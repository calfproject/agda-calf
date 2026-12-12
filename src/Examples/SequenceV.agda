{-# OPTIONS --type-in-type #-}

module Examples.SequenceV where

open import Cubical.Foundations.Function
open import Cubical.Foundations.Path
import Cubical.Foundations.GroupoidLaws as Grpd
open import Cubical.Foundations.Univalence
import Cubical.Data.List.Properties as List
import Cubical.Data.Nat.Properties as Nat
import Cubical.Data.Bool.Properties as Bool



open import Cubical.Data.Sigma using (map-snd; ΣPathP; Σ-contractFst; Σ-cong-snd)

open import Calf.Core.Abstract
open import Calf.Value hiding (empty)
open import Calf.Value.Abstraction
open import Calf.Value.Glue using (fracture-isEquiv; proj◦)
open import Calf.Value.List
open import Calf.Value.Nat
open import Calf.Value.Bool
open import Calf.Value.Product
open import Calf.Value.Sigma
open import Calf.Value.Open
open import Calf.Value.Closed as ●
open import Calf.Value.Empty
open import Calf.Value.Unit

isContr◦ : 𝒱 → 𝒱
isContr◦ X = Σ[ x ∈ X ] (∀ x' → x ≗ x')

module _ (E : 𝒱) (isSetE : isSet E) where

  record MonoidOn : 𝒱 where
    field
      Carrier : 𝒱
      is-set : isSet Carrier
      empty : Carrier
      append : Carrier → Carrier → Carrier
      identityˡ : (x : Carrier) → append empty x ≗ x
      identityʳ : (x : Carrier) → append x empty ≗ x
      assoc : (x y z : Carrier) → append (append x y) z ≗ append x (append y z)

    field
      singleton : E → Carrier
  open MonoidOn public


  record Hom (M N : MonoidOn) : 𝒱 where
    field
      Carrier : M .Carrier → N .Carrier
      empty : Carrier (M .empty) ≗ N .empty
      append : ∀ m m' → Carrier (M .append m m') ≗ N .append (Carrier m) (Carrier m')
      singleton : ∀ e → Carrier (M .singleton e) ≗ N .singleton e
  open Hom public

  Hom-path
    : {M N : MonoidOn} {f f' : Hom M N}
    → ((m : M .Carrier) → f .Carrier m ≡ f' .Carrier m)
    → f ≡ f'
  Hom-path p i .Carrier = funExt p i
  Hom-path {M} {N} {f} {f'} p i .empty abs =
    isProp→PathP
      (λ i → N .is-set (funExt p i (M .empty)) (N .empty))
      (f .empty abs) (f' .empty abs)
      i
  Hom-path {M} {N} {f} {f'} p i .append m m' abs =
    isProp→PathP
      (λ i →
         N .is-set (funExt p i (M .append m m'))
         (N .append (funExt p i m) (funExt p i m')))
      (f .append m m' abs) (f' .append m m' abs)
    i
  Hom-path {M} {N} {f} {f'} p i .singleton e abs =
    isProp→PathP
      (λ i → N .is-set (funExt p i (M .singleton e)) (N .singleton e))
      (f .singleton e abs) (f' .singleton e abs)
      i

  record Sequence : 𝒱 where
    field
      monoid-on : MonoidOn
      mapreduce : (M : MonoidOn) → isContr◦ (Hom monoid-on M)
  open Sequence public

  module Examples (S : Sequence) where
    T : 𝒱
    T = S .monoid-on .Carrier

    -- reverse empty = empty
    -- reverse (append s₁ s₂) = append (reverse s₂) (reverse s₁)
    -- reverse (singleton e) = singleton e

    rev : T → T
    rev =
      S .mapreduce
        (record
           { Carrier = T
           ; is-set = S .monoid-on .is-set
           ; empty = S .monoid-on .empty
           ; append = λ s₁ s₂ → S .monoid-on .append s₂ s₁
           ; identityˡ = S .monoid-on .identityʳ
           ; identityʳ = S .monoid-on .identityˡ
           ; assoc = λ s₁ s₂ s₃ → sym ∘ S .monoid-on .assoc s₃ s₂ s₁
           ; singleton = S .monoid-on .singleton
           })
        .fst
        .Carrier

    rev-rev : ∀ s → rev (rev s) ≗ s
    rev-rev = {!   !}

  list-monoid : MonoidOn
  list-monoid .Carrier = List E
  list-monoid .is-set = isSetList isSetE
  list-monoid .empty = []
  list-monoid .append = _++_
  list-monoid .identityˡ _ abs = refl
  list-monoid .identityʳ _ abs = List.++-unit-r _
  list-monoid .assoc l _ _ abs = List.++-assoc l _ _
  list-monoid .singleton = [_]

  list-seq-Hom : (M : MonoidOn) → List E → M .Carrier
  list-seq-Hom M = foldr (λ e m → M .append (M .singleton e) m) (M .empty)

  ++-Hom-append : (M : MonoidOn) (m m' : List E) →
    list-seq-Hom M (m ++ m') ≗ M .append (list-seq-Hom M m) (list-seq-Hom M m')
  ++-Hom-append M [] m' abs =
    sym (M .identityˡ (list-seq-Hom M  m') abs)
  ++-Hom-append M (x ∷ m) m' abs =
      list-seq-Hom M ((x ∷ m) ++ m')
    ≡⟨ cong (M .append (M .singleton x)) (++-Hom-append M m m' abs) ⟩
      M .append
        (M .singleton x)
        (M .append (list-seq-Hom M m) (list-seq-Hom M m'))
    ≡⟨ sym (M .assoc (M .singleton x) (list-seq-Hom M m) (list-seq-Hom M m') abs) ⟩
      M .append (list-seq-Hom M (x ∷ m)) (list-seq-Hom M m')
    ∎

  list-Hom-unique :
    (M : MonoidOn) (f : Hom list-monoid M) (abs : ⟨ ABS ⟩) (l : List E)  →
    list-seq-Hom M l ≡ f .Carrier l
  list-Hom-unique M f abs [] = sym (f .empty abs)
  list-Hom-unique M f abs (x ∷ xs) =
      list-seq-Hom M (x ∷ xs)
    ≡⟨ cong (λ hole → M .append hole (list-seq-Hom M xs))
         (sym (f .singleton x abs))
     ⟩
      M .append (f .Carrier ([ x ]))
        (list-seq-Hom M xs)
    ≡⟨ cong (λ hole → M .append (f .Carrier [ x ]) hole)
            (list-Hom-unique M f abs xs)
     ⟩
      M .append (f .Carrier [ x ]) (f .Carrier xs)
    ≡⟨ sym (f .append [ x ] xs abs) ⟩
      f .Carrier (x ∷ xs)
    ∎

  list-sequence : Sequence
  list-sequence .monoid-on = list-monoid
  list-sequence .mapreduce M .fst .Carrier = list-seq-Hom M
  list-sequence .mapreduce M .fst .empty abs = refl
  list-sequence .mapreduce M .fst .append m m' abs = ++-Hom-append M m m' abs
  list-sequence .mapreduce M .fst .singleton = λ e → M .identityʳ (M .singleton e)
  list-sequence .mapreduce M .snd f abs = Hom-path (list-Hom-unique M f abs)

  module Tree where
    module Abstraction where
      data Tree : 𝒱 where
        leaf : E → Tree
        null : Tree
        node : Tree → Tree → Tree

      trec : (M : MonoidOn) → Tree → M .Carrier
      trec M (leaf e) = M .singleton e
      trec M null = M .empty
      trec M (node t1 t2) = M .append (trec M t1) (trec M t2)

      χ : Tree → List E
      χ (leaf e) = [ e ]
      χ null = []
      χ (node t₁ t₂) = χ t₁ ++ χ t₂

      module TreePath where

        Cover : Tree → Tree → 𝒱
        Cover (leaf e1) (leaf e2) = e1 ≡ e2
        Cover null null = 1ᵛ
        Cover (node t1 t2) (node t1' t2') = Cover t1 t1' × Cover t2 t2'
        Cover (leaf _) null = 0ᵛ
        Cover (leaf _) (node _ _) = 0ᵛ
        Cover null (leaf _) = 0ᵛ
        Cover null (node _ _) = 0ᵛ
        Cover (node _ _) (leaf _) = 0ᵛ
        Cover (node _ _) null = 0ᵛ

        reflCode : (t : Tree) → Cover t t
        reflCode (leaf _) = refl
        reflCode null = tt
        reflCode (node t1 t2) = reflCode t1 , reflCode t2

        encode : (t1 t2 : Tree) → (p : t1 ≡ t2) → Cover t1 t2
        encode t1 _ = J (λ t2 _ → Cover t1 t2) (reflCode t1)

        encodeRefl : (t : Tree) → encode t t refl ≡ reflCode t
        encodeRefl t1 = JRefl (λ t2 _ → Cover t1 t2) (reflCode t1)

        decode : (t1 t2 : Tree) → Cover t1 t2 → t1 ≡ t2
        decode (leaf e1) (leaf e2) p = cong leaf p
        decode null null _ = refl
        decode (node t1 t2) (node t1' t2') (p1 , p2) =
          cong₂ node (decode t1 t1' p1) (decode t2 t2' p2)

        decodeRefl : (t : Tree) → decode t t (reflCode t) ≡ refl
        decodeRefl (leaf e) = refl
        decodeRefl null = refl
        decodeRefl (node t1 t2) =
          cong₂ (λ p1 p2 → cong₂ node p1 p2) (decodeRefl t1) (decodeRefl t2)

        decodeEncode : (t1 t2 : Tree) → (p : t1 ≡ t2)
          → decode t1 t2 (encode t1 t2 p) ≡ p
        decodeEncode t1 _ =
          J (λ t2 p → decode t1 t2 (encode t1 t2 p) ≡ p)
            (cong (decode t1 t1) (encodeRefl t1) ∙ decodeRefl t1 )

        isOfHLevelCover : (n : HLevel) (p : isOfHLevel (suc (suc n)) E)
          (t1 t2 : Tree) → isOfHLevel (suc n) (Cover t1 t2)
        isOfHLevelCover n p (leaf e1) (leaf e2) = p e1 e2
        isOfHLevelCover n p null null = (isProp→isOfHLevelSuc n isProp1ᵛ)
        isOfHLevelCover n p (node t1 t2) (node t1' t2') =
          isOfHLevelΣ (suc n) (isOfHLevelCover n p t1 t1')
            (λ _ → isOfHLevelCover n p t2 t2')
        isOfHLevelCover n p (leaf _) null = (isProp→isOfHLevelSuc n isProp0ᵛ)
        isOfHLevelCover n p (leaf _) (node _ _) = (isProp→isOfHLevelSuc n isProp0ᵛ)
        isOfHLevelCover n p null (leaf _) = (isProp→isOfHLevelSuc n isProp0ᵛ)
        isOfHLevelCover n p null (node _ _) = (isProp→isOfHLevelSuc n isProp0ᵛ)
        isOfHLevelCover n p (node _ _) (leaf _) = (isProp→isOfHLevelSuc n isProp0ᵛ)
        isOfHLevelCover n p (node _ _) null = (isProp→isOfHLevelSuc n isProp0ᵛ)

      isOfHLevelTree : (n : HLevel) → isOfHLevel (suc (suc n)) E
        → isOfHLevel (suc (suc n)) Tree
      isOfHLevelTree n ofLevel t1 t2 =
        isOfHLevelRetract (suc n)
          (TreePath.encode t1 t2)
          (TreePath.decode t1 t2)
          (TreePath.decodeEncode t1 t2)
          (TreePath.isOfHLevelCover n ofLevel t1 t2)

      isSetTree : isSet E → isSet Tree
      isSetTree = isOfHLevelTree 0

      trec-coherent : (M : MonoidOn) (t : Tree) →
        trec M t ≗ list-seq-Hom M (χ t)
      trec-coherent M (leaf e) abs = sym (M .identityʳ (M .singleton e) abs)
      trec-coherent M null abs = refl
      trec-coherent M (node t1 t2) abs =
          trec M (node t1 t2)
        ≡⟨ cong₂ (M .append) (trec-coherent M t1 abs) (trec-coherent M t2 abs) ⟩
          M .append
            (list-sequence .mapreduce M .fst .Carrier (χ t1))
            (list-sequence .mapreduce M .fst .Carrier (χ t2))
        ≡⟨ sym (++-Hom-append M (χ t1) (χ t2) abs) ⟩
          list-sequence .mapreduce M .fst .Carrier (χ (node t1 t2))
        ∎

      tree-seq-Hom : (M : MonoidOn) → Abstraction χ → M .Carrier
      tree-seq-Hom M =
        square χ id (trec M)
          (list-seq-Hom M)
          (trec-coherent M)
        ⨾ invEq (Abstraction-id (M .Carrier))

      tree-Hom-open : (M : MonoidOn) (t : Abstraction χ) (abs : ⟨ ABS ⟩) →
        tree-seq-Hom M t ≡ list-seq-Hom M (proj◦ t abs)
      tree-Hom-open M t abs = ua→⁻ lemma t
        where
          lemma :
            PathP (λ i → ua (Abstraction-open χ abs) i → M .Carrier)
            (tree-seq-Hom M)
            (list-seq-Hom M)
          lemma =
              congP
                (λ i hole → hole ⨾ (Abstraction-id-openP (M .Carrier) abs) i)
                (square-openP χ id (trec M) (list-seq-Hom M) (trec-coherent M) abs)

      tree-seq-empty : Abstraction χ
      tree-seq-empty = triangle χ null [] refl

      tree-seq-append : Abstraction χ → Abstraction χ → Abstraction χ
      tree-seq-append = square₂ χ χ χ node _++_ λ _ _ _ → refl

      tree-seq-singl : E → Abstraction χ
      tree-seq-singl e = triangle χ (leaf e) [ e ] refl

      tree-monoid : MonoidOn
      tree-monoid .Carrier = Abstraction χ
      tree-monoid .is-set =
        isSetAbstraction (isSetTree isSetE) (isSetList isSetE)
      tree-monoid .empty = tree-seq-empty
      tree-monoid .append = tree-seq-append
      tree-monoid .identityˡ x abs = Abstraction-path-open abs refl
      tree-monoid .identityʳ x abs =
        Abstraction-path-open abs (List.++-unit-r (proj◦ x abs))
      tree-monoid .assoc x y z abs =
        Abstraction-path-open abs
          (List.++-assoc (proj◦ x abs) (proj◦ y abs) (proj◦ z abs))
      tree-monoid .singleton e = tree-seq-singl e

      tree-empty-unique : (abs : ⟨ ABS ⟩) →
        (invEq (Abstraction-open χ abs) []) ≡ tree-seq-empty
      tree-empty-unique abs = Abstraction-path-open abs refl

      tree-append-unique : (l l' : List E) (abs : ⟨ ABS ⟩) →
        (invEq (Abstraction-open χ abs) (l ++ l'))
        ≡
        tree-seq-append
          (invEq (Abstraction-open χ abs) l)
          (invEq (Abstraction-open χ abs) l')
      tree-append-unique l l' abs = Abstraction-path-open abs $
          proj◦ (invEq (Abstraction-open χ abs) (l ++ l')) abs
        ≡⟨ secEq (Abstraction-open χ abs) (l ++ l') ⟩
          l ++ l'
        ≡⟨
           cong₂ _++_
             (sym $ secEq (Abstraction-open χ abs) l)
             (sym $ secEq (Abstraction-open χ abs) l') ⟩
          proj◦ (tree-seq-append
            (invEq (Abstraction-open χ abs) l)
            (invEq (Abstraction-open χ abs) l'))
            abs
        ∎

      tree-singl-unique : (e : E) (abs : ⟨ ABS ⟩) →
        invEq (Abstraction-open χ abs) [ e ] ≡ tree-seq-singl e
      tree-singl-unique e abs =
        Abstraction-path-open abs (secEq (Abstraction-open χ abs) [ e ])

      Hom-tree→Hom-list :
        (M : MonoidOn) (abs : ⟨ ABS ⟩)  → Hom tree-monoid M → Hom list-monoid M
      Hom-tree→Hom-list M abs t .Carrier =
        t .Carrier ∘ invEq (Abstraction-open χ abs)
      Hom-tree→Hom-list M abs t .empty _ =
          Hom-tree→Hom-list M abs t .Carrier (list-monoid .empty)
        ≡⟨ cong (t .Carrier) (tree-empty-unique abs) ⟩
          t .Carrier tree-seq-empty
        ≡⟨ t .empty abs ⟩
          M .empty
        ∎
      Hom-tree→Hom-list M abs t .append m m' _ =
          Hom-tree→Hom-list M abs t .Carrier (list-monoid .append m m')
        ≡⟨ cong (t .Carrier) (tree-append-unique m m' abs) ⟩
          t .Carrier (tree-seq-append
            (invEq (Abstraction-open χ abs) m)
            (invEq (Abstraction-open χ abs) m'))
        ≡⟨
           t .append
             (invEq (Abstraction-open χ abs) m)
             (invEq (Abstraction-open χ abs) m')
             abs
         ⟩
          M .append
            (t .Carrier (invEq (Abstraction-open χ abs) m))
            (t .Carrier (invEq (Abstraction-open χ abs) m'))
        ∎
      Hom-tree→Hom-list M abs t .singleton e _ =
          Hom-tree→Hom-list M abs t .Carrier [ e ]
        ≡⟨ cong (t .Carrier) (tree-singl-unique e abs) ⟩
          t .Carrier (tree-seq-singl e)
        ≡⟨ t .singleton e abs ⟩
          M .singleton e
        ∎

      tree-sequence : Sequence
      tree-sequence .monoid-on = tree-monoid
      tree-sequence .mapreduce M .fst .Carrier = tree-seq-Hom M
      tree-sequence .mapreduce M .fst .empty abs =
        tree-Hom-open M tree-seq-empty abs
      tree-sequence .mapreduce M .fst .append m m' abs =
          tree-seq-Hom M (tree-sequence .monoid-on .append m m')
        ≡⟨ tree-Hom-open M (tree-seq-append m m') abs ⟩
          list-seq-Hom M ((proj◦ m abs) ++ (proj◦ m' abs))
        ≡⟨ ++-Hom-append M (proj◦ m abs) (proj◦ m' abs) abs ⟩
          M .append
            (list-seq-Hom M (proj◦ m abs))
            (list-seq-Hom M (proj◦ m' abs))
        ≡⟨ cong₂ (M .append)
                 (sym (tree-Hom-open M m abs))
                 (sym (tree-Hom-open M m' abs))
         ⟩
          M .append (tree-seq-Hom M m) (tree-seq-Hom M m')
        ∎
      tree-sequence .mapreduce M .fst .singleton e abs =
          tree-seq-Hom M (tree-seq-singl e)
        ≡⟨ tree-Hom-open M (tree-seq-singl e) abs ⟩
          M .append (M .singleton e) (M .empty)
        ≡⟨ M .identityʳ (M .singleton e) abs ⟩
          M .singleton e
        ∎
      tree-sequence .mapreduce M .snd f abs = Hom-path hom-lemma
       where
         hom-lemma : (m : Abstraction χ) →
           tree-seq-Hom M m ≡ f .Carrier m
         hom-lemma m =
             tree-seq-Hom M m
           ≡⟨ tree-Hom-open M m abs ⟩
             list-seq-Hom M (proj◦ m abs)
           ≡⟨ list-Hom-unique M (Hom-tree→Hom-list M abs f) abs (proj◦ m abs) ⟩
             Hom-tree→Hom-list M abs f .Carrier (proj◦ m abs)
           ≡⟨ cong (f .Carrier) (retEq (Abstraction-open χ abs) m) ⟩
             f .Carrier m
           ∎


    module Quotient where
      data Tree• : 𝒱 where
        leaf : E → Tree•
        null : Tree•
        node : Tree• → Tree• → Tree•
        identityˡ• : ∀ t → node null t ≗ t
        identityʳ• : ∀ t → node t null ≗ t
        assoc• : ∀ t₁ t₂ t₃ → node (node t₁ t₂) t₃ ≗ node t₁ (node t₂ t₃)
        squash : isSet Tree•

      tqrec : (M : MonoidOn) → Tree• → M .Carrier
      tqrec M (leaf e) = M .singleton e
      tqrec M null = M .empty
      tqrec M (node t1 t2) = M .append (tqrec M t1) (tqrec M t2)
      tqrec M (identityˡ• t abs i) = M .identityˡ (tqrec M t) abs i
      tqrec M (identityʳ• t abs i) = M .identityʳ (tqrec M t) abs i
      tqrec M (assoc• t1 t2 t3 abs i) =
        M .assoc (tqrec M t1) (tqrec M t2) (tqrec M t3) abs i
      tqrec M (squash t1 t2 x y i j) =
        M .is-set (tqrec M t1) (tqrec M t2)
          (cong (tqrec M) x) (cong (tqrec M) y) i j

      tqind-prop :
        {P : Tree• → 𝒱}
        → (∀ t → isProp (P t))
        → (∀ e → P (leaf e))
        → P null
        → (∀ {t₁ t₂} → P t₁ → P t₂ → P (node t₁ t₂))
        → (t : Tree•)
        → P t
      tqind-prop isPropP pleaf pnull pnode (leaf e) = pleaf e
      tqind-prop isPropP pleaf pnull pnode null = pnull
      tqind-prop isPropP pleaf pnull pnode (node t₁ t₂) =
        pnode (tqind-prop isPropP pleaf pnull pnode t₁)
              (tqind-prop isPropP pleaf pnull pnode t₂)
      tqind-prop isPropP pleaf pnull pnode (identityˡ• t abs i) =
        isProp→PathP (λ i → isPropP (identityˡ• t abs i))
          (pnode pnull (tqind-prop isPropP pleaf pnull pnode t))
          (tqind-prop isPropP pleaf pnull pnode t)
          i
      tqind-prop isPropP pleaf pnull pnode (identityʳ• t abs i) =
        isProp→PathP (λ i → isPropP (identityʳ• t abs i))
          (pnode (tqind-prop isPropP pleaf pnull pnode t) pnull)
          (tqind-prop isPropP pleaf pnull pnode t)
          i
      tqind-prop isPropP pleaf pnull pnode (assoc• t1 t2 t3 abs i) =
        isProp→PathP (λ i → isPropP (assoc• t1 t2 t3 abs i))
          (pnode (pnode
            (tqind-prop isPropP pleaf pnull pnode t1)
            (tqind-prop isPropP pleaf pnull pnode t2))
            (tqind-prop isPropP pleaf pnull pnode t3))
          ((pnode
            (tqind-prop isPropP pleaf pnull pnode t1) (pnode
            (tqind-prop isPropP pleaf pnull pnode t2)
            (tqind-prop isPropP pleaf pnull pnode t3))))
          i
      tqind-prop isPropP pleaf pnull pnode (squash t1 t2 x y i j) =
        isOfHLevel→isOfHLevelDep 2 (isProp→isSet ∘ isPropP ) _ _
          (cong (tqind-prop isPropP pleaf pnull pnode) x)
          (cong (tqind-prop isPropP pleaf pnull pnode) y)
          (squash t1 t2 x y) i j
        

      tree-sequence : Sequence
      tree-sequence .monoid-on .Carrier = Tree•
      tree-sequence .monoid-on .is-set = squash
      tree-sequence .monoid-on .empty = null
      tree-sequence .monoid-on .append = node
      tree-sequence .monoid-on .identityˡ = identityˡ•
      tree-sequence .monoid-on .identityʳ = identityʳ•
      tree-sequence .monoid-on .assoc = assoc•
      tree-sequence .monoid-on .singleton = leaf
      tree-sequence .mapreduce M .fst .Carrier = tqrec M
      tree-sequence .mapreduce M .fst .empty abs = refl
      tree-sequence .mapreduce M .fst .append t1 t2 abs = refl
      tree-sequence .mapreduce M .fst .singleton e abs = refl
      tree-sequence .mapreduce M .snd f abs =
        Hom-path $
        tqind-prop (λ _ → M .is-set _ _)
          (λ e → sym (f .singleton e abs))
          (sym (f .empty abs))
          λ {t1} {t2} ih1 ih2 →
              tqrec M (node t1 t2)
            ≡⟨ cong₂ (M .append) ih1 ih2 ⟩
              M .append (f .Carrier t1) (f .Carrier t2)
            ≡⟨ sym (f .append t1 t2 abs) ⟩
              f .Carrier (node t1 t2)
            ∎

  module RedBlackTree where
    data Color : 𝒱 where
      red black : Color

    variable
      c₁ c₂ c : Color
      n₁ n₂ n : ℕ

    data LeafInvariant : Color → ℕ → 𝒱 where
      black : LeafInvariant black zero

    data Invariant : (c₁ c₂ c : Color) (n₁ n₂ n : ℕ) → 𝒱 where
      black : Invariant c₁ c₂ black n n (suc n)
      red : Invariant black black red n n n

    module Abstraction where
      data IRBT : Color → ℕ → 𝒱 where
        leaf : LeafInvariant c n → E → IRBT c n
        null : LeafInvariant c n → IRBT c n
        node :
            Invariant c₁ c₂ c n₁ n₂ n
          → IRBT c₁ n₁ → IRBT c₂ n₂ → IRBT c n

      RBT : 𝒱
      RBT = Σ[ c ∈ Color ] Σ[ n ∈ ℕ ] IRBT c n

      elements : IRBT c n → List E
      elements (leaf _ e) = [ e ]
      elements (null _) = []
      elements (node _ t₁ t₂) = elements t₁ ++ elements t₂

      χ : RBT → List E
      χ (_ , _ , t) = elements t

      rbt-sequence : Sequence
      rbt-sequence .monoid-on .Carrier = Abstraction χ
      rbt-sequence .monoid-on .is-set = isSetAbstraction {!   !} (isSetList isSetE)
      rbt-sequence .monoid-on .empty = {!   !}
      rbt-sequence .monoid-on .append = {! node ?  !}
      rbt-sequence .monoid-on .identityˡ = {!   !}
      rbt-sequence .monoid-on .identityʳ = {!   !}
      rbt-sequence .monoid-on .assoc = {!   !}
      rbt-sequence .monoid-on .singleton = {!   !}
      rbt-sequence .mapreduce = {!   !}

    module Quotient where
      LeafInvariant• : ● Color → ● ℕ → 𝒱
      LeafInvariant• c• n• = {!   !}

      Invariant• : (c₁• c₂• c• : ● Color) (n₁• n₂• n• : ● ℕ) → 𝒱
      Invariant• = {!   !}

      variable
        c₁• c₂• c• : ● Color
        n₁• n₂• n• : ● ℕ

      data Tree• : ● Color → ● ℕ → 𝒱 where
        leaf : LeafInvariant• c• n• → E → Tree• c• n•
        null : LeafInvariant• c• n• → Tree• c• n•
        node :
            Invariant• c₁• c₂• c• n₁• n₂• n•
          → Tree• c₁• n₁• → Tree• c₂• n₂• → Tree• c• n•
        identityˡ• : ∀ inv linv t
          → node {c₁•} {c•} {c•} {n₁•} {n•} {n•} inv (null linv) t ≗ t
        identityʳ• : {!   !}
        assoc• : {!   !}
        squash : isSet (Tree• c₁• n₁•)

      RBT• : 𝒱
      RBT• = Σ[ c• ∈ ● Color ] Σ[ n• ∈ ● ℕ ] Tree• c• n•

      rbt-sequence : Sequence
      rbt-sequence .monoid-on .Carrier = RBT•
      rbt-sequence .monoid-on .is-set =
        isSetΣ (isSet● {!   !}) λ _ →
        isSetΣ (isSet● isSetℕ) λ _ →
        squash
      rbt-sequence .monoid-on .empty = η• black , η• zero , null {!   !}
      rbt-sequence .monoid-on .append = {!   !}
      rbt-sequence .monoid-on .identityˡ = {!   !}
      rbt-sequence .monoid-on .identityʳ = {!   !}
      rbt-sequence .monoid-on .assoc = {!   !}
      rbt-sequence .monoid-on .singleton = {!   !}
      rbt-sequence .mapreduce = {!   !}


demo : List ℕ
demo =
  M.rev (app (sing 1) (sing 7))
  where
    S = list-sequence ℕ isSetℕ -- Tree.Quotient.tree-sequence ℕ isSetℕ
    app = S .monoid-on .append
    sing = S .monoid-on .singleton
    emp = S .monoid-on .empty
    module M = Examples ℕ isSetℕ S
