/-
Labels for the cells of a functor by the cells of a sub-4-category of the Morita 4-category of
braided tensor categories.
-/
import Canon.PrTensor.Presentation

/-!
# Labels by the cells of a sub-4-category of `BrTens`

A presentation of a functor as a sub-4-category `S` of the Morita 4-category `BrTens` of braided
tensor categories consists of labels for its cells and of the condition that it is this part of the
Morita 4-category.  The labels alone form the structure `PrTensor.BrTensLabels`, and
`PrTensor.isPartOfBrTens_iff` says with them what it means to be that part.
-/

namespace PrTensor

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe v u

variable {k : Type u} [Field k]

set_option genInjectivity false in
/-- Labels for the cells of a functor `A` from Segal's category `Γ` to 4-uple simplicial spaces by
the cells of a sub-4-category `S` of `BrTens`.

The functor `A` is a symmetric monoidal complete 4-fold Segal space, and `A⟨1⟩` carries
the cells of `S`: braided tensor categories of `S` label objects (`obj`), central algebras of
`S` between `X` and `Y` arrows from `obj X` to `obj Y` (`one`), centered bimodule categories
the 2-morphisms between these (`two`), centered bimodule functors the 3-morphisms (`three`)
and bimodule transformations the 4-morphisms (`four`). The labels exhaust the cells of every
dimension up to equivalence, and `four` is a bijection onto the path components of spaces that
are homotopy discrete. Identities and compositions are those that `S` inherits from `BrTens`
(`PrTensor.BrTensPresentation.MatchesComposition`).

The category of vector spaces labels a unit object, and the monoidal product of objects and of
1-, 2-, 3- and 4-morphisms is their Deligne–Kelly product, through one family of
identifications in each dimension, under which the symmetry of `A` exchanges the two factors
of a product of objects (`PrTensor.BrTensPresentation.MatchesProduct`).

Induced functors are determined up to isomorphism only, so composites of transformations are
matched for diagrams of functors and transformations. -/
structure BrTensLabels (S : SubBrTens k) (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4) where
  /-- The object labelled by a braided tensor category. -/
  obj : S.Obj → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism labelled by a central algebra. -/
  one {X Y : S.Obj} : S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj
  /-- The 2-morphism labelled by a centered bimodule category. -/
  two {X Y : S.Obj} {C D : S.One X Y} :
    S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj
  /-- The 3-morphism labelled by a centered bimodule functor. -/
  three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} :
    S.Three M N →
      ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).Obj
  /-- The 4-morphism labelled by a bimodule transformation. -/
  four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} :
    (f.1 ⟶ g.1) →
      (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj
  /-- Every object is equivalent to the object of a braided tensor category. -/
  obj_essSurj : ∀ x : (A.obj (1 : ℕ)).Obj, ∃ X, IsEquivalentObj (A.obj (1 : ℕ)) (obj X) x
  /-- Every 1-morphism is equivalent to that of a central algebra. -/
  one_essSurj : ∀ {X Y : S.Obj} (x : ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj),
    ∃ C : S.One X Y, IsEquivalentObj _ (one C) x
  /-- Every 2-morphism is equivalent to that of a centered bimodule category. -/
  two_essSurj : ∀ {X Y : S.Obj} {C D : S.One X Y}
    (x : (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj),
    ∃ M : S.Two C D, IsEquivalentObj _ (two M) x
  /-- Every 3-morphism is equivalent to that of a centered bimodule functor. -/
  three_essSurj : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (x : ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).Obj),
    ∃ f : S.Three M N, IsEquivalentObj _ (three f) x
  /-- Every 4-morphism lies in the path component of that of a bimodule transformation. -/
  four_surjective : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (x : (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj),
    ∃ η : f.1 ⟶ g.1, IsEquivalentObj _ (four η) x
  /-- Distinct bimodule transformations give 4-morphisms in distinct path components. -/
  four_injective : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (η θ : f.1 ⟶ g.1), IsEquivalentObj _ (four η) (four θ) → η = θ
  /-- The spaces of 4-morphisms are homotopy discrete. -/
  four_discrete : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N),
    IsHomotopyDiscrete
      (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).core
  /-- Compositions and identities are those of the Morita 4-category. -/
  matchesComposition :
    BrTensPresentation.MatchesComposition S (A.obj (1 : ℕ)) obj @one @two @three @four
  /-- The functor `A` is a symmetric monoidal 4-fold Segal space. -/
  symmetricMonoidal : IsSymmetricMonoidal A
  /-- Every value of the functor `A` is a complete 4-fold Segal space. -/
  complete_values : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)
  /-- The unit object is the category of vector spaces. -/
  obj_vect : IsUnitObj A (obj ⟨BrTensCat.vect k, S.obj_vect⟩)
  /-- The monoidal product is the Deligne–Kelly product in every dimension. -/
  matchesProduct : BrTensPresentation.MatchesProduct S A obj @one @two @three @four

/-- A map `F` of functors on Segal's category *carries* the labels `P'` by the cells of `S` to the
labels `P` by all cells of `BrTens` if it sends every labelled cell to the one with the same
label. -/
structure BrTensLabels.IsCarried {S : SubBrTens k} {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P' : BrTensLabels S A') (P : BrTensLabels (⊤ : SubBrTens k) A) (F : A' ⟶ A) : Prop where
  obj (X : S.Obj) : objMap (F.app (1 : ℕ)) (P'.obj X) = P.obj (topObj X)
  one {X Y : S.Obj} (C : S.One X Y) :
    objMap (homSpaceMapOfEq (F.app (1 : ℕ)) (obj X) (obj Y)) (P'.one C) = P.one (topOne C)
  two {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (F.app (1 : ℕ)) (obj X) (obj Y)) (one C) (one D))
      (P'.two M) = P.two (topTwo M)
  three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (F.app (1 : ℕ)) (obj X) (obj Y))
      (one C) (one D)) (two M) (two N)) (P'.three f) = P.three (topThree f)
  four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
      (F.app (1 : ℕ)) (obj X) (obj Y)) (one C) (one D)) (two M) (two N)) (three f) (three g))
        (P'.four η) = P.four (f := topThree f) (g := topThree g) η

section

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- The labels of a structure label the cells in the sense of presentations. -/
theorem BrTensLabels.isLabelling (L : BrTensLabels S A) :
    BrTensPresentation.IsLabelling S A L.obj @L.one @L.two @L.three @L.four :=
  ⟨⟨L.symmetricMonoidal, L.complete_values⟩,
    ⟨L.obj_essSurj, L.one_essSurj, L.two_essSurj, L.three_essSurj, L.four_surjective,
      L.four_injective, L.four_discrete⟩,
    L.matchesComposition, L.obj_vect, L.matchesProduct⟩

/-- Functions that label the cells in the sense of presentations, as a structure. -/
abbrev BrTensPresentation.IsLabelling.labels {obj : S.Obj → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) →
        (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
          (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : BrTensPresentation.IsLabelling S A obj @one @two @three @four) : BrTensLabels S A where
  obj := obj
  one := one
  two := two
  three := three
  four := four
  obj_essSurj := h.2.1.1
  one_essSurj := h.2.1.2.1
  two_essSurj := h.2.1.2.2.1
  three_essSurj := h.2.1.2.2.2.1
  four_surjective := h.2.1.2.2.2.2.1
  four_injective := h.2.1.2.2.2.2.2.1
  four_discrete := h.2.1.2.2.2.2.2.2
  matchesComposition := h.2.2.1
  symmetricMonoidal := h.1.1
  complete_values := h.1.2
  obj_vect := h.2.2.2.1
  matchesProduct := h.2.2.2.2

/-- The labels of a presentation. -/
abbrev BrTensPresentation.toBrTensLabels (P : BrTensPresentation S A) : BrTensLabels S A :=
  P.isLabelling.labels

/-- Labels for the cells of the part of `BrTens` with the cells of `S` present it as that part. -/
abbrev BrTensLabels.presentation (L : BrTensLabels S A) (h : IsPartOfBrTens S A) :
    BrTensPresentation S A where
  obj := L.obj
  one := L.one
  two := L.two
  three := L.three
  four := L.four
  isLabelling := L.isLabelling
  isPart := h

/-- A functor is the part of `BrTens` with the cells of `S` exactly when it is levelwise equivalent
to one whose labels by these cells are carried to labels of the Morita 4-category by all cells. -/
theorem isPartOfBrTens_iff : IsPartOfBrTens S A ↔
    ∃ (B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4) (P : BrTensLabels (⊤ : SubBrTens k) B)
      (P' : BrTensLabels S B') (F : B' ⟶ B),
      IsMoritaPr k 2 B ∧ P'.IsCarried P F ∧ IsLevelwiseEquivalent A B' := by
  constructor
  · rintro ⟨B, B', F, _, _, _, _, _, _, _, _, _, _, hB, hA, h, h', h₀, h₁, h₂, h₃, h₄⟩
    exact ⟨B, B', h.labels, h'.labels, F, hB, ⟨h₀, h₁, h₂, h₃, h₄⟩, hA⟩
  · rintro ⟨B, B', P, P', F, hB, ⟨h₀, h₁, h₂, h₃, h₄⟩, hA⟩
    exact ⟨B, B', F, P.obj, @P.one, @P.two, @P.three, @P.four, P'.obj, @P'.one, @P'.two,
      @P'.three, @P'.four, hB, hA, P.isLabelling, P'.isLabelling, h₀, h₁, h₂, h₃, h₄⟩

end

end PrTensor
