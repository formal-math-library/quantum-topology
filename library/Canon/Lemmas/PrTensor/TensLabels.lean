/-
Labels for the cells of a functor by the cells of the Morita 3-category of tensor categories.
-/
import Canon.PrTensor.Presentation.Tens

/-!
# Labels by the cells of `Tens`

A presentation of a functor as the Morita 3-category `Tens` of tensor categories consists of labels
for its cells and of the condition that it is this Morita 3-category.  The labels alone form the
structure `PrTensor.TensLabels`.
-/

namespace PrTensor

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

universe v u

variable {k : Type u} [Field k]

set_option genInjectivity false in
/-- Labels for the cells of a functor `A` from Segal's category `Γ` to 3-uple simplicial spaces by
the cells of `Tens`.

The functor `A` is a symmetric monoidal complete 3-fold Segal space, and `A⟨1⟩` carries the cells of
`Tens`: tensor categories label objects, bimodule categories 1-morphisms, bimodule functors
2-morphisms and bimodule transformations 3-morphisms. The labels exhaust the cells of every
dimension up to equivalence, `three` is a bijection onto the path components of spaces that are
homotopy discrete, the identity bimodule categories, functors and transformations label identities
(`PrTensor.TensPresentation.LabelsIdentities`), and compositions are the relative Deligne–Kelly
product along an object and composition of functors and of transformations above it, naturally
(`PrTensor.TensPresentation.MatchesComposition`). The category of vector spaces labels a unit
object, and the monoidal product of objects and of 1-, 2- and 3-morphisms is their Deligne–Kelly
product, through one family of identifications in each dimension, under which the symmetry of `A`
exchanges the two factors of a product of objects (`PrTensor.TensPresentation.MatchesProduct`). -/
structure TensLabels (k : Type u) [Field k]
    (A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3) where
  /-- The object labelled by a tensor category. -/
  obj : TensCat k → (A.obj (1 : ℕ)).Obj
  /-- The 1-morphism labelled by a bimodule category. -/
  one {C D : TensCat k} : BimodCatB C D → ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj
  /-- The 2-morphism labelled by a cocontinuous bimodule functor. -/
  two {C D : TensCat k} {M N : BimodCatB C D} :
    (M ⟶ N) → (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj
  /-- The 3-morphism labelled by a bimodule transformation. -/
  three {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} :
    (f ⟶ g) →
      ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj
  /-- Every object is equivalent to the object of a tensor category. -/
  obj_essSurj : ∀ x : (A.obj (1 : ℕ)).Obj, ∃ C, IsEquivalentObj (A.obj (1 : ℕ)) (obj C) x
  /-- Every 1-morphism is equivalent to that of a bimodule category. -/
  one_essSurj : ∀ {C D : TensCat k} (x : ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj),
    ∃ M : BimodCatB C D, IsEquivalentObj ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)) (one M) x
  /-- Every 2-morphism is equivalent to that of a cocontinuous bimodule functor. -/
  two_essSurj : ∀ {C D : TensCat k} {M N : BimodCatB C D}
    (x : (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj),
    ∃ f : M ⟶ N,
      IsEquivalentObj (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N))
        (two f) x
  /-- Every 3-morphism lies in the path component of that of a bimodule transformation. -/
  three_surjective : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}
    (x : ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj),
    ∃ η : f ⟶ g,
      IsEquivalentObj
        ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
          (two f) (two g)) (three η) x
  /-- Distinct bimodule transformations give 3-morphisms in distinct path components. -/
  three_injective : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η θ : f ⟶ g),
    IsEquivalentObj
        ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
          (two f) (two g)) (three η) (three θ) →
      η = θ
  /-- The spaces of 3-morphisms are homotopy discrete. -/
  three_discrete : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N),
    IsHomotopyDiscrete
      ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).core
  /-- Identities are those of the Morita 3-category. -/
  labelsIdentities : TensPresentation.LabelsIdentities obj @one @two @three
  /-- Compositions are those of the Morita 3-category. -/
  matchesComposition : TensPresentation.MatchesComposition obj @one @two @three
  /-- The functor `A` is a symmetric monoidal complete 3-fold Segal space. -/
  monoidal : IsSymmetricMonoidalComplete A
  /-- The unit object is the category of vector spaces. -/
  obj_vect : IsUnitObj A (obj (BrTensCat.vect k).toTensCat)
  /-- The monoidal product is the Deligne–Kelly product in every dimension. -/
  matchesProduct : TensPresentation.MatchesProduct A obj @one @two @three

/-- The labels of a presentation. -/
abbrev TensPresentation.toTensLabels {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) : TensLabels k A where
  obj := P.obj
  one := P.one
  two := P.two
  three := P.three
  obj_essSurj := P.obj_essSurj
  one_essSurj := P.one_essSurj
  two_essSurj := P.two_essSurj
  three_surjective := P.three_surjective
  three_injective := P.three_injective
  three_discrete := P.three_discrete
  labelsIdentities := P.labelsIdentities
  matchesComposition := P.matchesComposition
  monoidal := P.monoidal
  obj_vect := P.obj_vect
  matchesProduct := P.matchesProduct

/-- Labels for the cells of the Morita 3-category of algebras in `Pr` present it as `Tens`. -/
abbrev TensLabels.presentation {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (L : TensLabels k A)
    (h : IsMoritaPr k 1 A) : TensPresentation k A where
  obj := L.obj
  one := L.one
  two := L.two
  three := L.three
  cells := ⟨L.obj_essSurj, L.one_essSurj, L.two_essSurj, L.three_surjective, L.three_injective,
    L.three_discrete⟩
  labelsIdentities := L.labelsIdentities
  matchesComposition := L.matchesComposition
  monoidal := L.monoidal
  obj_vect := L.obj_vect
  matchesProduct := L.matchesProduct
  isMoritaPr := h

end PrTensor
