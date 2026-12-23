/-
Müger's modularity criterion for the twist of a spherical structure.
-/
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Modularity of a braided spherical fusion category

Let `C` be a braided spherical fusion category over an algebraically closed field `k`, with the
twist `TensorCat.pivotalTwist C` of its spherical structure.

* `TensorCat.premodularDimAux_pivotalTwist_eq_categoryDim`: the sum `∑ d(X)²` computed with
  this twist is the dimension of the spherical category, the sum of the squares of the dimensions
  of the chosen simple objects.
* `TensorCat.isModular_pivotalTwist_iff_categoryDim`: `C` is modular for this twist if and only
  if its
  dimension is not zero and its Müger centre is trivial (Müger's criterion,
  `TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`, without any
  hypothesis on the characteristic).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- In a braided spherical category, the dimension of an object with respect to the twist of the
spherical structure is its dimension as an object of the spherical category. -/
theorem ribbonScalarDim_pivotalTwist (X : C) :
    ribbonScalarDim k (pivotalTwist C pivotalIso pivotalIso_naturality) X =
      PivotalCategoryB.scalarDim k X := by
  rw [ribbonScalarDim, ribbonDim_pivotalTwist, ← IsSpherical.leftTrace_eq_rightTrace]
  rfl

/-- In a braided spherical category, the sum `∑ d(X)²` computed with the twist of the
spherical structure is the sum of the squares of the dimensions of the chosen simple objects. -/
theorem premodularDimAux_pivotalTwist_eq_categoryDim :
    premodularDimAux k (pivotalTwist C pivotalIso pivotalIso_naturality) =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) := by
  unfold premodularDimAux PivotalCategoryB.categoryDim
  exact finsum_congr fun a => by rw [ribbonScalarDim_pivotalTwist]

variable [IsAlgClosed k] [IsFusion k C]

/-- **Müger's criterion for a braided spherical fusion category.** Over an algebraically closed
field, a braided spherical fusion category is modular, for the twist of the spherical
structure, if and only if its dimension is not zero and its Müger centre is trivial. -/
theorem isModular_pivotalTwist_iff_categoryDim :
    IsModular k (pivotalTwist C pivotalIso pivotalIso_naturality) ↔
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 ∧
        HasTrivialMugerCenter C := by
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have hC : IsPremodular k (pivotalTwist C pivotalIso pivotalIso_naturality) :=
    ⟨inferInstance, isRibbon_pivotalTwist_of_isTwist k (isTwist_pivotalTwist C) fun X hX =>
      exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2⟩
  rw [isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k (pivotalTwist C
    pivotalIso pivotalIso_naturality) hC hsplit,
    premodularDim, if_pos hC, premodularDimAux_pivotalTwist_eq_categoryDim]

end TensorCat
