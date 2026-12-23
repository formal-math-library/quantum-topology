/-
The dimensions of the representations of a group for the pivotal structure of the symmetry.
-/
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.RepDihedralClasses
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# The spherical structure of the representations of a group

The category of finite-dimensional representations of a group is symmetric, so the identity is
a ribbon structure on it, and `TensorCat.twistPivotal` makes of it a spherical structure.

* `TensorCat.fdRep_scalarDim_twistPivotal_refl`: for this structure the dimension of a
  representation is its dimension as a vector space.
* `TensorCat.fdRep_dihedralThree_finsum_scalarDim`: a sum over the classes of simple complex
  representations of the dihedral group of order six of a function `g` of the dimension is
  `g 1 + g 1 + g 2`.
-/

universe u

open CategoryTheory MonoidalCategory Module

namespace TensorCat

/-- For the pivotal structure of the trivial twist of the symmetric category of representations
of a group, the dimension of a representation is its dimension as a vector space. -/
theorem fdRep_scalarDim_twistPivotal_refl (k : Type u) [Field k] (G : Type u) [Group G]
    (X : FDRep k G) :
    @PivotalCategoryB.scalarDim _ _ _ _ k _ _ _
        (twistPivotal (Iso.refl (𝟭 (FDRep k G))) isTwist_refl_of_symmetric) X =
      (finrank k X : k) := by
  rw [← fdRep_ribbonScalarDim_refl k G X]
  change endScalar k (@PivotalCategoryB.leftTrace _ _ _ _
    (twistPivotal (Iso.refl (𝟭 (FDRep k G))) isTwist_refl_of_symmetric) _ (𝟙 X)) =
    endScalar k (ribbonTrace (Iso.refl (𝟭 (FDRep k G))) (𝟙 X))
  rw [isRibbon_refl_of_symmetric.ribbonTrace_eq_leftTrace_twistPivotal]

/-- For the pivotal structure of the trivial twist, a sum over the classes of simple complex
representations of the dihedral group of order six of a function `g` of the dimension of the
representative is `g 1 + g 1 + g 2`. -/
theorem fdRep_dihedralThree_finsum_scalarDim (g : ℂ → ℂ) :
    ∑ᶠ a : SimpleClass (FDRep ℂ (DihedralGroup 3)),
        g (@PivotalCategoryB.scalarDim _ _ _ _ ℂ _ _ _
          (twistPivotal (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) isTwist_refl_of_symmetric)
          a.out) = g 1 + g 1 + g 2 := by
  have h := fdRep_dihedralThree_finsum_finrank fun n : ℕ => g (n : ℂ)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  rw [← h]
  exact finsum_congr fun a => by rw [fdRep_scalarDim_twistPivotal_refl]

end TensorCat
