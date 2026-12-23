/-
The evaluation of an interior 2-cell by dual bases.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Value

/-!
# The evaluation of an interior 2-cell by dual bases

The evaluation of an interior 2-cell is a sum of products of functionals, for any dual bases of the
colours of the 2-cell seen from its two sides.

## Main results

* `TuraevViro.CombinatorialThreeManifold.sidePairing_eq_sum`: the sum.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
  (b : M.FirstSides) (X : M.toCellGluing.MEdge → C)

/-- The evaluation of an interior 2-cell is the sum over dual bases of the products of their
functionals. -/
theorem sidePairing_eq_sum {i : Σ p, M.Face p} (h : M.partner b i ≠ i) {J : Type*} [Fintype J]
    (x : J → M.outerColours o b X i) (y : J → M.outerColours o b X (M.partner b i))
    (z : J → M.faceColours o b X i) (hz : ∀ j, HEq (y j) (z j))
    (hx : ∀ ζ, ∑ j, M.coFaceColours k o b X i.1 i.2 ζ (z j) • x j = ζ) (u v) :
    M.sidePairing o b X k i h u v =
      ∑ j, M.coFaceColours k o b X i.1 i.2 (x j) u * M.coFaceColours k o b X _ _ (y j) v := by
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  have h' : M.partner b (M.partner b i) ≠ M.partner b i := by
    rw [M.involutive_partner b i]
    exact h.symm
  have hy : ∀ j, M.coFaceColours k o b X _ _ (y j) v = M.sidePairing o b X k i h (z j) v := by
    intro j
    refine Eq.trans ?_ (M.sidePairing_comm o b X k i h h' (z j) v
      (y j ≫ eqToHom (M.partnerWord_eq o b X h').symm) ((key _ _).trans (hz j)))
    refine congrArg (fun t => M.coFaceColours k o b X _ _ t v) ?_
    exact (((Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))).trans
      (Category.comp_id _)).symm
  have hu : ∀ t, M.sidePairing o b X k i h t v =
      M.coFaceColours k o b X i.1 i.2 (v ≫ eqToHom (M.partnerWord_eq o b X h)) t := fun _ => rfl
  rw [hu, ← hx (v ≫ eqToHom (M.partnerWord_eq o b X h)), map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, hy, hu]

end TuraevViro.CombinatorialThreeManifold
