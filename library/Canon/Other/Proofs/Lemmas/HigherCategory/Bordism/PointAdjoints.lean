import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalPoints
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StraightSteps
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Rectification

/-!
# Duals of objects of framed bordisms

In every injectively fibrant multi-simplicial space to which the delooping of framed bordisms maps
the image of an object, as a 1-morphism, has both adjoints: the object is that of finitely many
framed points, which the straight steps take to it, and steps are adjointable among the types of
planar grids.

## Main results

* `Canon.Bordism.hasAdjointsAt_map_deloop_pBordFr`
-/

open CategoryTheory Opposite Simplicial

namespace Canon.Bordism

open MultiSimplicialSpace

/-- The image of an object of framed bordisms in the delooping has both adjoints. -/
theorem hasAdjointsAt_map_deloop_pBordFr {r : ℕ} {R : MultiSimplicialSpace.{0} (r + 2)}
    (hR : IsInjectivelyFibrant R) (Φ : GammaSpace.deloop (PBordFr (r + 1)) ⟶ R)
    (x : ((GammaSpace.deloop (PBordFr (r + 1))).obj (op (MultiSimplex.cell 1 (r + 2)))) _⦋0⦌) :
    HasAdjointsAt 1 R ((Φ.app _).app _ x) := by
  obtain ⟨τ, hτ, e⟩ := exists_isNormalCell 0 (r + 1) x
  obtain ⟨X, rfl⟩ := IsNormalCell.exists_eq_shearObject hτ
  have hW : ∀ A, IsHomotopyDiscrete ((planarGrids 0 r).obj A) :=
    isHomotopyDiscrete_planarGrids 0 r
  have key : ∀ {c : ℝ} (hc : c ≠ 0) (P : ((planarGrids 0 r).obj (op (lineIndex r 1))) _⦋0⦌),
      SSet.π₀.mk (((X.planarMap hc).app _).app _ P) = SSet.π₀.mk (X.shearObject 0 0) →
      SSet.π₀.mk (((X.planarMap hc ≫ Φ).app _).app _ P) =
        SSet.π₀.mk ((Φ.app (op (lineIndex r 1))).app _ x) := fun hc P hP ↦
    congrArg (SSet.mapπ₀ (Φ.app (op (lineIndex r 1)))) (hP.trans e)
  constructor
  · obtain ⟨P, hP, hPX⟩ := X.exists_fallingStep_grid
    exact HoldsAt.congr (key _ P hPX) (HasRightAdjointAt.of_rectification
      (n := r + 2) (k := 1) (w := P) hW hR
      (X.planarMap _ ≫ Φ) (hP.symm ▸ hasRightAdjointAt_fallingStep r))
  · obtain ⟨P, hP, hPX⟩ := X.exists_risingStep_grid
    exact HoldsAt.congr (key _ P hPX) (HasLeftAdjointAt.of_rectification
      (n := r + 2) (k := 1) (w := P) hW hR
      (X.planarMap _ ≫ Φ) (hP.symm ▸ hasLeftAdjointAt_risingStep r))

end Canon.Bordism
