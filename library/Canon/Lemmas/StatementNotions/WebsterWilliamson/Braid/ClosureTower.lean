import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Closure
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.LetterClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyFibreAction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.IsometryTower

/-!
# The Koszul tower of the closure of a braid

The direct image of the constant sheaf from the space of the closed braid is the beginning of a
Koszul tower for the differences of the classes of the strands before the first and after the last
letter. The Frobenius map acts on this tower and multiplies the `j`-th term by `2 ^ j`.
-/

universe w

open CategoryTheory Limits TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.ClosedBraid

attribute [local instance] sheafLinear endGRing endGAlgebra

variable {n : ℕ} {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2}
  (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) (w : List (Fin (n - 1) × Bool))

/-- The square of the map that cuts the closure open and the Frobenius maps. -/
theorem cut_comp_frobenius : TopCat.ofHom (cut (w := w)) ≫ TopCat.ofHom OpenBraid.frobenius =
    TopCat.ofHom frobenius ≫ TopCat.ofHom cut :=
  TopCat.hom_ext (ContinuousMap.ext fun y ↦ (cut_frobenius y).symm)

/-- A fixed point of the Frobenius map. -/
abbrev fixedPoint : TopCat.of (OpenBraid w) := cut (fibre w 1)

theorem pointMap_comp_frobenius : pointMap (fixedPoint w) ≫ TopCat.ofHom OpenBraid.frobenius =
    pointMap (fixedPoint w) :=
  TopCat.hom_ext (ContinuousMap.ext fun _ ↦ (cut_frobenius _).symm.trans
    (congrArg cut ((frobenius_fibre w 1).trans (congrArg _ (one_pow 2)))))

theorem toPoint_comp_pointMap_fixedPoint : toPoint (TopCat.of (Fin n → Circle)) ≫
    pointMap (fixedPoint w) =
      (TopCat.ofHom (fibre w) ≫ TopCat.ofHom (isometries w)) ≫ TopCat.ofHom LineIsometries.base :=
  TopCat.hom_ext (ContinuousMap.ext fun c ↦
    ((cut_fibre w c).symm.trans (base_isometries w (fibre w c)).symm))

/-- Base change for the isometries over the fixed point. -/
theorem isIso_baseChange_fibre (G : DPlus k (TopCat.of (LineIsometries _ _))) :
    IsIso ((baseChange k (toPoint_comp_pointMap_fixedPoint w)).app G) := by
  refine isIso_baseChange_app_of_isClosedMap _ LineIsometries.isClosedMap_base ?_ ?_ ?_ ?_ _
  · exact fun s _ ↦ isClosed_discrete _
  · exact fun _ ↦ (IsClosed.preimage (toPoint _).hom.continuous (isClosed_discrete _)).isCompact
  · intro _ c _ c' _ h
    have h' : c⁻¹ • isometries w (fibre w 1) = c'⁻¹ • isometries w (fibre w 1) :=
      (isometries_fibre w c).symm.trans (Eq.trans h (isometries_fibre w c'))
    rw [inv_smul_eq_iff, ← mul_smul, eq_comm] at h'
    exact mul_inv_eq_one.1 (LineIsometries.eq_one_of_smul_eq h')
  · intro _ z hz
    obtain ⟨c, rfl⟩ := (LineIsometries.base_eq_iff (isometries w (fibre w 1)) z).1
      ((base_isometries w _).trans (Eq.symm hz))
    exact ⟨c⁻¹, rfl, (isometries_fibre w c⁻¹).trans (by rw [inv_inv])⟩

/-- **The Koszul tower of the closure of a braid**, with the action of the Frobenius map. -/
theorem hasKoszulTower : HasKoszulTower
    (pullConstantIso (TopCat.ofHom (OpenBraid.frobenius (w := w)))).hom
    (koszulD ((OpenBraid.classFamily hx w).xl - (OpenBraid.classFamily hx w).xr))
    (pullDirect k (cut_comp_frobenius w)) := by
  obtain ⟨T, ⟨e⟩, hT⟩ := LineIsometries.exists_koszulTower (Y := TopCat.of (OpenBraid w)) hx
    (OpenBraid.firstLine w) (OpenBraid.lastLine w)
  exact hasKoszulTower_pullDirect (a := TopCat.ofHom (isometries w))
    (b := TopCat.ofHom LineIsometries.base)
    (TopCat.hom_ext (ContinuousMap.ext (base_isometries w))) (isIso_unit_isometries w k)
    (cut_comp_frobenius w)
    (pointMap_comp_frobenius w) (t := TopCat.ofHom (fibre w))
    (toPoint_comp_pointMap_fixedPoint w) (isIso_baseChange_fibre w _)
    (TopCat.hom_ext (ContinuousMap.ext (frobenius_fibre w)))
    (exists_eq_smul_id (OpenBraid.exists_smul_oneClass hx)) T ⟨n + 1, hT⟩ e

end WebsterWilliamson.ClosedBraid
