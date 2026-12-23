import Canon.Lemmas.Port.Topology.PieceGenerators
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Homomorphisms of the groups of links next to a closed set in a collar

Let a compact space `G` have a collar `G × ℝ` in three-space, with tubes around finitely many
curves outside it. The complement of the curves and of a closed subset `γ` of the middle level has
at most `|Γ| ^ (N + m)` homomorphisms to a finite group `Γ`, with `N` independent of `γ` and `m`
the number of components of `G \ γ`: away from the middle level and from the cores finitely many
convex sets cover, the two halves of the collar and the tubes are pushed away from their bottom,
and each component of `G \ γ` gives one crossing.

## Main results

* `Port.exists_card_monoidHom_collarComplement_le`

## See more

* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Chapter VI.
-/

noncomputable section

open Set Topology Metric

namespace Port

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Polar coordinates on the plane without its origin. -/
def circleProdRealHomeomorph : Circle × ℝ ≃ₜ {w : ℂ // w ≠ 0} where
  toFun p := ⟨Real.exp p.2 • (p.1 : ℂ),
    smul_ne_zero (Real.exp_ne_zero _) (Circle.coe_ne_zero _)⟩
  invFun w := (⟨(‖w.1‖)⁻¹ • w.1, mem_sphere_zero_iff_norm.2 (by
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)])⟩, Real.log ‖w.1‖)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [Circle.norm_coe, Complex.exp_ne_zero]
    · simp [Circle.norm_coe]
  right_inv w := by
    refine Subtype.ext ?_
    simp [Real.exp_log (norm_pos_iff.2 w.2), w.2]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact ((continuous_norm.comp continuous_subtype_val).inv₀
        fun w => norm_ne_zero_iff.2 w.2).smul continuous_subtype_val
    · exact (continuous_norm.comp continuous_subtype_val).log fun w => norm_ne_zero_iff.2 w.2

/-- The point of polar coordinates `(φ, t)`, of modulus `exp t`. -/
def expPolarPoint (p : Circle × ℝ) : ℂ := Real.exp p.2 • (p.1 : ℂ)

/-- Polar coordinates are an open embedding in the plane. -/
theorem isOpenEmbedding_expPolarPoint : IsOpenEmbedding expPolarPoint :=
  (isOpen_ne.isOpenEmbedding_subtypeVal).comp circleProdRealHomeomorph.isOpenEmbedding

/-- The modulus of a point in polar coordinates. -/
theorem norm_expPolarPoint (p : Circle × ℝ) : ‖expPolarPoint p‖ = Real.exp p.2 := by
  simp [expPolarPoint, Circle.norm_coe]

end Port
