/-
At an event of a generic sweep the static curve crosses the core transversally, across a
normal of the charts.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepChart
import Canon.Lemmas.RibbonGraph.TailIndep.EventWindow

/-!
# The crossing at an event of a generic sweep

At an event of a sweep that is generic with respect to a family of curves, the curve of the
event, run through an affine change of its parameter, crosses the moving core nondegenerately:
the derivative of its position relative to the core in the time and the parameter is
invertible. Moreover the shear of the normals of the charts of the sweep can be chosen, as `0`
or `1`, so that the relative velocity of the curve is not parallel to the normal at the height
of the event. These are the hypotheses on the crossing of the window of a crossing in affine
charts (`RibbonGraphB.exists_chartWindow`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- A vector of the plane whose scalar product and whose determinant with a nonzero vector
vanish is zero. -/
theorem eq_zero_of_det₂_eq_zero_of_inner_eq_zero {v w : ℝ × ℝ} (hw : w ≠ 0)
    (h1 : det₂ v (-w.2, w.1) = 0) (h2 : det₂ v w = 0) : v = 0 := by
  simp only [det₂] at h1 h2
  have hpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra hcon
    have e1 : w.1 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have e2 : w.2 = 0 := by nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    exact hw (Prod.ext e1 e2)
  have e1 : v.1 * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination w.1 * h1 + w.2 * h2
  have e2 : v.2 * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination w.2 * h1 - w.1 * h2
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hpos.ne')
    ((mul_eq_zero.1 e2).resolve_right hpos.ne')

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} {S : τ.Sweep c}

/-- **The crossing at an event of a generic sweep.** Let `p₀` be an event of the curve `ρ i₀`
of a sweep that is generic with respect to the curves `ρ`, and let the curve be run through the
affine change of parameter `u ↦ α * u + β`, `α ≠ 0`, which carries `u₀` to the parameter of the
event. Then the position of the curve relative to the core vanishes at the time of the event
and the parameter `u₀`, its derivative there is invertible, and for the shear `0` or `1` of
the normals of the charts the derivative along the curve is not parallel to the normal at the
height of the event. -/
theorem IsGeneric.exists_normal_transversal {ι : Type*} {ρ : ι → ℝ → ℝ × ℝ × ℝ} {e : ι → ℝ}
    (hgen : S.IsGeneric ρ e) {i₀ : ι} {p₀ : ℝ × ℝ} (hev : S.IsEvent ρ e i₀ p₀)
    (hρ : ContDiff ℝ ∞ (ρ i₀)) {α β u₀ : ℝ} (hα : α ≠ 0) (hu₀ : α * u₀ + β = p₀.2) :
    S.gap (fun u => ρ i₀ (α * u + β)) (p₀.1, u₀) = 0 ∧
      (fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀)).det ≠ 0 ∧
      ∃ lam : ℝ, (lam = 0 ∨ lam = 1) ∧
        det₂ (fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀) (0, 1))
          (S.normal lam (p₀.1, (ρ i₀ p₀.2).2.2)) ≠ 0 := by
  have hφ : HasDerivAt (fun u : ℝ => α * u + β) α u₀ := by
    simpa using ((hasDerivAt_id u₀).const_mul α).add_const β
  have hG : DifferentiableAt ℝ (S.gap (ρ i₀)) (p₀.1, α * u₀ + β) :=
    (S.contDiff_gap hρ).differentiable (by simp) _
  have hpt : ((p₀.1, α * u₀ + β) : ℝ × ℝ) = p₀ := Prod.ext rfl hu₀
  have hdet : (fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀)).det ≠ 0 := by
    have h : (fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀)).det =
        α * (fderiv ℝ (S.gap (ρ i₀)) (p₀.1, α * u₀ + β)).det :=
      det_fderiv_comp_snd (G := S.gap (ρ i₀)) (φ := fun u => α * u + β) (y := (p₀.1, u₀)) hG hφ
    rw [h, hpt]
    exact mul_ne_zero hα (hgen.det_ne_zero i₀ p₀ hev)
  refine ⟨?_, hdet, ?_⟩
  · show S.gap (ρ i₀) (p₀.1, α * u₀ + β) = 0
    rw [hpt]
    exact hev.2.2
  · have hz : (ρ i₀ p₀.2).2.2 ∈ Icc S.b S.z₀ := hev.2.1
    have hw : S.w (ρ i₀ p₀.2).2.2 ≠ 0 :=
      S.isRuled.row_ne_zero (le_trans (le_trans S.a_pos.le S.a_lt.le) hz.1)
        (lt_of_le_of_lt hz.2 (S.z₀_lt.trans S.z₁_lt))
    have hv : fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀) (0, 1) ≠ 0 := by
      intro h0
      apply hdet
      rw [det_eq_det₂, h0]
      simp [det₂]
    by_cases h1 : det₂ (fderiv ℝ (S.gap fun u => ρ i₀ (α * u + β)) (p₀.1, u₀) (0, 1))
        (-(S.w (ρ i₀ p₀.2).2.2).2, (S.w (ρ i₀ p₀.2).2.2).1) = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      rw [S.normal_of_ge 1 (p := (p₀.1, (ρ i₀ p₀.2).2.2)) hz.1, one_smul]
      intro h2
      apply hv
      refine eq_zero_of_det₂_eq_zero_of_inner_eq_zero hw h1 ?_
      simp only [det₂, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
      linarith
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [S.normal_of_ge 0 (p := (p₀.1, (ρ i₀ p₀.2).2.2)) hz.1, zero_smul, add_zero]
      exact h1

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
