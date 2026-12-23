import Canon.Lemmas.Riemannian.Geometrisation.NormalCoordinates.Radial
import Canon.Published3.Riemannian.NormalCoordinates

/-!
# Metrics in normal coordinates

The geometrisation proof calls a metric normal on a star-shaped open set when the position vector
`y` satisfies `Γ_y(y, y) = 0` at every point `y`. This says that the rays from the origin are
geodesics, so that the coordinates are normal in the official sense.

## Main results

* `Published3.Links.NormalMetric.isNormalMetricOn_iff`: the two notions agree.
-/

namespace Published3.Links.NormalMetric

open TopologicalSpace _root_.Riemannian _root_.Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Opens (Space n)}

/-- The velocity of a ray. -/
theorem deriv_smul_const (v : Space n) : deriv (fun t : ℝ => t • v) = fun _ => v := by
  funext t
  simpa using ((hasDerivAt_id t).smul_const v).deriv

/-- **Metrics in normal coordinates agree** on nonempty domains. In the proof the bilinear forms are
symmetric also outside the domain. -/
theorem isNormalMetricOn_iff (hU : (U : Set (Space n)).Nonempty) :
    IsNormalMetricOn g U ↔
      Published3.Riemannian.IsNormalMetric g U ∧ ∀ y v w, g y v w = g y w v := by
  constructor
  · intro h
    have h0 : (0 : Space n) ∈ U := h.zero_mem hU.some_mem
    refine ⟨⟨h0, h.starConvex, h.at_zero, h.contDiffOn, fun y _ => h.symm y, h.pos, fun v =>
      ⟨U.isOpen.preimage (f := fun t : ℝ => t • v) (by fun_prop), fun t ht =>
        ⟨((hasDerivAt_id t).smul_const v).differentiableAt, ?_⟩⟩⟩, h.symm⟩
    have h1 : christoffel g (t • v) v v = 0 := by
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [zero_smul, ← christoffelCLM_apply, h.christoffelCLM_zero h0]
        rfl
      · have e := h.radial _ ht
        simp only [← christoffelCLM_apply, map_smul, smul_apply, smul_smul] at e
        exact (smul_eq_zero.1 e).resolve_left (mul_ne_zero ht0 ht0)
    rw [deriv_smul_const]
    simpa [h1] using hasDerivAt_const t v
  · rintro ⟨h, hs⟩
    refine ⟨⟨U.isOpen, h.contDiffOn, hs, h.pos⟩, h.starConvex, fun y hy => ?_, h.apply_zero⟩
    have h1 := ((h.isGeodesicOn y).isParallelAlong_deriv 1 (by simpa using hy)).2
    rw [deriv_smul_const] at h1
    simpa using h1.unique (hasDerivAt_const 1 y)

end Published3.Links.NormalMetric
