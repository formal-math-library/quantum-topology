/-
Local degrees in dimensions zero, one and two.
-/
import Canon.Geometry.Manifold.SignedAtlas
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.PlanarSign

/-!
# Local degrees in dimensions zero, one and two

In these dimensions the local degree of a map is the sign of a point, the direction of the map and
its local sign.

## Main results

* `SignedModel.HasLocalDegree.eq_one`: points.
* `SignedModel.HasLocalDegree.eventually_pos`: maps of the line.
* `SignedModel.HasLocalDegree.localSign_eq`: maps of the plane.
-/

open Filter Topology

namespace SignedModel.HasLocalDegree

variable {σ : ℤˣ}

/-- At a point the local degree is one. -/
theorem eq_one {g : (Fin 0 → ℝ) → Fin 0 → ℝ} {x : Fin 0 → ℝ} (h : HasLocalDegree σ g x) :
    σ = 1 := by
  obtain ⟨A, hA, -⟩ := h
  rw [ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton, mul_one] at hA
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rfl
  · norm_num [sign] at hA

/-- On a line a map of local degree `σ` goes in the direction `σ`. -/
theorem eventually_pos {g : (Fin 1 → ℝ) → Fin 1 → ℝ} {x : Fin 1 → ℝ} (h : HasLocalDegree σ g x) :
    ∀ᶠ y in 𝓝 x, y ≠ x → 0 < sign σ * ((g y 0 - g x 0) * (y 0 - x 0)) := by
  obtain ⟨A, hA, hg⟩ := h
  have hdet (v : Fin 1 → ℝ) : A v 0 = (A : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ).det * v 0 := by
    have hv : v = v 0 • Pi.single 0 1 := by
      ext i
      fin_cases i
      simp
    rw [hv, map_smul, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_one]
    simp [LinearMap.toMatrix'_apply, mul_comm]
  let L := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  obtain ⟨ε, hε, -, hpos⟩ := isOrientationPreservingAt_real_iff.1 (hg.conj L)
  filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)]
    with y hy hne
  have h₁ := hpos (L y) ⟨hy, fun e => hne (L.injective e)⟩
  simp only [Function.comp_apply, L.symm_apply_apply] at h₁
  have h₂ (v : Fin 1 → ℝ) : v 0 = (A : (Fin 1 → ℝ) →L[ℝ] Fin 1 → ℝ).det * L (A.symm v) := by
    rw [← A.apply_symm_apply v, hdet]
    simp [L]
  rw [h₂ (g y), h₂ (g x)]
  exact (mul_pos hA h₁).trans_eq (by simp only [L, ContinuousLinearEquiv.coe_funUnique,
    Function.eval, Fin.default_eq_zero]; ring)

/-- In the plane it is the local sign. -/
theorem localSign_eq {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h : HasLocalDegree σ F ![z.re, z.im]) (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : Set.InjOn g U) (hz : z ∈ U)
    (hg : ∀ᶠ w in 𝓝 z, ![(g w).re, (g w).im] = F ![w.re, w.im]) :
    Complex.localSign g z = sign σ := by
  obtain ⟨A, hA, hF⟩ := h
  let e : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFun.toContinuousLinearEquiv
  have he (w : ℂ) : e w = ![w.re, w.im] := Complex.coe_basisOneI_repr w
  let B : ℂ ≃L[ℝ] ℂ := e.trans (A.trans e.symm)
  have hB : IsOrientationPreservingAt (B.symm ∘ g) z := by
    have h := hF.conj e.symm
    rw [← he, e.symm_apply_apply] at h
    refine h.congr (hg.mono fun w hw => ?_)
    simp [B, he, hw]
  have hdet : LinearMap.det (B.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) =
      (A : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ).det :=
    LinearMap.det_conj (A.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) e.symm.toLinearEquiv
  have hBg : B ∘ B.symm ∘ g = g := funext fun w => B.apply_symm_apply _
  rw [← hdet] at hA
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [sign_one, one_mul] at hA
    rw [Complex.localSign, sign_one, if_pos]
    exact hBg ▸ (isOrientationPreservingAt_linear_comp_iff B hA).2 hB
  · have hn : sign (-1) = -1 := by simp [sign]
    rw [hn, neg_one_mul, neg_pos] at hA
    rw [Complex.localSign, hn, if_neg]
    exact hBg ▸ LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hU
      (B.symm.continuous.comp_continuousOn hc) (B.symm.injective.comp_injOn hi) hz B hA hB

end SignedModel.HasLocalDegree
