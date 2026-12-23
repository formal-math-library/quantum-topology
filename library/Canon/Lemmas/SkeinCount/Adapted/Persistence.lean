/-
Solutions of equations with bijective differential persist under convergence of first derivatives.
-/
import Canon.Lemmas.Manifold.C1Limit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Persistence of solutions

If maps to a vector space tend to `u` at `q₀` with their tangent maps and the differential of `u`
there is bijective, late maps take every value near `u q₀` near `q₀`.

## Main statements

* `Manifold.TendstoC1At.eventually_exists_eq`.
-/

open Set Filter Metric
open scoped Manifold Topology NNReal

noncomputable section

namespace Manifold

/-- If maps to a vector space converge at `q₀` with their tangent maps to a map with bijective
differential there, then late maps take all values near the value of the limit near `q₀`. -/
theorem TendstoC1At.eventually_exists_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Type*} [TopologicalSpace A] [ChartedSpace E A]
    [IsManifold 𝓘(ℝ, E) 1 A] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Λ : Type*} {l : Filter Λ} {h : Λ → A → V} {u : A → V} {q₀ : A}
    (H : TendstoC1At 𝓘(ℝ, E) 𝓘(ℝ, V) l h u q₀)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) u q₀)) {O : Set A} (hO : O ∈ 𝓝 q₀) :
    ∀ᶠ p : Λ × V in l ×ˢ 𝓝 (u q₀), ∃ q ∈ O, h p.1 q = p.2 := by
  let D : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) u q₀
  let A₀ : E ≃L[ℝ] V := (LinearEquiv.ofBijective D.toLinearMap hbij).toContinuousLinearEquiv
  have hA₀ : (A₀ : E →L[ℝ] V) = D := ContinuousLinearMap.ext fun _ => rfl
  let N : ℝ≥0 := ‖(A₀.symm : V →L[ℝ] E)‖₊ + 1
  let inv : (A₀ : E →L[ℝ] V).NonlinearRightInverse :=
    { toFun := A₀.symm
      nnnorm := N
      bound' := fun y => ((A₀.symm : V →L[ℝ] E).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (by simp [N]) (norm_nonneg y))
      right_inv' := A₀.apply_symm_apply }
  have hN : (0 : ℝ) < N := lt_of_lt_of_le one_pos (by simp [N])
  let c : ℝ≥0 := (2 * N)⁻¹
  have hc : (c : ℝ) = (2 * (N : ℝ))⁻¹ := by simp [c]
  have hcpos : (0 : ℝ) < c := hc ▸ by positivity
  set α := extChartAt 𝓘(ℝ, E) q₀
  set z₀ := α q₀
  have hα : Tendsto α.symm (𝓝 z₀) (𝓝 q₀) := by
    have := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) q₀).tendsto
    rwa [α.left_inv (mem_extChartAt_source q₀)] at this
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 (hα hO)
  obtain ⟨r, hr, hrδ, hr0⟩ := ((H.eventually_norm_fderivWithin_sub_le hcpos).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)).and
      eventually_mem_nhdsWithin)).exists
  rw [mem_Ioi] at hr0
  have hval : Tendsto (fun a => h a (α.symm z₀)) l (𝓝 (u q₀)) := by
    rw [α.left_inv (mem_extChartAt_source q₀)]
    exact H.tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds (x := q₀)))
  set ρ : ℝ := ((N : ℝ)⁻¹ - c) * r
  have hρ : 0 < ρ := by
    refine mul_pos ?_ hr0
    rw [hc, mul_inv, show (N : ℝ)⁻¹ - 2⁻¹ * (N : ℝ)⁻¹ = 2⁻¹ * (N : ℝ)⁻¹ by ring]
    positivity
  have hpair : Tendsto (fun p : Λ × V => dist p.2 (h p.1 (α.symm z₀))) (l ×ˢ 𝓝 (u q₀))
      (𝓝 0) := by
    have := (tendsto_snd (f := l)).dist (hval.comp (tendsto_fst (g := 𝓝 (u q₀))))
    rwa [dist_self] at this
  filter_upwards [hpair.eventually (ge_mem_nhds hρ),
    hr.prod_inl (𝓝 (u q₀))] with p hp hball
  have hder : ∀ z ∈ closedBall z₀ r, HasFDerivWithinAt (h p.1 ∘ α.symm)
      (fderivWithin ℝ (h p.1 ∘ α.symm) (range 𝓘(ℝ, E)) z) (closedBall z₀ r) z ∧
      ‖fderivWithin ℝ (h p.1 ∘ α.symm) (range 𝓘(ℝ, E)) z - (A₀ : E →L[ℝ] V)‖ ≤ c := by
    intro z hz
    obtain ⟨h1, h2⟩ := hball z ⟨hz, by simp⟩
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h1 h2
    exact ⟨h1.mono (by simp), hA₀ ▸ h2⟩
  have happrox : ApproximatesLinearOn (h p.1 ∘ α.symm) (A₀ : E →L[ℝ] V) (closedBall z₀ r) c :=
    fun x hx y hy => (convex_closedBall z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hder z hz).1) (fun z hz => (hder z hz).2) hy hx
  obtain ⟨z, hz, hzy⟩ := happrox.surjOn_closedBall_of_nonlinearRightInverse inv hr0.le
    Subset.rfl (show p.2 ∈ closedBall ((h p.1 ∘ α.symm) z₀) (((inv.nnnorm : ℝ)⁻¹ - c) * r) from
      mem_closedBall.2 hp)
  exact ⟨α.symm z, hδO (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) hrδ)), hzy⟩

end Manifold
