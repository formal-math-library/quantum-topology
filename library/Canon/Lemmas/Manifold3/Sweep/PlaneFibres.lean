import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Functions whose levels are planes

A function on a space has plane fibres, with speed at most `M` on `K`, when the space is a plane
times a line on which it is the coordinate of the line, the lines moving at most that fast in `K`.
Such functions stay so after dilations, and a perturbation small against the speed leaves every
level a plane.

## Main results

* `Manifold3.Sweep.hasPlaneFibres_affine`
* `Manifold3.Sweep.HasPlaneFibres.dilate`
* `Manifold3.Sweep.HasPlaneFibres.exists_isEmbedding_level`
-/

open Set Filter Metric Module Topology

namespace Manifold3.Sweep

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f q : V → ℝ} {K : Set V} {M : ℝ}

/-- The space is a plane times a line on which `f` is the coordinate of the line, and the lines
move at speed at most `M` in `K`. -/
def HasPlaneFibres (f : V → ℝ) (K : Set V) (M : ℝ) : Prop :=
  ∃ h : (ℂ × ℝ) ≃ₜ V, ∀ w t, f (h (w, t)) = t ∧
    ∃ d, HasDerivAt (fun u => h (w, u)) d t ∧ (h (w, t) ∈ K → ‖d‖ ≤ M)

/-- A larger bound is a bound. -/
theorem HasPlaneFibres.mono {M' : ℝ} (hf : HasPlaneFibres f K M) (hM : M ≤ M') :
    HasPlaneFibres f K M' :=
  let ⟨h, hh⟩ := hf
  ⟨h, fun w t => ⟨(hh w t).1, let ⟨d, hd, hdM⟩ := (hh w t).2; ⟨d, hd, fun hK => (hdM hK).trans hM⟩⟩⟩

/-- An affine function that is not constant has plane fibres. -/
theorem hasPlaneFibres_affine [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) {ℓ : V →L[ℝ] ℝ}
    {v : V} (hv : ℓ v = 1) (c : ℝ) : HasPlaneFibres (fun x => c + ℓ x) K ‖v‖ := by
  have hne : (ℓ : V →ₗ[ℝ] ℝ) ≠ 0 := fun h => by simpa [hv] using LinearMap.congr_fun h v
  have hker : finrank ℝ (LinearMap.ker (ℓ : V →ₗ[ℝ] ℝ)) = 2 := by
    have := (ℓ : V →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self, hV] at this
    omega
  let k : ℂ ≃ₗ[ℝ] LinearMap.ker (ℓ : V →ₗ[ℝ] ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hker, Complex.finrank_real_complex])
  let J : ℂ × ℝ →ₗ[ℝ] V := ((LinearMap.ker (ℓ : V →ₗ[ℝ] ℝ)).subtype ∘ₗ k.toLinearMap).coprod
    (LinearMap.toSpanSingleton ℝ V v)
  have hJ : ∀ p : ℂ × ℝ, ℓ (J p) = p.2 := fun p => by
    have : ℓ (k p.1 : V) = 0 := (k p.1).2
    simp [J, hv, this]
  have hinj : Function.Injective J := (injective_iff_map_eq_zero _).2 fun p hp => by
    have h2 : p.2 = 0 := (hJ p).symm.trans (by rw [hp, map_zero])
    have h1 : (k p.1 : V) = 0 := by simpa [J, h2] using hp
    exact Prod.ext (k.map_eq_zero_iff.1 (Subtype.ext h1)) h2
  let e := (J.linearEquivOfInjective hinj (by
    rw [finrank_prod, finrank_self, Complex.finrank_real_complex, hV])).toContinuousLinearEquiv
  have he : ∀ p, e p = J p := fun _ => rfl
  refine ⟨((Homeomorph.refl ℂ).prodCongr (Homeomorph.addLeft (-c))).trans e.toHomeomorph,
    fun w t => ⟨?_, v, ?_, fun _ => le_rfl⟩⟩
  · show c + ℓ (e (w, -c + t)) = t
    rw [he, hJ]
    ring
  · show HasDerivAt (fun u => e (w, -c + u)) v t
    have h1 : HasDerivAt (fun u : ℝ => (w, -c + u)) ((0 : ℂ), (1 : ℝ)) t :=
      (hasDerivAt_const t w).prodMk ((hasDerivAt_id t).const_add (-c))
    have := e.hasFDerivAt.comp_hasDerivAt t h1
    simpa [he, J, Function.comp_def] using this

/-- The dilations about the origin of a function with plane fibres have plane fibres. -/
theorem HasPlaneFibres.dilate {R : ℝ} (hf : HasPlaneFibres f (closedBall 0 R) M) {α : ℝ}
    (hα : α ∈ Ioc (0 : ℝ) 1) (c : ℝ) :
    HasPlaneFibres (fun x => c + α⁻¹ * (f (α • x) - c)) (closedBall 0 R) M := by
  obtain ⟨h, hh⟩ := hf
  let A : ℝ ≃ₜ ℝ := (Homeomorph.addLeft (-c)).trans
    ((Homeomorph.mulLeft₀ α hα.1.ne').trans (Homeomorph.addLeft c))
  refine ⟨(((Homeomorph.refl ℂ).prodCongr A).trans h).trans
    (Homeomorph.smulOfNeZero α⁻¹ (inv_ne_zero hα.1.ne')), fun w t => ?_⟩
  obtain ⟨hft, d, hd, hdM⟩ := hh w (c + α * (-c + t))
  refine ⟨?_, d, ?_, fun hK => hdM ?_⟩
  · show c + α⁻¹ * (f (α • α⁻¹ • h (w, c + α * (-c + t))) - c) = t
    rw [smul_inv_smul₀ hα.1.ne', hft]
    field_simp [hα.1.ne']
    ring
  · show HasDerivAt (fun u => α⁻¹ • h (w, c + α * (-c + u))) d t
    have := (hd.scomp t ((((hasDerivAt_id t).const_add (-c)).const_mul α).const_add c)).const_smul α⁻¹
    simpa [smul_smul, hα.1.ne', Function.comp_def, Pi.smul_def] using this
  · change α⁻¹ • h (w, c + α * (-c + t)) ∈ closedBall 0 R at hK
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hα.1.le] at hK
    rw [mem_closedBall_zero_iff]
    calc ‖h (w, c + α * (-c + t))‖ ≤ α⁻¹ * ‖h (w, c + α * (-c + t))‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hα.1 |>.2 hα.2)
      _ ≤ R := hK

variable {B : ℝ}

/-- A perturbation small against the speed leaves the derivative along each line positive. -/
theorem HasPlaneFibres.exists_pos_deriv {h : (ℂ × ℝ) ≃ₜ V}
    (hh : ∀ w t, f (h (w, t)) = t ∧
      ∃ d, HasDerivAt (fun u => h (w, u)) d t ∧ (h (w, t) ∈ K → ‖d‖ ≤ M))
    (hq : Differentiable ℝ q) (hqK : ∀ x ∉ K, fderiv ℝ q x = 0)
    (hqM : ∀ x ∈ K, ‖fderiv ℝ q x‖ * M ≤ 1 / 2) (w : ℂ) (t : ℝ) :
    ∃ d, HasDerivAt (fun u => h (w, u)) d t ∧ ∃ r, 0 < r ∧
      HasDerivAt (fun u => f (h (w, u)) + q (h (w, u))) r t := by
  obtain ⟨-, d, hd, hdM⟩ := hh w t
  refine ⟨d, hd, 1 + fderiv ℝ q (h (w, t)) d, ?_, ?_⟩
  · by_cases hK : h (w, t) ∈ K
    · have := ((fderiv ℝ q (h (w, t))).le_opNorm d).trans
        ((mul_le_mul_of_nonneg_left (hdM hK) (norm_nonneg _)).trans (hqM _ hK))
      linarith [(abs_le.1 (Real.norm_eq_abs _ ▸ this)).1]
    · simp [hqK _ hK]
  · simp only [fun u => (hh w u).1]
    exact (hasDerivAt_id t).add ((hq _).hasFDerivAt.comp_hasDerivAt t hd)

/-- After a bounded perturbation small against the speed every level is a plane. -/
theorem HasPlaneFibres.exists_isEmbedding_level (hf : HasPlaneFibres f K M)
    (hq : Differentiable ℝ q) (hqK : ∀ x ∉ K, fderiv ℝ q x = 0)
    (hqM : ∀ x ∈ K, ‖fderiv ℝ q x‖ * M ≤ 1 / 2) (hqB : ∀ x, |q x| ≤ B) (a : ℝ) :
    ∃ P : ℂ → V, IsEmbedding P ∧ range P = {x | f x + q x = a} := by
  obtain ⟨h, hh⟩ := hf
  set φ : ℂ → ℝ → ℝ := fun w t => f (h (w, t)) + q (h (w, t))
  have hmono : ∀ w, StrictMono (φ w) := fun w => by
    choose d hd r hr hfq using exists_pos_deriv hh hq hqK hqM w
    exact strictMono_of_hasDerivAt_pos hfq hr
  have hφc : Continuous fun p : ℂ × ℝ => φ p.1 p.2 := by
    simp only [φ, fun w u => (hh w u).1]
    exact continuous_snd.add (hq.continuous.comp h.continuous)
  have hex : ∀ w, ∃ t, φ w t = a := fun w => by
    refine mem_range_of_exists_le_of_exists_ge (hφc.comp (Continuous.prodMk_right w))
      ⟨a - B, ?_⟩ ⟨a + B, ?_⟩ <;> simp only [φ, (hh w _).1]
    · linarith [(abs_le.1 (hqB (h (w, a - B)))).2]
    · linarith [(abs_le.1 (hqB (h (w, a + B)))).1]
  choose c hc using hex
  have hcc : Continuous c := by
    refine continuous_iff_continuousAt.2 fun w₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : φ w₀ (c w₀ - ε) < a := (hmono w₀ (by linarith)).trans_eq (hc w₀)
    have h2 : a < φ w₀ (c w₀ + ε) := (hc w₀).symm.trans_lt (hmono w₀ (by linarith))
    filter_upwards [(hφc.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (eventually_lt_nhds h1),
      (hφc.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (eventually_gt_nhds h2)] with w hw1 hw2
    have l1 : c w₀ - ε < c w := (hmono w).lt_iff_lt.1 (hw1.trans_eq (hc w).symm)
    have l2 : c w < c w₀ + ε := (hmono w).lt_iff_lt.1 ((hc w).trans_lt hw2)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun w => h (w, c w), h.isEmbedding.comp (.of_leftInverse (f := Prod.fst)
    (fun w => rfl) continuous_fst (continuous_id.prodMk hcc)), ?_⟩
  ext x
  obtain ⟨⟨w, t⟩, rfl⟩ := h.surjective x
  refine ⟨fun ⟨w', hw'⟩ => ?_, fun hx => ⟨w, ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h.injective hw'
    exact hc _
  · exact congrArg (fun u => h (w, u)) ((hmono w).injective ((hc w).trans hx.symm))

end Manifold3.Sweep
