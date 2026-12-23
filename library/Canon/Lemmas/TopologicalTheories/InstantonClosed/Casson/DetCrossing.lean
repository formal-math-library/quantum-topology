/-
Lemmas only: the change of sign of a determinant at a transversal degeneracy.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The determinant at a transversal degeneracy

Let `F s` be endomorphisms of a finite-dimensional space, `F μ = M₀` and
`F s = M₀ + (s - μ) C s` with `C` continuous at `μ`, and let `C μ` map the kernel of `M₀` to a
complement of the range.  Then the determinant vanishes at `μ` of order the dimension `m` of that
kernel: it is `(s - μ) ^ m` times a function that is continuous and not zero at `μ`.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_det_eq_pow_mul`: the order of the zero.
* `FarTopology.InstantonClosed.Casson.eventually_det_mul_det_pos`: the sign changes by `(-1) ^ m`.
-/

open Module Filter Topology

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {M₀ : W →L[ℝ] W} {C : ℝ → W →L[ℝ] W} {μ : ℝ}

/-- **The order of the zero of the determinant** at a transversal degeneracy. -/
theorem exists_det_eq_pow_mul (hC : ContinuousAt C μ)
    (htr : ∀ w v, M₀ w = 0 → C μ w = M₀ v → w = 0) :
    ∃ G : ℝ → ℝ, ContinuousAt G μ ∧ G μ ≠ 0 ∧ ∀ s, (M₀ + (s - μ) • C s).det =
      (s - μ) ^ finrank ℝ (LinearMap.ker (M₀ : W →ₗ[ℝ] W)) * G s := by
  set K : Submodule ℝ W := LinearMap.ker (M₀ : W →ₗ[ℝ] W)
  obtain ⟨q, hq⟩ := K.subtype.exists_leftInverse_of_injective K.ker_subtype
  have hqK : ∀ k : K, q k = k := fun k => LinearMap.congr_fun hq k
  have hcompl : IsCompl K (LinearMap.ker q) := LinearMap.isCompl_of_proj hqK
  set P : W →ₗ[ℝ] W := K.subtype.comp q with hP
  set Pc : W →L[ℝ] W := LinearMap.toContinuousLinearMap P with hPc
  set N : ℝ → W →L[ℝ] W := fun s =>
    C s ∘L Pc + (M₀ + (s - μ) • C s) ∘L (ContinuousLinearMap.id ℝ W - Pc) with hN
  refine ⟨fun s => (N s).det, ?_, ?_, fun s => ?_⟩
  · refine ContinuousLinearMap.continuous_det.continuousAt.comp ?_
    have hcont : Continuous fun p : (W →L[ℝ] W) × ℝ =>
        p.1 ∘L Pc + (M₀ + (p.2 - μ) • p.1) ∘L (ContinuousLinearMap.id ℝ W - Pc) :=
      (continuous_fst.clm_comp continuous_const).add ((continuous_const.add
        ((continuous_snd.sub continuous_const).smul continuous_fst)).clm_comp continuous_const)
    exact hcont.continuousAt.comp (hC.prodMk continuousAt_id)
  · -- the map at `μ` is injective
    refine fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) ?_
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    simp only [hN, hPc, hP, sub_self, zero_smul, add_zero, ContinuousLinearMap.coe_coe,
      add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      Submodule.subtype_apply] at hw
    have hk : (q w : W) = 0 := by
      refine htr _ (-(w - (q w : W))) (q w).2 ?_
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hw
    rw [hk, map_zero, zero_add, sub_zero] at hw
    have hmem : w ∈ K := hw
    have hfix : q w = ⟨w, hmem⟩ := hqK ⟨w, hmem⟩
    rw [hfix] at hk
    exact hk
  · -- the factor `(s - μ) P + (1 - P)`
    set Φ : W →ₗ[ℝ] W := (s - μ) • P + (LinearMap.id - P) with hΦ
    have hfac : ((M₀ + (s - μ) • C s : W →L[ℝ] W) : W →ₗ[ℝ] W) =
        (N s : W →ₗ[ℝ] W) ∘ₗ Φ := by
      refine LinearMap.ext fun w => ?_
      have hPP : P (P w) = P w := by simp [hP, hqK]
      have hM : M₀ (P w) = 0 := (q w).2
      simp only [hN, hΦ, hPc, ContinuousLinearMap.coe_coe, LinearMap.comp_apply,
        LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
        add_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', map_add, map_smul,
        map_sub, hPP, hM]
      module
    set e := Submodule.prodEquivOfIsCompl K (LinearMap.ker q) hcompl
    have hconj : Φ = (e : _ →ₗ[ℝ] W) ∘ₗ
        (((s - μ) • LinearMap.id).prodMap LinearMap.id : _ →ₗ[ℝ] K × LinearMap.ker q) ∘ₗ
          (e.symm : W →ₗ[ℝ] K × LinearMap.ker q) := by
      refine LinearMap.ext fun w => ?_
      obtain ⟨⟨k, v⟩, rfl⟩ := e.surjective w
      have hv : q (v : W) = 0 := v.2
      simp [e, hΦ, hP, hqK, hv]
    change LinearMap.det (_ : W →ₗ[ℝ] W) = _ * LinearMap.det (N s : W →ₗ[ℝ] W)
    rw [hfac, LinearMap.det_comp, hconj, LinearMap.det_conj, LinearMap.det_prodMap,
      LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one, mul_one, mul_comm]

/-- **The sign changes by the parity of the order.** -/
theorem eventually_det_mul_det_pos (hC : ContinuousAt C μ)
    (htr : ∀ w v, M₀ w = 0 → C μ w = M₀ v → w = 0) {F : ℝ → W →L[ℝ] W}
    (hF : ∀ᶠ s in 𝓝 μ, F s = M₀ + (s - μ) • C s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < (-1 : ℝ) ^ finrank ℝ (LinearMap.ker (M₀ : W →ₗ[ℝ] W)) *
      ((F (μ - h)).det * (F (μ + h)).det) := by
  obtain ⟨G, hGc, hG0, hG⟩ := exists_det_eq_pow_mul hC htr
  have hsub : Tendsto (fun h : ℝ => μ - h) (𝓝 0) (𝓝 μ) :=
    (continuous_const.sub continuous_id).tendsto' 0 μ (sub_zero μ)
  have hadd : Tendsto (fun h : ℝ => μ + h) (𝓝 0) (𝓝 μ) :=
    (continuous_const.add continuous_id).tendsto' 0 μ (add_zero μ)
  have hpos : ∀ᶠ h : ℝ in 𝓝 0, 0 < G (μ - h) * G (μ + h) := by
    have h1 : Tendsto (fun h => G (μ - h) * G (μ + h)) (𝓝 0) (𝓝 (G μ * G μ)) := by
      exact (hGc.tendsto.comp hsub).mul (hGc.tendsto.comp hadd)
    exact h1.eventually (lt_mem_nhds (mul_self_pos.2 hG0))
  have hFm : ∀ᶠ h : ℝ in 𝓝 0, F (μ - h) = M₀ + (μ - h - μ) • C (μ - h) :=
    hsub.eventually hF
  have hFp : ∀ᶠ h : ℝ in 𝓝 0, F (μ + h) = M₀ + (μ + h - μ) • C (μ + h) :=
    hadd.eventually hF
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hpos.and (hFm.and hFp))]
    with h hh ⟨hp, e1, e2⟩
  set m := finrank ℝ (LinearMap.ker (M₀ : W →ₗ[ℝ] W))
  rw [e1, e2, hG, hG]
  have hsq : (-1 : ℝ) ^ m * (μ - h - μ) ^ m = h ^ m := by
    rw [← mul_pow]
    ring_nf
  have hp' : 0 < h ^ m * (h ^ m * (G (μ - h) * G (μ + h))) :=
    mul_pos (pow_pos hh m) (mul_pos (pow_pos hh m) hp)
  rw [show μ + h - μ = h by ring]
  calc (0 : ℝ) < h ^ m * (h ^ m * (G (μ - h) * G (μ + h))) := hp'
    _ = (-1 : ℝ) ^ m * ((μ - h - μ) ^ m * G (μ - h) * (h ^ m * G (μ + h))) := by
        rw [← hsq]; ring

end FarTopology.InstantonClosed.Casson
