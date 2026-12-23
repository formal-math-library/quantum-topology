/-
The spectral flow of the zero modes of a vortex along a closed orbit, coupled by the core.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CoupledFlow
import Canon.Lemmas.EmbeddedContact.Ends.Covers
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreModes

/-!
# The flow of the zero modes of a vortex along an orbit

The equations on the zero modes of a vortex along a closed orbit are operators on loops. The core
couples them, and the spectral flow from no coupling to a large one is the sum of the
Conley-Zehnder indices of the covers of the orbit.

## Main definition

* `SeibergWitten.SpinorFlow.IsCoreSystem`: the zero modes with this flow.

## Main result

* `SeibergWitten.SpinorFlow.exists_isCoreSystem`: the Conley-Zehnder indices.
-/

open Complex EmbeddedContact.Ends Manifold3 Set SpectralFlow
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.SpinorFlow

section Flow

variable {Φ : ℝ → ℂ →L[ℝ] ℂ} {c : ℂ}

private theorem hasDerivAt_of_apply {L : ℂ →L[ℝ] ℂ} {t : ℝ}
    (h : ∀ z, HasDerivAt (fun s => Φ s z) (L z) t) : HasDerivAt Φ L t := by
  have h1 (L : ℂ →L[ℝ] ℂ) : L = ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM (L 1) +
      ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM (L I) := by
    ext1 z
    conv_lhs => rw [← re_add_im z, map_add, ← mul_one (z.re : ℂ)]
    simp only [← real_smul, map_smul]
    simp
  rw [h1 L, funext fun t => h1 (Φ t)]
  exact ((ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt t (h 1)).add
    ((ContinuousLinearMap.hasFDerivAt _).comp_hasDerivAt t (h I))

/-- The Conley-Zehnder index does not depend on the frame of the plane. -/
private theorem conleyZehnderIndex_conj_mul (hΦ : Continuous Φ)
    (hi : ∀ t, Function.Injective (Φ t)) (hc : c ≠ 0) {T : ℝ} (hT : 0 ≤ T) {Ψ : ℝ → ℂ →L[ℝ] ℂ}
    (hΨ : ∀ t z, Ψ t z = c⁻¹ * Φ t (c * z)) : conleyZehnderIndex Ψ T = conleyZehnderIndex Φ T := by
  have h0 {z : ℂ} (hz : z ≠ 0) (t) : Φ t z ≠ 0 := fun h => hz (hi t (h.trans (map_zero _).symm))
  have hc' : (‖c‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc)
  have h1 {v : ℂ} (hv : v ≠ 0) : turns Ψ T v = turns Φ T (c / ‖c‖ * v) := by
    obtain ⟨φ, hφ, h1⟩ := exists_argument hT hΦ.continuousOn fun t _ => h0 (mul_ne_zero hc hv) t
    have h2 := turns_smul (v := c / ‖c‖ * v) hT hΦ.continuousOn
      (fun t _ => h0 (mul_ne_zero (div_ne_zero hc hc') hv) t) (norm_ne_zero_iff.2 hc)
    rw [real_smul, ← mul_assoc, mul_div_cancel₀ c hc'] at h2
    rw [← h2, turns_eq hT hφ h1, turns_eq (φ := fun t => φ t - arg c) hT
      (hφ.sub continuousOn_const) fun t ht => ?_]
    · ring
    · obtain ⟨r, hr, h3⟩ := h1 t ht
      refine ⟨‖c‖⁻¹ * r, mul_pos (inv_pos.2 (norm_pos_iff.2 hc)) hr, ?_⟩
      have h4 : exp (φ t * I) = exp ((φ t - arg c : ℝ) * I) * exp (arg c * I) := by
        rw [← exp_add]
        push_cast
        ring_nf
      rw [hΨ, h3, inv_mul_eq_iff_eq_mul₀ hc, h4, eq_div_of_mul_eq hc'
        ((mul_comm _ _).trans (norm_mul_exp_arg_mul_I c))]
      push_cast
      ring
  have h2 : turns Ψ T '' Metric.sphere 0 1 = turns Φ T '' Metric.sphere 0 1 := by
    have h3 : ‖c / ‖c‖‖ = 1 := by simp [hc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      refine ⟨c / ‖c‖ * v, ?_, (h1 (Metric.ne_of_mem_sphere hv one_ne_zero)).symm⟩
      rwa [mem_sphere_zero_iff_norm, norm_mul, h3, one_mul, ← mem_sphere_zero_iff_norm]
    · rintro _ ⟨v, hv, rfl⟩
      have h4 : v ≠ 0 := Metric.ne_of_mem_sphere hv one_ne_zero
      refine ⟨(c / ‖c‖)⁻¹ * v, ?_, ?_⟩
      · rwa [mem_sphere_zero_iff_norm, norm_mul, norm_inv, h3, inv_one, one_mul,
          ← mem_sphere_zero_iff_norm]
      rw [h1 (mul_ne_zero (inv_ne_zero (div_ne_zero hc hc')) h4),
        mul_inv_cancel_left₀ (div_ne_zero hc hc')]
  rw [conleyZehnderIndex, conleyZehnderIndex, h2]

/-- The Conley-Zehnder index of a rotation with constant speed. -/
private theorem conleyZehnderIndex_rotation {ν T : ℝ} (hT : 0 ≤ T)
    (hΦ : ∀ t z, Φ t z = exp (I * ν * t) * z) (h : ∀ n : ℤ, T * ν / (2 * Real.pi) ≠ n) :
    conleyZehnderIndex Φ T = 2 * ⌊T * ν / (2 * Real.pi)⌋ + 1 := by
  refine conleyZehnderIndex_eq_two_mul_add_one fun v hv => ?_
  have h1 : turns Φ T v = T * ν / (2 * Real.pi) := by
    rw [turns_eq (φ := fun t => t * ν + arg v) hT (by fun_prop) fun t _ => ⟨1, one_pos, ?_⟩]
    · ring
    · have h2 := norm_mul_exp_arg_mul_I v
      rw [hv, ofReal_one, one_mul] at h2
      nth_rw 1 [hΦ, ← h2]
      rw [ofReal_one, one_mul, ← exp_add]
      push_cast
      ring_nf
  rw [h1]
  exact ⟨(Int.floor_le _).lt_of_ne (h _).symm, Int.lt_floor_add_one _⟩

end Flow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Zero modes `m` of a vortex along a closed orbit, with the linear equations `s' = a s`, that are
coupled in pairs by the core. The spectral flow of their operators on loops from no coupling to a
large one is `-N`. -/
structure IsCoreSystem (T : LinearTube e) (κ : ℝ) (g : ℂ → ℝ) {d : ℕ}
    (η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)) (N : ℤ)
    (m : Module.Basis (Fin d) ℂ (zeroModes κ (realConnection g) fun z => z ^ d * Real.exp (g z)))
    (a : Fin d → ℝ → ℂ →L[ℝ] ℂ) (k : Fin d → ℝ) (S : Fin d → ℝ → ℂ →L[ℝ] ℂ) : Prop where
  isModeSystem : IsModeSystem T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η
    (fun z => !₂[0, (Real.exp (g z) : ℂ)]) (fun j => (m j).1) a k
  pos (j : Fin d) : 0 < k j ∧ k j.rev = k j
  isSymmetricLoop (j : Fin d) : IsSymmetricLoop (S j)
  apply_eq (j : Fin d) (t : ℝ) (z : ℂ) : S j t z = -(T.period * I * a j (T.period * t) z)
  eq_zero (j : Fin d) (f : loops) : loopOperator (isSymmetricLoop j) f = 0 → f = 0
  exists_isSpectralFlow : ∃ C₀ : ℝ, ∀ C, C₀ ≤ C → IsSpectralFlow (fun t =>
    (coupledOperator (fun _ => T.period) k Fin.rev isSymmetricLoop (t * C)).toPMap ⊤) 0 1 (-N)

variable {T : LinearTube e} {κ : ℝ} {g : ℂ → ℝ} {d : ℕ} {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
  {Φ : ℝ → ℂ →L[ℝ] ℂ}

/-- Vortices along elliptic orbits. -/
private theorem exists_isCoreSystem_rotation {ν : ℝ} (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t)
    (hN : ∀ k ∈ Finset.Icc 1 d, ∀ z, Φ (k * T.period) z = z → z = 0) :
    ∃ m a k S, IsCoreSystem T κ g (d := d) η
      (∑ k ∈ Finset.Icc 1 d, conleyZehnderIndex Φ (k * T.period)) m a k S := by
  have hl := T.period_pos
  have h1 (t : ℝ) (z : ℂ) : Φ t z = exp (I * ν * t) * z := by
    have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(I * ν) * t) * Φ t z) 0 t := by
      refine ((((hasDerivAt_id t).ofReal_comp.const_mul (-(I * ν))).cexp).mul
        (hΦ t z)).congr_deriv ?_
      rw [(hν t).1, (hν t).2, flow]
      simp
      ring
    have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
      t 0
    simp only [hΦ0, ofReal_zero, mul_zero, exp_zero, one_mul, ContinuousLinearMap.id_apply] at h3
    conv_rhs => rw [← h3, ← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]
  have h2 (k : ℕ) (hk : k ∈ Finset.Icc 1 d) : exp (I * ν * (k * T.period)) ≠ 1 := fun h2 =>
    one_ne_zero (hN k hk 1 (by
      rw [h1, ofReal_mul, ofReal_natCast, h2, one_mul]))
  obtain ⟨m, k, hk, hm⟩ := exists_isModeSystem_rotation hκ hg hr h hη hν h2
  let θ := T.period * ν / (2 * Real.pi)
  have hθ (k : ℕ) (hk : k ∈ Finset.Icc 1 d) (n : ℤ) : k * θ ≠ n := fun h3 => h2 k hk (by
    refine exp_eq_one_iff.2 ⟨n, ?_⟩
    have h4 : (k * (T.period * ν) : ℝ) = n * (2 * Real.pi) := by
      rw [← h3]
      simp only [θ]
      field_simp
    have h5 := congrArg ofReal h4
    push_cast at h5
    linear_combination I * h5)
  let S (j : Fin d) (_ : ℝ) : ℂ →L[ℝ] ℂ := (2 * Real.pi * ((d : ℝ) - j) * θ) • .id ℝ ℂ
  have hS (j) : IsSymmetricLoop (S j) := ⟨contDiff_const, fun _ => rfl, fun t v w => by
    simp only [S, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_smul_right]⟩
  have hSθ (j : Fin d) (t : ℝ) (z : ℂ) : S j t z = (2 * Real.pi * ((d : ℝ) - j) * θ : ℝ) * z :=
    real_smul
  have hSa (j : Fin d) (t : ℝ) (z : ℂ) :
      S j t z = -(T.period * I * ((I * ν * (d - j)) • ContinuousLinearMap.id ℝ ℂ) z) := by
    have h3 : 2 * Real.pi * θ = T.period * ν := by
      simp only [θ]
      field_simp
    have h4 := congrArg ofReal h3
    push_cast at h4
    rw [hSθ j t, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    push_cast
    linear_combination (d - j) * z * h4 + T.period * ν * (d - j) * z * I_sq
  have h0 (j : Fin d) (f) (hf : loopOperator (hS j) f = 0) : f = 0 := by
    have h3 : ((d - j : ℕ) : ℝ) = d - j := Nat.cast_sub j.2.le
    refine (forall_loopOperator_eq_zero_iff (Φ := fun t => Φ ((d - j : ℕ) * T.period * t)) (hS j)
      (by simpa using hΦ0) fun t => hasDerivAt_of_apply fun z => ?_).2 (fun z hz => ?_) f hf
    · have h4 : HasDerivAt (fun t => (d - j : ℕ) * T.period * t) ((d - j : ℕ) * T.period) t := by
        simpa using (hasDerivAt_id t).const_mul ((d - j : ℕ) * T.period)
      refine ((hΦ _ z).scomp t h4).congr_deriv ?_
      rw [(hν _).1, (hν _).2, smul_apply, ContinuousLinearMap.comp_apply, hSa j t, h3, flow,
        real_smul, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul]
      push_cast
      linear_combination (d - j) * T.period * I * ν * Φ ((d - j) * T.period * t) z * I_sq
    · exact hN (d - j) (Finset.mem_Icc.2 ⟨Nat.sub_pos_of_lt j.2, Nat.sub_le d j⟩) z
        (by simpa using hz)
  have h3 := exists_isSpectralFlow_coupled_elliptic hS hl hk hθ hSθ h0
  have h4 : ∑ k ∈ Finset.Icc 1 d, (2 * ⌊k * θ⌋ + 1) =
      ∑ k ∈ Finset.Icc 1 d, conleyZehnderIndex Φ (k * T.period) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have h5 : k * θ = k * T.period * ν / (2 * Real.pi) := by
      simp only [θ]
      ring
    rw [conleyZehnderIndex_rotation (by positivity) h1 fun n => h5 ▸ hθ k hk n, h5]
  rw [h4] at h3
  exact ⟨m, _, k, S, hm, hk, hS, hSa, h0, h3⟩

/-- Vortices of degree one. -/
private theorem exists_isCoreSystem_one (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (h : IsVortex κ (realConnection g) fun z => z ^ 1 * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ 1 * Real.exp (g z)) η)
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t)
    (hN : ∀ z, Φ T.period z = z → z = 0) :
    ∃ m a k S, IsCoreSystem T κ g (d := 1) η (conleyZehnderIndex Φ T.period) m a k S := by
  have hl := T.period_pos
  obtain ⟨m, k, c, a, hk, hc, ha, hm⟩ := exists_isModeSystem_one hκ hg hr h hη
  let S (_ : Fin 1) (t : ℝ) : ℂ →L[ℝ] ℂ := -((T.period * I : ℂ) • a (T.period * t))
  have hSa (j : Fin 1) (t : ℝ) (z : ℂ) : S j t z = -(T.period * I * a (T.period * t) z) := rfl
  have hS (j) : IsSymmetricLoop (S j) := by
    have h1 (t : ℝ) (z : ℂ) : S j t z = T.period * T.rotation (T.period * t) * z -
        T.period * I * c⁻¹ * conj c * T.shear (T.period * t) * conj z := by
      rw [hSa j, ha, flow, map_mul]
      field_simp
      linear_combination -(T.period * T.rotation (T.period * t) * z * c : ℂ) * I_sq
    refine ⟨contDiff_clm_apply_iff.2 fun z => ?_, fun t => ?_, fun t v w => ?_⟩
    · have h2 : ContDiff ℝ ∞ fun t => T.period * t := contDiff_const.mul contDiff_id
      simp only [h1]
      exact ((contDiff_const.mul (ofRealCLM.contDiff.comp (T.contDiff_rotation.comp h2))).mul
        contDiff_const).sub ((contDiff_const.mul (T.contDiff_shear.comp h2)).mul contDiff_const)
    · ext1 z
      rw [h1, h1, mul_add, mul_one, T.rotation_add, T.shear_add]
    · rw [h1, h1, Complex.inner, Complex.inner]
      generalize (T.period * I * c⁻¹ * conj c * T.shear (T.period * t) : ℂ) = β
      simp
      ring
  let Ψ (t : ℝ) : ℂ →L[ℝ] ℂ := c⁻¹ • Φ (T.period * t) ∘L (c • .id ℝ ℂ)
  have hΨ (t : ℝ) (z : ℂ) : Ψ t z = c⁻¹ * Φ (T.period * t) (c * z) := rfl
  have hΨ0 : Ψ 0 = ContinuousLinearMap.id ℝ ℂ := by
    ext1 z
    rw [hΨ, mul_zero, hΦ0, ContinuousLinearMap.id_apply, inv_mul_cancel_left₀ hc,
      ContinuousLinearMap.id_apply]
  have hΨ' (t : ℝ) : HasDerivAt Ψ (I • (S 0 t).comp (Ψ t)) t := hasDerivAt_of_apply fun z => by
    have h1 : HasDerivAt (fun t => T.period * t) T.period t := by
      simpa using (hasDerivAt_id t).const_mul T.period
    refine (((hΦ _ (c * z)).scomp t h1).const_mul c⁻¹).congr_deriv ?_
    rw [smul_apply, ContinuousLinearMap.comp_apply, hSa 0, ha, hΨ, mul_inv_cancel_left₀ hc,
      real_smul, smul_eq_mul]
    linear_combination c⁻¹ * T.period * flow (T.rotation (T.period * t))
      (T.shear (T.period * t)) (Φ (T.period * t) (c * z)) * I_sq
  have hn (z : ℂ) (hz : Ψ 1 z = z) : z = 0 := by
    rw [hΨ, mul_one, inv_mul_eq_iff_eq_mul₀ hc] at hz
    exact (mul_eq_zero.1 (hN _ hz)).resolve_left hc
  have hi (t : ℝ) : Function.Injective (Φ t) := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h1 := (injective_iff_map_eq_zero _).1 (injective_flow (hS 0) hΨ0 hΨ' (t / T.period))
      (c⁻¹ * z) (by rw [hΨ, mul_div_cancel₀ _ hl.ne', mul_inv_cancel_left₀ hc, hz, mul_zero])
    exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hc)
  have hΦc : Continuous Φ := continuous_clm_apply.2 fun z =>
    continuous_iff_continuousAt.2 fun t => (hΦ t z).continuousAt
  have h1 := exists_isSpectralFlow_coupled_one hS hl hk hΨ0 hΨ' hn
  rw [conleyZehnderIndex_conj_mul (Φ := fun t => Φ (T.period * t))
    (hΦc.comp (continuous_const_mul T.period)) (fun t => hi _) hc zero_le_one hΨ,
    conleyZehnderIndex_comp_mul hΦc hi hl] at h1
  refine ⟨m, _, k, S, hm, fun j => ?_, hS, hSa,
    fun j => (forall_loopOperator_eq_zero_iff (hS j) hΨ0 hΨ').2 hn, h1⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨hk, congrArg k (Subsingleton.elim _ _)⟩

/-- **The flow of the zero modes of a vortex along an orbit.** The core couples them, and the
spectral flow is given by the Conley-Zehnder indices of the covers of the orbit. -/
theorem exists_isCoreSystem (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (hr : ∀ z w, ‖z‖ = ‖w‖ → g z = g w)
    (h : IsVortex κ (realConnection g) fun z => z ^ d * Real.exp (g z))
    (hη : IsCorrection T κ (realConnection g) (fun z => z ^ d * Real.exp (g z)) η)
    (hell : d ≤ 1 ∨ T.shear = 0 ∧ ∃ ν, ∀ t, T.rotation t = ν)
    (hΦ0 : Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hΦ : ∀ t z, HasDerivAt (fun s => Φ s z) (flow (T.rotation t) (T.shear t) (Φ t z)) t)
    (hN : ∀ k ∈ Finset.Icc 1 d, ∀ z, Φ (k * T.period) z = z → z = 0) :
    ∃ m a k S, IsCoreSystem T κ g (d := d) η
      (∑ k ∈ Finset.Icc 1 d, conleyZehnderIndex Φ (k * T.period)) m a k S := by
  obtain hd | ⟨hμ, ν, hν⟩ := hell
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · obtain ⟨m, -⟩ := h.exists_basis_zeroModes_pow hκ hg
      refine ⟨m, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ⟨fun j => j.elim0,
        fun j => j.elim0, fun {j} => j.elim0, fun j => j.elim0⟩, fun j => j.elim0,
          fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩
      exact exists_isSpectralFlow_coupled_elliptic (θ := 0) _ T.period_pos (fun j => j.elim0)
        (by simp) (fun j => j.elim0) fun j => j.elim0
    · simpa using exists_isCoreSystem_one hκ hg hr h hη hΦ0 hΦ (by simpa using hN)
  · exact exists_isCoreSystem_rotation hκ hg hr h hη (fun t => ⟨hν t, congrFun hμ t⟩) hΦ0 hΦ hN

end SeibergWitten.SpinorFlow
