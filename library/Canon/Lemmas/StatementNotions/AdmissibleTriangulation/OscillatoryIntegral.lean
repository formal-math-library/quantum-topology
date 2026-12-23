/-
Damped integrals of oscillating functions.
-/
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.LinearPhase
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Damped integrals of oscillating functions

A function on a finite-dimensional space that neither decays nor grows along a subspace `N`, but
oscillates there with a phase linear in the transversal directions, need not be integrable.  Its
integrals against Gaussians that widen to `1` converge to the integral over a linear slice, whatever
the Gaussians are.

## Main definitions

* `StatementNotions.IsPhase`: a bilinear form that is a nondegenerate phase along a subspace.
* `StatementNotions.IsOscillating`: a function that oscillates with the phase and decays otherwise.
* `StatementNotions.complexGaussian`: a Gaussian with an imaginary displacement.

## Main results

* `StatementNotions.IsOscillating.integrable`
* `StatementNotions.IsPhase.exists_slice`
-/

noncomputable section

open MeasureTheory Filter Topology Matrix
open scoped Real NNReal

namespace StatementNotions

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The form `ω` is a phase along `N`, nondegenerate relative to the linear map `L`. -/
structure IsPhase (N : Submodule ℝ V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W) : Prop where
  /-- In the orthogonal space of `N` the kernel of `L` is `N`. -/
  mem_iff : ∀ x, x ∈ N ↔ L x = 0 ∧ ∀ k ∈ N, ω k x = 0
  /-- The form is not degenerate along `N`. -/
  eq_zero : ∀ k ∈ N, (∀ x, ω k x = 0) → k = 0

variable {N : Submodule ℝ V} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {L : V →ₗ[ℝ] W}

/-- Coordinates in which a phase is the standard pairing. -/
theorem IsPhase.exists_chart (h : IsPhase N ω L) :
    ∃ (p r : ℕ) (Ψ : (((Fin p → ℝ) × (Fin r → ℝ)) × (Fin r → ℝ)) ≃ₗ[ℝ] V),
      (∀ k, Ψ (0, k) ∈ N) ∧ (∀ k x, ω (Ψ (0, k)) (Ψ x) = x.1.2 ⬝ᵥ k) ∧
        ∀ z, L (Ψ ((z, 0), 0)) = 0 → z = 0 := by
  let b := Module.finBasis ℝ N
  let Φ : V →ₗ[ℝ] Fin (Module.finrank ℝ N) → ℝ := LinearMap.pi fun i => ω (b i)
  have hΦk : ∀ (k : Fin (Module.finrank ℝ N) → ℝ) x,
      ω (b.equivFun.symm k : V) x = Φ x ⬝ᵥ k := fun k x => by
    rw [b.equivFun_symm_apply]
    simp [Φ, dotProduct, mul_comm]
  have hΦ : Function.Surjective Φ := by
    refine LinearMap.dualMap_injective_iff.1 ((injective_iff_map_eq_zero _).2 fun g hg => ?_)
    have h1 : ∀ v, g v = v ⬝ᵥ fun i => g (Pi.single i 1) := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have h2 := h.eq_zero _ (b.equivFun.symm fun i => g (Pi.single i 1)).2 fun x => by
      rw [hΦk, ← h1]
      exact LinearMap.congr_fun hg x
    have h3 := b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h2)
    refine LinearMap.ext fun v => ?_
    rw [h1, h3, dotProduct_zero]
    rfl
  obtain ⟨T, hT⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΦ)
  have hTa : ∀ τ, Φ (T τ) = τ := LinearMap.congr_fun hT
  obtain ⟨Z', hZ'⟩ := Submodule.exists_isCompl N
  have hNΦ : ∀ k ∈ N, Φ k = 0 := fun k hk => funext fun i => ((h.mem_iff k).1 hk).2 _ (b i).2
  let Z := Z' ⊓ LinearMap.ker Φ
  let a := Module.finBasis ℝ Z
  let Ψ : (((Fin (Module.finrank ℝ Z) → ℝ) × (Fin (Module.finrank ℝ N) → ℝ)) ×
      (Fin (Module.finrank ℝ N) → ℝ)) →ₗ[ℝ] V :=
    LinearMap.coprod (LinearMap.coprod (Z.subtype ∘ₗ a.equivFun.symm.toLinearMap) T)
      (N.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hΨ : ∀ z τ k, Ψ ((z, τ), k) = a.equivFun.symm z + T τ + b.equivFun.symm k :=
    fun z τ k => rfl
  have hΦΨ : ∀ x, Φ (Ψ x) = x.1.2 := fun ⟨⟨z, τ⟩, k⟩ => by
    rw [hΨ, map_add, map_add, hTa, hNΦ _ (b.equivFun.symm k).2,
      show Φ (a.equivFun.symm z : V) = 0 from (a.equivFun.symm z).2.2]
    simp
  have h0 : ∀ z k, (a.equivFun.symm z : V) + b.equivFun.symm k = 0 → z = 0 ∧ k = 0 :=
    fun z k hzk => by
    have h1 : (a.equivFun.symm z : V) ∈ N := by
      rw [eq_neg_of_add_eq_zero_left hzk]
      exact N.neg_mem (b.equivFun.symm k).2
    have h2 := Submodule.disjoint_def.1 hZ'.disjoint _ h1 (a.equivFun.symm z).2.1
    rw [h2, zero_add] at hzk
    exact ⟨a.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h2),
      b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext hzk)⟩
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun ⟨⟨z, τ⟩, k⟩ hx => by
    have h1 := hΦΨ ((z, τ), k)
    rw [hx, map_zero] at h1
    obtain rfl : 0 = τ := h1
    rw [hΨ, map_zero, add_zero] at hx
    obtain ⟨rfl, rfl⟩ := h0 _ _ hx
    rfl
  have hsurj : Function.Surjective Ψ := fun x => by
    have h1 : x - T (Φ x) ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hTa, sub_self]
    obtain ⟨k, hk, z, hz, hkz⟩ := Submodule.mem_sup.1 (show x - T (Φ x) ∈ N ⊔ Z' by
      rw [hZ'.sup_eq_top]; trivial)
    have hzΦ : z ∈ LinearMap.ker Φ := by
      rw [← hkz, LinearMap.mem_ker, map_add, hNΦ k hk, zero_add] at h1
      exact h1
    refine ⟨((a.equivFun ⟨z, hz, hzΦ⟩, Φ x), b.equivFun ⟨k, hk⟩), ?_⟩
    rw [hΨ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, add_right_comm,
      add_comm z k, hkz, sub_add_cancel]
  refine ⟨_, _, LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩, fun k => ?_, fun k x => ?_, fun z hz => ?_⟩
  · show Ψ ((0, 0), k) ∈ N
    rw [hΨ, map_zero, map_zero, ZeroMemClass.coe_zero, zero_add, zero_add]
    exact (b.equivFun.symm k).2
  · show ω (Ψ ((0, 0), k)) (Ψ x) = _
    rw [hΨ, map_zero, map_zero, ZeroMemClass.coe_zero, zero_add, zero_add, hΦk, hΦΨ]
  · have h1 : Ψ ((z, 0), 0) ∈ N := (h.mem_iff _).2 ⟨hz, fun k hk => by
      have := hΦk (b.equivFun ⟨k, hk⟩) (Ψ ((z, 0), 0))
      rw [hΦΨ, zero_dotProduct, LinearEquiv.symm_apply_apply] at this
      exact this⟩
    rw [hΨ, map_zero, map_zero, ZeroMemClass.coe_zero, add_zero, add_zero] at h1
    have h2 := Submodule.disjoint_def.1 hZ'.disjoint _ h1 (a.equivFun.symm z).2.1
    exact a.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h2)

/-- The function `f` oscillates along `N` and decays fast with `L`. -/
structure IsOscillating (N : Submodule ℝ V) (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] W)
    (f : V → ℂ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous f
  /-- A shift along `N` multiplies the function by a phase. -/
  apply_add : ∀ k ∈ N, ∀ x, f (x + k) = f x * Complex.exp (2 * π * Complex.I * ω k x)
  /-- The function decays faster than every power of `L`. -/
  decay : ∀ n : ℕ, ∃ C, ∀ x, ‖f x‖ ≤ C * (1 + ‖L x‖) ^ (-(n : ℝ))

/-- A Gaussian whose centre may be displaced in imaginary directions. -/
def complexGaussian {J : Type*} [Fintype J] (P : V →ₗ[ℝ] J → ℝ) (d : J → ℝ) (x : V) : ℂ :=
  Complex.exp (-π * ∑ j, ((P x j : ℂ) + Complex.I * d j) ^ 2)

omit [FiniteDimensional ℝ V] in
/-- A Gaussian without displacement. -/
theorem complexGaussian_zero {J : Type*} [Fintype J] (P : V →ₗ[ℝ] J → ℝ) (x : V) :
    complexGaussian P 0 x = ((Real.exp (-π * ∑ j, P x j ^ 2) : ℝ) : ℂ) := by
  simp [complexGaussian]

/-- Gaussians are continuous. -/
theorem continuous_complexGaussian {J : Type*} [Fintype J] (P : V →ₗ[ℝ] J → ℝ) (d : J → ℝ) :
    Continuous (complexGaussian P d) := by
  have h : ∀ j, Continuous fun x => P x j := fun j =>
    (continuous_apply j).comp P.continuous_of_finiteDimensional
  unfold complexGaussian
  fun_prop

omit [FiniteDimensional ℝ V] in
/-- The modulus of a Gaussian with an imaginary displacement. -/
theorem norm_complexGaussian_le {J : Type*} [Fintype J] (P : V →ₗ[ℝ] J → ℝ) (d : J → ℝ) (x : V) :
    ‖complexGaussian P d x‖ ≤ Real.exp (π * (d ⬝ᵥ d)) * Real.exp (-π * ‖P x‖ ^ 2) := by
  have h1 : (∑ j, ((P x j : ℂ) + Complex.I * d j) ^ 2).re = P x ⬝ᵥ P x - d ⬝ᵥ d := by
    rw [Complex.re_sum, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [pow_two]
  rw [complexGaussian, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, neg_mul, Complex.neg_re,
    Complex.re_ofReal_mul, h1]
  nlinarith [mul_le_mul_of_nonneg_left (sq_norm_le_dotProduct (P x)) Real.pi_pos.le]

/-- A Gaussian decays faster than every power. -/
theorem exp_neg_pi_mul_sq_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-π * t ^ 2) ≤ Real.exp (n ^ 2 / (4 * π)) * (1 + t) ^ (-(n : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  have h1 : (1 + t) ^ n ≤ Real.exp (n * t) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) n
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h2 : (n : ℝ) ^ 2 / (4 * π) - (-π * t ^ 2 + n * t) = (n - 2 * π * t) ^ 2 / (4 * π) := by
    field_simp
    ring
  have h3 : 0 ≤ (n - 2 * π * t) ^ 2 / (4 * π) := by positivity
  linarith

variable {f : V → ℂ} [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- The integrals against Gaussians converge absolutely. -/
theorem IsOscillating.integrable {J : Type*} [Fintype J] (hf : IsOscillating N ω L f)
    {P : V →ₗ[ℝ] J → ℝ} (hP : ∀ x, L x = 0 → P x = 0 → x = 0) (d : J → ℝ) :
    Integrable (fun x => f x * complexGaussian P d x) μ := by
  obtain ⟨κ, hκ, hκx⟩ := AndersenKashaev.exists_mul_norm_le (Φ := fun x : V => ‖L x‖ + ‖P x‖)
    ((L.continuous_of_finiteDimensional.norm).add P.continuous_of_finiteDimensional.norm)
    (fun r hr x => by simp only [map_smul, norm_smul, Real.norm_of_nonneg hr, mul_add])
    (fun x hx => by
      rcases eq_or_ne (L x) 0 with h | h
      · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 fun h' => hx (hP x h h'))
      · exact add_pos_of_pos_of_nonneg (norm_pos_iff.2 h) (norm_nonneg _))
  set n : ℕ := Module.finrank ℝ V + 1 with hn
  obtain ⟨C, hC⟩ := hf.decay n
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  set κ' := min κ 1
  have hκ' : 0 < κ' := lt_min hκ one_pos
  refine ((integrable_one_add_norm (μ := μ) (r := n) (by rw [hn]; push_cast; linarith)).const_mul
    (C * (Real.exp (π * (d ⬝ᵥ d)) * Real.exp (n ^ 2 / (4 * π))) * κ' ^ (-(n : ℝ)))).mono'
    (hf.continuous.mul (continuous_complexGaussian P d)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : κ' * (1 + ‖x‖) ≤ (1 + ‖L x‖) * (1 + ‖P x‖) := by
    have h2 : κ' * ‖x‖ ≤ κ * ‖x‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    nlinarith [hκx x, min_le_right κ 1, mul_nonneg (norm_nonneg (L x)) (norm_nonneg (P x))]
  have h2 : (1 + ‖L x‖) ^ (-(n : ℝ)) * (1 + ‖P x‖) ^ (-(n : ℝ)) ≤
      κ' ^ (-(n : ℝ)) * (1 + ‖x‖) ^ (-(n : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow hκ'.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by simp)
  rw [norm_mul]
  calc ‖f x‖ * ‖complexGaussian P d x‖
      ≤ (C * (1 + ‖L x‖) ^ (-(n : ℝ))) * (Real.exp (π * (d ⬝ᵥ d)) *
          (Real.exp (n ^ 2 / (4 * π)) * (1 + ‖P x‖) ^ (-(n : ℝ)))) :=
        mul_le_mul (hC x) ((norm_complexGaussian_le P d x).trans (mul_le_mul_of_nonneg_left
          (exp_neg_pi_mul_sq_le n (norm_nonneg _)) (Real.exp_pos _).le)) (norm_nonneg _)
          (by positivity)
    _ = C * (Real.exp (π * (d ⬝ᵥ d)) * Real.exp (n ^ 2 / (4 * π))) *
          ((1 + ‖L x‖) ^ (-(n : ℝ)) * (1 + ‖P x‖) ^ (-(n : ℝ))) := by ring
    _ ≤ _ := by
        rw [mul_assoc _ (κ' ^ (-(n : ℝ)))]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Independence of the damping.**  The integrals of an oscillating function against Gaussians
that widen to `1` tend to a multiple of its integral over a slice, on which it decays. -/
theorem IsPhase.exists_slice (h : IsPhase N ω L) :
    ∃ (p : ℕ) (e : (Fin p → ℝ) →ₗ[ℝ] V) (c : ℝ≥0), (∃ κ > 0, ∀ z, κ * ‖z‖ ≤ ‖L (e z)‖) ∧
      ∀ {f : V → ℂ}, IsOscillating N ω L f →
      ∀ {α : Type} {l : Filter α} [l.IsCountablyGenerated] {J : Type} [Fintype J]
        {P : α → V →ₗ[ℝ] J → ℝ} {d : α → J → ℝ}, (∀ x, Tendsto (fun n => P n x) l (𝓝 0)) →
        (∀ᶠ n in l, ∀ x, L x = 0 → P n x = 0 → x = 0) → Tendsto d l (𝓝 0) →
        Tendsto (fun n => ∫ x, f x * complexGaussian (P n) (d n) x ∂μ) l
          (𝓝 (c * ∫ z, f (e z))) := by
  obtain ⟨p, r, Ψ, hΨN, hΨω, hΨL⟩ := h.exists_chart
  set e : (Fin p → ℝ) →ₗ[ℝ] V := Ψ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _
  have hΨc : Continuous Ψ := Ψ.toLinearMap.continuous_of_finiteDimensional
  have hΨm : MeasurableEmbedding Ψ :=
    Ψ.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  obtain ⟨κ, hκ, hκz⟩ := AndersenKashaev.exists_mul_norm_le (Φ := fun z => ‖L (e z)‖)
    (L.continuous_of_finiteDimensional.comp e.continuous_of_finiteDimensional).norm
    (fun r hr x => by simp only [map_smul, norm_smul, Real.norm_of_nonneg hr])
    (fun z hz => norm_pos_iff.2 fun h' => hz (hΨL z h'))
  have hv : (volume : Measure (((Fin p → ℝ) × (Fin r → ℝ)) × (Fin r → ℝ))).IsAddHaarMeasure :=
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin p → ℝ))
      (volume : Measure (Fin r → ℝ))
    Measure.prod.instIsAddHaarMeasure (volume.prod volume) volume
  have : (volume.map Ψ).IsAddHaarMeasure :=
    Ψ.toContinuousLinearEquiv.toContinuousAddEquiv.isAddHaarMeasure_map _
  set c : ℝ≥0 := Measure.addHaarScalarFactor μ (volume.map Ψ)
  have hμ : μ = c • volume.map Ψ := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨p, e, c, ⟨κ, hκ, hκz⟩, fun {f} hf {α l} _ {J} _ {P d} hP hPL hd => ?_⟩
  have hfΨ : ∀ q, f (Ψ q) = f (Ψ (q.1, 0)) *
      Complex.exp (2 * π * Complex.I * (q.1.2 ⬝ᵥ q.2 : ℝ)) := fun q => by
    have h1 : Ψ q = Ψ (q.1, 0) + Ψ (0, q.2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [h1, hf.apply_add _ (hΨN _), hΨω]
  have h1 : ∀ n, ∫ x, f x * complexGaussian (P n) (d n) x ∂μ = c * ∫ q, f (Ψ (q.1, 0)) *
      (Complex.exp (2 * π * Complex.I * (q.1.2 ⬝ᵥ q.2 : ℝ)) *
        Complex.exp (-π * ∑ j, (((P n ∘ₗ Ψ.toLinearMap) q j : ℂ) + Complex.I * d n j) ^ 2)) :=
    fun n => by
    rw [hμ, integral_smul_nnreal_measure, hΨm.integral_map, NNReal.smul_def, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [hfΨ, mul_assoc]
    rfl
  simp only [h1]
  refine Tendsto.const_mul _ ?_
  obtain ⟨C, hC⟩ := hf.decay (p + 1)
  have hF : Continuous fun x => f (Ψ (x, 0)) :=
    hf.continuous.comp (hΨc.comp (continuous_id.prodMk continuous_const))
  set κ' := min κ 1
  have hκ' : 0 < κ' := lt_min hκ one_pos
  set T : (Fin r → ℝ) →L[ℝ] W := LinearMap.toContinuousLinearMap
    (L ∘ₗ Ψ.toLinearMap ∘ₗ LinearMap.inl ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _)
  refine (tendsto_integral_linearPhase (F := fun x => f (Ψ (x, 0))) hF (B := fun z =>
      C * κ' ^ (-((p + 1 : ℕ) : ℝ)) * (1 + ‖z‖) ^ (-((p + 1 : ℕ) : ℝ))) ?_
      (c := (p + 1 : ℕ) * ‖T‖) (fun z τ => ?_) (fun q => hP _) ?_ hd ?_)
  · exact (integrable_one_add_norm (by simp)).const_mul _
  · refine (hC _).trans ?_
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    have h2 : Ψ ((z, τ), 0) = e z + Ψ ((0, τ), 0) := by
      simp only [e, LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe, ← map_add,
        Prod.mk_add_mk, add_zero, zero_add]
    have h3 : ‖L (e z)‖ ≤ ‖L (Ψ ((z, τ), 0))‖ + ‖T‖ * ‖τ‖ := by
      have h4 : L (e z) = L (Ψ ((z, τ), 0)) - T τ := by
        rw [h2, map_add]
        exact (add_sub_cancel_right _ _).symm
      rw [h4]
      exact (norm_sub_le _ _).trans (add_le_add_right (T.le_opNorm τ) _)
    have h5 : κ' * (1 + ‖z‖) ≤ (1 + ‖L (Ψ ((z, τ), 0))‖) * Real.exp (‖T‖ * ‖τ‖) := by
      have h6 : κ' * ‖z‖ ≤ κ * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
      have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖T‖ * ‖τ‖))
        (by positivity : 0 ≤ 1 + ‖L (Ψ ((z, τ), 0))‖)
      nlinarith [hκz z, min_le_right κ 1, mul_nonneg (norm_nonneg (L (Ψ ((z, τ), 0))))
        (mul_nonneg (norm_nonneg T) (norm_nonneg τ))]
    have h8 := pow_le_pow_left₀ (by positivity) h5 (p + 1)
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← mul_assoc] at h8
    rw [mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hκ'.le, Real.rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, ← mul_inv, ← div_eq_inv_mul,
      inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (Real.exp_pos _)]
    exact h8
  · filter_upwards [hPL] with n hn k hk
    have := hn (Ψ (0, k)) ((h.mem_iff _).1 (hΨN k)).1 hk
    simpa using this
  · filter_upwards [hPL] with n hn
    refine ((hΨm.integrable_map_iff).1 (hf.integrable (volume.map Ψ) hn (d n))).congr
      (Eventually.of_forall fun q => ?_)
    simp only [Function.comp_apply]
    rw [hfΨ, mul_assoc]
    rfl

end StatementNotions

end
