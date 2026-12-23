/-
The partition function of a gluing, as a tempered distribution.
-/
import Canon.Lemmas.StatementNotions.PartitionDistribution.Seams
import Canon.QuantumTeichmuller.TeichmullerTQFT
import Canon.StatementNotions.PartitionDistribution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# The partition function of a gluing

The partition function of what is glued, paired with narrow Gaussians of the differences of the
identified variables, tends to that of the gluing, if the gluing has no relative cocycles.  Written
with one dual variable for each difference, both are damped integrals of one oscillating function,
and the limit of these does not depend on the damping.

## Main results

* `StatementNotions.IsPartitionDistribution.tendsto_of_isGluing`
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation Topology
open scoped Real SchwartzMap

namespace StatementNotions

/-- The limits of the rows of a double sequence tend to `R` if every sequence far enough out in
the rows does. -/
theorem tendsto_of_forall_tendsto_apply {I : ℕ → ℝ → ℂ} {z : ℕ → ℂ} {R : ℂ}
    (hz : ∀ n, Tendsto (I n) (𝓝[>] 0) (𝓝 (z n)))
    (h : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => I n (ε n)) atTop (𝓝 R)) : Tendsto z atTop (𝓝 R) := by
  have hex : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < 1 / (n + 1) ∧ dist (I n ε) (z n) < 1 / (n + 1) :=
    fun n => by
      have h1 := (Metric.tendsto_nhds.1 (hz n)) (1 / (n + 1)) (by positivity)
      have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) (1 / (n + 1)) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨ε, h3, h4⟩ := (h1.and h2).exists
      exact ⟨ε, h4.1, h4.2, h3⟩
  choose ε h0 h1 h2 using hex
  have hε : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun n => (h0 n).le) (fun n => (h1 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n => dist (z n) (I n (ε n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (h2 n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle _ (I n (ε n)) _)
    (by simpa using h3.add (tendsto_iff_dist_tendsto_zero.1 (h ε h0 hε))))

/-- The Fourier transform of a Gaussian. -/
theorem integral_exp_mul_gaussian {ι : Type*} [Fintype ι] {s : ℝ} (hs : 0 < s) (w : ι → ℝ) :
    ∫ p : ι → ℝ, Complex.exp (2 * π * Complex.I * ((∑ i, p i * w i : ℝ) : ℂ) -
      π * ((∑ i, (s * p i) ^ 2 : ℝ) : ℂ)) =
    ((∏ i, s⁻¹ * Real.exp (-π * (s⁻¹ * w i) ^ 2) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sum_add (b := ((π * s ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) fun i => 2 * π * Complex.I * w i
  refine (integral_congr_ae (Eventually.of_forall fun p => ?_)).trans (h.trans ?_)
  · congr 1
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, sub_eq_neg_add, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_) <;> ring
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Complex.ofReal_mul (s⁻¹ ^ _), Complex.ofReal_exp]
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    congr 1
    · rw [show (π : ℂ) / ((π * s ^ 2 : ℝ) : ℂ) = ((s⁻¹ ^ 2 : ℝ) : ℂ) by push_cast; field_simp,
        show ((Fintype.card ι : ℂ) / 2) = (((Fintype.card ι : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast s⁻¹ 2,
        ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ (two_ne_zero),
        Real.rpow_natCast]
    · congr 1
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp
      rw [this]
      ring

/-- Narrow Gaussians tend to the delta function. -/
theorem tendsto_integral_gaussian {ι : Type*} [Fintype ι] {g : (ι → ℝ) → ℂ} (hg : Integrable g)
    (h0 : ContinuousAt g 0) :
    Tendsto (fun s : ℝ => ∫ w, g w * ((∏ i, s⁻¹ * Real.exp (-π * (s⁻¹ * w i) ^ 2) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (g 0)) := by
  set φ : (ι → ℝ) → ℝ := fun w => ∏ i, Real.exp (-π * w i ^ 2) with hφ
  have h1 : ∫ w, φ w = 1 := by
    rw [hφ, integral_fintype_prod_volume_eq_prod (fun (_ : ι) (t : ℝ) => Real.exp (-π * t ^ 2)),
      integral_gaussian π, div_self Real.pi_ne_zero, Real.sqrt_one, Finset.prod_const_one]
  have h2 : Tendsto (fun w => ‖w‖ ^ Module.finrank ℝ (ι → ℝ) * φ w)
      (Bornology.cobounded (ι → ℝ)) (𝓝 0) := by
    set n := Module.finrank ℝ (ι → ℝ)
    refine squeeze_zero (g := fun w => Real.exp ((n + 1 : ℕ) ^ 2 / (4 * π)) * (1 + ‖w‖)⁻¹)
      (fun w => by positivity) (fun w => ?_) ?_
    · have h3 : φ w ≤ Real.exp (-π * ‖w‖ ^ 2) := by
        simp only [hφ]
        rw [← Real.exp_sum, Real.exp_le_exp, ← Finset.mul_sum]
        have := sq_norm_le_dotProduct w
        simp only [dotProduct, ← pow_two] at this
        nlinarith [Real.pi_pos]
      have h4 := h3.trans (exp_neg_pi_mul_sq_le (n + 1) (norm_nonneg w))
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_succ (1 + ‖w‖), mul_inv] at h4
      have h5 : ‖w‖ ^ n * ((1 + ‖w‖) ^ n)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact div_le_one_of_le₀ (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n) (by positivity)
      calc ‖w‖ ^ n * φ w ≤ ‖w‖ ^ n * (Real.exp ((n + 1 : ℕ) ^ 2 / (4 * π)) *
            (((1 + ‖w‖) ^ n)⁻¹ * (1 + ‖w‖)⁻¹)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = Real.exp ((n + 1 : ℕ) ^ 2 / (4 * π)) * (1 + ‖w‖)⁻¹ *
            (‖w‖ ^ n * ((1 + ‖w‖) ^ n)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) h5
    · simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 tendsto_norm_cobounded_atTop)).const_mul
        (Real.exp ((n + 1 : ℕ) ^ 2 / (4 * π)))
  refine ((tendsto_integral_comp_smul_smul_of_integrable (fun w => by positivity) h1 h2 hg
    h0).comp tendsto_inv_nhdsGT_zero).congr fun s => integral_congr_ae
      (Eventually.of_forall fun w => ?_)
  simp only [hφ, Module.finrank_fintype_fun_eq_card, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  ring

variable {X Y : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α : X.Shape} {β : Y.Shape}
  {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)

/-- Gaussians of the dual variables, of width `1 / s`, and of linear functions of the others. -/
def seamDamping {J : Type} (s : ℝ)
    (P : (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] J → ℝ) :
    SeamSpace h →ₗ[ℝ] h.Seam ⊕ J → ℝ :=
  LinearMap.pi (Sum.elim (fun d => s • LinearMap.proj d ∘ₗ LinearMap.snd ℝ _ _)
    fun j => LinearMap.proj j ∘ₗ P ∘ₗ LinearMap.fst ℝ _ _)

/-- These Gaussians damp every direction if those of the other variables do. -/
theorem seamDamping_eq_zero {J : Type} {s : ℝ} (hs : 0 < s)
    {P : (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] J → ℝ} (hP : ∀ q, P q = 0 → q = 0)
    {x : SeamSpace h} (hx : seamDamping h s P x = 0) : x = 0 := by
  refine Prod.ext (hP _ (funext fun j => congrFun hx (.inr j))) (funext fun d => ?_)
  have : s * x.2 d = 0 := congrFun hx (.inl d)
  simpa [hs.ne'] using this

/-- The Gaussian is the product of that of the dual variables and that of the others. -/
theorem complexGaussian_seamDamping {J : Type} [Fintype J] (s : ℝ)
    (P : (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] J → ℝ) (x : SeamSpace h) :
    complexGaussian (seamDamping h s P) 0 x =
      Complex.exp (-π * ((∑ d, (s * x.2 d) ^ 2 : ℝ) : ℂ)) * complexGaussian P 0 x.1 := by
  rw [complexGaussian, complexGaussian, ← Complex.exp_add, ← mul_add, Fintype.sum_sum_type]
  simp [seamDamping]

/-- The integral over the dual variables gives narrow Gaussians of the differences. -/
theorem integral_seamIntegrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ν : Measure (LinearMap.ker Y.faceForms)) [ν.IsAddHaarMeasure]
    {J : Type} [Fintype J] {s : ℝ} (hs : 0 < s)
    {P : (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] J → ℝ} (hP : ∀ q, P q = 0 → q = 0) :
    ∫ x : SeamSpace h, seamIntegrand h b φ x * complexGaussian (seamDamping h s P) 0 x
      ∂(ν.prod volume).prod volume =
    ∫ q : LinearMap.ker Y.faceForms × (h.Seam → ℝ), α.integrand b (h.seamChart (q.1.1, q.2)) *
      φ (fun s => X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.boundaryFace s)) *
        complexGaussian P 0 q * ((∏ d, s⁻¹ * Real.exp (-π * (s⁻¹ * q.2 d) ^ 2) : ℝ) : ℂ)
      ∂ν.prod volume := by
  have h1 := Measure.prod.instIsAddHaarMeasure ν (volume : Measure (h.Seam → ℝ))
  have h2 := Measure.prod.instIsAddHaarMeasure (ν.prod (volume : Measure (h.Seam → ℝ)))
    (volume : Measure (h.Seam → ℝ))
  rw [integral_prod _ ((isOscillating_seamIntegrand h hQ hb φ).integrable _
    (fun x _ hx => seamDamping_eq_zero h hs hP hx) 0)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [complexGaussian_seamDamping, seamIntegrand]
  rw [← integral_exp_mul_gaussian hs, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [sub_eq_add_neg, Complex.exp_add, neg_mul]
  rw [show seamFaces h (q, p) = h.seamChart (q.1.1, q.2) from rfl]
  ring

/-- Integrals over the constrained variables of what is glued. -/
theorem exists_integral_constraintMeasure_eq (hX : Function.Surjective X.faceForms)
    (hY : Function.Surjective Y.faceForms) :
    ∃ ν : Measure (LinearMap.ker Y.faceForms), ν.IsAddHaarMeasure ∧
      (∀ F : (Y.Face → ℝ) → ℂ, Continuous F → ∫ y, F y ∂Y.constraintMeasure = ∫ y, F y.1 ∂ν) ∧
      ∀ F : (X.Face → ℝ) → ℂ, Continuous F → ∫ x, F x ∂X.constraintMeasure =
        ∫ q : LinearMap.ker Y.faceForms × (h.Seam → ℝ), F (h.seamChart (q.1.1, q.2))
          ∂ν.prod volume := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hY
  have hv : Measurable (Subtype.val : LinearMap.ker Y.faceForms → Y.Face → ℝ) :=
    measurable_subtype_coe
  have hC : Continuous h.seamChart := h.seamChart.continuous_of_finiteDimensional
  refine ⟨ν, hν, fun F hF => ?_, fun F hF => ?_⟩
  · rw [← hmap, integral_map hv.aemeasurable hF.aestronglyMeasurable]
  · have h1 := Measure.map_prod_map ν (volume : Measure (h.Seam → ℝ)) hv measurable_id
    rw [Measure.map_id, hmap] at h1
    rw [h.constraintMeasure_eq hX hY, h1, integral_map hC.measurable.aemeasurable
      hF.aestronglyMeasurable]
    exact integral_map (hv.prodMap measurable_id).aemeasurable (hF.comp hC).aestronglyMeasurable

/-- The chart across the seams is injective. -/
theorem seamChart_eq_zero {q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)}
    (hq : h.seamChart (q.1.1, q.2) = 0) : q = 0 := by
  obtain ⟨y, w⟩ := q
  have hw : w = 0 := funext fun d => by
    have h1 := h.boundaryValues_seamSource (y.1 - Y.faceSection (h.seamForms w)) w d
    have h2 := h.boundaryValues_seamTarget (y.1 - Y.faceSection (h.seamForms w)) w d
    rw [← h.seamChart_apply, hq] at h1 h2
    rw [← h2] at h1
    simpa [boundaryValues] using h1.symm
  subst hw
  rw [h.seamChart_apply, map_zero, map_zero, sub_zero] at hq
  refine Prod.ext (Subtype.ext (funext fun a => ?_)) rfl
  induction a using Quot.ind with
  | mk s =>
    have := congrFun hq (X.face (e.symm s.1) s.2)
    rwa [h.unglue_zero_face, Equiv.apply_symm_apply] at this

/-- The damping of a partition function as a Gaussian. -/
theorem sum_sqrt_mul_sq {J : Type*} [Fintype J] {ε : ℝ} (hε : 0 < ε) (v : J → ℝ) :
    -π * ∑ j, (√(ε / π) * v j) ^ 2 = -ε * ∑ j, v j ^ 2 := by
  simp only [mul_pow, Real.sq_sqrt (div_pos hε Real.pi_pos).le, ← Finset.mul_sum]
  field_simp

/-- Gaussians of the variables of the gluing and of the differences across the seams. -/
def innerDamping (ε : ℝ) :
    (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] Y.Face ⊕ h.Seam → ℝ :=
  √(ε / π) • LinearMap.pi (Sum.elim
    (fun a => LinearMap.proj a ∘ₗ (LinearMap.ker Y.faceForms).subtype ∘ₗ LinearMap.fst ℝ _ _)
    fun d => LinearMap.proj d ∘ₗ LinearMap.snd ℝ _ _)

/-- Gaussians of the variables of what is glued: cut-offs at the seams, and the damping. -/
def outerDamping (n : ℕ) (ε : ℝ) :
    (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] h.Seam ⊕ X.Face → ℝ :=
  LinearMap.pi (Sum.elim
    (fun d => (n + 1 : ℝ)⁻¹ • LinearMap.proj (X.face d.1.1 d.1.2))
    fun a => √(ε / π) • LinearMap.proj a) ∘ₗ h.seamChart ∘ₗ
      (LinearMap.ker Y.faceForms).subtype.prodMap LinearMap.id

/-- The inner damping damps every direction. -/
theorem innerDamping_eq_zero {ε : ℝ} (hε : 0 < ε) {q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)}
    (hq : innerDamping h ε q = 0) : q = 0 := by
  have h0 := (smul_eq_zero.1 hq).resolve_left (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne'
  exact Prod.ext (Subtype.ext (funext fun a => congrFun h0 (.inl a)))
    (funext fun d => congrFun h0 (.inr d))

/-- The outer damping damps every direction. -/
theorem outerDamping_eq_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)} (hq : outerDamping h n ε q = 0) : q = 0 :=
  seamChart_eq_zero h (funext fun a => (mul_eq_zero.1 (congrFun hq (.inr a) :
    √(ε / π) * h.seamChart (q.1.1, q.2) a = 0)).resolve_left
      (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne')

/-- The inner damping is the damping of the gluing, times that of the differences. -/
theorem complexGaussian_innerDamping {ε : ℝ} (hε : 0 < ε)
    (q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)) :
    complexGaussian (innerDamping h ε) 0 q =
      ((gaussianDamping ε q.1.1 * Real.exp (-ε * ∑ d, q.2 d ^ 2) : ℝ) : ℂ) := by
  rw [complexGaussian_zero, gaussianDamping, ← Real.exp_add, ← mul_add]
  refine congrArg (fun r : ℝ => (Real.exp r : ℂ)) ((sum_sqrt_mul_sq hε _).trans ?_)
  rw [Fintype.sum_sum_type]
  rfl

/-- The outer damping is that of what is glued, times the cut-offs at the seams. -/
theorem complexGaussian_outerDamping (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)) :
    complexGaussian (outerDamping h n ε) 0 q =
      ((Real.exp (-π * ∑ d : h.Seam,
        (h.seamChart (q.1.1, q.2) (X.face d.1.1 d.1.2) / (n + 1)) ^ 2) *
          gaussianDamping ε (h.seamChart (q.1.1, q.2)) : ℝ) : ℂ) := by
  rw [complexGaussian_zero, gaussianDamping, ← sum_sqrt_mul_sq hε, ← Real.exp_add, ← mul_add,
    Fintype.sum_sum_type]
  simp only [div_eq_inv_mul _ ((n : ℝ) + 1)]
  rfl

/-- A bounded continuous function times a Gaussian is integrable. -/
theorem integrable_mul_complexGaussian_of_bounded {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [μ.IsAddHaarMeasure] {J : Type*} [Fintype J] {f : V → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) {P : V →ₗ[ℝ] J → ℝ} (hP : ∀ x, P x = 0 → x = 0) :
    Integrable (fun x => f x * complexGaussian P 0 x) μ :=
  IsOscillating.integrable (N := ⊥) (ω := 0) (L := (0 : V →ₗ[ℝ] ℝ)) μ
    ⟨hf, fun k hk x => by rw [(Submodule.mem_bot ℝ).1 hk]; simp,
      fun n => ⟨C, fun x => by simpa using hC x⟩⟩ (fun x _ => hP x) 0

/-- As the Gaussians of the differences shrink, the damped integral of what is glued tends to that
of the gluing. -/
theorem tendsto_integral_innerDamping (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ν : Measure (LinearMap.ker Y.faceForms)) [ν.IsAddHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s : ℝ => ∫ q : LinearMap.ker Y.faceForms × (h.Seam → ℝ),
      α.integrand b (h.seamChart (q.1.1, q.2)) *
        φ (fun s => X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.boundaryFace s)) *
          complexGaussian (innerDamping h ε) 0 q *
            ((∏ d, s⁻¹ * Real.exp (-π * (s⁻¹ * q.2 d) ^ 2) : ℝ) : ℂ) ∂ν.prod volume)
      (𝓝[>] 0) (𝓝 (∫ y : LinearMap.ker Y.faceForms, β.integrand b y.1 *
        φ (Y.boundaryValues y.1) * gaussianDamping ε y.1 ∂ν)) := by
  have h1 := Measure.prod.instIsAddHaarMeasure ν (volume : Measure (h.Seam → ℝ))
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  obtain ⟨S, hS⟩ : ∃ S, ∀ z, ‖φ z‖ ≤ S := ⟨_, fun z => φ.norm_le_seminorm ℂ z⟩
  set A : LinearMap.ker Y.faceForms × (h.Seam → ℝ) → ℂ := fun q =>
    α.integrand b (h.seamChart (q.1.1, q.2)) *
      φ (fun s => X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.boundaryFace s)) with hA
  have hc : Continuous fun q : LinearMap.ker Y.faceForms × (h.Seam → ℝ) =>
      h.seamChart (q.1.1, q.2) :=
    h.seamChart.continuous_of_finiteDimensional.comp (by fun_prop)
  have hAc : Continuous A := ((α.continuous_integrand hQ hb).comp hc).mul
    (φ.continuous.comp (continuous_pi fun s => (continuous_apply _).comp hc))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hAb : ∀ q, ‖A q‖ ≤ M * S := fun q => by
    rw [hA, norm_mul]
    exact mul_le_mul (hM _) (hS _) (norm_nonneg _) hM0
  have hG := integrable_mul_complexGaussian_of_bounded
    (ν.prod (volume : Measure (h.Seam → ℝ))) hAc hAb fun q hq => innerDamping_eq_zero h hε hq
  have hGc : Continuous fun q => A q * complexGaussian (innerDamping h ε) 0 q :=
    hAc.mul (continuous_complexGaussian _ _)
  have hg0 : ContinuousAt
      (fun w => ∫ y, A (y, w) * complexGaussian (innerDamping h ε) 0 (y, w) ∂ν) 0 := by
    refine continuousAt_of_dominated (bound := fun y => M * S * gaussianDamping ε y.1)
      (Eventually.of_forall fun w => (hGc.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun w => Eventually.of_forall fun y => ?_) ?_
      (Eventually.of_forall fun y => (hGc.comp (by fun_prop)).continuousAt)
    · rw [norm_mul, complexGaussian_innerDamping h hε, Complex.norm_real,
        Real.norm_of_nonneg (by unfold gaussianDamping; positivity)]
      refine mul_le_mul (hAb _) (mul_le_of_le_one_right (by unfold gaussianDamping; positivity)
        (Real.exp_le_one_iff.2 ?_)) (by unfold gaussianDamping; positivity)
        ((norm_nonneg _).trans (hAb 0))
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε.le)
        (Finset.sum_nonneg fun d _ => sq_nonneg _)
    · refine Integrable.const_mul ?_ _
      have := (integrable_mul_complexGaussian_of_bounded ν (f := fun _ => 1) continuous_const
        (fun _ => norm_one.le) (P := √(ε / π) • (LinearMap.ker Y.faceForms).subtype)
        fun y hy => Subtype.ext ((smul_eq_zero.1 hy).resolve_left
          (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne')).re
      refine this.congr (Eventually.of_forall fun y => ?_)
      show RCLike.re ((1 : ℂ) * _) = gaussianDamping ε y.1
      rw [one_mul, complexGaussian_zero, gaussianDamping, ← sum_sqrt_mul_sq hε]
      exact Complex.ofReal_re _
  have hval : ∫ y, A (y, 0) * complexGaussian (innerDamping h ε) 0 (y, 0) ∂ν =
      ∫ y : LinearMap.ker Y.faceForms, β.integrand b y.1 * φ (Y.boundaryValues y.1) *
        gaussianDamping ε y.1 ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h2 : h.seamChart (y.1, 0) = h.unglue (y.1, 0) := by
      rw [h.seamChart_apply, map_zero, map_zero, sub_zero]
    simp only [hA]
    rw [complexGaussian_innerDamping h hε, h2, h.integrand_unglue_zero,
      funext fun s => h.boundaryValues_unglue y.1 0 s]
    simp
  rw [← hval]
  refine (tendsto_integral_gaussian hG.integral_prod_right hg0).congr fun s => ?_
  rw [integral_prod_symm _ (hG.mul_bdd (c := ∏ _d : h.Seam, |s⁻¹|)
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun q => ?_))]
  · exact integral_congr_ae (Eventually.of_forall fun w => (integral_mul_const _ _).symm)
  · rw [Complex.norm_real, norm_prod]
    refine Finset.prod_le_prod (fun d _ => norm_nonneg _) fun d _ => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    nlinarith [Real.pi_pos, sq_nonneg (s⁻¹ * q.2 d)]

/-- The integrand of what is glued with the test functions that define the gluing. -/
theorem integrand_mul_gluingTest (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) {n : ℕ}
    {ψ : 𝓢(X.BoundaryFace → ℝ, ℂ)}
    (hψ : ∀ x, ψ x = φ (fun s => x (h.boundaryFace s)) *
      open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
            Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then (gluingGaussian n (x s) (x s') : ℂ)
        else 1)
    {ε : ℝ} (hε : 0 < ε) (q : LinearMap.ker Y.faceForms × (h.Seam → ℝ)) :
    α.integrand b (h.seamChart (q.1.1, q.2)) * ψ (X.boundaryValues (h.seamChart (q.1.1, q.2))) *
        gaussianDamping ε (h.seamChart (q.1.1, q.2)) =
      α.integrand b (h.seamChart (q.1.1, q.2)) *
        φ (fun s => X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.boundaryFace s)) *
          complexGaussian (outerDamping h n ε) 0 q *
            ((∏ d, (1 / (n + 1 : ℝ))⁻¹ * Real.exp (-π * ((1 / (n + 1 : ℝ))⁻¹ * q.2 d) ^ 2) : ℝ) :
              ℂ) := by
  have h1 : ∀ d, X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.seamSource d) -
      X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.seamTarget d) = q.2 d := fun d => by
    rw [h.seamChart_apply, h.boundaryValues_seamSource, h.boundaryValues_seamTarget,
      add_sub_cancel_left]
  rw [hψ, h.prod_pairs_eq, complexGaussian_outerDamping h n hε]
  have h2 : ∏ d, (gluingGaussian n
      (X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.seamSource d))
      (X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.seamTarget d)) : ℂ) =
      ((Real.exp (-π * ∑ d : h.Seam,
        (h.seamChart (q.1.1, q.2) (X.face d.1.1 d.1.2) / (n + 1)) ^ 2) *
        ∏ d, (1 / (n + 1 : ℝ))⁻¹ * Real.exp (-π * ((1 / (n + 1 : ℝ))⁻¹ * q.2 d) ^ 2) : ℝ) : ℂ) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun d _ => congrArg _ ?_
    rw [gluingGaussian, h1, one_div, inv_inv, mul_add, Real.exp_add,
      show X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.seamSource d) =
        h.seamChart (q.1.1, q.2) (X.face d.1.1 d.1.2) from rfl]
    ring
  rw [h2]
  push_cast
  ring

variable {Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} {W : 𝓢(Y.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}

/-- **The partition function of a gluing** is the limit of the pairings of that of what is glued
with shrinking Gaussians of the differences of the identified variables, cut off by widening
ones. -/
theorem IsPartitionDistribution.tendsto_of_isGluing (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hY : ∀ w : Y.Edge → ℤ, IsRelativeCocycle Y w → w = 0) (hZ : IsPartitionDistribution b α Z)
    (hW : IsPartitionDistribution b β W) {φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)}
    {ψ : ℕ → 𝓢(X.BoundaryFace → ℝ, ℂ)}
    (hψ : ∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
      open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
            Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then (gluingGaussian n (x s) (x s') : ℂ)
        else 1) :
    Tendsto (fun n => Z (ψ n)) atTop (𝓝 (W φ)) := by
  obtain ⟨ν, hν, hνY, hνX⟩ := exists_integral_constraintMeasure_eq h hZ.1 hW.1
  have h1 := Measure.prod.instIsAddHaarMeasure ν (volume : Measure (h.Seam → ℝ))
  have h2 := Measure.prod.instIsAddHaarMeasure (ν.prod (volume : Measure (h.Seam → ℝ)))
    (volume : Measure (h.Seam → ℝ))
  obtain ⟨p, E, c, -, hslice⟩ := (isPhase_seam h hY).exists_slice
    ((ν.prod (volume : Measure (h.Seam → ℝ))).prod (volume : Measure (h.Seam → ℝ)))
  set R : ℂ := c * ∫ z, seamIntegrand h b φ (E z)
  have hd : ∀ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) → Tendsto (fun n => √(ε n / π)) atTop (𝓝 0) :=
    fun ε hε => (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp
      (by simpa using hε.div_const π)
  have hone : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  -- all dampings give the same limit
  have hR : ∀ {J : Type} [Fintype J] (s : ℕ → ℝ)
      (P : ℕ → (LinearMap.ker Y.faceForms × (h.Seam → ℝ)) →ₗ[ℝ] J → ℝ), (∀ n, 0 < s n) →
      Tendsto s atTop (𝓝 0) → (∀ n q, P n q = 0 → q = 0) →
      (∀ q, Tendsto (fun n => P n q) atTop (𝓝 0)) →
      Tendsto (fun n => ∫ q : LinearMap.ker Y.faceForms × (h.Seam → ℝ),
        α.integrand b (h.seamChart (q.1.1, q.2)) *
          φ (fun s => X.boundaryValues (h.seamChart (q.1.1, q.2)) (h.boundaryFace s)) *
            complexGaussian (P n) 0 q *
              ((∏ d, (s n)⁻¹ * Real.exp (-π * ((s n)⁻¹ * q.2 d) ^ 2) : ℝ) : ℂ) ∂ν.prod volume)
        atTop (𝓝 R) := fun s P hs hs0 hP hP0 => by
    refine (hslice (isOscillating_seamIntegrand h hQ hb φ)
      (P := fun n => seamDamping h (s n) (P n)) (d := fun _ => 0) (fun x => ?_)
      (Eventually.of_forall fun n x _ hx => seamDamping_eq_zero h (hs n) (hP n) hx)
      tendsto_const_nhds).congr fun n => integral_seamIntegrand h hQ hb φ ν (hs n) (hP n)
    refine tendsto_pi_nhds.2 fun j => ?_
    rcases j with d | j
    · show Tendsto (fun n => s n * x.2 d) atTop (𝓝 0)
      simpa using hs0.mul_const (x.2 d)
    · exact tendsto_pi_nhds.1 (hP0 x.1) j
  -- the limit is the partition function of the gluing
  have hRW : R = W φ := by
    refine tendsto_nhds_unique (tendsto_of_forall_tendsto_apply
      (fun n => tendsto_integral_innerDamping h hQ hb φ ν (hpos n)) fun s hs hs0 =>
        hR s (fun n => innerDamping h (1 / (n + 1))) hs hs0
          (fun n q => innerDamping_eq_zero h (hpos n)) fun q => ?_) ?_
    · have h3 := (hd _ hone).smul_const (LinearMap.pi (Sum.elim
        (fun a => LinearMap.proj a ∘ₗ (LinearMap.ker Y.faceForms).subtype ∘ₗ LinearMap.fst ℝ _ _)
        fun d => LinearMap.proj d ∘ₗ LinearMap.snd ℝ _ _) q)
      rw [zero_smul] at h3
      exact h3
    · refine ((hW.2 φ).comp (tendsto_nhdsWithin_iff.2
        ⟨hone, Eventually.of_forall hpos⟩)).congr fun n => hνY _ ?_
      exact ((β.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)).mul
        (Complex.continuous_ofReal.comp (continuous_gaussianDamping _))
  rw [← hRW]
  refine tendsto_of_forall_tendsto_apply (fun n => hZ.2 (ψ n)) fun ε hε hε0 =>
    (hR (fun n => 1 / (n + 1)) (fun n => outerDamping h n (ε n)) hpos hone
      (fun n q => outerDamping_eq_zero h (hε n)) fun q => ?_).congr fun n => ?_
  · refine tendsto_pi_nhds.2 fun j => ?_
    rcases j with d | a
    · show Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * h.seamChart (q.1.1, q.2) (X.face d.1.1 d.1.2))
        atTop (𝓝 0)
      simpa using hone.mul_const (h.seamChart (q.1.1, q.2) (X.face d.1.1 d.1.2))
    · show Tendsto (fun n : ℕ => √(ε n / π) * h.seamChart (q.1.1, q.2) a) atTop (𝓝 0)
      simpa using (hd ε hε0).mul_const (h.seamChart (q.1.1, q.2) a)
  · rw [hνX]
    · exact integral_congr_ae (Eventually.of_forall fun q =>
        (integrand_mul_gluingTest h φ (hψ n) (hε n) q).symm)
    · exact ((α.continuous_integrand hQ hb).mul ((ψ n).continuous.comp
        continuous_boundaryValues)).mul
        (Complex.continuous_ofReal.comp (continuous_gaussianDamping _))

end StatementNotions

end
