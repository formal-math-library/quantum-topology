/-
The partition function of a triangulation without relative cocycles.
-/
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Integrand
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.OscillatoryIntegral
import Canon.StatementNotions.PartitionDistribution
import Canon.Lemmas.Analysis.SchwartzTests

/-!
# The partition function of a triangulation without relative cocycles

If a triangulation has no relative cocycles, the integral that defines its partition function
oscillates in every direction in which it does not decay.  So the partition function is a tempered
distribution, and the damping by Gaussians of all face variables may be replaced by every other one.

## Main results

* `StatementNotions.exists_isPartitionDistribution`
* `StatementNotions.integrable_mul_complexGaussian`
* `StatementNotions.IsPartitionDistribution.tendsto`
-/

noncomputable section

open MeasureTheory Filter Topology
open QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped Real SchwartzMap NNReal

namespace StatementNotions

/-- The restriction of an oscillating function to a slice is integrable. -/
theorem IsOscillating.integrable_comp {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {N : Submodule ℝ V} {ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {L : V →ₗ[ℝ] W} {f : V → ℂ}
    (hf : IsOscillating N ω L f) {e : E →ₗ[ℝ] V} (he : ∀ z, L (e z) = 0 → z = 0) :
    Integrable (fun z => f (e z)) μ := by
  have h : IsOscillating (⊥ : Submodule ℝ E) 0 (L ∘ₗ e) fun z => f (e z) :=
    ⟨hf.continuous.comp e.continuous_of_finiteDimensional, fun k hk x => by
      rw [(Submodule.mem_bot ℝ).1 hk]
      simp, fun n => (hf.decay n).imp fun C hC x => hC (e x)⟩
  simpa [complexGaussian] using h.integrable μ (P := (0 : E →ₗ[ℝ] Empty → ℝ))
    (fun z hz _ => he z hz) 0

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ}

variable (X) in
/-- The variables in which the integrand decays: the arguments of the dilogarithms and the values on
the boundary. -/
def decayVars : (X.Face → ℝ) →ₗ[ℝ] (X.Tet → ℝ) × (X.BoundaryFace → ℝ) :=
  (LinearMap.pi fun t => (LinearMap.proj (X.face t 3) : (X.Face → ℝ) →ₗ[ℝ] ℝ) -
    LinearMap.proj (X.face t 2)).prod (LinearMap.pi fun s => LinearMap.proj (X.face s.1.1 s.1.2))

/-- In the zero set of the delta factors these variables vanish in the flat directions only. -/
theorem decayVars_eq_zero_iff {x : X.Face → ℝ} (hx : X.faceForms x = 0) :
    decayVars X x = 0 ↔ x ∈ flatDirections X :=
  ⟨fun h => ⟨hx, congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.2.1 h.2.2⟩

variable (X) in
/-- The flat directions in the common zero set of the delta factors. -/
def flatSubspace : Submodule ℝ (LinearMap.ker X.faceForms) :=
  (flatDirections X).comap (LinearMap.ker X.faceForms).subtype

variable (X) in
/-- The form of the phase on the common zero set of the delta factors. -/
def restrictedPhaseForm :
    LinearMap.ker X.faceForms →ₗ[ℝ] LinearMap.ker X.faceForms →ₗ[ℝ] ℝ :=
  (phaseForm X).compl₁₂ (LinearMap.ker X.faceForms).subtype (LinearMap.ker X.faceForms).subtype

/-- Without relative cocycles the phase of the integrand is not degenerate. -/
theorem isPhase_restrictedPhaseForm (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) :
    IsPhase (flatSubspace X) (restrictedPhaseForm X)
      (decayVars X ∘ₗ (LinearMap.ker X.faceForms).subtype) := by
  refine ⟨fun x => ⟨fun hx => ⟨(decayVars_eq_zero_iff x.2).2 hx, fun k _ => ?_⟩, fun hx =>
    (decayVars_eq_zero_iff x.2).1 hx.1⟩, fun k hk h => Subtype.ext
      (eq_zero_of_phaseForm hX hk fun x hx => h ⟨x, hx⟩)⟩
  show phaseForm X k x = 0
  rw [phaseForm_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [show X.shearVar x t = 0 from congrFun hx.2.1 t, mul_zero, mul_zero]

/-- The integrand paired with a test function oscillates. -/
theorem isOscillating_integrand (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (α : X.Shape)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    IsOscillating (flatSubspace X) (restrictedPhaseForm X)
      (decayVars X ∘ₗ (LinearMap.ker X.faceForms).subtype)
      fun x => α.integrand b x * φ (X.boundaryValues x) := by
  refine ⟨((α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)).comp
    continuous_subtype_val, fun k hk x => ?_, fun n => ?_⟩
  · have h1 : X.boundaryValues (x + k : X.Face → ℝ) = X.boundaryValues x := funext fun s =>
      (congrArg (X.boundaryValues x s + ·) (congrFun hk.2.2 s)).trans (add_zero _)
    rw [Submodule.coe_add, integrand_add (k := (k : X.Face → ℝ)) α hk.2.1, h1, mul_right_comm]
    rfl
  · obtain ⟨C, hC⟩ := exists_norm_integrand_mul_le hQ hb α φ n
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0 0)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    refine ⟨C, fun x => (hC x _).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simp)
    rw [add_assoc]
    refine add_le_add_right (max_le ?_ ?_) 1
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)

/-- The damped integrand is continuous. -/
theorem continuous_integrand_mul_complexGaussian (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : X.Shape) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {J : Type*} [Fintype J]
    (P : (X.Face → ℝ) →ₗ[ℝ] J → ℝ) (d : J → ℝ) :
    Continuous fun x => α.integrand b x * φ (X.boundaryValues x) * complexGaussian P d x :=
  ((α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)).mul
    (continuous_complexGaussian P d)

/-- Without relative cocycles the integrals against Gaussians converge absolutely. -/
theorem integrable_mul_complexGaussian (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) (α : X.Shape)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {J : Type*} [Fintype J] {P : (X.Face → ℝ) →ₗ[ℝ] J → ℝ}
    (hP : ∀ k ∈ flatDirections X, P k = 0 → k = 0) (d : J → ℝ) :
    Integrable (fun x => α.integrand b x * φ (X.boundaryValues x) * complexGaussian P d x)
      X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure (surjective_faceForms hX)
  rw [← hmap, integrable_map_measure
    (continuous_integrand_mul_complexGaussian hQ hb α φ P d).aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  exact (isOscillating_integrand hQ hb α φ).integrable ν
    (P := P ∘ₗ (LinearMap.ker X.faceForms).subtype)
    (fun x hx hPx => Subtype.ext (hP x ((decayVars_eq_zero_iff x.2).1 hx) hPx)) d

/-- Without relative cocycles there is a tempered distribution to which the integrals converge
whatever the damping is. -/
theorem exists_forall_tendsto (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) (α : X.Shape) :
    ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ι : Type}
      {l : Filter ι} [l.IsCountablyGenerated] {J : Type} [Fintype J]
      {P : ι → (X.Face → ℝ) →ₗ[ℝ] J → ℝ} {d : ι → J → ℝ},
      (∀ᶠ i in l, ∀ k ∈ flatDirections X, P i k = 0 → k = 0) →
      (∀ x, Tendsto (fun i => P i x) l (𝓝 0)) → Tendsto d l (𝓝 0) →
      Tendsto (fun i => ∫ x, α.integrand b x * φ (X.boundaryValues x) *
        complexGaussian (P i) (d i) x ∂X.constraintMeasure) l (𝓝 (Z φ)) := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure (surjective_faceForms hX)
  obtain ⟨p, e, c, ⟨κ, hκ, hκz⟩, H⟩ := (isPhase_restrictedPhaseForm hX).exists_slice ν
  have hint : ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Integrable
      (fun z : Fin p → ℝ => α.integrand b (e z) * φ (X.boundaryValues (e z))) volume := fun φ =>
    (isOscillating_integrand hQ hb α φ).integrable_comp volume (e := e) fun z hz => by
      have h := hκz z
      rw [hz, norm_zero] at h
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h hκ) (norm_nonneg z))
  obtain ⟨T, hT⟩ : ∃ T : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
      T φ = ∫ z : Fin p → ℝ, α.integrand b (e z) * φ (X.boundaryValues (e z)) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, p < n := ⟨p + 1, Nat.lt_succ_self p⟩
    obtain ⟨κ', hκ', hκκ, hκ1⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ κ ∧ κ' ≤ 1 :=
      ⟨min κ 1, lt_min hκ one_pos, min_le_left _ _, min_le_right _ _⟩
    -- the integrand alone decays: pair it with the function `1` on a point
    let χ : 𝓢(Fin 0 → ℝ, ℂ) :=
      { toFun := fun _ => 1
        smooth' := contDiff_const
        decay' := fun k m => ⟨‖(0 : Fin 0 → ℝ)‖ ^ k *
          ‖iteratedFDeriv ℝ m (fun _ : Fin 0 → ℝ => (1 : ℂ)) 0‖, fun x => by
            rw [Subsingleton.elim x 0]⟩ }
    obtain ⟨C, hC⟩ := exists_norm_integrand_mul_le hQ hb α χ n
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0 0)
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hC' : ∀ x : X.Face → ℝ,
        ‖α.integrand b x‖ ≤ C * (1 + ‖X.shearVar x‖) ^ (-(n : ℝ)) := fun x => by
      have h := hC x 0
      rwa [show χ 0 = 1 from rfl, mul_one, norm_zero, add_zero] at h
    let q : Seminorm ℂ 𝓢(X.BoundaryFace → ℝ, ℂ) :=
      (Finset.Iic (n, 0)).sup fun m => SchwartzMap.seminorm ℂ m.1 m.2
    have hq : ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (y : X.BoundaryFace → ℝ),
        (1 + ‖y‖) ^ n * ‖φ y‖ ≤ 2 ^ n * q φ := fun φ y => by
      have h : (1 + ‖y‖) ^ n * ‖iteratedFDeriv ℝ 0 φ y‖ ≤ 2 ^ n * q φ :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n, 0)) le_rfl le_rfl φ y
      rwa [norm_iteratedFDeriv_zero] at h
    have hbd : ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (z : Fin p → ℝ),
        ‖α.integrand b (e z) * φ (X.boundaryValues (e z))‖ ≤
          C * 2 ^ n * κ' ^ (-(n : ℝ)) * q φ * (1 + ‖z‖) ^ (-(n : ℝ)) := fun φ z => by
      have hq0 : 0 ≤ q φ := apply_nonneg q φ
      have h1 : κ * ‖z‖ ≤ ‖X.shearVar (e z)‖ + ‖X.boundaryValues (e z)‖ := by
        refine (hκz z).trans (max_le ?_ ?_)
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      have h2 : κ' * (1 + ‖z‖) ≤
          (1 + ‖X.shearVar (e z)‖) * (1 + ‖X.boundaryValues (e z)‖) := by
        have h3 : κ' * ‖z‖ ≤ κ * ‖z‖ := mul_le_mul_of_nonneg_right hκκ (norm_nonneg _)
        nlinarith [mul_nonneg (norm_nonneg (X.shearVar (e z)))
          (norm_nonneg (X.boundaryValues (e z)))]
      have h3 : (1 + ‖X.shearVar (e z)‖) ^ (-(n : ℝ)) *
          (1 + ‖X.boundaryValues (e z)‖) ^ (-(n : ℝ)) ≤
          κ' ^ (-(n : ℝ)) * (1 + ‖z‖) ^ (-(n : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow hκ'.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by simp)
      have h4 : ‖φ (X.boundaryValues (e z))‖ ≤
          (1 + ‖X.boundaryValues (e z)‖) ^ (-(n : ℝ)) * (2 ^ n * q φ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_inv_mul,
          le_div_iff₀ (by positivity)]
        exact (mul_comm _ _).trans_le (hq φ _)
      rw [norm_mul]
      calc ‖α.integrand b (e z)‖ * ‖φ (X.boundaryValues (e z))‖
          ≤ (C * (1 + ‖X.shearVar (e z)‖) ^ (-(n : ℝ))) *
              ((1 + ‖X.boundaryValues (e z)‖) ^ (-(n : ℝ)) * (2 ^ n * q φ)) :=
            mul_le_mul (hC' _) h4 (norm_nonneg _) (by positivity)
        _ = C * (2 ^ n * q φ) * ((1 + ‖X.shearVar (e z)‖) ^ (-(n : ℝ)) *
              (1 + ‖X.boundaryValues (e z)‖) ^ (-(n : ℝ))) := by ring
        _ ≤ C * (2 ^ n * q φ) * (κ' ^ (-(n : ℝ)) * (1 + ‖z‖) ^ (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    have hI : Integrable (fun z : Fin p → ℝ => (1 + ‖z‖) ^ (-(n : ℝ))) volume :=
      integrable_one_add_norm (by simpa using hn)
    have hI0 : 0 ≤ ∫ z : Fin p → ℝ, (1 + ‖z‖) ^ (-(n : ℝ)) :=
      integral_nonneg fun z => Real.rpow_nonneg (by positivity) _
    have hadd : ∀ φ ψ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        ∫ z : Fin p → ℝ, α.integrand b (e z) * (φ + ψ) (X.boundaryValues (e z)) =
          (∫ z : Fin p → ℝ, α.integrand b (e z) * φ (X.boundaryValues (e z))) +
            ∫ z : Fin p → ℝ, α.integrand b (e z) * ψ (X.boundaryValues (e z)) := fun φ ψ => by
      simp only [SchwartzMap.add_apply, mul_add]
      exact integral_add (hint φ) (hint ψ)
    have hsmul : ∀ (a : ℂ) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)),
        ∫ z : Fin p → ℝ, α.integrand b (e z) * (a • φ) (X.boundaryValues (e z)) =
          a • ∫ z : Fin p → ℝ, α.integrand b (e z) * φ (X.boundaryValues (e z)) := fun a φ => by
      simp only [SchwartzMap.smul_apply, mul_smul_comm]
      exact integral_smul a _
    have hbound : ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
        ‖∫ z : Fin p → ℝ, α.integrand b (e z) * φ (X.boundaryValues (e z))‖ ≤
          C * 2 ^ n * κ' ^ (-(n : ℝ)) * (∫ z : Fin p → ℝ, (1 + ‖z‖) ^ (-(n : ℝ))) * q φ :=
        fun φ => by
      refine (norm_integral_le_of_norm_le
        (hI.const_mul (C * 2 ^ n * κ' ^ (-(n : ℝ)) * q φ))
        (Eventually.of_forall fun z => hbd φ z)).trans_eq ?_
      rw [integral_const_mul]
      ring
    exact ⟨SchwartzMap.mkCLMtoNormedSpace
      (fun φ : 𝓢(X.BoundaryFace → ℝ, ℂ) =>
        ∫ z : Fin p → ℝ, α.integrand b (e z) * φ (X.boundaryValues (e z))) hadd hsmul
      ⟨Finset.Iic (n, 0), _, mul_nonneg (by positivity) hI0, hbound⟩, fun _ => rfl⟩
  refine ⟨(c : ℂ) • T, fun φ {ι l} _ {J} _ {P d} hP hP0 hd => ?_⟩
  have h := H (isOscillating_integrand hQ hb α φ)
    (P := fun i => P i ∘ₗ (LinearMap.ker X.faceForms).subtype) (d := d) (fun x => hP0 x)
    (hP.mono fun i hi x hx hPx => Subtype.ext (hi x ((decayVars_eq_zero_iff x.2).1 hx) hPx)) hd
  rw [show ((c : ℂ) • T) φ = c * T φ from rfl, hT]
  refine h.congr fun i => ?_
  rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
    (continuous_integrand_mul_complexGaussian hQ hb α φ (P i) (d i)).aestronglyMeasurable]
  rfl

/-- The damping by Gaussians of all face variables. -/
theorem complexGaussian_smul_id {ε : ℝ} (hε : 0 ≤ ε) (x : X.Face → ℝ) :
    complexGaussian (√(ε / π) • LinearMap.id) 0 x = gaussianDamping ε x := by
  have h : ((√(ε / π) : ℝ) : ℂ) ^ 2 = (ε / π : ℝ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [complexGaussian, gaussianDamping, Complex.ofReal_exp]
  congr 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_mul, mul_pow, h, ← Finset.mul_sum]
  push_cast
  field_simp

/-- Without relative cocycles the partition function is the limit of the integrals with every
damping. -/
theorem exists_isPartitionDistribution_forall_tendsto (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) (α : X.Shape) :
    ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, IsPartitionDistribution b α Z ∧
      ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ι : Type}
      {l : Filter ι} [l.IsCountablyGenerated] {J : Type} [Fintype J]
      {P : ι → (X.Face → ℝ) →ₗ[ℝ] J → ℝ} {d : ι → J → ℝ},
      (∀ᶠ i in l, ∀ k ∈ flatDirections X, P i k = 0 → k = 0) →
      (∀ x, Tendsto (fun i => P i x) l (𝓝 0)) → Tendsto d l (𝓝 0) →
      Tendsto (fun i => ∫ x, α.integrand b x * φ (X.boundaryValues x) *
        complexGaussian (P i) (d i) x ∂X.constraintMeasure) l (𝓝 (Z φ)) := by
  obtain ⟨Z, hZ⟩ := exists_forall_tendsto hQ hb hX α
  refine ⟨Z, ⟨surjective_faceForms hX, fun φ => ?_⟩, hZ⟩
  have hs : Tendsto (fun ε : ℝ => √(ε / π)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ => √(ε / π) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hZ φ (P := fun ε : ℝ => √(ε / π) • LinearMap.id) (d := fun _ => 0) ?_ (fun x => ?_)
    tendsto_const_nhds).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε k _ hk
    exact (smul_eq_zero.1 hk).resolve_left
      (Real.sqrt_pos.2 (div_pos hε Real.pi_pos)).ne'
  · simpa using hs.smul_const x
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [complexGaussian_smul_id (le_of_lt hε)]

/-- Without relative cocycles the partition function is a tempered distribution. -/
theorem exists_isPartitionDistribution (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) (α : X.Shape) :
    ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, IsPartitionDistribution b α Z :=
  (exists_isPartitionDistribution_forall_tendsto hQ hb hX α).imp fun _ h => h.1

/-- **Independence of the damping.**  Without relative cocycles the partition function is the limit
of the integrals with every damping by Gaussians that widen to `1`. -/
theorem IsPartitionDistribution.tendsto (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) {α : X.Shape}
    {Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ} (hZ : IsPartitionDistribution b α Z)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {J : Type} [Fintype J] {P : ι → (X.Face → ℝ) →ₗ[ℝ] J → ℝ}
    (hP : ∀ᶠ i in l, ∀ k ∈ flatDirections X, P i k = 0 → k = 0)
    (hP0 : ∀ x, Tendsto (fun i => P i x) l (𝓝 0)) {d : ι → J → ℝ} (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun i => ∫ x, α.integrand b x * φ (X.boundaryValues x) *
      complexGaussian (P i) (d i) x ∂X.constraintMeasure) l (𝓝 (Z φ)) := by
  obtain ⟨Z', hZ', h⟩ := exists_isPartitionDistribution_forall_tendsto hQ hb hX α
  rw [tendsto_nhds_unique (hZ.2 φ) (hZ'.2 φ)]
  exact h φ hP hP0 hd

end StatementNotions

end
