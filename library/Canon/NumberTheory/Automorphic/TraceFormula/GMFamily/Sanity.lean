import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace TraceFormula.GMFamilySanity

/-- The coroots `Δ_B^∨ = 1`, `Δ_B̄^∨ = −1` of the rank-one model. -/
def rankOneCoroot : Bool → Fin 1 → ℝ
  | true, _ => 1
  | false, _ => -1

/-- The family `c_B(iν) = 1 + 3iν(1)`, `c_B̄ = 1`: it agrees on the common wall `ν = 0`. -/
def polyFamily : Bool → (ℝ →L[ℝ] ℝ) → ℂ
  | true, ν => 1 + Complex.I * (ν 1 : ℂ) * 3
  | false, _ => 1

/-- The invertible operators `R_{Q|P}(π_ν)` of a toy model: permutations of `Fin 3`. -/
def permIntertwining (_ : Unit) (ν : ℤ) : (Equiv.Perm (Fin 3))ˣ :=
  if ν = 0 then toUnits (Equiv.swap 0 1) else toUnits (Equiv.swap 1 2)

theorem volume_parallelepiped_rankOneCoroot (b : Bool) :
    volume (parallelepiped (rankOneCoroot b)) = 1 := by
  cases b
  · have h : parallelepiped (rankOneCoroot false) = Icc (-1) 0 := by
      ext x
      rw [mem_parallelepiped_iff]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        have h0' := h0 0
        have h1' := h1 0
        simp only [Pi.zero_apply, Pi.one_apply] at h0' h1'
        simp only [Fin.sum_univ_one, rankOneCoroot, smul_eq_mul, mem_Icc]
        constructor <;> linarith
      · intro hx
        refine ⟨fun _ => -x, ⟨fun _ => by simp; linarith [hx.2], fun _ => by simp; linarith [hx.1]⟩,
          by simp [rankOneCoroot]⟩
    rw [h, Real.volume_Icc]
    norm_num
  · have h : parallelepiped (rankOneCoroot true) = Icc 0 1 := by
      ext x
      rw [mem_parallelepiped_iff]
      constructor
      · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
        have h0' := h0 0
        have h1' := h1 0
        simp only [Pi.zero_apply, Pi.one_apply] at h0' h1'
        simp only [Fin.sum_univ_one, rankOneCoroot, smul_eq_mul, mem_Icc]
        constructor <;> linarith
      · intro hx
        exact ⟨fun _ => x, ⟨fun _ => hx.1, fun _ => hx.2⟩, by simp [rankOneCoroot]⟩
    rw [h, Real.volume_Icc]
    norm_num

theorem theta_rankOneCoroot (b : Bool) (ν : ℝ →L[ℝ] ℝ) :
    (volume : Measure ℝ).thetaPolynomial (rankOneCoroot b)
      (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν.toLinearMap ∘ₗ LinearMap.id)) =
      Complex.I * (if b then (ν 1 : ℂ) else -(ν 1 : ℂ)) := by
  rw [Measure.thetaPolynomial, volume_parallelepiped_rankOneCoroot, Fin.prod_univ_one]
  cases b <;> simp [rankOneCoroot]

theorem volume_parallelepiped_empty :
    volume (parallelepiped (fun i : Fin 0 => i.elim0 : Fin 0 → Fin 0 → ℝ)) = 1 := by
  have h : parallelepiped (fun i : Fin 0 => i.elim0 : Fin 0 → Fin 0 → ℝ) = univ :=
    eq_univ_of_forall fun x =>
      (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, Subsingleton.elim _ _⟩
  rw [h, volume_pi, Measure.pi_univ]
  simp

theorem theta_empty (ℓ : (Fin 0 → ℝ) →ₗ[ℝ] ℂ) :
    (volume : Measure (Fin 0 → ℝ)).thetaPolynomial (fun i : Fin 0 => i.elim0) ℓ = 1 := by
  rw [Measure.thetaPolynomial, volume_parallelepiped_empty]
  simp

theorem limUnder_nhdsWithin_of_eqOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty Y] {s : Set X} {a : X} {f g : X → Y} (ha : a ∈ closure s)
    (hg : ContinuousAt g a)
    (h : ∀ x ∈ s, f x = g x) : limUnder (𝓝[s] a) f = g a := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ha
  exact Tendsto.limUnder_eq ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun x hx => (h x hx).symm))

theorem harishChandraMap_top_bot (x : Multiplicative ℝ) :
    Subgroup.harishChandraMap (⊤ : Subgroup (Multiplicative ℝ)) ⊥ ⊥
      (⊤ : Subgroup (Multiplicative ℝ)).subtype x = x.toAdd := by
  have h : ∃ m : (⊤ : Subgroup (Multiplicative ℝ)), ∃ u ∈ (⊥ : Subgroup (Multiplicative ℝ)),
      ∃ k ∈ (⊥ : Subgroup (Multiplicative ℝ)), x = m * u * k :=
    ⟨⟨x, trivial⟩, 1, one_mem _, 1, one_mem _, by simp⟩
  rw [Subgroup.harishChandraMap, dif_pos h]
  obtain ⟨u, hu, k, hk, hx⟩ := h.choose_spec
  rw [Subgroup.mem_bot] at hu hk
  subst hu hk
  simp only [mul_one] at hx
  exact congrArg Multiplicative.toAdd hx.symm

/-- The rank-one family `c_B = 1 + 3iν`, `c_B̄ = 1` is a `(G,M)`-family. -/
theorem isGMFamily_polyFamily : IsGMFamily LinearMap.id rankOneCoroot polyFamily := by
  refine ⟨fun p => ?_, fun p p' α α' _ ν hν => ?_⟩
  · cases p
    · exact contDiff_const
    · have h : ContDiff ℝ ∞ fun ν : ℝ →L[ℝ] ℝ => ((ν 1 : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff
      exact contDiff_const.add ((contDiff_const.mul h).mul contDiff_const)
  · have h1 : ν 1 = 0 := by cases p <;> simpa [rankOneCoroot] using hν
    cases p <;> cases p' <;> simp [polyFamily, h1]

/-- Constants `1` on `B`, `2` on `B̄` are not a `(G,M)`-family: they differ on the wall `ν = 0`. -/
theorem not_isGMFamily_const :
    ¬ IsGMFamily LinearMap.id rankOneCoroot
      (fun b (_ : ℝ →L[ℝ] ℝ) => if b then (1 : ℂ) else 2) := by
  rintro ⟨-, h⟩
  have := h true false 0 0 ⟨0, by simp, by simp, fun β hβ => absurd (Subsingleton.elim β 0) hβ,
    fun β hβ => absurd (Subsingleton.elim β 0) hβ⟩ 0 (by simp)
  norm_num at this

/-- For `M = G` (`𝒫(G) = {G}`, every `κ p` empty: no walls) every smooth family is a
`(G,G)`-family. -/
theorem isGMFamily_of_isEmpty {E F S V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] {κ : S → Type*} [∀ p, IsEmpty (κ p)] [NormedAddCommGroup V]
    [NormedSpace ℂ V] (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (c : S → (E →L[ℝ] ℝ) → V)
    (hc : ∀ p, ContDiff ℝ ∞ (c p)) : IsGMFamily j Δ c :=
  ⟨hc, fun _ _ α => isEmptyElim α⟩

/-- `c_M = lim Σ_P c_P θ_P⁻¹ = 3` for the rank-one family `c_B = 1 + 3iν`, `c_B̄ = 1`. -/
theorem gmFamilyValue_polyFamily :
    gmFamilyValue volume LinearMap.id rankOneCoroot polyFamily 0 = 3 := by
  unfold gmFamilyValue
  refine limUnder_nhdsWithin_of_eqOn (g := fun _ => 3) (Metric.mem_closure_iff.2 fun ε hε =>
    ⟨(ε / 2) • ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩) continuousAt_const fun ν hν => ?_
  · rw [Set.mem_ofPred_eq]
    intro p
    rw [theta_rankOneCoroot]
    cases p <;> simp [hε.ne']
  · rw [dist_zero_left, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  · have h1 : (ν 1 : ℂ) ≠ 0 := by
      have := hν true
      rw [theta_rankOneCoroot] at this
      simpa using this
    rw [Fintype.sum_bool, theta_rankOneCoroot, theta_rankOneCoroot]
    simp only [polyFamily, smul_eq_mul, Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring

/-- `R_Q(Λ, π_ν, P) = R_{Q|P}(π_ν)⁻¹ R_{Q|P}(π_{ν+Λ})`: at `ν = 0`, `Λ = 1` the toy operator is
`(0 1)(1 2)`, which sends `0` to `1` (the opposite order sends `0` to `2`). -/
theorem normalizedIntertwiningFamily_perm :
    normalizedIntertwiningFamily permIntertwining 0 () 1 0 = 1 := by
  decide

/-- `R_Q(0, π_ν, P) = 1`. -/
theorem normalizedIntertwiningFamily_zero {S X A : Type*} [AddZeroClass X] [Monoid A]
    (R : S → X → Aˣ) (ν : X) (q : S) : normalizedIntertwiningFamily R ν q 0 = 1 := by
  rw [normalizedIntertwiningFamily, add_zero, Units.inv_mul]

/-- The cocycle `R_Q(Λ₁ + Λ₂, π_ν) = R_Q(Λ₁, π_ν) R_Q(Λ₂, π_{ν+Λ₁})`, in this order. -/
theorem normalizedIntertwiningFamily_add {S X A : Type*} [AddSemigroup X] [Monoid A]
    (R : S → X → Aˣ) (ν : X) (q : S) (Λ₁ Λ₂ : X) :
    normalizedIntertwiningFamily R ν q (Λ₁ + Λ₂) =
      normalizedIntertwiningFamily R ν q Λ₁ * normalizedIntertwiningFamily R (ν + Λ₁) q Λ₂ := by
  simp only [normalizedIntertwiningFamily, ← add_assoc, mul_assoc, Units.mul_inv_cancel_left]

/-- The rank-one descent, `T = {P, G}`: `θ̂_P^P = θ_G = 1`, `θ_P(ν) = θ̂_P^G(ν) = ν` (in rank one
`θ̂_P^G = θ_P^G`), `ν_P = ν`, `ν_G = 0`. For `c(x) = x² + 5`, `c'_P(ν) = (c(ν) − c(0))/ν = ν`
extends smoothly (Lemma 17.3): `c'_P(2) = 9/2 − 5/2 = 2`. -/
theorem descentFamily_rankOne :
    descentFamily (fun b : Bool => if b then 0 else 1) (fun b (x : ℂ) => if b then x else 0)
      (fun b x => if b then 1 else x) (fun b x => if b then x else 1) (fun x => x ^ 2 + 5) 2 =
      2 := by
  simp [descentFamily]
  norm_num

/-- The degenerate descent `T = {P}` (only `Q = P`: `dim(A_P/A_P) = 0`, `λ_P = λ`, trivial
polynomials): `c'_P = c_P`. -/
theorem descentFamily_self {X V : Type*} [AddCommMonoid V] [Module ℂ V] (c : X → V) (ν : X) :
    descentFamily (fun _ : Unit => 0) (fun _ x => x) (fun _ _ => 1) (fun _ _ => 1) c ν = c ν := by
  simp [descentFamily]

/-- `d = 0` when `𝔞^M_{M₁} ⊕ 𝔞^{L₁}_{M₁} → 𝔞^G_{M₁}` is not bijective (`A = B` the same line). -/
theorem splittingCoefficient_inl_inl :
    splittingCoefficient (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inl ℝ ℝ ℝ) volume volume volume = 0 := by
  rw [splittingCoefficient, if_neg]
  intro h
  have := h.1 (a₁ := ((1 : ℝ), (-1 : ℝ))) (a₂ := 0) (by simp)
  simp at this

/-- `d = 2` for the coordinate axes of `ℝ²` and the measure `2 · Lebesgue` on `ℝ²`. -/
theorem splittingCoefficient_inl_inr :
    splittingCoefficient (LinearMap.inl ℝ ℝ ℝ) (LinearMap.inr ℝ ℝ ℝ) volume volume
      ((2 : ENNReal) • volume) = 2 := by
  rw [splittingCoefficient, LinearMap.coprod_inl_inr, if_pos (by exact Function.bijective_id)]
  simp only [LinearMap.id_coe, image_id, Measure.smul_apply, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_ball, smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- `d = 0` whenever the sum map is not bijective, for all measures. -/
theorem splittingCoefficient_eq_zero_of_not_bijective {A B W : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [MeasurableSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [AddCommGroup W] [Module ℝ W] [MeasurableSpace W] (iA : A →ₗ[ℝ] W)
    (iB : B →ₗ[ℝ] W) (μA : Measure A) (μB : Measure B) (μW : Measure W)
    (h : ¬ Function.Bijective (iA.coprod iB)) : splittingCoefficient iA iB μA μB μW = 0 := by
  rw [splittingCoefficient, if_neg h]

/-- `M = G ⊋ M₁ = T` in `GL(2)`, `L₁ = T`, `ξ = 1`: the point `ξ` lies in the chamber of `B`. -/
theorem sectionParabolics_rankOne :
    sectionParabolics (⊥ : Submodule ℝ ℝ) ⊤ (fun b : Bool => if b then Ioi 0 else Iio 0) 1 =
      {true} := by
  ext b
  cases b <;> simp [sectionParabolics, sub_eq_zero]

/-- The singular case `ξ = 0` of the same model: the point `0` lies in no open chamber. -/
theorem sectionParabolics_rankOne_zero :
    sectionParabolics (⊥ : Submodule ℝ ℝ) ⊤ (fun b : Bool => if b then Ioi 0 else Iio 0) 0 = ∅ := by
  ext b
  cases b <;> simp [sectionParabolics]

/-- `v_P(ν, x) = e^{−iν(H_P(x))} = e^{−i}` for `H_P(x) = 1`, `ν = id`. -/
theorem weightFamily_rankOne :
    weightFamily (⊤ : Subgroup (Multiplicative ℝ)) ⊥ (fun _ : Unit => ⊥)
      (⊤ : Subgroup (Multiplicative ℝ)).subtype (Multiplicative.ofAdd 1) ()
      (ContinuousLinearMap.id ℝ ℝ) = Complex.exp (-Complex.I) := by
  rw [weightFamily, harishChandraMap_top_bot]
  simp

/-- For `M = G`, `v_G(x) = 1` for every `x` (here `𝔞_G = ℝ`, so `v_G(ν, x)` is not constant). -/
theorem weightFunction_rankZero {G : Type*} [Group G] (Mₗ K : Subgroup G) (U : Unit → Subgroup G)
    (H : Mₗ →* Multiplicative ℝ) (x : G) :
    gmFamilyValue (volume : Measure (Fin 0 → ℝ)) 0 (fun (_ : Unit) (i : Fin 0) => i.elim0)
      (weightFamily Mₗ K U H x) 0 = 1 := by
  unfold gmFamilyValue
  refine (limUnder_nhdsWithin_of_eqOn (g := weightFamily Mₗ K U H x ())
    (subset_closure (by rw [Set.mem_ofPred_eq]; intro p; rw [theta_empty]; exact one_ne_zero)) ?_
    fun ν _ => ?_).trans ?_
  · exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (ContinuousLinearMap.apply ℝ ℝ _).continuous)).neg)).continuousAt
  · simp [theta_empty]
  · simp [weightFamily]

/-- `r_P(ν) = |a^β − a^{−β}|^{ρ·iν(β^∨)/2} = e^{i}` for `|a^β − a^{−β}| = e`, `ρ = 2`,
`ν(β^∨) = 1`. -/
theorem rootFactorFamily_rankOne :
    rootFactorFamily (fun _ : Unit => (Finset.univ : Finset Unit)) (fun _ => Real.exp 1)
      (fun _ => 2) (fun _ => (1 : ℝ)) () (ContinuousLinearMap.id ℝ ℝ) = Complex.exp Complex.I := by
  simp only [rootFactorFamily, Finset.univ_unique, Finset.prod_singleton]
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]
  congr 1
  simp only [ContinuousLinearMap.id_apply, Complex.ofReal_one, Complex.ofReal_ofNat, one_mul]
  ring

/-- For `M = G`, `r_G^G(γ, a) = 1` (the empty product over roots). -/
theorem rootFactorWeight_rankZero :
    gmFamilyValue (volume : Measure (Fin 0 → ℝ)) 0 (fun (_ : Unit) (i : Fin 0) => i.elim0)
      (rootFactorFamily (fun _ : Unit => (∅ : Finset Unit)) (fun _ => Real.exp 1) (fun _ => 2)
        (fun _ => (1 : ℝ))) 0 = 1 := by
  unfold gmFamilyValue
  refine (limUnder_nhdsWithin_of_eqOn (g := fun _ => 1)
    (subset_closure (by rw [Set.mem_ofPred_eq]; intro p; rw [theta_empty]; exact one_ne_zero))
    continuousAt_const fun ν _ => ?_)
  simp [theta_empty, rootFactorFamily]

/-- For `M = G`, `J_G(γ, f)` is the ordinary orbital integral `∫_{G_γ\G} f(x⁻¹γx) dx`. -/
theorem leviWeightedOrbitalIntegral_rankZero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (Mₗ K : Subgroup G) (U : Unit → Subgroup G)
    (H : Mₗ →* Multiplicative ℝ) {Gγ : Subgroup G} (dx : QuotientHaarData G Gγ) (γ : G)
    (f : G → ℂ) :
    leviWeightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) Mₗ K U H dx γ f =
      ∫ q, f (q.out⁻¹ * γ * q.out) ∂dx.quot := by
  unfold leviWeightedOrbitalIntegral
  simp only [weightFunction_rankZero, mul_one]

/-- Independence of the representative `q.out` under the condition of (18.3): when `Gγ` commutes
with `γ` (`Gγ` the centralizer of `γ`) and the weight `v_M` is left `Gγ`-invariant (`Gγ ≤ M`), any
section `σ` of `G → G_γ\G` gives the same integral. -/
theorem leviWeightedOrbitalIntegral_eq_of_section_of_le_centralizer {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] {E F S : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [Fintype S]
    {κ : S → Type*} [∀ p, Fintype (κ p)] (μ : Measure F) (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    (Mₗ K : Subgroup G) (U : S → Subgroup G) (H : Mₗ →* Multiplicative E) {Gγ : Subgroup G}
    (dx : QuotientHaarData G Gγ) (γ : G) (f : G → ℂ)
    (σ : Quotient (QuotientGroup.rightRel Gγ) → G) (hσ : ∀ q, Quotient.mk _ (σ q) = q)
    (hγ : Gγ ≤ Subgroup.centralizer {γ})
    (hv : ∀ g ∈ Gγ, ∀ y, gmFamilyValue μ j Δ (weightFamily Mₗ K U H (g * y)) 0 =
      gmFamilyValue μ j Δ (weightFamily Mₗ K U H y) 0) :
    leviWeightedOrbitalIntegral μ j Δ Mₗ K U H dx γ f =
      ∫ q, f ((σ q)⁻¹ * γ * σ q) * gmFamilyValue μ j Δ (weightFamily Mₗ K U H (σ q)) 0
        ∂dx.quot := by
  unfold leviWeightedOrbitalIntegral
  congr 1
  funext q
  have h : σ q * q.out⁻¹ ∈ Gγ :=
    QuotientGroup.rightRel_apply.1 (Quotient.exact ((Quotient.out_eq q).trans (hσ q).symm))
  have hc : γ * (σ q * q.out⁻¹) = σ q * q.out⁻¹ * γ :=
    Subgroup.mem_centralizer_iff.1 (hγ h) γ (Set.mem_singleton γ)
  have hf : (σ q)⁻¹ * γ * σ q = q.out⁻¹ * γ * q.out := by
    calc (σ q)⁻¹ * γ * σ q
        = q.out⁻¹ * ((σ q * q.out⁻¹)⁻¹ * (γ * (σ q * q.out⁻¹))) * q.out := by group
      _ = q.out⁻¹ * γ * q.out := by rw [hc, inv_mul_cancel_left]
  have hw := hv _ h q.out
  rw [inv_mul_cancel_right] at hw
  rw [hf, hw]

end TraceFormula.GMFamilySanity

