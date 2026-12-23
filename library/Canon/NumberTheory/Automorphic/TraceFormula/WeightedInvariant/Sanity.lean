import Canon.Lemmas.ComplementaryLemmas.WeightedCharacter.KTypes
import Canon.NumberTheory.Automorphic.TraceFormula.WeightedInvariant

noncomputable section

open MeasureTheory Filter Topology Set TraceFormula
open scoped InnerProductSpace

namespace TraceFormula.WeightedInvariantSanity

/-- The coroots `Δ_B^∨ = 1`, `Δ_B̄^∨ = −1` of the rank-one model. -/
def rankOneCoroot : Bool → Fin 1 → ℝ
  | true, _ => 1
  | false, _ => -1

/-- `G = ℝ × ℝ`, written multiplicatively. -/
abbrev G2 : Type := Multiplicative ℝ × Multiplicative ℝ

/-- `M = ℝ × 1`. -/
def M2 : Subgroup G2 := (⊤ : Subgroup (Multiplicative ℝ)).prod ⊥

/-- `N_B = 1 × ℝ`, `N_B̄ = {(s, s)}`. -/
def U2 : Bool → Subgroup G2
  | true => (⊥ : Subgroup (Multiplicative ℝ)).prod ⊤
  | false => MonoidHom.eqLocus (MonoidHom.fst _ _) (MonoidHom.snd _ _)

/-- `H_M(m) = m₁`. -/
def H2 : M2 →* Multiplicative ℝ := (MonoidHom.fst _ _).comp M2.subtype

/-- The point `x = (1, e^{-2})`. -/
def x2 : G2 := (1, Multiplicative.ofAdd (-2))

/-- `ℤˣ` acting on `ℂ` by its sign. -/
def sgn : ℤˣ →* (ℂ →L[ℂ] ℂ) where
  toFun u := ((u : ℤ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

/-- The Hilbert basis `{1}` of `ℂ`. -/
def basis1 : HilbertBasis Unit ℂ ℂ := (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

theorem one_add_ne_zero (t : ℝ) : 1 + Complex.I * (t : ℂ) * 3 ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- Rank-one normalised operators on `ℂ`: `R_{B|·}(ν) = 1 + 3iν(1)`, `R_{B̄|·} = 1`. -/
def rankOneR : Bool → (ℝ →L[ℝ] ℝ) → ((⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (⊤ : Submodule ℂ ℂ))ˣ
  | true, ν => Units.map (algebraMap ℂ (Module.End ℂ (⊤ : Submodule ℂ ℂ))).toMonoidHom
      (Units.mk0 _ (one_add_ne_zero (ν 1)))
  | false, _ => 1

/-- The trivial group with Dirac measures. -/
theorem isHaarMeasure_dirac_one {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [Subsingleton H] : (Measure.dirac (1 : H)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [show (fun x : H => g * x) = id from funext fun _ => Subsingleton.elim _ _, Measure.map_id]
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Measure.dirac_apply_of_mem (Subsingleton.elim x 1 ▸ hx)]
    exact one_ne_zero

/-- Quotient Haar data on `1\1` (all measures Dirac). -/
def unitHaar : QuotientHaarData Unit ⊤ where
  dh := Measure.dirac 1
  isHaarMeasure_dh := isHaarMeasure_dirac_one
  dt := Measure.dirac 1
  isHaarMeasure_dt := isHaarMeasure_dirac_one
  quot := Measure.dirac (Quotient.mk _ ())
  weil φ _ _ := by
    rw [integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom,
      integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom,
      integral_dirac' _ _ StronglyMeasurable.of_subsingleton_dom]

instance : MeasurableSingletonClass ℤˣ :=
  ⟨fun x => MeasurableSpace.measurableSet_comap.2
    ⟨{(x : ℤ)}, measurableSet_singleton _, by ext y; simp [Units.ext_iff]⟩⟩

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

theorem limUnder_nhdsWithin_of_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty Y] {s : Set X} {a : X} {f : X → Y} {y : Y} (ha : a ∈ closure s)
    (h : Tendsto f (𝓝[s] a) (𝓝 y)) : limUnder (𝓝[s] a) f = y :=
  haveI := mem_closure_iff_nhdsWithin_neBot.1 ha
  h.limUnder_eq

/-- `c_G(0) = c_G(0)` for `M = G` (`θ_G = 1`), for any `c_G` continuous at `0`. -/
theorem gmFamilyValue_rankZero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : Unit → (ℝ →L[ℝ] ℝ) → V) (hc : ContinuousAt (c ()) 0) :
    gmFamilyValue (volume : Measure (Fin 0 → ℝ)) 0 (fun (_ : Unit) (i : Fin 0) => i.elim0) c 0 =
      c () 0 := by
  unfold gmFamilyValue
  refine limUnder_nhdsWithin_of_tendsto
    (subset_closure (by rw [Set.mem_ofPred_eq]; intro p; rw [theta_empty]; exact one_ne_zero))
    (hc.tendsto.mono_left nhdsWithin_le_nhds |>.congr' (eventually_nhdsWithin_of_forall
      fun ν _ => ?_))
  simp [theta_empty]

theorem mem_closure_rankOne :
    (0 : ℝ →L[ℝ] ℝ) ∈ closure {ν' : ℝ →L[ℝ] ℝ | ∀ p, (volume : Measure ℝ).thetaPolynomial
      (rankOneCoroot p) (Complex.I • (Complex.ofRealCLM.toLinearMap ∘ₗ ν'.toLinearMap ∘ₗ
        LinearMap.id)) ≠ 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ⟨(ε / 2) • ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq]
    intro p
    rw [theta_rankOneCoroot]
    cases p <;> simp [hε.ne']
  · rw [dist_zero_left, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith

/-- `lim_{Λ → 0} Σ_P θ_P(Λ)⁻¹ c_P(Λ) v = 3v` for `c_B = 1 + 3iΛ(1)`, `c_B̄ = 1`. -/
theorem gmFamilyValue_rankOne_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (v : V) :
    gmFamilyValue volume LinearMap.id rankOneCoroot
      (fun q (Λ : ℝ →L[ℝ] ℝ) => (if q then 1 + Complex.I * (Λ 1 : ℂ) * 3 else 1) • v) 0 =
      (3 : ℂ) • v := by
  unfold gmFamilyValue
  refine limUnder_nhdsWithin_of_tendsto mem_closure_rankOne
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ν hν => ?_))
  have h1 : (ν 1 : ℂ) ≠ 0 := by
    have := hν true
    rw [theta_rankOneCoroot] at this
    simpa using this
  beta_reduce
  rw [Fintype.sum_bool, theta_rankOneCoroot, theta_rankOneCoroot]
  simp only [smul_smul, ↓reduceIte, Bool.false_eq_true, ← add_smul]
  congr 1
  field_simp
  ring

theorem harishChandraMap_eq_of_forall {G Λ : Type*} [Group G] [AddCommGroup Λ]
    (M U K : Subgroup G) (H : M →* Multiplicative Λ) (g : G) (v : Λ)
    (hex : ∃ m : M, ∃ u ∈ U, ∃ k ∈ K, g = m * u * k)
    (hv : ∀ m : M, ∀ u ∈ U, ∀ k ∈ K, g = m * u * k → (H m).toAdd = v) :
    Subgroup.harishChandraMap M U K H g = v := by
  rw [Subgroup.harishChandraMap, dif_pos hex]
  obtain ⟨u, hu, k, hk, hg⟩ := hex.choose_spec
  exact hv _ u hu k hk hg

theorem tendsto_rankOne_weight :
    Tendsto (fun t : ℝ => (1 - Complex.exp (-(Complex.I * 2 * t))) / (Complex.I * t)) (𝓝[≠] 0)
      (𝓝 2) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Complex.exp (-(Complex.I * 2 * t))) (Complex.I * 2) 0 := by
    have h1 :=
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (Complex.I * 2)).neg.cexp.const_sub 1
    simpa using h1
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hd).div_const Complex.I
  rw [mul_div_cancel_left₀ (2 : ℂ) Complex.I_ne_zero] at h2
  refine h2.congr' (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => ?_)
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
  rw [slope_def_module]
  simp only [sub_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, sub_self,
    Complex.real_smul, Complex.ofReal_inv]
  field_simp

theorem inner_integratedOperator_eigen {G V ι : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : G →* (V →L[ℂ] V)) (μ : Measure G) (b : HilbertBasis ι ℂ V) (i : ι) (χ : G → ℂ)
    (hχ : ∀ g, ρ g (b i) = χ g • b i) (f : G → ℂ) :
    ⟪b i, Representation.integratedOperator ρ μ f (b i)⟫_ℂ = ∫ g, f g * χ g ∂μ := by
  simp only [Representation.integratedOperator, hχ, smul_smul]
  rw [integral_smul_const, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
  simp

theorem distributionCharacter_sgn_dirac (a : ℤˣ) (f : ℤˣ → ℂ) :
    Representation.distributionCharacter sgn (Measure.dirac a) basis1 f = f a * ((a : ℤ) : ℂ) := by
  rw [Representation.distributionCharacter, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton, inner_integratedOperator_eigen sgn _ basis1 _ (fun u => ((u : ℤ) : ℂ))
      (fun g => by simp [sgn]), integral_dirac]

theorem rankOneFamily_apply (q : Bool) (Λ : ℝ →L[ℝ] ℝ) :
    normalizedIntertwiningFamily rankOneR 0 q Λ =
      (if q then 1 + Complex.I * (Λ 1 : ℂ) * 3 else 1) •
        (1 : Module.End ℂ (⊤ : Submodule ℂ ℂ)) := by
  cases q <;> simp [normalizedIntertwiningFamily, rankOneR, Algebra.algebraMap_eq_smul_one]

theorem invariantFourierTransform_id (c : ℂ) (hs : Function.Surjective (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
    (h : LinearMap.ker (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≤ LinearMap.ker (c • LinearMap.id)) (x : ℂ) :
    invariantFourierTransform LinearMap.id hs (c • LinearMap.id) h x = c * x := by
  have e : ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).quotKerEquivOfSurjective hs).symm x =
      Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]; rfl
  show Submodule.liftQ (LinearMap.ker LinearMap.id) (c • LinearMap.id) h
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).quotKerEquivOfSurjective hs).symm x) = _
  rw [e, Submodule.liftQ_apply]
  simp

theorem id_surjective : Function.Surjective (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := fun x => ⟨x, rfl⟩

theorem ker_id_le (c : ℂ) :
    LinearMap.ker (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≤ LinearMap.ker (c • LinearMap.id) := fun x hx => by
  simp only [LinearMap.mem_ker, LinearMap.id_apply] at hx ⊢
  simp [hx]

/-- For `M = G`, `v_G(x) = 1` for every `x` (the volume of a point). -/
theorem weightFunction_rankZero {G : Type*} [Group G] (Mₗ K : Subgroup G) (U : Unit → Subgroup G)
    (H : Mₗ →* Multiplicative ℝ) (x : G) :
    weightFunction (volume : Measure (Fin 0 → ℝ)) 0 (fun (_ : Unit) (i : Fin 0) => i.elim0)
      Mₗ K U H x = 1 := by
  rw [weightFunction, gmFamilyValue_rankZero]
  · simp [weightFamily]
  · exact (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      (ContinuousLinearMap.apply ℝ ℝ _).continuous)).neg)).continuousAt

theorem hc_true : Subgroup.harishChandraMap M2 (U2 true) ⊥ H2 x2 = 0 := by
  refine harishChandraMap_eq_of_forall _ _ _ _ _ _
    ⟨⟨1, one_mem _⟩, x2, Subgroup.mem_prod.2 ⟨Subgroup.mem_bot.2 rfl, trivial⟩, 1, one_mem _,
      by simp⟩ ?_
  rintro m u hu k hk hg
  rw [Subgroup.mem_bot] at hk
  subst hk
  have hu1 : u.1 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 hu).1
  have h := congrArg Prod.fst hg
  simp only [mul_one, Prod.fst_mul, hu1] at h
  simp [H2, ← h, x2]

theorem hc_false : Subgroup.harishChandraMap M2 (U2 false) ⊥ H2 x2 = 2 := by
  refine harishChandraMap_eq_of_forall _ _ _ _ _ _
    ⟨⟨(Multiplicative.ofAdd 2, 1), Subgroup.mem_prod.2 ⟨trivial, Subgroup.mem_bot.2 rfl⟩⟩,
      (Multiplicative.ofAdd (-2), Multiplicative.ofAdd (-2)), rfl, 1, one_mem _, ?_⟩ ?_
  · refine Prod.ext ?_ ?_ <;> simp only [x2, Prod.fst_mul, Prod.snd_mul, mul_one, one_mul]
    rw [← ofAdd_add]
    norm_num
  · rintro m u hu k hk hg
    rw [Subgroup.mem_bot] at hk
    subst hk
    have hu' : u.1 = u.2 := hu
    have hm2 : (m : G2).2 = 1 := Subgroup.mem_bot.1 (Subgroup.mem_prod.1 m.2).2
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    simp only [mul_one, Prod.fst_mul, Prod.snd_mul, hm2, one_mul] at h1 h2
    have hm : (m : G2).1 = x2.1 * x2.2⁻¹ := by rw [h1, h2, hu']; group
    simp [H2, hm, x2]

/-- Rank one, `v_M(x) = 2`, the length of the segment `[−H_B(x), −H_B̄(x)] = [0, −2]`
(`v_P(λ,x) = e^{−λ(H_P(x))}`; the sign `e^{+λ(H_P(x))}` would give `−2`). -/
theorem weightFunction_rankOne :
    weightFunction volume LinearMap.id rankOneCoroot M2 ⊥ U2 H2 x2 = 2 := by
  unfold weightFunction gmFamilyValue
  refine limUnder_nhdsWithin_of_tendsto mem_closure_rankOne ?_
  have hT : Tendsto (fun ν : ℝ →L[ℝ] ℝ => ν 1) (𝓝[{ν' : ℝ →L[ℝ] ℝ | ∀ p,
      (volume : Measure ℝ).thetaPolynomial (rankOneCoroot p) (Complex.I •
        (Complex.ofRealCLM.toLinearMap ∘ₗ ν'.toLinearMap ∘ₗ LinearMap.id)) ≠ 0}] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.tendsto'
      0 0 (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ν hν => ?_⟩
    have := hν true
    rw [theta_rankOneCoroot] at this
    simpa using this
  refine (tendsto_rankOne_weight.comp hT).congr' (eventually_nhdsWithin_of_forall fun ν hν => ?_)
  have h1 : (ν 1 : ℂ) ≠ 0 := by
    have := hν true
    rw [theta_rankOneCoroot] at this
    simpa using this
  have h2 : ν 2 = 2 * ν 1 := by rw [← smul_eq_mul, ← ν.map_smul, smul_eq_mul, mul_one]
  simp only [Function.comp_apply]
  rw [Fintype.sum_bool, theta_rankOneCoroot, theta_rankOneCoroot]
  simp only [weightFamily, hc_true, hc_false, map_zero, h2, smul_eq_mul, ↓reduceIte,
    Bool.false_eq_true]
  push_cast
  field_simp
  simp only [mul_zero, neg_zero, Complex.exp_zero]
  ring

/-- For `M = G`, `J_G(γ,f) = |D(γ)|^{1/2} ∫_{G_γ\G} f(x⁻¹γx) dx`, the invariant orbital
integral with its discriminant factor. -/
theorem weightedOrbitalIntegral_rankZero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (Mₗ K : Subgroup G) (U : Unit → Subgroup G)
    (H : Mₗ →* Multiplicative ℝ) {Gγ : Subgroup G} (dx : QuotientHaarData G Gγ) {ι : Type*}
    (V : Finset ι) {k 𝔤 : ι → Type*} [∀ v, Field (k v)] [∀ v, AddCommGroup (𝔤 v)]
    [∀ v, Module (k v) (𝔤 v)] [∀ v, FiniteDimensional (k v) (𝔤 v)] (absv : ∀ v, k v →*₀ NNReal)
    (ρ : ∀ v, Representation (k v) G (𝔤 v)) (γ : G) (f : G → ℂ) :
    weightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) Mₗ K U H dx V absv ρ γ f =
      ((Representation.normWeylDiscriminant V absv ρ fun _ => γ) ^ (1 / 2 : ℝ) : ℝ) *
        ∫ q, f (q.out⁻¹ * γ * q.out) ∂dx.quot := by
  have hw : ∀ x : G, gmFamilyValue (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (weightFamily Mₗ K U H x) 0 = 1 :=
    weightFunction_rankZero Mₗ K U H
  simp only [weightedOrbitalIntegral, leviWeightedOrbitalIntegral, hw, mul_one]

/-- On the trivial group (`D = 1`, `v_G = 1`, Dirac measures), `J_G(1,f) = f(1) = 5`. -/
theorem weightedOrbitalIntegral_unit :
    weightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) ⊤ ⊥ (fun _ => ⊥)
      (1 : (⊤ : Subgroup Unit) →* Multiplicative ℝ) unitHaar (∅ : Finset Unit)
      (fun _ => nnnormHom) (fun _ => Representation.trivial ℝ Unit ℝ) () (fun _ => 5) = 5 := by
  rw [weightedOrbitalIntegral_rankZero]
  simp [Representation.normWeylDiscriminant, unitHaar]

/-- `H_P = ℂ × ℂ = H_{P,π₁} ⊕ H_{P,π₂}`, `M_{Q|P} = 1`, `r(π₁) = 2`, `r(π₂) = 3`:
`R_{Q|P}(1,1) = (1/2, 1/3)` (the uninverted factor would give `(2, 3)`). -/
theorem normalizedIntertwining_two_three :
    normalizedIntertwining (ContinuousLinearMap.id ℂ (ℂ × ℂ))
      (fun b : Bool => if b then
          (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
        else (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ))
      (fun b => if b then 2 else 3) (1, 1) = (1 / 2, 1 / 3) := by
  rw [normalizedIntertwining, tsum_fintype, Fintype.sum_bool]
  ext <;> simp

/-- On `H_{P,π₀}` (`E_π v = δ_{π,π₀} v`), `R_{Q|P}(λ) v = r_{Q|P}(π₀,λ)⁻¹ M_{Q|P}(λ) v`. -/
theorem normalizedIntertwining_of_isotypic {D V W : Type*} [Fintype D] [DecidableEq D]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (M : V →L[ℂ] W) (E : D → V →L[ℂ] V) (r : D → ℂ) (π₀ : D) (v : V)
    (hv : ∀ π, E π v = if π = π₀ then v else 0) :
    normalizedIntertwining M E r v = (r π₀)⁻¹ • M v := by
  rw [normalizedIntertwining, tsum_fintype, Finset.sum_eq_single π₀]
  · rw [hv, if_pos rfl]
  · intro π _ hπ
    rw [hv, if_neg hπ, map_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For `M = G` (`R_{G|G} = 1`), `J_G(π_λ,f) = tr π(f)`, the ordinary character. -/
theorem weightedCharacter_rankZero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ι : Type*}
    {V₀ : Submodule ℂ V} (lam : ℝ →L[ℝ] ℝ) (ρ : G →* (V →L[ℂ] V)) (dx : Measure G)
    (b : HilbertBasis ι ℂ V) (f : G → ℂ)
    (hf : ∀ i, Representation.integratedOperator ρ dx f (b i) ∈ V₀) :
    weightedCharacter (volume : Measure (Fin 0 → ℝ)) 0 (fun (_ : Unit) (i : Fin 0) => i.elim0)
      (AddMonoidHom.id _) (fun _ _ => 1) lam ρ dx b f hf =
      Representation.distributionCharacter ρ dx b f := by
  refine tsum_congr fun i => ?_
  rw [gmFamilyValue_rankZero]
  · simp [normalizedIntertwiningFamily]
  · simp only [normalizedIntertwiningFamily, inv_one, Units.val_one, one_mul]
    exact continuousAt_const

/-- Rank one, `R_M(π_0,P) = lim Σ_Q θ_Q(Λ)⁻¹ R_Q(Λ) = 3` for `R_B(ν) = 1 + 3iν`,
`R_B̄ = 1`, so `J_M(π,f) = 3 tr π(f) = 3 · i · sgn(−1) = −3i` (`π = sgn`, `dx = δ_{−1}`, `f = i`).
Dropping `R_M` gives `−i`; the conjugate trace gives `3i`. -/
theorem weightedCharacter_rankOne :
    weightedCharacter volume LinearMap.id rankOneCoroot (AddMonoidHom.id _) rankOneR 0 sgn
      (Measure.dirac (-1)) basis1 (fun _ => Complex.I) (fun _ => Submodule.mem_top) =
        -3 * Complex.I := by
  rw [weightedCharacter]
  simp only [AddMonoidHom.id_apply, rankOneFamily_apply, LinearMap.smul_apply,
    Module.End.one_apply, Submodule.coe_smul]
  simp only [gmFamilyValue_rankOne_smul]
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton, inner_smul_right,
    inner_integratedOperator_eigen sgn _ basis1 _ (fun u => ((u : ℤ) : ℂ)) (fun g => by simp [sgn]),
    integral_dirac]
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  ring

/-- `J_M(π,f) = ∫ J_M(π_{iν},f) dν` evaluates the integrand at `ν₀` for `dν = δ_{ν₀}`. -/
theorem integratedWeightedCharacter_dirac {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ι : Type*} {V₀ : Submodule ℂ V}
    (R : Bool → (ℝ →L[ℝ] ℝ) → (V₀ →ₗ[ℂ] V₀)ˣ)
    [MeasurableSpace (ℝ →L[ℝ] ℝ)] [MeasurableSingletonClass (ℝ →L[ℝ] ℝ)] (ν₀ : ℝ →L[ℝ] ℝ)
    (ρ : (ℝ →L[ℝ] ℝ) → G →* (V →L[ℂ] V)) (dx : Measure G) (b : HilbertBasis ι ℂ V) (f : G → ℂ)
    (hf : ∀ ν i, Representation.integratedOperator (ρ ν) dx f (b i) ∈ V₀) :
    integratedWeightedCharacter volume LinearMap.id rankOneCoroot R (Measure.dirac ν₀) ρ dx b f hf =
      weightedCharacter volume LinearMap.id rankOneCoroot (AddMonoidHom.id _) R ν₀ (ρ ν₀) dx b f
        (hf ν₀) := by
  rw [integratedWeightedCharacter, integral_dirac]

/-- `M = G`, `π = sgn`, `dν = δ_0`, `f = i`: `J_G(π,f) = tr π(f) = −i`. -/
theorem integratedWeightedCharacter_sgn [MeasurableSpace (ℝ →L[ℝ] ℝ)]
    [MeasurableSingletonClass (ℝ →L[ℝ] ℝ)] :
    integratedWeightedCharacter (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (V₀ := ⊤)
      (fun (_ : Unit) (_ : ℝ →L[ℝ] ℝ) => 1) (Measure.dirac 0) (fun _ => sgn)
      (Measure.dirac (-1)) basis1 (fun _ => Complex.I) (fun _ _ => Submodule.mem_top) =
        -Complex.I := by
  rw [integratedWeightedCharacter, integral_dirac, weightedCharacter_rankZero,
    distributionCharacter_sgn_dirac]
  simp

/-- Agreement: for `M = G`, `J_G(π_λ,f^Z) = f_G(π,Z)` (`Representation.restrictedCharacter`). -/
theorem fiberWeightedCharacter_rankZero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] {ι : Type*} {V₀ : Submodule ℂ V} (lam : ℝ →L[ℝ] ℝ)
    (ρ : G →* (V →L[ℂ] V)) {𝔞 : Type*}
    [AddCommGroup 𝔞] (μZ : 𝔞 → Measure G) (b : HilbertBasis ι ℂ V) (HG : G →* Multiplicative 𝔞)
    (f : G → ℂ) (Z : 𝔞) (hf : ∀ i, Representation.integratedOperator ρ (μZ Z)
      ({x | (HG x).toAdd = Z}.indicator f) (b i) ∈ V₀) :
    fiberWeightedCharacter (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (AddMonoidHom.id (ℝ →L[ℝ] ℝ)) (fun _ _ => 1) lam ρ μZ
      b HG f Z hf =
      Representation.restrictedCharacter ρ μZ b HG f Z := by
  rw [fiberWeightedCharacter, weightedCharacter_rankZero]
  rfl

/-- `π = sgn`, `H_G = 1`, `Z = 0` (the fibre is all of `G`): `J_G(π,f^0) = −i` for
`f = i`; the complement of the fibre would give `0`. -/
theorem fiberWeightedCharacter_sgn :
    fiberWeightedCharacter (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (AddMonoidHom.id (ℝ →L[ℝ] ℝ)) (V₀ := ⊤)
      (fun _ _ => 1) 0 sgn (fun _ => Measure.dirac (-1)) basis1 (1 : ℤˣ →* Multiplicative ℝ)
      (fun _ => Complex.I) 0 (fun _ => Submodule.mem_top) = -Complex.I := by
  rw [fiberWeightedCharacter_rankZero, Representation.restrictedCharacter,
    distributionCharacter_sgn_dirac]
  simp

/-- Test (catalogue, `f_G(π,Z)`): `f_G(π,0)` is the character of `π` restricted to
`G(F_S)¹ = ker H_G`. -/
theorem restrictedCharacter_zero_eq_ker {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {ι : Type*}
    {𝔞 : Type*} [AddCommGroup 𝔞] (ρ : G →* (V →L[ℂ] V)) (μZ : 𝔞 → Measure G)
    (b : HilbertBasis ι ℂ V) (HG : G →* Multiplicative 𝔞) (f : G → ℂ) :
    Representation.restrictedCharacter ρ μZ b HG f 0 =
      Representation.distributionCharacter ρ (μZ 0) b ((HG.ker : Set G).indicator f) := by
  rw [Representation.restrictedCharacter]
  congr 2

/-- `dν = δ_{id}`, `J ≡ 1`, `ε = 0`, `X = π/2`: `J_M(π,X,f) = e^{−iπ/2} = −i`
(the sign `e^{+λ(X)}` gives `+i`). -/
theorem weightedCharacterTransform_quarter [MeasurableSpace (Module.Dual ℝ ℝ)]
    [MeasurableSingletonClass (Module.Dual ℝ ℝ)] :
    weightedCharacterTransform (Measure.dirac LinearMap.id) (fun _ => 1) (0 : Module.Dual ℝ ℝ)
      (Real.pi / 2) = -Complex.I := by
  simp only [weightedCharacterTransform, integral_dirac, LinearMap.zero_apply, LinearMap.id_apply,
    one_mul]
  rw [← Complex.exp_neg_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

/-- The contour `ε + i𝔞_M^*`: `dν = δ_0`, `J(λ) = λ(1)`, `ε = id`, `X = 1`:
`J_M(π,X,f) = J(ε) e^{−ε(X)} = e^{−1}`. -/
theorem weightedCharacterTransform_shift [MeasurableSpace (Module.Dual ℝ ℝ)]
    [MeasurableSingletonClass (Module.Dual ℝ ℝ)] :
    weightedCharacterTransform (Measure.dirac 0) (fun l => l 1) (LinearMap.id : Module.Dual ℝ ℝ) 1 =
      Complex.exp (-1) := by
  simp [weightedCharacterTransform, integral_dirac]

/-- `T(f) = f(1)` is invariant on a finite group (counting measure): `(h*f)(1) = (f*h)(1)`. -/
theorem isConvolutionInvariant_evalOne {G : Type*} [Group G] [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] :
    IsConvolutionInvariant (Measure.count : Measure G)
      ((LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) 1).comp
        (⊤ : Submodule ℂ (G → ℂ)).subtype) := by
  intro h f a c ha hc
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
  rw [ha 1, hc 1, integral_count, integral_count]
  simp only [mul_one]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun y => by rw [Equiv.inv_apply, inv_inv, mul_comm]

/-- Non-instance: `T(f) = f(στ)` is not invariant when `στ ≠ τσ`: `(δ_σ * δ_τ)(στ) = 1` but
`(δ_τ * δ_σ)(στ) = 0`. -/
theorem not_isConvolutionInvariant_eval {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (σ τ : G) (h : σ * τ ≠ τ * σ) :
    ¬ IsConvolutionInvariant (Measure.count : Measure G)
      ((LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) (σ * τ)).comp
        (⊤ : Submodule ℂ (G → ℂ)).subtype) := by
  intro hT
  have key := hT ⟨Pi.single σ 1, trivial⟩ ⟨Pi.single τ 1, trivial⟩
    ⟨fun x => ∫ y, (Pi.single σ 1 : G → ℂ) y * (Pi.single τ 1 : G → ℂ) (y⁻¹ * x) ∂Measure.count,
      trivial⟩
    ⟨fun x => ∫ y, (Pi.single τ 1 : G → ℂ) y * (Pi.single σ 1 : G → ℂ) (y⁻¹ * x) ∂Measure.count,
      trivial⟩ (fun _ => rfl) (fun _ => rfl)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply,
    integral_count] at key
  rw [Fintype.sum_eq_single σ (fun y hy => by simp [Pi.single_apply, hy]),
    Fintype.sum_eq_single τ (fun y hy => by simp [Pi.single_apply, hy])] at key
  have hne : τ⁻¹ * (σ * τ) ≠ σ := fun he =>
    h (by rw [show σ * τ = τ * (τ⁻¹ * (σ * τ)) by group, he])
  simp [hne] at key

/-- Test (non-instance in `S_3`): evaluation at `(0 1)(1 2)` is not invariant. -/
theorem not_isConvolutionInvariant_perm [MeasurableSpace (Equiv.Perm (Fin 3))]
    [MeasurableSingletonClass (Equiv.Perm (Fin 3))] :
    ¬ IsConvolutionInvariant (Measure.count : Measure (Equiv.Perm (Fin 3)))
      ((LinearMap.proj (R := ℂ) (φ := fun _ : Equiv.Perm (Fin 3) => ℂ)
        (Equiv.swap 0 1 * Equiv.swap 1 2)).comp
          (⊤ : Submodule ℂ (Equiv.Perm (Fin 3) → ℂ)).subtype) :=
  not_isConvolutionInvariant_eval _ _ (by decide)

/-- Agreement (`LinearMap.range`): with zero characters, `I(G(F_S)) = range 0 = 0`, not every
function. -/
theorem temperedCharacterSpace_zero :
    temperedCharacterSpace (fun _ : Unit => (0 : Module.Dual ℂ ℂ)) =
      LinearMap.range (0 : ℂ →ₗ[ℂ] Unit → ℂ) := by
  rw [temperedCharacterSpace]
  congr 1

/-- Test (non-instance): two tempered representations with the same character `Θ = id`:
the function `(1, 0)` is not of the form `f_G`. -/
theorem not_mem_temperedCharacterSpace :
    (fun b : Bool => if b then (1 : ℂ) else 0) ∉
      temperedCharacterSpace (fun _ : Bool => (LinearMap.id : Module.Dual ℂ ℂ)) := by
  rintro ⟨f, hf⟩
  have h1 : f = 1 := congrFun hf true
  have h2 : f = 0 := congrFun hf false
  exact one_ne_zero (h1.symm.trans h2)

/-- Instance: two tempered representations with characters `Θ₁ = id`, `Θ₂ = 2 · id` on
`H(G(F_S)) = ℂ`: the function `(1, 2)` is `f_G` for `f = 1`, so it lies in `I(G(F_S))`. -/
theorem mem_temperedCharacterSpace :
    (fun b : Bool => if b then (1 : ℂ) else 2) ∈
      temperedCharacterSpace
        (fun b : Bool => if b then (LinearMap.id : Module.Dual ℂ ℂ) else (2 : ℂ) • LinearMap.id) :=
  LinearMap.mem_range.2 ⟨1, funext fun b => by cases b <;> simp⟩

/-- Degenerate: with all characters zero, `I(G(F_S)) = 0` (only `f_G = 0`), not every function. -/
theorem temperedCharacterSpace_eq_bot_of_zero {Hk Pt : Type*} [AddCommGroup Hk] [Module ℂ Hk] :
    temperedCharacterSpace (fun _ : Pt => (0 : Module.Dual ℂ Hk)) = ⊥ := by
  rw [temperedCharacterSpace, LinearMap.range_eq_bot]
  ext f π
  simp

/-- `G(F_S)¹ = ℤ ↪ G(𝔸)¹ = ℤ × ℤ` (`x ↦ (x, 0)`), `I = δ_1`, `f(a, b) = a + 10b`:
`I_M(γ,f) = f(1, 0) = 1` (restricting along `x ↦ ι(x)⁻¹` would give `−1`). -/
theorem adelicInvariantForm_inl :
    adelicInvariantForm (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ))
      (fun φ => φ (Multiplicative.ofAdd 1))
      (fun g => ((g.1.toAdd + 10 * g.2.toAdd : ℤ) : ℂ)) = 1 := by
  simp [adelicInvariantForm]

/-- `I_M(γ, f) = I_M(γ, f_S)` whenever `f` restricts to `f_S` on `G(F_S)¹`
(e.g. `f = f_S × u^S`). -/
theorem adelicInvariantForm_of_restrict {GS GA : Type*} [Group GS] [Group GA] (ι : GS →* GA)
    (I : (GS → ℂ) → ℂ) (f : GA → ℂ) (fS : GS → ℂ) (h : ∀ x, f (ι x) = fS x) :
    adelicInvariantForm ι I f = I fS := by
  rw [adelicInvariantForm]
  congr 1
  funext x
  exact h x

/-- Degenerate: `ℒ = {G}` (no proper Levi): `I = J`. -/
theorem inductiveInvariantForm_unit {Hk : Type*} [AddCommGroup Hk] [Module ℂ Hk]
    (w : Unit → ℕ) (J : Module.Dual ℂ Hk) (φ : Unit → Hk →ₗ[ℂ] ℂ) :
    inductiveInvariantForm () w J φ (fun _ => LinearMap.id) (fun _ => id_surjective)
      (fun _ => (2 : ℂ) • LinearMap.id) (fun _ => ker_id_le 2) = J := by
  simp [inductiveInvariantForm]

/-- `ℒ = {G, T}`, `|W_0^G| = 2`, `|W_0^T| = 1`, `J = 3`, `Î^T = 2`, `φ_T = id`:
`I(1) = 3 − (1/2)·2 = 2` (inverted weights give `−1`, a `+` gives `4`). -/
theorem inductiveInvariantForm_rankOne :
    inductiveInvariantForm true (fun b => if b then 2 else 1) ((3 : ℂ) • LinearMap.id)
      (fun _ => LinearMap.id) (fun _ => LinearMap.id) (fun _ => id_surjective)
      (fun _ => (2 : ℂ) • LinearMap.id) (fun _ => ker_id_le 2) (1 : ℂ) = 2 := by
  have he : (Finset.univ : Finset Bool).erase true = {false} := by decide
  unfold inductiveInvariantForm
  rw [he, Finset.sum_singleton]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply]
  norm_num
  show (3 : ℂ) - 1 / 2 * invariantFourierTransform (LinearMap.id : ℂ →ₗ[ℂ] ℂ) id_surjective
    ((2 : ℂ) • LinearMap.id) (ker_id_le 2) 1 = 2
  rw [invariantFourierTransform_id]
  norm_num

/-- One Levi, `|W_0^M|/|W_0^G| = 1/2`, `Π_0(M)` a point of mass `1`, `a^M = 3`,
`I_M = 4`: `I_0(f) = 6` (dropping `a^M` gives `2`). -/
theorem multiplierDegreeComponent_unit :
    multiplierDegreeComponent (fun _ : Unit => 1) 2 (fun _ => Measure.dirac ())
      (fun _ t => if t = 0 then (Set.univ : Set Unit) else ∅) (fun _ _ => 3) (fun _ _ => 4) 0 =
      6 := by
  simp [multiplierDegreeComponent]
  norm_num

/-- Degenerate: `Π_1(M) = ∅` gives `I_1(f) = 0`. -/
theorem multiplierDegreeComponent_empty :
    multiplierDegreeComponent (fun _ : Unit => 1) 2 (fun _ => Measure.dirac ())
      (fun _ t => if t = 0 then (Set.univ : Set Unit) else ∅) (fun _ _ => 3) (fun _ _ => 4) 1 =
      0 := by
  simp [multiplierDegreeComponent]

end TraceFormula.WeightedInvariantSanity

namespace ComplementaryLemmas.WeightedInvariantSanity

open TraceFormula.WeightedInvariantSanity ComplementaryLemmas.WeightedCharacter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- In rank one `R_M(π_λ,P)` is a logarithmic derivative: for `R_B(ν) b_n = e^{iφ_n(ν(1))} b_n`,
`R_B̄ = 1` it is `b_n ↦ φ_n'(ν(1)) b_n`. If `π(f) b_n = c_n b_n`, then
`J_M(π_λ,f) = Σ_n c_n φ_n'(ν(1))`. -/
theorem weightedCharacter_of_diagonal {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (b : HilbertBasis ℤ ℂ V) (φ : ℤ → ℝ → ℝ) (ν : ℝ →L[ℝ] ℝ)
    (hφ : ∀ n, DifferentiableAt ℝ (φ n) (ν 1)) (ρ : G →* (V →L[ℂ] V)) (dx : Measure G) (f : G → ℂ)
    (hf : ∀ n, Representation.integratedOperator ρ dx f (b n) ∈ kFinite b) (c : ℤ → ℂ)
    (hc : ∀ n, Representation.integratedOperator ρ dx f (b n) = c n • b n) :
    weightedCharacter volume LinearMap.id coroots (AddMonoidHom.id _) (kTypeR b φ) ν ρ dx b f hf =
      ∑' n, c n * (deriv (φ n) (ν 1) : ℝ) := by
  refine tsum_congr fun n => ?_
  simp only [AddMonoidHom.id_apply]
  rw [gmFamilyValue_kTypeR b φ ν n (hφ n) _ _ (hc n), inner_smul_right]
  simp only [hc]
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
  simp [mul_comm]

/-- Real example (infinitely many `K`-types): the spherical principal series of `SL(2, ℝ)`, seen on
`L²(SO(2))`. On the projection to the `K`-type `2m` the weighted character is
`-2 Σ_{j < |m|} (2j + 1) / ((2j + 1)² + ν²)`. At `ν = 0` these numbers are unbounded, so that
`R_M(π_0,P)` is defined on `K`-finite vectors alone. -/
theorem weightedCharacter_slTwo (ν : ℝ →L[ℝ] ℝ) (m : ℤ) :
    weightedCharacter volume LinearMap.id coroots (AddMonoidHom.id _)
      (kTypeR (fourierBasis (T := 1)) slTwoPhase) ν (rotation fourierBasis) SO2.haar fourierBasis
      (SO2.character (-m)) (integratedOperator_rotation_mem fourierBasis m) =
      (-2 * ∑ j ∈ Finset.range m.natAbs, (2 * j + 1) / ((2 * j + 1) ^ 2 + ν 1 ^ 2) : ℝ) := by
  rw [weightedCharacter_of_diagonal _ slTwoPhase ν
    (fun n => (hasDerivAt_slTwoPhase n _).differentiableAt) _ _ _ _ _
    (integratedOperator_rotation _ m)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq' m, (hasDerivAt_slTwoPhase m _).deriv]

theorem integral_slTwoPhase (j : ℕ) :
    Integrable (fun x : ℝ => (2 * j + 1) / ((2 * j + 1) ^ 2 + x ^ 2)) ∧
      ∫ x : ℝ, (2 * j + 1) / ((2 * j + 1) ^ 2 + x ^ 2) = Real.pi := by
  have h : (0 : ℝ) < 2 * j + 1 := by positivity
  have he (x : ℝ) : (2 * j + 1) / ((2 * j + 1) ^ 2 + x ^ 2) =
      (1 + (x / (2 * j + 1)) ^ 2)⁻¹ / (2 * j + 1) := by field_simp
  simp only [he]
  refine ⟨(integrable_inv_one_add_sq.comp_div h.ne').div_const _, ?_⟩
  rw [integral_div, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos h, mul_div_cancel_left₀ _ h.ne']

/-- The same example, integrated over `i𝔞_M^*`: on the projection to the `K`-type `2m`,
`J_M(π,f) = -2π|m|`. -/
theorem integratedWeightedCharacter_slTwo (m : ℤ) :
    integratedWeightedCharacter volume LinearMap.id coroots
      (kTypeR (fourierBasis (T := 1)) slTwoPhase) dualVolume (fun _ => rotation fourierBasis)
      SO2.haar fourierBasis (SO2.character (-m))
      (fun _ => integratedOperator_rotation_mem fourierBasis m) = (-2 * Real.pi * |m| : ℝ) := by
  simp only [integratedWeightedCharacter, weightedCharacter_slTwo]
  rw [integral_complex_ofReal, integral_dualVolume fun x : ℝ => -2 * ∑ j ∈ Finset.range m.natAbs,
    (2 * j + 1) / ((2 * j + 1) ^ 2 + x ^ 2), integral_const_mul,
    integral_finsetSum _ fun j _ => (integral_slTwoPhase j).1]
  simp only [(integral_slTwoPhase _).2]
  simp
  ring

/-- The same example with a central factor: `G = SO(2) × ℝ`, `H_G(t,z) = z`,
`f(t,z) = e^{-2πimt} g(z)`. Then `J_M(π_λ,f^Z)` is `g(Z)` times the value for `e^{-2πimt}`. -/
theorem fiberWeightedCharacter_slTwo (ν : ℝ →L[ℝ] ℝ) (m : ℤ) (g : ℝ → ℂ) (Z : ℝ) :
    fiberWeightedCharacter volume LinearMap.id coroots (AddMonoidHom.id _)
      (kTypeR (fourierBasis (T := 1)) slTwoPhase) ν
      ((rotation fourierBasis).comp CentralSO2.rotationPart) CentralSO2.haar fourierBasis
      CentralSO2.height (CentralSO2.weight (-m) g) Z
      (CentralSO2.integratedOperator_fibre_mem fourierBasis m g Z) =
      g Z * (-2 * ∑ j ∈ Finset.range m.natAbs, (2 * j + 1) / ((2 * j + 1) ^ 2 + ν 1 ^ 2) : ℝ) := by
  rw [fiberWeightedCharacter, weightedCharacter_of_diagonal _ slTwoPhase ν
    (fun n => (hasDerivAt_slTwoPhase n _).differentiableAt) _ _ _ _ _
    (CentralSO2.integratedOperator_fibre _ m g Z)]
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [tsum_ite_eq' m, (hasDerivAt_slTwoPhase m _).deriv]

end ComplementaryLemmas.WeightedInvariantSanity
