import Canon.NumberTheory.Automorphic.TraceFormula.GeometricCoefficient

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ContDiff

namespace TraceFormula.GeometricCoefficientSanity

/-- The two-element group. -/
abbrev P := Equiv.Perm (Fin 2)

instance : TopologicalSpace P := ⊥
instance : DiscreteTopology P := ⟨rfl⟩
instance : MeasurableSpace P := ⊤
instance : BorelSpace P := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P := ⟨fun _ => trivial⟩
instance : MeasurableMul P := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (⊤ : Subgroup P) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (⊤ : Subgroup P) := ⟨fun s => s.toFinite.measurableSet⟩
instance : MeasurableMul (⊤ : Subgroup P) := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel (⊤ : Subgroup P))) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

theorem isHaarMeasure_count (X : Type*) [Group X] [Finite X] [TopologicalSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableMul X] :
    (count : Measure X).IsHaarMeasure :=
  { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
    toIsMulLeftInvariant := inferInstance
    open_pos := fun _ _ h => count_ne_zero_iff.2 h }

theorem integral_count_fin {X : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (φ : X → ℂ) : ∫ x, φ x ∂count = ∑ x, φ x := by
  rw [integral_fintype .of_finite]
  simp

/-- `G_k = G = S₂`: `dh`, `dt` counting measures, `dh/dt` the unit mass on the single coset. -/
def haarDataTop : QuotientHaarData P ⊤ where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := Measure.dirac (Quotient.mk _ 1)
  weil φ _ _ := by
    rw [integral_dirac, integral_count_fin, integral_count_fin]
    exact (Fintype.sum_bijective (fun t : (⊤ : Subgroup P) => (t : P) * (Quotient.mk _ 1 :
      Quotient (QuotientGroup.rightRel (⊤ : Subgroup P))).out) ((Equiv.mulRight _).bijective.comp
      Subgroup.topEquiv.bijective) _ _ fun _ => rfl).symm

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
    (hg : ContinuousAt g a) (h : ∀ x ∈ s, f x = g x) : limUnder (𝓝[s] a) f = g a := by
  have := mem_closure_iff_nhdsWithin_neBot.1 ha
  exact Tendsto.limUnder_eq ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun x hx => (h x hx).symm))

/-- For `M = G`, `v_G(x) = 1`. -/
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

theorem sqrt_four_rpow : |(4 : ℝ)| ^ (1 / 2 : ℝ) = 2 := by
  rw [abs_of_pos (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem univ_erase_true : (Finset.univ : Finset Bool).erase true = {false} := by decide

/-- The classes `e 0 = (1, 0)`, `e 1 = (1, 2)` in the coordinates `γ_M × k`, `k ∈ {0, 1}`. -/
def eToy (γ : Fin 2) (p : Unit × Fin 2) : ℂ :=
  if p.2 = 0 then 1 else if γ = 1 then 2 else 0

/-- The extended `J_G(c, f) = 2c f((0 1))` on `D = ℂ`, `𝓗` all functions on `S₂`. -/
def jToy : ℂ →ₗ[ℂ] Module.Dual ℂ (⊤ : Submodule ℂ (P → ℂ)) :=
  LinearMap.toSpanSingleton ℂ _
    ((2 : ℂ) • (LinearMap.proj (Equiv.swap 0 1) ∘ₗ (⊤ : Submodule ℂ (P → ℂ)).subtype))

theorem conj_swap_perm (q : P) : q⁻¹ * Equiv.swap 0 1 * q = Equiv.swap 0 1 := by
  revert q
  decide

/-- `M = G` (`ℒ(G) = {G}`): `I_G(γ, f) = J_G(γ, f)`, no correction term. -/
theorem invariantOrbitalDistribution_self {D H : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup H] [Module ℂ H] {IL : Unit → Type*} [∀ L, AddCommGroup (IL L)]
    [∀ L, Module ℂ (IL L)] (J : D →ₗ[ℂ] Module.Dual ℂ H) (φ : ∀ L, H →ₗ[ℂ] IL L)
    (Ihat : ∀ L, D →ₗ[ℂ] Module.Dual ℂ (IL L)) :
    invariantOrbitalDistribution () J φ Ihat = J := by
  simp [invariantOrbitalDistribution]

/-- `ℒ(M) = {G, M}`, `D = H = I(M) = ℂ`, `J_M(γ, f) = 2γf`, `φ_M = id`, `Î^M_M(γ, g) = γg`:
`I_M(1, 3) = 6 − 3 = 3`. -/
theorem invariantOrbitalDistribution_toy :
    invariantOrbitalDistribution (IL := fun _ : Bool => ℂ) true (2 • LinearMap.mul ℂ ℂ)
      (fun _ => LinearMap.id) (fun _ => LinearMap.mul ℂ ℂ) 1 3 = 3 := by
  simp only [invariantOrbitalDistribution, univ_erase_true, Finset.sum_singleton,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.dualMap_apply, LinearMap.smul_apply,
    LinearMap.mul_apply', LinearMap.id_apply]
  norm_num

/-- The coefficient function `a` pairs with the basis vector `b γ` to `a(γ)`. -/
theorem coefficientDualEquiv_apply_basis {ι D : Type*} [AddCommGroup D] [Module ℂ D]
    (b : Module.Basis ι ℂ D) (a : ι → ℂ) (i : ι) : coefficientDualEquiv b a (b i) = a i :=
  Module.Basis.constr_basis b ℂ a i

/-- On `ℂ²` with its standard basis, `a = (2, 3)` is `Module.Basis.constr`'s form, and
`⟨a, (1, 1)⟩ = 5`. -/
theorem coefficientDualEquiv_basisFun :
    coefficientDualEquiv (Pi.basisFun ℂ (Fin 2)) ![2, 3] =
        Module.Basis.constr (Pi.basisFun ℂ (Fin 2)) ℂ ![2, 3] ∧
      coefficientDualEquiv (Pi.basisFun ℂ (Fin 2)) ![2, 3] ![1, 1] = 5 := by
  refine ⟨rfl, ?_⟩
  rw [coefficientDualEquiv, Module.Basis.constr_apply_fintype]
  simp [Fin.sum_univ_two]
  norm_num

/-- With `D_orb = ℂ e₀` in `ℂ²`, `Γ_orb = {e₀}`. -/
theorem orbitalBasisIndex_span :
    orbitalBasisIndex (Pi.basisFun ℂ (Fin 2)) (ℂ ∙ Pi.single 0 1) = {0} := by
  ext i
  simp only [orbitalBasisIndex, Set.mem_ofPred_eq, Set.mem_singleton_iff, Pi.basisFun_apply,
    Submodule.mem_span_singleton]
  fin_cases i
  · exact iff_of_true ⟨1, one_smul _ _⟩ rfl
  · refine iff_of_false ?_ (by decide)
    rintro ⟨a, h⟩
    have := congrFun h 1
    simp at this

/-- `D_orb = 0` contains no basis vector: `Γ_orb = ∅`. -/
theorem orbitalBasisIndex_bot {ι D : Type*} [AddCommGroup D] [Module ℂ D]
    (b : Module.Basis ι ℂ D) : orbitalBasisIndex b ⊥ = ∅ := by
  ext i
  simp [orbitalBasisIndex, b.ne_zero i]

/-- Classes `e 0 = (1, 0)`, `e 1 = (1, 2)`, coefficients `a = (2, 3)`:
`a^M_ell(γ_M × k₁) = 0·2 + 2·3 = 6`. -/
theorem compressedCoefficient_toy :
    compressedCoefficient (Pi.basisFun ℂ (Unit × Fin 2)) eToy ![2, 3] () 1 = 6 := by
  simp [compressedCoefficient, finsum_eq_sum_of_fintype, eToy]
  norm_num

/-- When every class is a basis vector `p γ`, `a^M_ell(γ_M × k)` sums `a^M(γ)` over the classes
mapping to `γ_M × k`. -/
theorem compressedCoefficient_basis {X ΓV κ DS : Type*} [Fintype X] [DecidableEq ΓV]
    [DecidableEq κ] [AddCommGroup DS] [Module ℂ DS] (bS : Module.Basis (ΓV × κ) ℂ DS)
    (p : X → ΓV × κ) (a : X → ℂ) (γM : ΓV) (k : κ) :
    compressedCoefficient bS (fun γ => bS (p γ)) a γM k =
      ∑ γ ∈ Finset.univ.filter (fun γ => p γ = (γM, k)), a γ := by
  rw [compressedCoefficient, finsum_eq_sum_of_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

/-- Trivial central data (`dz = δ_1`): the projection is the identity. -/
theorem centralProjection_dirac_one {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Z : Subgroup G} (ζ : Z →* ℂˣ) (f : G → ℂ) :
    centralProjection (dirac (1 : Z)) ζ f = f := by
  funext x
  simp [centralProjection, integral_dirac]

/-- For right-invariant `dz`, `u(zx) = ζ(z)⁻¹ u(x)`: the projection lands in `H(G, ζ)`. -/
theorem centralProjection_mul {G : Type*} [Group G] [MeasurableSpace G] {Z : Subgroup G}
    [MeasurableMul Z] (ν : Measure Z) [ν.IsMulRightInvariant] (ζ : Z →* ℂˣ) (f : G → ℂ)
    (z₀ : Z) (x : G) :
    centralProjection ν ζ f ((z₀ : G) * x) = (((ζ z₀)⁻¹ : ℂˣ) : ℂ) * centralProjection ν ζ f x := by
  unfold centralProjection
  calc ∫ z, (ζ z : ℂ) * f ((z : G) * ((z₀ : G) * x)) ∂ν
      = ∫ z, (fun w : Z => (((ζ z₀)⁻¹ : ℂˣ) : ℂ) * ((ζ w : ℂ) * f ((w : G) * x))) (z * z₀) ∂ν := by
        congr 1
        funext z
        simp only [map_mul, Units.val_mul, Subgroup.coe_mul, mul_assoc]
        rw [mul_left_comm (ζ z : ℂ), Units.inv_mul_cancel_left]
    _ = (((ζ z₀)⁻¹ : ℂˣ) : ℂ) * ∫ z, (ζ z : ℂ) * f ((z : G) * x) ∂ν := by
        rw [integral_mul_right_eq_self (fun w : Z =>
          (((ζ z₀)⁻¹ : ℂˣ) : ℂ) * ((ζ w : ℂ) * f ((w : G) * x))), integral_const_mul]

/-- On `S₂` with `K = 1`, `Z = S₂`, `dz` counting, `ζ = 1`: `u = Σ_z 1_K(zx) = 1` everywhere,
also at `x = (0 1) ∉ K` where `1_K` vanishes. -/
theorem centralProjection_perm (x : P) :
    centralProjection (count : Measure (⊤ : Subgroup P)) 1
      (((⊥ : Subgroup P) : Set P).indicator 1) x = 1 := by
  unfold centralProjection
  rw [integral_count_fin]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  rw [Fintype.sum_bijective (fun z : (⊤ : Subgroup P) => (z : P) * x)
    ((Equiv.mulRight x).bijective.comp Subgroup.topEquiv.bijective) _
    (fun y => ((⊥ : Subgroup P) : Set P).indicator 1 y) fun _ => rfl]
  simp [Set.indicator_apply]

/-- The (18.3) formula: if the extended `J_M` agrees at the class `k` with the integral of
(18.3) whenever `G_k ≤ M` (its range of validity), then for `G_k ≤ M`,
`r_M^G(k) = |D(k)|^{1/2} ∫_{G_k\G} u^V_S(x⁻¹kx) v_M(x) dx`. -/
theorem unramifiedGeometricFactor_eq_equivariantWeightedOrbitalIntegral {G E F S DS : Type*}
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] [MeasurableSpace F] [Fintype S]
    [AddCommGroup DS] [Module ℂ DS] {κ : S → Type*} [∀ p, Fintype (κ p)] (μ : Measure F)
    (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F) (Mₗ K : Subgroup G) (U : S → Subgroup G)
    (H : Mₗ →* Multiplicative E) {Gk : Subgroup G} (dx : QuotientHaarData G Gk) {Z : Subgroup G}
    (ν : Measure Z) (ζ : Z →* ℂˣ) (D : ℝ) (k : G) (𝓗 : Submodule ℂ (G → ℂ))
    (hu : centralProjection ν ζ ((K : Set G).indicator 1) ∈ 𝓗) (J : DS →ₗ[ℂ] Module.Dual ℂ 𝓗)
    (cls : DS) (hJ : Gk ≤ Mₗ → ∀ f : 𝓗,
      J cls f = equivariantWeightedOrbitalIntegral μ j Δ Mₗ K U H dx D k 𝓗 f) (hGk : Gk ≤ Mₗ) :
    unramifiedGeometricFactor K ν ζ 𝓗 hu J cls =
      leviWeightedOrbitalIntegral μ j Δ Mₗ K U H dx k
        (centralProjection ν ζ ((K : Set G).indicator 1)) * ((|D| ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
  (hJ hGk _).trans (mul_comm _ _)

/-- On `S₂` (`K = 1`, `Z = S₂`, `ζ = 1`, `𝓗` all functions), `D(M(F^V_S)) = ℂ`, and the extended
`J_M(c, f) = 2c f((0 1))` (`|D(k)|^{1/2} = 2` times the orbital integral at `k = (0 1)`, `M = G`):
at the class `c = 1`, `r_M^G(k) = 2 u((0 1)) = 2`, where `J_M(k, 1_K) = 0`. -/
theorem unramifiedGeometricFactor_perm :
    unramifiedGeometricFactor (⊥ : Subgroup P) (count : Measure (⊤ : Subgroup P)) 1 ⊤
      Submodule.mem_top jToy 1 = 2 := by
  simp only [unramifiedGeometricFactor, jToy, LinearMap.toSpanSingleton_apply, one_smul,
    LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.proj_apply,
    centralProjection_perm, smul_eq_mul, mul_one]

/-- In the same model (`M = G = G_k = S₂`, `k = (0 1)`, `D(k) = 4`, `v_G = 1`), `jToy` at the class
`1` is the (18.3) integral at `k`, so `r_G^G(k)` is the (18.3) value
`|4|^{1/2} ∫_{G_k\G} u(x⁻¹kx) dx = 2`. -/
theorem unramifiedGeometricFactor_perm_formula :
    unramifiedGeometricFactor (⊥ : Subgroup P) (count : Measure (⊤ : Subgroup P)) 1 ⊤
        Submodule.mem_top jToy 1 =
      leviWeightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
          (fun (_ : Unit) (i : Fin 0) => i.elim0) (⊤ : Subgroup P) ⊥ (fun _ => ⊥)
          (1 : (⊤ : Subgroup P) →* Multiplicative ℝ) haarDataTop (Equiv.swap 0 1)
          (centralProjection (count : Measure (⊤ : Subgroup P)) 1
            (((⊥ : Subgroup P) : Set P).indicator 1)) * ((|(4 : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) ∧
      unramifiedGeometricFactor (⊥ : Subgroup P) (count : Measure (⊤ : Subgroup P)) 1 ⊤
        Submodule.mem_top jToy 1 = 2 := by
  refine ⟨unramifiedGeometricFactor_eq_equivariantWeightedOrbitalIntegral _ _ _ _ _ _ _
    haarDataTop _ _ 4 _ _ _ _ 1 (fun _ f => ?_) le_rfl, unramifiedGeometricFactor_perm⟩
  simp only [jToy, equivariantWeightedOrbitalIntegral, leviWeightedOrbitalIntegral,
    LinearMap.toSpanSingleton_apply, one_smul, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearMap.proj_apply, smul_eq_mul, haarDataTop, integral_dirac,
    weightFunction_rankZero, mul_one, sqrt_four_rpow, conj_swap_perm]
  norm_num

/-- `ℒ = {G}`, `ind = (e_δ ↦ e_{(0 1)δ})` on `ℂ²`, `a_ell(δ × k) = (1, 2)_δ`, `r = 5`: the
restriction of `e₀` is `e₁`, so `a^G(e₀) = a_ell(e₁) r = 10`. -/
theorem geometricClassCoefficient_swap :
    geometricClassCoefficient (ℒ := Unit) (κ := fun _ => Unit) (fun _ => 1) 1
      (Pi.basisFun ℂ (Fin 2)) (fun _ => Pi.basisFun ℂ (Fin 2))
      (fun _ => LinearMap.funLeft ℂ ℂ (Equiv.swap 0 1)) (fun _ δ _ => ![1, 2] δ) (fun _ _ => 5) 0
      = 10 := by
  simp [geometricClassCoefficient, geometricCoefficient, finsum_eq_sum_of_fintype,
    LinearMap.funLeft_apply, Pi.single_apply]
  norm_num

/-- `ℒ = {G}`, `ind = id`: `γ_G = γ` and `a^G(γ) = Σ_k a^G_ell(γ × k) r_G^G(k)`. -/
theorem geometricClassCoefficient_self {ΓG DG κ : Type*} [AddCommGroup DG] [Module ℂ DG]
    (bG : Module.Basis ΓG ℂ DG) (aEll : ΓG → κ → ℂ) (r : κ → ℂ) (γ : ΓG) :
    geometricClassCoefficient (ℒ := Unit) (κ := fun _ => κ) (fun _ => 1) 1 bG (fun _ => bG)
      (fun _ => (LinearMap.id : DG →ₗ[ℂ] DG)) (fun _ => aEll) (fun _ => r) γ =
        ∑ᶠ k, aEll γ k * r k := by
  have h : ∀ k, ∑ᶠ δ, bG.repr (bG δ) γ * aEll δ k = aEll γ k := fun k => by
    rw [finsum_eq_single _ γ fun δ hδ => by simp [Module.Basis.repr_self, hδ]]
    simp [Module.Basis.repr_self]
  simp only [geometricClassCoefficient, geometricCoefficient, LinearMap.id_apply, h]
  simp

/-- `ℒ = {G}`: `I_t = J_t`. -/
theorem invariantSpectralSummand_self {H : Type*} [AddCommGroup H] [Module ℂ H] {IM : Unit → Type*}
    [∀ M, AddCommGroup (IM M)] [∀ M, Module ℂ (IM M)] (wM : Unit → ℕ)
    (J : Set.Ici (0 : ℝ) → Module.Dual ℂ H) (φ : ∀ M, H →ₗ[ℂ] IM M)
    (Ihat : ∀ M, Set.Ici (0 : ℝ) → Module.Dual ℂ (IM M)) (t : Set.Ici (0 : ℝ)) :
    invariantSpectralSummand () wM J φ Ihat t = J t := by
  simp [invariantSpectralSummand, invariantLinearForm]

/-- `ℒ = {G, M}`, `|W_0^G| = 2`, `|W_0^M| = 1`, `J_t = 3t`, `Î^M_t = t²`, `φ_M = id` on `ℂ`:
`I_2(1) = 6 − (1/2)·4 = 4`. -/
theorem invariantSpectralSummand_toy :
    invariantSpectralSummand (IM := fun _ : Bool => ℂ) true (fun b => if b then 2 else 1)
      (fun t => ((3 * t : ℝ) : ℂ) • LinearMap.id) (fun _ => LinearMap.id)
      (fun _ t => (((t : ℝ) ^ 2 : ℝ) : ℂ) • LinearMap.id) ⟨2, by norm_num⟩ 1 = 4 := by
  simp only [invariantSpectralSummand, invariantLinearForm, univ_erase_true,
    Finset.sum_singleton, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply]
  norm_num

end TraceFormula.GeometricCoefficientSanity

