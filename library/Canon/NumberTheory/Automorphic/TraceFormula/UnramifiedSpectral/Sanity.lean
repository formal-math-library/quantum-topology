import Canon.Lemmas.ComplementaryLemmas.TraceFormula.RankOneFamily
import Canon.NumberTheory.Automorphic.TraceFormula.UnramifiedSpectral
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ContDiff

namespace TraceFormula.UnramifiedSpectralSanity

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

theorem perm_comm (a b : P) : a * b = b * a := by
  revert a b
  decide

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

/-- `G_γ = G = S₂`: `dh`, `dt` counting measures, `dh/dt` the unit mass on the single coset. -/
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

/-- The evaluation `f ↦ f(γ)` on all functions of `S₂`. -/
def ev (γ : P) : Module.Dual ℂ (⊤ : Submodule ℂ (P → ℂ)) :=
  (LinearMap.proj γ).comp (⊤ : Submodule ℂ (P → ℂ)).subtype

/-- `3 · 1_{1}` on `S₂`. -/
def f3 : (⊤ : Submodule ℂ (P → ℂ)) := ⟨fun x => if x = 1 then 3 else 0, trivial⟩

/-- The one-dimensional representation of a group by a character `χ`. -/
def charRep {G : Type*} [Group G] (χ : G →* ℂ) : Representation ℂ G ℂ where
  toFun g := χ g • LinearMap.id
  map_one' := by simp only [map_one, one_smul]; rfl
  map_mul' g h := by
    ext
    simp only [map_mul, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one,
      Module.End.mul_apply]

theorem charRep_apply {G : Type*} [Group G] (χ : G →* ℂ) (g : G) :
    charRep χ g = χ g • LinearMap.id := rfl

theorem det_one_sub_smul_id (a b : ℂ) :
    LinearMap.det ((1 : Module.End ℂ ℂ) - a • b • LinearMap.id) = 1 - a * b := by
  have h : (1 : Module.End ℂ ℂ) - a • b • LinearMap.id = (1 - a * b) • LinearMap.id := by
    ext
    simp [mul_comm]
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

/-- The sign character `ℤˣ → ℂ`. -/
def signChar : ℤˣ →* ℂ := (Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)

/-- The coroots `Δ_B^∨ = 1`, `Δ_B̄^∨ = −1` of the rank-one model. -/
def rankOneCoroot : Bool → Fin 1 → ℝ
  | true, _ => 1
  | false, _ => -1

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

/-- The symmetric group `S₃`, discrete. -/
abbrev P3 := Equiv.Perm (Fin 3)

instance : TopologicalSpace P3 := ⊥
instance : DiscreteTopology P3 := ⟨rfl⟩
instance : MeasurableSpace P3 := ⊤
instance : BorelSpace P3 := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P3 := ⟨fun _ => trivial⟩
instance : MeasurableMul P3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (⊥ : Subgroup P3) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (⊥ : Subgroup P3) := ⟨fun s => s.toFinite.measurableSet⟩
instance : MeasurableMul (⊥ : Subgroup P3) := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance : Fintype (Quotient (QuotientGroup.rightRel (⊥ : Subgroup P3))) := Fintype.ofFinite _
instance : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel (⊥ : Subgroup P3))) :=
  ⟨fun s => MeasurableSet.of_discrete (s := Quotient.mk _ ⁻¹' s)⟩

/-- With `G_γ = ⊥`, the quotient `⊥ \ S₃` is `S₃` itself, through `Quotient.out`. -/
theorem bijective_out_rightRel_bot :
    Function.Bijective (Quotient.out : Quotient (QuotientGroup.rightRel (⊥ : Subgroup P3)) → P3) :=
  ⟨Quotient.out_injective, fun x => ⟨Quotient.mk _ x, by
    have h := Quotient.mk_out (s := QuotientGroup.rightRel (⊥ : Subgroup P3)) x
    rw [QuotientGroup.rightRel_apply, Subgroup.mem_bot, mul_inv_eq_one] at h
    exact h.symm⟩⟩

theorem integral_count_out_bot (φ : P3 → ℂ) :
    ∫ q : Quotient (QuotientGroup.rightRel (⊥ : Subgroup P3)), φ q.out ∂count = ∑ x, φ x := by
  rw [integral_count_fin]
  exact Fintype.sum_bijective _ bijective_out_rightRel_bot _ _ fun _ => rfl

/-- `G_γ = ⊥` in `S₃`: `dh`, `dt` and `dh/dt` counting measures. -/
def haarDataBot : QuotientHaarData P3 ⊥ where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P3
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := count
  weil φ _ _ := by
    have h (q : Quotient (QuotientGroup.rightRel (⊥ : Subgroup P3))) :
        ∫ t : (⊥ : Subgroup P3), φ (t * q.out) ∂count = φ q.out := by
      rw [integral_count_fin, Fintype.sum_unique,
        Subsingleton.elim (default : (⊥ : Subgroup P3)) 1, OneMemClass.coe_one, one_mul]
    simp_rw [h]
    rw [integral_count_fin, integral_count_out_bot]

/-- For `G_γ = ⊥` in `S₃` the orbital integral (conjugation action) at `γ` is `∑_x f(x⁻¹γx)`. -/
theorem orbitalIntegral_haarDataBot (γ : P3) (f : P3 → ℂ) :
    (letI : MulAction P3 P3 := MulAction.compHom P3 MulAut.conj;
      haarDataBot.orbitalIntegral γ f) = ∑ x, f (x⁻¹ * γ * x) := by
  simp only [QuotientHaarData.orbitalIntegral, haarDataBot, MulAction.compHom_smul_def,
    MulAut.smul_def, MulAut.conj_apply, inv_inv]
  exact integral_count_out_bot fun x => f (x⁻¹ * γ * x)

/-- `f₀ = 1_{(0 1)} − 1_{(0 2)}` on `S₃`. -/
def fSwap : (⊤ : Submodule ℂ (P3 → ℂ)) :=
  ⟨fun x => (if x = Equiv.swap 0 1 then 1 else 0) - (if x = Equiv.swap 0 2 then 1 else 0), trivial⟩

/-- Two transpositions of `S₃` are conjugate to `γ` by equally many `x`. -/
theorem card_conj_swap (γ : P3) :
    (Finset.univ.filter fun x : P3 => x⁻¹ * γ * x = Equiv.swap 0 1).card =
      (Finset.univ.filter fun x : P3 => x⁻¹ * γ * x = Equiv.swap 0 2).card := by
  revert γ
  decide

/-- The evaluation `f ↦ f(γ)` on all functions of `S₃`. -/
def ev3 (γ : P3) : Module.Dual ℂ (⊤ : Submodule ℂ (P3 → ℂ)) :=
  (LinearMap.proj γ).comp (⊤ : Submodule ℂ (P3 → ℂ)).subtype

/-- For `M = G` on `S₂`, `J_G(1, 3·1_{1}) = |4|^{1/2} · 3 = 6` (`D(γ) = 4`). -/
theorem equivariantWeightedOrbitalIntegral_perm :
    equivariantWeightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (⊤ : Subgroup P) ⊥ (fun _ => ⊥)
      (1 : (⊤ : Subgroup P) →* Multiplicative ℝ) haarDataTop 4 1 ⊤ f3 = 6 := by
  unfold equivariantWeightedOrbitalIntegral leviWeightedOrbitalIntegral
  simp only [weightFunction_rankZero, mul_one, haarDataTop, integral_dirac, sqrt_four_rpow, f3,
    inv_mul_cancel, ↓reduceIte]
  norm_num

/-- For `M = G`, `J_G(γ, f) = |D(γ)|^{1/2} ∫_{G_γ\G} f(x⁻¹γx) dx`, the normalised orbital
integral. -/
theorem equivariantWeightedOrbitalIntegral_rankZero {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (Mₗ K : Subgroup G) (U : Unit → Subgroup G)
    (H : Mₗ →* Multiplicative ℝ) {Gγ : Subgroup G} (dx : QuotientHaarData G Gγ) (D : ℝ) (γ : G)
    (𝓗 : Submodule ℂ (G → ℂ)) (f : 𝓗) :
    equivariantWeightedOrbitalIntegral (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) Mₗ K U H dx D γ 𝓗 f =
      ((Real.sqrt |D| : ℝ) : ℂ) * ∫ q, (f : G → ℂ) (q.out⁻¹ * γ * q.out) ∂dx.quot := by
  unfold equivariantWeightedOrbitalIntegral leviWeightedOrbitalIntegral
  simp only [weightFunction_rankZero, mul_one, Real.sqrt_eq_rpow]

/-- On `S₂` (`G_γ = G`, unit mass on `G_γ \ G`) `D_orb` is the span of the evaluations `f ↦ f(γ)`:
the orbital integral at `γ` is evaluation at `γ`. -/
theorem equivariantOrbitalDistributions_perm :
    equivariantOrbitalDistributions (⊤ : Submodule ℂ (P → ℂ)) (Gγ := fun _ => ⊤)
      (fun _ => haarDataTop) = Submodule.span ℂ (Set.range ev) := by
  unfold equivariantOrbitalDistributions
  congr 1
  have key : ∀ (γ : P) (f : (⊤ : Submodule ℂ (P → ℂ))),
      (letI : MulAction P P := MulAction.compHom P MulAut.conj;
        haarDataTop.orbitalIntegral γ (f : P → ℂ)) = ev γ f := by
    intro γ f
    simp only [QuotientHaarData.orbitalIntegral, haarDataTop, integral_dirac,
      MulAction.compHom_smul_def, MulAut.smul_def, MulAut.conj_apply, inv_inv, ev,
      LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.coe_proj,
      Function.eval]
    rw [perm_comm _ γ, mul_assoc, inv_mul_cancel, mul_one]
  ext T
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ, LinearMap.ext fun f => by rw [h f, key]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨γ, fun f => (key γ f).symm⟩

/-- Evaluation at the transposition lies in `D_orb` on `S₂`. -/
theorem ev_swap_mem_equivariantOrbitalDistributions :
    ev (Equiv.swap 0 1) ∈ equivariantOrbitalDistributions (⊤ : Submodule ℂ (P → ℂ))
      (Gγ := fun _ => ⊤) (fun _ => haarDataTop) := by
  rw [equivariantOrbitalDistributions_perm]
  exact Submodule.subset_span ⟨_, rfl⟩

/-- Non-instance: `D_orb` is not all of `𝓗^*`: every `T ∈ D_orb` vanishes on an `f₀` on which all
orbital integrals (conjugation action, `G_γ = Gγ γ` with quotient data `μ γ`) vanish. -/
theorem equivariantOrbitalDistributions_vanish {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (𝓗 : Submodule ℂ (G → ℂ)) {Gγ : G → Subgroup G}
    (μ : ∀ γ, QuotientHaarData G (Gγ γ)) (f₀ : 𝓗)
    (h : ∀ γ, (letI : MulAction G G := MulAction.compHom G MulAut.conj;
      (μ γ).orbitalIntegral γ f₀) = 0)
    (T : Module.Dual ℂ 𝓗) (hT : T ∈ equivariantOrbitalDistributions 𝓗 μ) : T f₀ = 0 := by
  induction hT using Submodule.span_induction with
  | mem x hx => obtain ⟨γ, hγ⟩ := hx; exact (hγ f₀).trans (h γ)
  | zero => exact LinearMap.zero_apply f₀
  | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- Non-instance on the nonabelian `S₃` (`G_γ = ⊥`, counting measures): evaluation at the
transposition `(0 1)` is not in `D_orb`, since it does not vanish on `1_{(0 1)} − 1_{(0 2)}`, which
every orbital integral kills. -/
theorem ev_swap_notMem_equivariantOrbitalDistributions :
    ev3 (Equiv.swap 0 1) ∉ equivariantOrbitalDistributions (⊤ : Submodule ℂ (P3 → ℂ))
      (Gγ := fun _ => ⊥) (fun _ => haarDataBot) := by
  intro hT
  have h0 := equivariantOrbitalDistributions_vanish _ _ fSwap (fun γ => by
    rw [orbitalIntegral_haarDataBot]
    simp only [fSwap, Finset.sum_sub_distrib, Finset.sum_boole, card_conj_swap, sub_self]) _ hT
  have hne : (Equiv.swap 0 1 : P3) ≠ Equiv.swap 0 2 := by decide
  simp only [ev3, fSwap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
    LinearMap.coe_proj, Function.eval, ↓reduceIte, hne, sub_zero] at h0
  exact one_ne_zero h0

/-- A toy Satake map: `c(π_b) = {±1}` on one place, with central character `b`. -/
def satToy (b : Bool) (_ : Unit) : ConjClasses ℤˣ := ConjClasses.mk (if b then -1 else 1)

/-- Central character `true` singles out `c = {−1}`. -/
theorem unramifiedFamilies_mem :
    (fun _ => ConjClasses.mk (-1)) ∈ unramifiedFamilies satToy id true :=
  ⟨true, rfl, rfl⟩

/-- `c = {1}` comes from an unramified representation, but not one with central character
`true`. -/
theorem unramifiedFamilies_notMem :
    (fun _ => ConjClasses.mk 1) ∉ unramifiedFamilies satToy id true := by
  rintro ⟨b, hb, h⟩
  simp only [mem_preimage, id_eq, mem_singleton_iff] at hb
  subst hb
  have h1 := ConjClasses.mk_eq_mk_iff_isConj.1 (congrFun h ())
  rw [isConj_iff_eq] at h1
  exact absurd h1 (by decide)

/-- The central twists `z(n) = n ∈ ℤ = Z(^L M)` (`^L M = ℤ`, written multiplicatively). -/
def zToy (_ : Unit) (n : ℤ) : Subgroup.center (Multiplicative ℤ) :=
  ⟨Multiplicative.ofAdd n, Subgroup.mem_center_iff.2 fun g => mul_comm g _⟩

/-- `c_λ = z(λ) c`: twisting `c = {1}` by `λ = 2` gives `{3}`. -/
theorem unramifiedTwist_toy :
    unramifiedTwist zToy (fun _ => ConjClasses.mk (Multiplicative.ofAdd 1)) 2 () =
      ConjClasses.mk (Multiplicative.ofAdd 3) := rfl

/-- The twist is Mathlib's `Quotient.map'` of multiplication by `z(λ) = 2` on classes. -/
theorem unramifiedTwist_eq_map' :
    unramifiedTwist zToy (fun _ => ConjClasses.mk (Multiplicative.ofAdd 1)) 2 () =
      Quotient.map' (s₁ := IsConj.setoid _) (s₂ := IsConj.setoid _)
        (fun g : Multiplicative ℤ => Multiplicative.ofAdd 2 * g)
        (fun a b (h : IsConj a b) => (isConj_iff_eq.1 h) ▸ IsConj.refl _)
        (ConjClasses.mk (Multiplicative.ofAdd 1)) := rfl

/-- On representatives, `c_{v,λ}` is the class of `z_v(λ) g` for `c_v` the class of `g`. -/
theorem unramifiedTwist_mk {LM P' Λ : Type*} [Group LM] (z : P' → Λ → Subgroup.center LM)
    (c : P' → ConjClasses LM) (ν : Λ) (v : P') (g : LM) (hg : c v = ConjClasses.mk g) :
    unramifiedTwist z c ν v = ConjClasses.mk ((z v ν : LM) * g) := by
  simp only [unramifiedTwist, hg]
  rfl

/-- Degenerate: twisting by the identity central element is the identity, `c_0 = c`. -/
theorem unramifiedTwist_one {LM P' Λ : Type*} [Group LM] (c : P' → ConjClasses LM) (l : Λ) :
    unramifiedTwist (fun (_ : P') (_ : Λ) => (1 : Subgroup.center LM)) c l = c := by
  funext v
  unfold unramifiedTwist
  generalize c v = x
  induction x using Quotient.inductionOn
  simp
  rfl

/-- If `λ ↦ z v λ` is additive then `(c_λ)_μ = c_{λ+μ}`. -/
theorem unramifiedTwist_add {LM P' Λ : Type*} [Group LM] [Add Λ]
    (z : P' → Λ → Subgroup.center LM) (hz : ∀ v l m, z v (l + m) = z v l * z v m)
    (c : P' → ConjClasses LM) (l m : Λ) :
    unramifiedTwist z (unramifiedTwist z c l) m = unramifiedTwist z c (l + m) := by
  funext v
  unfold unramifiedTwist
  generalize c v = x
  induction x using Quotient.inductionOn with
  | h a =>
    show Quotient.mk'' (↑(z v m) * (↑(z v l) * a)) = Quotient.mk'' (↑(z v (l + m)) * a)
    rw [hz, Subgroup.coe_mul, ← mul_assoc, (Subgroup.mem_center_iff.mp (z v l).2 (z v m))]

/-- `2 ∈ Π_disc` for `π × c = π + c` and `Π_{t,disc} = {5}` (take `c = 3`). -/
theorem discreteLocalComponents_mem :
    (2 : ℕ) ∈ discreteLocalComponents (fun π c : ℕ => π + c) {5} :=
  ⟨3, rfl⟩

/-- `2 ∉ Π_disc` for `π × c = π c` and `Π_{t,disc} = {5}` (`5` is odd). -/
theorem discreteLocalComponents_notMem :
    (2 : ℕ) ∉ discreteLocalComponents (fun π c : ℕ => π * c) {5} := by
  rintro ⟨c, hc⟩
  simp only [mem_singleton_iff] at hc
  omega

/-- For the trivial representation of `^L M = 1` and `q_p = p` over all primes,
`L(s, c, ρ) = ∏_p (1 − p^{−s})⁻¹ = ζ(s)` for `Re s > 1`. -/
theorem unramifiedLFunction_trivial_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    unramifiedLFunction (charRep (1 : Unit →* ℂ)) (fun p : Nat.Primes => (p : ℕ))
      (fun _ => ConjClasses.mk ()) s = riemannZeta s := by
  rw [← riemannZeta_eulerProduct_tprod hs]
  refine tprod_congr fun p => ?_
  change (LinearMap.det (1 - (((p : ℕ) : ℂ) ^ (-s)) • charRep 1 ()))⁻¹ = _
  rw [charRep_apply, det_one_sub_smul_id, MonoidHom.one_apply, mul_one]

/-- For the sign character of `^L M = ℤˣ`, one place with `q = 2`, `c = {−1}`, `s = 1`:
`L = (1 + 2⁻¹)⁻¹ = 2/3`. -/
theorem unramifiedLFunction_sign :
    unramifiedLFunction (charRep signChar) (fun _ : Unit => 2) (fun _ => ConjClasses.mk (-1)) 1 =
      2 / 3 := by
  rw [unramifiedLFunction, tprod_fintype, Fintype.prod_unique]
  change (LinearMap.det (1 - (((2 : ℕ) : ℂ) ^ (-1 : ℂ)) • charRep signChar (-1)))⁻¹ = _
  rw [charRep_apply, det_one_sub_smul_id, Complex.cpow_neg_one]
  simp [signChar]
  norm_num

/-- Toy L-functions: `L(0, c_λ, ρ_{B|B̄}) = 1 + λ`, all others `1`. -/
def LToy (b : Bool) (ν : Unit → ℂ) (s : ℂ) : ℂ := if b ∧ s = 0 then 1 + ν () else 1

/-- For `r_{B|B̄}(c_λ) = 1 + λ`, `r_{B̄|B} = 1`:
`r_M^G(c_0) = lim ((1 + iν/2)/(iν) − 1/(iν)) = 1/2`. -/
theorem unramifiedSpectralFactor_rankOne :
    unramifiedSpectralFactor volume LinearMap.id rankOneCoroot LToy (fun _ : Unit => (1 : ℝ)) 0 =
      1 / 2 := by
  unfold unramifiedSpectralFactor gmFamilyValue
  refine limUnder_nhdsWithin_of_eqOn (g := fun _ => 1 / 2) (Metric.mem_closure_iff.2 fun ε hε =>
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
    simp only [Representation.unramifiedGMFamily, Representation.unramifiedNormalizingFactor,
      LToy, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, zero_add, add_zero, inv_one, mul_one, one_mul, and_true, one_ne_zero,
      and_false]
    field_simp
    ring

/-- For `M = G` (`𝒫(G) = {G}`, `θ_G = 1`), `r_G^G(c_λ) = r_{G|G}(c_λ)⁻¹ r_{G|G}(c_λ) = 1`. -/
theorem unramifiedSpectralFactor_rankZero (ν : Unit → ℂ) :
    unramifiedSpectralFactor (volume : Measure (Fin 0 → ℝ)) 0
      (fun (_ : Unit) (i : Fin 0) => i.elim0) (fun _ _ s => s + 1) (fun _ : Unit => (1 : ℝ)) ν =
      1 := by
  unfold unramifiedSpectralFactor gmFamilyValue
  refine limUnder_nhdsWithin_of_eqOn (g := fun _ => 1)
    (subset_closure (by rw [Set.mem_ofPred_eq]; intro p; rw [theta_empty]; exact one_ne_zero))
    continuousAt_const fun ν' _ => ?_
  rw [Fintype.sum_unique, theta_empty]
  norm_num [Representation.unramifiedGMFamily, Representation.unramifiedNormalizingFactor]

/-- The two characters `x⁻¹` (on the Lie algebra of the unipotent radical for `B|B̄`) and `x` (for
`B̄|B`) of the dual torus `ℂˣ` of `SL(2)`. -/
def rootChar (b : Bool) : ℂˣ →* ℂ :=
  if b then (Units.coeHom ℂ).comp invMonoidHom else Units.coeHom ℂ

/-- The twist `p ^ (-ν)` in `ℂˣ`. -/
def zPadic (p : ℕ) (_ : Unit) (ν : Unit → ℂ) : Subgroup.center ℂˣ :=
  ⟨Units.mk0 (Complex.exp (-(Complex.log p * ν ()))) (Complex.exp_ne_zero _),
    Subgroup.mem_center_iff.2 fun g => mul_comm g _⟩

/-- For `SL(2, ℚ_p)` and the twists `c_ν` of `c = 1`, `L(s, c_ν, ρ_{B̄|B}) = (1 − p^{−s−ν})⁻¹` and
`L(s, c_ν, ρ_{B|B̄}) = (1 − p^{−s+ν})⁻¹`. -/
theorem unramifiedLFunction_padic {p : ℕ} (hp : p.Prime) (b : Bool) (ν : Unit → ℂ) (s : ℂ) :
    unramifiedLFunction (charRep (rootChar b)) (fun _ : Unit => p)
      (unramifiedTwist (zPadic p) (fun _ => ConjClasses.mk 1) ν) s =
      (1 - (p : ℂ) ^ (-s + if b then ν () else -ν ()))⁻¹ := by
  have hp0 : (p : ℂ) ≠ 0 := mod_cast hp.ne_zero
  rw [unramifiedLFunction, tprod_fintype, Fintype.prod_unique]
  change (LinearMap.det (1 - ((p : ℂ) ^ (-s)) •
    charRep (rootChar b) ((zPadic p () ν : ℂˣ) * 1)))⁻¹ = _
  rw [charRep_apply, det_one_sub_smul_id, mul_one, Complex.cpow_add _ _ hp0]
  congr 3
  cases b
  · simp [rootChar, zPadic, Complex.cpow_def_of_ne_zero hp0]
  · simp [rootChar, zPadic, Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_neg]

/-- Real example: for `SL(2)`, its torus `M` and the twists `c_ν` of `c = 1` at one prime `p`,
`r_M^G(c_ν) = −½ (log p) (1 − p⁻²) / ((1 − p^{ν−1}) (1 − p^{−ν−1}))`. -/
theorem unramifiedSpectralFactor_padic {p : ℕ} (hp : p.Prime) {ν : ℂ} (h0 : (p : ℂ) ^ ν ≠ 1)
    (h1 : (p : ℂ) ^ (ν - 1) ≠ 1) (h2 : (p : ℂ) ^ (-ν - 1) ≠ 1) :
    unramifiedSpectralFactor volume LinearMap.id rankOneCoroot
      (fun b ν' => unramifiedLFunction (charRep (rootChar b)) (fun _ : Unit => p)
        (unramifiedTwist (zPadic p) (fun _ => ConjClasses.mk 1) ν'))
      (fun _ : Unit => (1 : ℝ)) (fun _ => ν) =
      -(Complex.log p / 2 * ((1 - (p : ℂ)⁻¹ ^ 2) /
        ((1 - (p : ℂ) ^ (ν - 1)) * (1 - (p : ℂ) ^ (-ν - 1))))) := by
  have hp0 : (p : ℂ) ≠ 0 := mod_cast hp.ne_zero
  have h0' : (p : ℂ) ^ (-ν) ≠ 1 := by rwa [Complex.cpow_neg, ne_eq, inv_eq_one]
  have ht := ComplementaryLemmas.hasDerivAt_eulerQuotient hp.ne_zero (1 / 2) (1 / 2) h0 h1
  have hf := ComplementaryLemmas.hasDerivAt_eulerQuotient hp.ne_zero (-1 / 2) (-1 / 2) h0' h2
  have hne {a b : ℂ} (ha : (p : ℂ) ^ a ≠ 1) (hb : (p : ℂ) ^ b ≠ 1) :
      (1 - (p : ℂ) ^ a)⁻¹ * (1 - (p : ℂ) ^ b) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (sub_ne_zero.2 ha.symm)) (sub_ne_zero.2 hb.symm)
  have h := ComplementaryLemmas.gmFamilyValue_rankOne (Δ := rankOneCoroot) rfl rfl
    (g := fun b w => if b
      then ((1 - (p : ℂ) ^ ν)⁻¹ * (1 - (p : ℂ) ^ (ν - 1)))⁻¹ *
        ((1 - (p : ℂ) ^ (ν + 1 / 2 * w))⁻¹ * (1 - (p : ℂ) ^ (ν - 1 + 1 / 2 * w)))
      else ((1 - (p : ℂ) ^ (-ν))⁻¹ * (1 - (p : ℂ) ^ (-ν - 1)))⁻¹ *
        ((1 - (p : ℂ) ^ (-ν + -1 / 2 * w))⁻¹ * (1 - (p : ℂ) ^ (-ν - 1 + -1 / 2 * w))))
    (fun b => by
      cases b
      · exact hf.differentiableAt
      · exact ht.differentiableAt)
    (by simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, inv_mul_cancel₀ (hne h0 h1),
      inv_mul_cancel₀ (hne h0' h2)])
  simp only [↓reduceIte, Bool.false_eq_true, ht.deriv, hf.deriv] at h
  have hfam : (fun (b : Bool) (ν' : ℝ →L[ℝ] ℝ) => Representation.unramifiedGMFamily
      (fun b ν' => unramifiedLFunction (charRep (rootChar b)) (fun _ : Unit => p)
        (unramifiedTwist (zPadic p) (fun _ => ConjClasses.mk 1) ν')) b (fun _ : Unit => ν)
      fun _ => Complex.I * ν' 1) = fun b ν' => if b
      then ((1 - (p : ℂ) ^ ν)⁻¹ * (1 - (p : ℂ) ^ (ν - 1)))⁻¹ *
        ((1 - (p : ℂ) ^ (ν + 1 / 2 * (Complex.I * ν' 1)))⁻¹ *
          (1 - (p : ℂ) ^ (ν - 1 + 1 / 2 * (Complex.I * ν' 1))))
      else ((1 - (p : ℂ) ^ (-ν))⁻¹ * (1 - (p : ℂ) ^ (-ν - 1)))⁻¹ *
        ((1 - (p : ℂ) ^ (-ν + -1 / 2 * (Complex.I * ν' 1)))⁻¹ *
          (1 - (p : ℂ) ^ (-ν - 1 + -1 / 2 * (Complex.I * ν' 1)))) := by
    funext b ν'
    simp only [Representation.unramifiedGMFamily, Representation.unramifiedNormalizingFactor,
      unramifiedLFunction_padic hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, inv_inv]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      ring_nf
    · simp only [↓reduceIte]
      ring_nf
  rw [unramifiedSpectralFactor, hfam, h]
  have hz : (p : ℂ) ^ (ν - 1) = (p : ℂ) ^ ν * (p : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hp0, Complex.cpow_one, div_eq_mul_inv]
  have hz' : (p : ℂ) ^ (-ν - 1) = ((p : ℂ) ^ ν)⁻¹ * (p : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hp0, Complex.cpow_one, div_eq_mul_inv, Complex.cpow_neg]
  have hz0 : (p : ℂ) ^ ν ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hp0]
  rw [hz] at h1 ⊢
  rw [hz'] at h2 ⊢
  rw [Complex.cpow_neg] at h0' ⊢
  generalize (p : ℂ) ^ ν = z at *
  generalize (p : ℂ)⁻¹ = q at *
  have e0 := sub_ne_zero.2 h0.symm
  have e0' := sub_ne_zero.2 h0'.symm
  have e1 := sub_ne_zero.2 h1.symm
  have e2 := sub_ne_zero.2 h2.symm
  have e3 : z - 1 ≠ 0 := sub_ne_zero.2 h0
  have e4 : z - q ≠ 0 := fun h => e2 (by rw [← sub_eq_zero.1 h, inv_mul_cancel₀ hz0, sub_self])
  have e5 : 1 - z⁻¹ = (z - 1) / z := by field_simp
  have e6 : 1 - z⁻¹ * q = (z - q) / z := by field_simp
  rw [e5, e6]
  field_simp
  ring

/-- `GL(2)` (`true`, `|W_0^G| = 2`) and `M₀` (`false`, `|W_0^{M₀}| = 1`), `π_G = π`, `π_{M₀} = 2π`,
`π × c = π + c`, `a_disc = id`, `r(c) = [c]`: `a^G(1) = (2/2)(1 + 1) + (1/2)(2 + 1) = 7/2`. -/
theorem spectralCoefficient_toy :
    spectralCoefficient (fun b : Bool => if b then 2 else 1) 2
      (fun b (π : ℕ) => if b then π else 2 * π)
      (fun _ (x : ℕ) (c : Bool) => x + if c then 1 else 0) (fun _ (y : ℕ) => (y : ℂ))
      (fun _ (c : Bool) => if c then 1 else 0) 1 = 7 / 2 := by
  simp only [spectralCoefficient, geometricCoefficient, finsum_eq_sum_of_fintype, Fintype.sum_bool]
  norm_num

/-- A torus (`ℒ = {G}`, `|W_0^G| = 1`) with one family `c`: `a^G(π) = a_disc(π × c) r(c)`. -/
theorem spectralCoefficient_torus {Ω X Y : Type*} (res : Ω → X) (times : X → Unit → Y)
    (aDisc : Y → ℂ) (r : Unit → ℂ) (π : Ω) :
    spectralCoefficient (ℒ := Unit) (fun _ => 1) 1 (fun _ => res) (fun _ => times)
      (fun _ => aDisc) (fun _ => r) π = aDisc (times (res π) ()) * r () := by
  simp [spectralCoefficient, geometricCoefficient, finsum_eq_sum_of_fintype]

end TraceFormula.UnramifiedSpectralSanity

