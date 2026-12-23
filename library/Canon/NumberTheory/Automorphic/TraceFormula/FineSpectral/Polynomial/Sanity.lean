import Canon.NumberTheory.Automorphic.TraceFormula.FineSpectral.Polynomial

noncomputable section

open MeasureTheory Filter Topology TraceFormula AutomorphicForm Real
open scoped ENNReal Manifold

namespace PolynomialSanity

/-- Singletons of `ℤˣ` are measurable (for the σ-algebra pulled back from `ℤ`). -/
instance : MeasurableSingletonClass ℤˣ :=
  ⟨fun u => MeasurableSpace.measurableSet_comap.2
    ⟨{(u : ℤ)}, measurableSet_singleton _, by
      ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact Units.val_inj⟩⟩

/-- The linear form `x ↦ x`, `ℝ → ℂ`. -/
def lin1 : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight LinearMap.id 1

theorem lin1_apply (x : ℝ) : lin1 x = x := by simp [lin1]

theorem unitsInt_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := by decide

/-- `ℤˣ` (discrete) as a `0`-dimensional manifold, modelled on `Fin 0 → ℝ`. -/
instance : ChartedSpace (Fin 0 → ℝ) ℤˣ := ChartedSpace.ofDiscreteTopology

/-- The Hecke algebra of `G(F_∞) = ℤˣ`, with `K_∞ = 1`. -/
abbrev Hinf : Submodule ℂ (ℤˣ → ℂ) := archimedeanHeckeAlgebra 𝓘(ℝ, Fin 0 → ℝ) ℤˣ ⊥

/-- Every function on `ℤˣ` lies in the Hecke algebra. -/
theorem mem_Hinf (g : ℤˣ → ℂ) : g ∈ Hinf :=
  ⟨⟨contMDiff_of_discreteTopology, (Set.toFinite _).isCompact⟩,
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)⟩

/-- The characters of `ℤˣ`: trivial (`false`) and sign (`true`). -/
def chi (b : Bool) (x : ℤˣ) : ℂ := if b then ((x : ℤ) : ℂ) else 1

/-- `π_b(g) = ĝ(χ_b) = Σ_x g(x) χ_b(x)`, acting on `ℂ` by scalars. -/
def charRep (b : Bool) : Hinf →ₗ[ℂ] Module.End ℂ ℂ where
  toFun g := (g.1 1 * chi b 1 + g.1 (-1) * chi b (-1)) • LinearMap.id
  map_add' g g' := by
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, ← add_smul]; congr 1; ring
  map_smul' a g := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul]
    congr 1; ring

theorem charRep_apply (b : Bool) (g : Hinf) :
    charRep b g = (g.1 1 * chi b 1 + g.1 (-1) * chi b (-1)) • LinearMap.id := rfl

/-- The two characters tell the functions on `ℤˣ` apart. -/
theorem charRep_separating (g : Hinf) (h : ∀ b, charRep b g = 0) : g = 0 := by
  have h1 := LinearMap.congr_fun (h false) 1
  have h2 := LinearMap.congr_fun (h true) 1
  simp only [charRep_apply, chi, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
    LinearMap.zero_apply] at h1 h2
  norm_num at h1 h2
  have h3 : g.1 1 = 0 := by linear_combination (h1 + h2) / 2
  have h4 : g.1 (-1) = 0 := by linear_combination (h1 - h2) / 2
  refine Subtype.ext (funext fun x => ?_)
  rcases Int.units_eq_one_or x with rfl | rfl
  · exact h3
  · exact h4

/-- The Fourier multiplier `g ↦ 2⁻¹ Σ_b c_b ĝ(χ_b) χ_b` on functions on `ℤˣ`. -/
def fourierMult (c : Bool → ℂ) : (ℤˣ → ℂ) →ₗ[ℂ] ℤˣ → ℂ where
  toFun g y := 2⁻¹ * ∑ b : Bool, c b * (g 1 * chi b 1 + g (-1) * chi b (-1)) * chi b y
  map_add' g g' := by funext y; simp only [Pi.add_apply]; simp only [Fintype.sum_bool]; ring
  map_smul' a g := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [Fintype.sum_bool]; ring

/-- The multiplier for `α̂` on `ℤˣ`, whatever the infinitesimal characters `ν` and `α̂` are. -/
def twoCharMultiplier {N : Type*} (ν : Bool → N) (αHat : N → ℂ) :
    ArchimedeanMultiplier 𝓘(ℝ, Fin 0 → ℝ) ⊥ charRep charRep_separating ν αHat where
  toLinearMap := (fourierMult fun b => αHat (ν b)).restrict fun g _ => mem_Hinf _
  spectral b g := by
    rw [charRep_apply, charRep_apply, smul_smul]
    congr 1
    cases b <;> simp [fourierMult, chi, LinearMap.restrict_apply] <;> ring

/-- The two-character multiplier with `α̂(ν(trivial)) = 1 ≠ 3 = α̂(ν(sign))`. -/
def signMultiplier : ArchimedeanMultiplier 𝓘(ℝ, Fin 0 → ℝ) ⊥ charRep charRep_separating
    (fun b => b) (fun b => if b then 3 else 1) :=
  twoCharMultiplier _ _

/-- `f = 1_{1} ⊗ 1` on `G(𝔸) = ℤˣ × Unit`. -/
def deltaOne : ℤˣ × Unit → ℂ := fun z => if z.1 = 1 then 1 else 0

/-- Every function on `ℤˣ × Unit` lies in `H(G(𝔸))` (the group is finite and discrete). -/
theorem mem_adelicHeckeAlgebra (f : ℤˣ × Unit → ℂ) :
    f ∈ adelicHeckeAlgebra 𝓘(ℝ, Fin 0 → ℝ) (⊥ : Subgroup ℤˣ) (⊥ : Subgroup Unit) :=
  ⟨⟨(Set.toFinite _).isCompact, fun _ => contMDiff_of_discreteTopology, Set.univ, univ_mem,
    fun _ _ _ _ => rfl⟩, FiniteDimensional.span_of_finite ℂ (Set.finite_range _)⟩

/-- `1_{1} ⊗ 1` as an element of `H(G(𝔸))`. -/
def heckeDeltaOne : adelicHeckeAlgebra 𝓘(ℝ, Fin 0 → ℝ) (⊥ : Subgroup ℤˣ) (⊥ : Subgroup Unit) :=
  ⟨deltaOne, mem_adelicHeckeAlgebra _⟩

/-- The simple root `T ↦ T` of `𝔞₀ = ℝ`. -/
def simpleRoot : Unit → ℝ →L[ℝ] ℝ := fun _ => ContinuousLinearMap.id ℝ ℝ

/-- In the one-point model (`G = Unit`, `Γ = ⊤`), `δ` on `N(F) \ N(𝔸)` is a constant-term
measure for every `N`. -/
theorem isConstantTermMeasure_unit :
    ∀ N ∈ ({⊤} : Set (Subgroup Unit)),
      IsConstantTermMeasure (⊤ : Subgroup Unit) N (Measure.dirac (Quotient.mk _ 1)) := by
  intro N _
  refine ⟨inferInstance, Measure.dirac_ne_zero, fun n s _ => ?_⟩
  congr 1
  ext x
  simp only [Set.mem_preimage]
  rw [Subsingleton.elim (quotientRightTranslate _ N n x) x]

/-- `α_H` is a probability measure. -/
theorem symmetrizedDirac_univ {W h : Type*} [Group W] [Fintype W] [MulAction W h]
    [MeasurableSpace h] (H : h) : symmetrizedDirac W H Set.univ = 1 := by
  simp only [symmetrizedDirac, Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- For `W = {±1}` on `ℝ`, `α_1({−1}) = 1/2`: the mass is spread over the orbit `{1, −1}`. -/
theorem symmetrizedDirac_neg_one : symmetrizedDirac ℤˣ (1 : ℝ) {-1} = 2⁻¹ := by
  simp only [symmetrizedDirac, Measure.smul_apply, UnitsInt.univ, Fintype.card_units_int,
    Finset.sum_pair unitsInt_one_ne_neg_one]
  norm_num [Measure.dirac_apply, Units.smul_def, Int.units_inv_eq_self]

/-- `α_0 = δ_0` for a linear action (so `f_{α_0} = f`). -/
theorem symmetrizedDirac_zero {W h : Type*} [Group W] [Fintype W] [AddMonoid h]
    [DistribMulAction W h] [MeasurableSpace h] :
    symmetrizedDirac W (0 : h) = Measure.dirac 0 := by
  simp only [symmetrizedDirac, smul_zero, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), one_smul]

/-- `∫ g dα_H = |W|⁻¹ Σ_s g(s⁻¹H)`; in particular `α̂_H(ν) = |W|⁻¹ Σ_s e^{ν(s⁻¹H)}`. -/
theorem integral_symmetrizedDirac {W h : Type*} [Group W] [Fintype W] [MulAction W h]
    [MeasurableSpace h] [MeasurableSingletonClass h] (H : h) (g : h → ℂ) :
    ∫ x, g x ∂symmetrizedDirac W H = (Fintype.card W : ℂ)⁻¹ * ∑ s : W, g (s⁻¹ • H) := by
  rw [symmetrizedDirac, integral_smul_measure,
    integral_finsetSum_measure (fun s _ => integrable_dirac enorm_lt_top)]
  simp [integral_dirac, Complex.real_smul]

section Multiplier

variable {E HE X Y Rep N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HE]
  {𝓜 : ModelWithCorners ℝ E HE} [Group X] [TopologicalSpace X] [ChartedSpace HE X] [Group Y]
  [TopologicalSpace Y] {K : Subgroup X} {L : Subgroup Y} {V : Rep → Type*}
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {R : ∀ p, archimedeanHeckeAlgebra 𝓜 X K →ₗ[ℂ] Module.End ℂ (V p)}
  {hR : ∀ g, (∀ p, R p g = 0) → g = 0} {ν : Rep → N} {αHat : N → ℂ}

/-- `α̂ = 1` belongs to `α = δ_0`, and the multiplier changes nothing: `g_α = g`. It fails if the
multiplier acts on all functions on the group. -/
theorem toLinearMap_of_eq_one (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat)
    (h : ∀ p, αHat (ν p) = 1) : m.toLinearMap = LinearMap.id :=
  LinearMap.ext fun g => sub_eq_zero.1 (hR _ fun p => by
    rw [map_sub, m.spectral, h, one_smul, LinearMap.id_apply, sub_self])

/-- Multipliers compose: `(g_β)_α` belongs to `α̂ β̂`. -/
theorem toLinearMap_comp {βHat : N → ℂ} (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat)
    (m' : ArchimedeanMultiplier 𝓜 K R hR ν βHat)
    (m'' : ArchimedeanMultiplier 𝓜 K R hR ν (αHat * βHat)) :
    m.toLinearMap ∘ₗ m'.toLinearMap = m''.toLinearMap :=
  LinearMap.ext fun g => sub_eq_zero.1 (hR _ fun p => by
    rw [map_sub, LinearMap.comp_apply, m.spectral, m'.spectral, m''.spectral, smul_smul,
      Pi.mul_apply, sub_self])

/-- For the characters of `ℤˣ`, and `α̂` equal to `1` on the trivial one and to `0` on the sign,
`g_α` is the mean of `g`. -/
theorem twoCharMultiplier_mean (g : Hinf) (x : ℤˣ) :
    ((twoCharMultiplier (fun b => b) fun b => if b then 0 else 1).toLinearMap g).1 x =
      (g.1 1 + g.1 (-1)) / 2 := by
  simp [twoCharMultiplier, fourierMult, chi, LinearMap.restrict_apply]
  ring

/-- A multiplier scales representations with one infinitesimal character alike: if both characters
of `ℤˣ` have the same, the operator of `signMultiplier` belongs to no `α̂`. -/
theorem not_multiplier_of_constant (αHat : Unit → ℂ)
    (m : ArchimedeanMultiplier 𝓘(ℝ, Fin 0 → ℝ) ⊥ charRep charRep_separating (fun _ => ()) αHat) :
    m.toLinearMap ≠ signMultiplier.toLinearMap := by
  intro h
  have key (b : Bool) (g : Hinf) :
      αHat () • charRep b g = (if b then 3 else 1 : ℂ) • charRep b g := by
    rw [← m.spectral b, h, signMultiplier.spectral b]
  have h1 := LinearMap.congr_fun (key false ⟨deltaOne ∘ fun x => (x, ()), mem_Hinf _⟩) 1
  have h2 := LinearMap.congr_fun (key true ⟨deltaOne ∘ fun x => (x, ()), mem_Hinf _⟩) 1
  simp [charRep_apply, chi, deltaOne] at h1 h2
  rw [h1] at h2
  norm_num at h2

/-- For `c false = 1 ≠ 3 = c true` and `f = 1_{1} ⊗ 1`: `f_α(−1, ·) = (c false − c true)/2 = −1`
(a scalar multiplier, or no multiplier, gives `0`). -/
theorem globalAction_signMultiplier :
    (signMultiplier.globalAction heckeDeltaOne).1 (-1, ()) = -1 := by
  change (signMultiplier.toLinearMap ⟨fun x => deltaOne (x, ()), _⟩).1 (-1) = -1
  simp [signMultiplier, twoCharMultiplier, fourierMult, chi, deltaOne, LinearMap.restrict_apply]
  norm_num

variable [T2Space X] [IsTopologicalGroup Y]

/-- On a pure tensor `f = g ⊗ k`, `f_α = g_α ⊗ k`: the action is `m ⊗ 1` on `G(F_∞) × G(𝔸^∞)`. -/
theorem globalAction_tensor (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat)
    (g : archimedeanHeckeAlgebra 𝓜 X K) (k : Y → ℂ)
    (hf : (fun z => g.1 z.1 * k z.2) ∈ adelicHeckeAlgebra 𝓜 K L) :
    (m.globalAction ⟨_, hf⟩).1 = fun z => (m.toLinearMap g).1 z.1 * k z.2 := by
  funext z
  have e : (⟨fun x => g.1 x * k z.2, adelicHeckeAlgebra.slice_mem hf z.2⟩ :
      archimedeanHeckeAlgebra 𝓜 X K) = k z.2 • g :=
    Subtype.ext (funext fun x => mul_comm _ _)
  change (m.toLinearMap ⟨fun x => g.1 x * k z.2, _⟩).1 z.1 = _
  rw [e, map_smul]
  exact mul_comm _ _

/-- `f_α` on `H(G)` is `F_α|A₁` for every extension `F ∈ H(G(𝔸))` of `f`. -/
theorem heckeAction_restrict (m : ArchimedeanMultiplier 𝓜 K R hR ν αHat) (A₁ : Subgroup (X × Y))
    (hA₁ : ∀ F : adelicHeckeAlgebra 𝓜 K L, adelicHeckeAlgebra.restrict 𝓜 K L A₁ F = 0 →
      adelicHeckeAlgebra.restrict 𝓜 K L A₁ (m.globalAction F) = 0)
    (F : adelicHeckeAlgebra 𝓜 K L) :
    m.heckeAction A₁ hA₁ ((adelicHeckeAlgebra.restrict 𝓜 K L A₁).rangeRestrict F) =
      (adelicHeckeAlgebra.restrict 𝓜 K L A₁).rangeRestrict (m.globalAction F) := by
  have h : (adelicHeckeAlgebra.restrict 𝓜 K L A₁).quotKerEquivRange.symm
      ((adelicHeckeAlgebra.restrict 𝓜 K L A₁).rangeRestrict F) = Submodule.Quotient.mk F := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [ArchimedeanMultiplier.heckeAction, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

omit [T2Space X] [IsTopologicalGroup Y] in
/-- The restrictions of the functions in `H(G(𝔸))` lie in the Hecke algebra of `G(𝔸)¹`. -/
theorem range_restrict_le (A₁ : Subgroup (X × Y)) :
    LinearMap.range (adelicHeckeAlgebra.restrict 𝓜 K L A₁) ≤
      heckeAlgebraNormOne 𝓜 X Y A₁ ((K.prod L).subgroupOf A₁) := by
  rintro _ ⟨F, rfl⟩
  refine ⟨Submodule.mem_map.2 ⟨F.1, F.2.1, rfl⟩, ?_⟩
  have := F.2.2
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.map
    (LinearMap.funLeft ℂ ℂ ((↑) : A₁ → X × Y)) (Submodule.span ℂ (Set.range
      fun k : K.prod L × K.prod L => fun x => F.1 (k.1 * x * k.2)))) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact Submodule.mem_map.2 ⟨_, Submodule.subset_span ⟨(⟨k.1, k.1.2⟩, ⟨k.2, k.2.2⟩), rfl⟩, rfl⟩

/-- For `W = {±1}` on `ℝ`, `ν(trivial) = id`, `ν(sign) = 0` and `J f = f(1)`, the function
`f = 1_{1} ⊗ 1` has `p^T(H,f) = (cosh(H) + 1)/2`. -/
theorem diracMultiplierTerm_sample (H : ℝ) :
    diracMultiplierTerm (L := (⊥ : Subgroup Unit)) ℤˣ
      (fun _ => twoCharMultiplier (fun b => if b then 0 else lin1) _)
      (fun F => F.1 (1, ())) H heckeDeltaOne = (Complex.cosh H + 1) / 2 := by
  change ((twoCharMultiplier (fun b => if b then 0 else lin1)
    fun l => ∫ x, Complex.exp (l x) ∂symmetrizedDirac ℤˣ H).toLinearMap
      ⟨fun x => deltaOne (x, ()), mem_Hinf _⟩).1 1 = _
  simp only [twoCharMultiplier, LinearMap.restrict_apply, fourierMult, LinearMap.coe_mk,
    AddHom.coe_mk, Fintype.sum_bool, integral_symmetrizedDirac, Fintype.card_units_int,
    UnitsInt.univ, Finset.sum_pair unitsInt_one_ne_neg_one]
  simp [chi, deltaOne, lin1_apply, Units.smul_def, Complex.cosh]
  ring

/-- `p^T(0,f) = J^T_χ(f)`, as `α_0 = δ_0`. -/
theorem diracMultiplierTerm_zero {W h : Type*} [Group W] [Fintype W] [AddCommGroup h]
    [Module ℝ h] [DistribMulAction W h] [MeasurableSpace h] [MeasurableSingletonClass h]
    {ν : Rep → h →ₗ[ℝ] ℂ} (m : ∀ H : h, ArchimedeanMultiplier 𝓜 K R hR ν
      (fun l => ∫ x, Complex.exp (l x) ∂symmetrizedDirac W H))
    (J : adelicHeckeAlgebra 𝓜 K L → ℂ) (f : adelicHeckeAlgebra 𝓜 K L) :
    diracMultiplierTerm W m J 0 f = J f := by
  have hm := toLinearMap_of_eq_one (m 0) fun p => by
    simp [symmetrizedDirac_zero, integral_dirac]
  have hf : (m 0).globalAction f = f := Subtype.ext (funext fun z => by
    change ((m 0).toLinearMap ⟨fun x => f.1 (x, z.2), _⟩).1 z.1 = _
    rw [hm]
    rfl)
  rw [diracMultiplierTerm, hf]

end Multiplier

/-- A function vanishing on `T ≥ 0` is `∼ 0` in the cones of `𝔞₀ = ℝ` (all inside `T ≥ 0`). -/
theorem coneAsymptotic_halfLine :
    ConeAsymptoticEquivalent simpleRoot (fun T => if 0 ≤ T then 0 else 1) 0 := by
  intro r hr
  refine tendsto_const_nhds.congr' ?_
  rw [EventuallyEq, eventually_inf_principal]
  refine Eventually.of_forall fun T hT => ?_
  have h0 : 0 ≤ T := (mul_nonneg hr.le (norm_nonneg T)).trans (by simpa [simpleRoot] using hT ())
  simp [h0]

/-- The constant `1` is not `∼ 0`: the cone `𝔞^1_{P₀} = [0, ∞)` is unbounded. -/
theorem not_coneAsymptotic_one : ¬ ConeAsymptoticEquivalent simpleRoot (fun _ => 1) 0 := by
  intro h
  have : (Bornology.cobounded ℝ ⊓ 𝓟 {T : ℝ | ∀ i, 1 * ‖T‖ ≤ simpleRoot i T}).NeBot := by
    refine NeBot.mono (f := atTop) inferInstance (le_inf IsOrderBornology.atTop_le_cobounded ?_)
    rw [le_principal_iff]
    exact mem_of_superset (Ici_mem_atTop 0) fun T (hT : 0 ≤ T) i => by
      simp [simpleRoot, abs_of_nonneg hT]
  have h1 := h 1 one_pos
  simp only [sub_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- `Δ₀ = ∅`: every cone `𝔞^r_{P₀}` is all of `𝔞₀`, so `a ∼ b` is `a − b → 0` as `T → ∞`. -/
theorem coneAsymptotic_empty {𝔞 : Type*} [NormedAddCommGroup 𝔞] [NormedSpace ℝ 𝔞]
    (α : Empty → 𝔞 →L[ℝ] ℝ) (a b : 𝔞 → ℂ) :
    ConeAsymptoticEquivalent α a b ↔ Tendsto (a - b) (Bornology.cobounded 𝔞) (𝓝 0) := by
  have e : ∀ r : ℝ, {T : 𝔞 | ∀ i, r * ‖T‖ ≤ α i T} = Set.univ := fun r =>
    Set.eq_univ_of_forall fun T i => i.elim
  constructor
  · intro h; simpa [e] using h 1 one_pos
  · intro h r _; simpa [e] using h

/-- Two classes, `p_0 = 1`, `p_1 = 2`, `dH = δ_1`, `β(H) = H + 1`: `P^T = (1 + 2) β(1) = 6`. -/
theorem finePolynomial_sample :
    finePolynomial (Measure.dirac (1 : ℝ)) (fun Γ _ => ![1, 2] Γ)
      (fun l => ∫ H, Complex.exp (Complex.I * l H) * ((H : ℂ) + 1) ∂Measure.dirac (1 : ℝ))
      (fun H => (H : ℂ) + 1) (fun _ => rfl) = 6 := by
  simp [finePolynomial, integral_dirac, Fin.sum_univ_two]
  norm_num

/-- One class (`X_Γ = 0`): `P^T(B,f) = p^T(β,f) = ∫ p^T(H,f) β(H) dH`. -/
theorem finePolynomial_unit {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥] [MeasurableSpace 𝔥]
    (dH : Measure 𝔥) (p : 𝔥 → ℂ) (B : (𝔥 →ₗ[ℝ] ℝ) → ℂ) (β : 𝔥 → ℂ)
    (hβ : ∀ l, B l = ∫ H, Complex.exp (Complex.I * l H) * β H ∂dH) :
    finePolynomial dH (fun _ : Unit => p) B β hβ = ∫ H, p H * β H ∂dH := by
  simp [finePolynomial]

/-- One triple `(P,π,−1)`, `Y_π = 0`, `ψ^T_π(H) = H`: `ψ^T_Γ(1) = ½ ψ^T_π(−1) = −½`. -/
theorem classTruncatedTransform_sign :
    classTruncatedTransform (W := ℤˣ) (fun _ : Unit => (0 : ℕ)) (fun _ => -1)
      (fun _ => (0 : ℝ)) (fun _ H => (H : ℂ)) (Quotient.mk _ ()) 1 = -2⁻¹ := by
  norm_num [classTruncatedTransform, Units.smul_def, Int.units_inv_eq_self, Finset.filter_singleton]

/-- One triple `(P,π,1)`, `Y_π = π/2`, `ψ^T_π = 1`: `ψ^T_Γ(1) = ½ e^{iπ/2} = i/2`. -/
theorem classTruncatedTransform_phase :
    classTruncatedTransform (W := ℤˣ) (fun _ : Unit => (0 : ℕ)) (fun _ => 1)
      (fun _ => π / 2) (fun _ _ => 1) (Quotient.mk _ ()) (1 : ℝ) = Complex.I / 2 := by
  have e1 : Complex.exp (Complex.I * ((π : ℂ) / 2)) = Complex.I := by
    rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
  simp [classTruncatedTransform, RCLike.inner_apply, e1]
  ring

/-- For `X_Γ = 3·id` on `ℝ`, `H_Γ = 3`. -/
theorem exponentDualPoint_three : exponentDualPoint (3 • ContinuousLinearMap.id ℝ ℝ) = 3 := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := ℝ) (x := 1)
    (y := 3 • ContinuousLinearMap.id ℝ ℝ)
  rw [RCLike.inner_apply] at h
  simpa [exponentDualPoint] using h

/-- `(H_Γ, H) = X_Γ(H)` for every `H`. -/
theorem inner_exponentDualPoint {𝔥 : Type*} [NormedAddCommGroup 𝔥] [InnerProductSpace ℝ 𝔥]
    [CompleteSpace 𝔥] (XΓ : 𝔥 →L[ℝ] ℝ) (H : 𝔥) : inner ℝ (exponentDualPoint XΓ) H = XΓ H :=
  InnerProductSpace.toDual_symm_apply

/-- `H_Γ` is Mathlib's Riesz point `(toDual ℝ 𝔥)⁻¹ X_Γ`, here for `X_Γ = 3·id` on `ℝ`. -/
theorem exponentDualPoint_eq_toDual : exponentDualPoint (3 • ContinuousLinearMap.id ℝ ℝ) =
    (InnerProductSpace.toDual ℝ ℝ).symm (3 • ContinuousLinearMap.id ℝ ℝ) := rfl

/-- `t = 2`, `T₀ = 1`, `T = 3`, `𝔞_M = 𝔞₀ = ℝ`: `Y_Q(T) = (3 − 1)/2 + 1 = 2`. -/
theorem truncationPoint_test :
    truncationPoint LinearMap.id (LinearEquiv.smulOfNeZero ℝ ℝ 2 two_ne_zero) 1 3 = (2 : ℝ) := by
  have h : (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero).symm 2 = 1 :=
    (LinearEquiv.symm_apply_eq _).2 (by simp)
  rw [truncationPoint, show (3 : ℝ) - 1 = 2 by norm_num, h]
  norm_num

/-- `Y_Q(T₀) = (T₀)_M` for every `t`. -/
theorem truncationPoint_basepoint {𝔞 𝔞M : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] [AddCommGroup 𝔞M]
    [Module ℝ 𝔞M] (proj : 𝔞 →ₗ[ℝ] 𝔞M) (t : 𝔞 ≃ₗ[ℝ] 𝔞) (T₀ : 𝔞) :
    truncationPoint proj t T₀ T₀ = proj T₀ := by
  simp [truncationPoint]

/-- `A_G = ℤˣ` with `da = δ_{−1}`, `f = 1_{1}`: `f^0(−1) = f(1) = 1`. -/
theorem centralAverage_test :
    centralAverage (⊤ : Subgroup ℤˣ) (Measure.dirac ⟨-1, Subgroup.mem_top _⟩)
      (fun g => if g = 1 then 1 else 0) (-1) = 1 := by
  simp [centralAverage, integral_dirac]

/-- Trivial `A_G` (`da = δ_1`): `f^0 = f`. -/
theorem centralAverage_bot {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (f : G → ℂ) (x : G) : centralAverage (⊥ : Subgroup G) (Measure.dirac 1) f x = f x := by
  simp [centralAverage]

section Cuspidal

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  (Γ A : Subgroup G) (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A))))
  (μN : ∀ N : Subgroup G, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (ν : Measure G) [ν.IsHaarMeasure] (μA : Measure (Quotient (QuotientGroup.rightRel A)))

/-- `f = 0` has purely cuspidal image (`R(0) = 0`). -/
theorem hasCuspidalImage_zero (𝒩 : Set (Subgroup G))
    (hμN : ∀ N ∈ 𝒩, IsConstantTermMeasure Γ N (μN N)) :
    HasCuspidalImage Γ A μ 𝒩 μN hμN ν μA 0 := by
  intro φ _
  have h : quotientConvolution A μA 0 φ = 0 := by funext g; simp [quotientConvolution]
  rw [h]; exact Submodule.zero_mem _

/-- No parabolics to take constant terms along (`𝒩 = ∅`): every `f` with `R(f) L² ⊆ L²` has
purely cuspidal image. -/
theorem hasCuspidalImage_of_empty (f : Quotient (QuotientGroup.rightRel A) → ℂ)
    (hf : ∀ φ ∈ automorphicL2 Γ A μ, quotientConvolution A μA f φ ∈ automorphicL2 Γ A μ) :
    HasCuspidalImage Γ A μ ∅ μN (fun N h => absurd h (Set.notMem_empty N)) ν μA f :=
  fun φ hφ => Submodule.mem_inf.2 ⟨hf φ hφ, fun N hN => absurd hN (Set.notMem_empty N)⟩

end Cuspidal

/-- `G` a point, `Γ = G`, `A_G = 1`, `𝒩 = {G}`: `L² = ℂ`, no nonzero constant is cuspidal, and
`R(1) = id`, so `f = 1` does not have purely cuspidal image. -/
theorem not_hasCuspidalImage_one :
    ¬ HasCuspidalImage (⊤ : Subgroup Unit) ⊥ (Measure.dirac (Quotient.mk _ 1)) {⊤}
      (fun _ => Measure.dirac (Quotient.mk _ 1)) isConstantTermMeasure_unit
      (Measure.haar : Measure Unit) (Measure.dirac (Quotient.mk _ 1)) 1 := by
  intro h
  have hmem : (1 : Unit → ℂ) ∈ MeasureTheory.automorphicL2 (⊤ : Subgroup Unit) ⊥
      (Measure.dirac (Quotient.mk _ 1)) :=
    ⟨measurable_const, fun _ _ _ => rfl, fun a g => by simp,
      fun _ => 1, memLp_const 1, fun g => by simp⟩
  have h1 := (Submodule.mem_inf.1 (h 1 hmem)).2 ⊤ rfl
  obtain ⟨g, -, hg⟩ := h1.exists
  apply one_ne_zero (α := ℂ)
  rw [← hg]
  simp only [AutomorphicForm.constantTerm, quotientConvolution, Pi.one_apply, mul_one]
  rw [integral_dirac' _ _ stronglyMeasurable_const, integral_dirac' _ _ stronglyMeasurable_const]

end PolynomialSanity
