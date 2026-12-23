import Canon.NumberTheory.Automorphic.TraceFormula.GMFamily.Operations

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace TraceFormula.GMFamilyOperationsSanity

open Representation AutomorphicForm

/-- The coroots `Δ_B^∨ = 1`, `Δ_B̄^∨ = −1` of the rank-one model. -/
def rankOneCoroot : Bool → Fin 1 → ℝ
  | true, _ => 1
  | false, _ => -1

/-- `𝔞_T^G = ℝ ↪ 𝔞_T = ℝ × ℝ`, `t ↦ (t, −t)`. -/
def torusRootSpace : ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.prod LinearMap.id (-LinearMap.id)

/-- `pr : 𝔞_T → 𝔞_G`, `(x, y) ↦ (x + y)/2`. -/
def torusToCentre : ℝ × ℝ →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The `(G,T)`-family `c_B(iν) = ν(1,0)`, `c_B̄(iν) = ν(0,1)` (equal on the wall `ν(1,−1) = 0`). -/
def torusFamily : Bool → (ℝ × ℝ →L[ℝ] ℝ) → ℂ
  | true, ν => (ν (1, 0) : ℂ)
  | false, ν => (ν (0, 1) : ℂ)

/-- The rank-one `(G,T)`-family `c_B(iν) = ν(1)`, `c_B̄ = 0`. -/
def rankOneFamily : Bool → (ℝ →L[ℝ] ℝ) → ℂ
  | true, ν => (ν 1 : ℂ)
  | false, _ => 0

/-- The rank-one `(G,T)`-family `d_B = 1`, `d_B̄(iν) = 1 + ν(1)`. -/
def rankOneFamily' : Bool → (ℝ →L[ℝ] ℝ) → ℂ
  | true, _ => 1
  | false, ν => 1 + (ν 1 : ℂ)

/-- Toy operators `J_{p|q}` on `V = ℂ`: `J_{B|B̄} = 2`, the others `1`. -/
def scalarJ (p q : Bool) (_ : Fin 1 → ℂ) : Module.End ℂ ℂ :=
  (if p = true ∧ q = false then (2 : ℂ) else 1) • 1

/-- Toy operators with a pole of `µ` on `i𝔞_T^*`: `J_{B|B̄}(π_λ) = 1`, `J_{B̄|B}(π_λ) = λ`, both
entire, so `J_{B̄|B}(π_λ) J_{B|B̄}(π_λ) = λ` vanishes at `λ = 0`. The pattern of `GL(2)`,
`π = |·|^{1/2} ⊗ |·|^{-1/2}`, where `J J = L(s)L(-s)/(L(1+s)L(1-s))`, `s = 1 + λ(α^∨)`, has a
simple zero at `λ = 0`. -/
def poleJ : Bool → Bool → (Fin 1 → ℂ) → Module.End ℂ ℂ
  | true, false, _ => 1
  | false, true, ν => ν 0 • 1
  | _, _, _ => 1

/-- The quotient `(N' ∩ N)\N'` for `N = N' = 1` in the trivial group. -/
abbrev PointQuotient := Quotient (QuotientGroup.rightRel
  (((⊥ : Subgroup Unit) ⊓ (⊥ : Subgroup Unit).comap
    (MulAut.conj (1 : Unit)⁻¹).toMonoidHom).subgroupOf ⊥))

/-- The point mass on `PointQuotient`. -/
def pointMass : Measure PointQuotient := Measure.dirac (Quotient.mk _ 1)

/-- `H_P = 1` on the trivial group. -/
def pointHeight : Unit → Fin 1 → ℝ := fun _ _ => 1

/-- The discrete σ-algebra on `G = ℤ` of the second intertwining model. -/
instance multiplicativeIntMeasurableSpace : MeasurableSpace (Multiplicative ℤ) := ⊤

/-- The quotient `(N' ∩ N)\N' = ℤ` for `N = 1`, `N' = G = ℤ`, `w = 1`. -/
abbrev IntQuotient := Quotient (QuotientGroup.rightRel
  (((⊤ : Subgroup (Multiplicative ℤ)) ⊓ (⊥ : Subgroup (Multiplicative ℤ)).comap
    (MulAut.conj (1 : Multiplicative ℤ)⁻¹).toMonoidHom).subgroupOf ⊤))

/-- `H_P(g) = g` on `G = ℤ`. -/
def intHeight : Multiplicative ℤ → Fin 1 → ℝ := fun g _ => ((Multiplicative.toAdd g : ℤ) : ℝ)

/-- `δ₁`, spanning `H_P^0 = ℂ δ₁` in the second intertwining model. -/
def intDelta : Multiplicative ℤ → ℂ := fun g => if Multiplicative.toAdd g = 1 then 1 else 0

/-- The class of `n ∈ ℤ` in `IntQuotient`. -/
def intClass (n : ℤ) : IntQuotient := Quotient.mk _ ⟨Multiplicative.ofAdd n, Subgroup.mem_top _⟩

/-- `φ(n) = e^{-5n}` (`n ≤ 0`), `0` (`n > 0`): left `N_P`-invariant, outside `H_P^0`. -/
def intDecay : Multiplicative ℤ → ℂ := fun g =>
  if Multiplicative.toAdd g ≤ 0 then Complex.exp (-5 * ((Multiplicative.toAdd g : ℤ) : ℂ)) else 0

/-- `n ↦ e^n` (`n ≤ 0`), `0` (`n > 0`): the (7.2) integrand of `intDecay` at `λ = 6`. -/
def intDecayReal (n : ℤ) : ℝ := if n ≤ 0 then Real.exp n else 0

theorem clm_real_apply (ν : ℝ →L[ℝ] ℝ) (t : ℝ) : ν t = t * ν 1 := by
  rw [← smul_eq_mul, ← ν.map_smul, smul_eq_mul, mul_one]

theorem torusToCentre_apply (x y : ℝ) : torusToCentre (x, y) = (x + y) / 2 := by
  simp [torusToCentre]
  ring

theorem torusToCentre_torusRootSpace (t : ℝ) : torusToCentre (torusRootSpace t) = 0 := by
  simp [torusToCentre, torusRootSpace]

theorem integral_dirac_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (f : α → ℂ) (a : α) : ∫ q, f q ∂(Measure.dirac a) = f a := by
  have h : f = fun _ => f a := funext fun q => congrArg f (Subsingleton.elim q a)
  conv_lhs => rw [h]
  simp

theorem cexp_one_ne_one : Complex.exp 1 ≠ 1 := by
  have h : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_one]
  rw [h, Ne, Complex.ofReal_eq_one, Real.exp_eq_one_iff]
  exact one_ne_zero

theorem intHeight_inv : ∀ n ∈ (⊥ : Subgroup (Multiplicative ℤ)), ∀ y,
    intHeight (n * y) = intHeight y := by
  intro n hn y
  rw [Subgroup.mem_bot.1 hn, one_mul]

instance : MeasurableSingletonClass IntQuotient :=
  ⟨fun x => ⟨Subtype.val '' (Quotient.mk _ ⁻¹' {x}), trivial,
    Subtype.val_injective.preimage_image _⟩⟩

theorem intQuotient_rel (a b : ↥(⊤ : Subgroup (Multiplicative ℤ)))
    (h : (QuotientGroup.rightRel (((⊤ : Subgroup (Multiplicative ℤ)) ⊓
      (⊥ : Subgroup (Multiplicative ℤ)).comap
        (MulAut.conj (1 : Multiplicative ℤ)⁻¹).toMonoidHom).subgroupOf ⊤)) a b) : a = b := by
  rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    Subgroup.mem_comap, Subgroup.mem_bot] at h
  have h2 := h.2
  simp only [inv_one, map_one, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulAut.one_apply] at h2
  ext
  simpa [mul_inv_eq_one, eq_comm] using h2

theorem intClass_eq_iff (g : ↥(⊤ : Subgroup (Multiplicative ℤ))) (n : ℤ) :
    (Quotient.mk _ g : IntQuotient) = intClass n ↔
      Multiplicative.toAdd (g : Multiplicative ℤ) = n := by
  constructor
  · intro h
    have := congrArg Subtype.val (intQuotient_rel _ _ (Quotient.exact h))
    simp only at this
    rw [this, toAdd_ofAdd]
  · intro h
    congr 1
    ext
    simp [← h]

theorem langlandsIntertwining_intDelta (z : Fin 1 → ℂ) (c : ℂ)
    (hφ : ∀ n ∈ (⊥ : Subgroup (Multiplicative ℤ)), ∀ y, (c • intDelta) (n * y) = (c • intDelta) y)
    (x : Multiplicative ℤ) :
    langlandsIntertwining ⊥ ⊤ 1 (Measure.count : Measure IntQuotient) intHeight intHeight_inv 0 0 0
      (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      (∑ i, z i • (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i)) (c • intDelta) hφ x =
      Complex.exp (z 0) • c := by
  rw [langlandsIntertwining]
  calc _ = ∫ q, Set.indicator {intClass (1 - Multiplicative.toAdd x)}
        (fun _ => Complex.exp (z 0) • c) q ∂(Measure.count : Measure IntQuotient) := by
        congr 1
        funext q
        induction q using Quotient.ind with
        | _ g =>
          classical
          rw [Set.indicator_apply]
          simp only [Set.mem_singleton_iff, intClass_eq_iff, Quotient.lift_mk]
          simp [intHeight, intDelta, smul_eq_mul]
          have e : Multiplicative.toAdd (g : Multiplicative ℤ) = 1 - Multiplicative.toAdd x ↔
              Multiplicative.toAdd (g : Multiplicative ℤ) + Multiplicative.toAdd x = 1 := by omega
          simp only [e]
          split_ifs with h
          · have h' : ((Multiplicative.toAdd (g : Multiplicative ℤ) : ℤ) : ℂ) +
                ((Multiplicative.toAdd x : ℤ) : ℂ) = 1 := by exact_mod_cast h
            rw [h', mul_one]
          · rfl
    _ = _ := by
        rw [integral_indicator_const _ (measurableSet_singleton _), count_real_singleton,
          one_smul]

/-- The (7.2) integrand of `intDecay` at `x = 1`, on `IntQuotient`. -/
def intDecayIntegrand (z : Fin 1 → ℂ) : IntQuotient → ℂ :=
  Quotient.lift (fun n : ↥(⊤ : Subgroup (Multiplicative ℤ)) =>
    Complex.exp (z 0 * ((Multiplicative.toAdd (n : Multiplicative ℤ) : ℤ) : ℂ)) * intDecay n)
    (fun a b h => by rw [intQuotient_rel a b h])

theorem intClass_bijective : Function.Bijective intClass := by
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · have := congrArg Subtype.val (intQuotient_rel _ _ (Quotient.exact h))
    simpa [intClass] using this
  · induction q using Quotient.ind with
    | _ g => exact ⟨Multiplicative.toAdd g.1, rfl⟩

theorem intDecayIntegrand_intClass (z : Fin 1 → ℂ) (n : ℤ) :
    intDecayIntegrand z (intClass n) =
      Complex.exp (z 0 * (n : ℂ)) * intDecay (Multiplicative.ofAdd n) := rfl

theorem langlandsIntertwining_intDecay (z : Fin 1 → ℂ) :
    langlandsIntertwining ⊥ ⊤ 1 (Measure.count : Measure IntQuotient) intHeight intHeight_inv
      0 0 0 (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      (∑ i, z i • (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i)) intDecay
      (fun n hn y => by rw [Subgroup.mem_bot.1 hn, one_mul]) 1 =
      ∫ q, intDecayIntegrand z q ∂Measure.count := by
  rw [langlandsIntertwining]
  congr 1
  funext q
  induction q using Quotient.ind with
  | _ g =>
    simp [intDecayIntegrand, intHeight, smul_eq_mul]
    rfl

theorem not_integrable_intDecayIntegrand (z : Fin 1 → ℂ) (hz : (z 0).re < 5) :
    ¬ Integrable (intDecayIntegrand z) Measure.count := by
  rw [integrable_count_iff]
  intro hs
  have h1 : Summable (fun n : ℤ => ‖intDecayIntegrand z (intClass n)‖) :=
    hs.comp_injective intClass_bijective.1
  have h2 : Summable (fun m : ℕ => ‖intDecayIntegrand z (intClass (-(m : ℤ)))‖) :=
    h1.comp_injective (neg_injective.comp Nat.cast_injective)
  have hge : ∀ m : ℕ, 1 ≤ ‖intDecayIntegrand z (intClass (-(m : ℤ)))‖ := by
    intro m
    rw [intDecayIntegrand_intClass, intDecay]
    simp only [toAdd_ofAdd, Left.neg_nonpos_iff, Nat.cast_nonneg, if_true, norm_mul,
      Complex.norm_exp]
    rw [← Real.exp_add]
    apply Real.one_le_exp
    simp
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨m, hm⟩ := (h2.tendsto_atTop_zero.eventually (gt_mem_nhds one_pos)).exists
  linarith [hge m]

theorem intDecayIntegrand_six (n : ℤ) :
    intDecayIntegrand (fun _ => 6) (intClass n) = (intDecayReal n : ℂ) := by
  rw [intDecayIntegrand_intClass, intDecay, intDecayReal]
  simp only [toAdd_ofAdd]
  split_ifs
  · rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · simp

theorem summable_intDecayReal : Summable intDecayReal := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun k hk => ?_, ?_⟩
  · simp only [Finset.mem_singleton] at hk
    simp [intDecayReal, hk]
  · refine Real.summable_exp_neg_nat.congr fun k => ?_
    simp [intDecayReal]

theorem integral_intDecayIntegrand_six_ne :
    ∫ q, intDecayIntegrand (fun _ => 6) q ∂Measure.count ≠ 0 := by
  let e := Equiv.ofBijective intClass intClass_bijective
  have hs : Summable (fun q => ‖intDecayIntegrand (fun _ => 6) q‖) := by
    rw [← e.summable_iff]
    refine summable_intDecayReal.congr fun n => ?_
    show intDecayReal n = ‖intDecayIntegrand (fun _ => 6) (intClass n)‖
    rw [intDecayIntegrand_six, Complex.norm_real, Real.norm_of_nonneg]
    unfold intDecayReal; split_ifs <;> positivity
  rw [integral_countable (integrable_count_iff.2 hs)]
  simp only [count_real_singleton, one_smul]
  rw [← e.tsum_eq]
  change ∑' n, intDecayIntegrand (fun _ => 6) (intClass n) ≠ 0
  simp only [intDecayIntegrand_six]
  rw [← Complex.ofReal_tsum, Complex.ofReal_ne_zero]
  refine (summable_intDecayReal.tsum_pos (fun n => ?_) 0 (by simp [intDecayReal])).ne'
  unfold intDecayReal; split_ifs <;> positivity

theorem ringInverse_unipotent :
    Ring.inverse !![(1 : ℚ), 1; 0, 1] = !![1, -1; 0, 1] := by
  have := Ring.inverse_unit (⟨!![(1 : ℚ), 1; 0, 1], !![1, -1; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩ :
      (Matrix (Fin 2) (Fin 2) ℚ)ˣ)
  simpa using this

/-- (7.2) in the intertwining model is `e^{λ(1)} φ`. -/
theorem langlandsIntertwining_point (z : Fin 1 → ℂ) (φ : Unit → ℂ)
    (hφ : ∀ n ∈ (⊥ : Subgroup Unit), ∀ y, φ (n * y) = φ y) (x : Unit) :
    langlandsIntertwining ⊥ ⊥ 1 pointMass pointHeight (fun _ _ _ => rfl) 0 0 0
      (LinearEquiv.refl ℝ (Fin 1 → ℝ))
      (∑ i, z i • (Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i)) φ hφ x =
      Complex.exp (z 0) • φ x := by
  rw [langlandsIntertwining, pointMass, integral_dirac_subsingleton]
  simp [pointHeight]

/-- `B ⊂ B` in `𝒫(T)`. -/
theorem isSubparabolic_self : IsSubparabolic (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (rankOneCoroot true)
    (ContinuousLinearMap.id ℝ ℝ) LinearMap.id (rankOneCoroot true) :=
  fun _ h β => (h β).le

/-- `B̄ ⊄ B`. -/
theorem not_isSubparabolic_opposite : ¬ IsSubparabolic (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (rankOneCoroot true) (ContinuousLinearMap.id ℝ ℝ) LinearMap.id (rankOneCoroot false) := by
  intro h
  have := h (ContinuousLinearMap.id ℝ ℝ) (fun _ => by simp [rankOneCoroot]) 0
  norm_num [rankOneCoroot] at this

/-- Both Borels of `GL(2)` lie in `G`: their coroots project to `0` in `𝔞_G`. -/
theorem isSubparabolic_torus_centre (b : Bool) : IsSubparabolic (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    (Empty.elim : Empty → ℝ) torusToCentre torusRootSpace (rankOneCoroot b) := fun ν _ _ => by
  rw [torusToCentre_torusRootSpace, map_zero]

/-- The `(G,G)`-family induced from `torusFamily` is `c_G(iν) = ν(1)/2`, for either `P₁ ⊂ G`. -/
theorem restrictGMFamily_torus (ν : ℝ →L[ℝ] ℝ) : ∀ σ, restrictGMFamily (κ := fun _ : Unit => Empty)
    LinearMap.id (fun _ => Empty.elim) torusToCentre torusRootSpace rankOneCoroot torusFamily σ ()
      ν = ((ν 1 / 2 : ℝ) : ℂ) := by
  intro σ
  simp only [restrictGMFamily]
  generalize σ () = p
  obtain ⟨b, -⟩ := p
  cases b
  · show ((ν (torusToCentre (0, 1)) : ℝ) : ℂ) = _
    rw [torusToCentre_apply, clm_real_apply ν]
    congr 1
    ring
  · show ((ν (torusToCentre (1, 0)) : ℝ) : ℂ) = _
    rw [torusToCentre_apply, clm_real_apply ν]
    congr 1
    ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F]
  {S : Type*} {κ : S → Type*}

/-- Restricting a `(G,M)`-family to `L = M` (`pr = id`, `σ P = P`) returns the family. -/
theorem restrictGMFamily_self {V : Type*} (j : F →ₗ[ℝ] E) (Δ : ∀ p, κ p → F)
    (c : S → (E →L[ℝ] ℝ) → V) :
    restrictGMFamily j Δ (ContinuousLinearMap.id ℝ E) j Δ c
      (fun q => ⟨q, fun _ h β => (h β).le⟩) = c := by
  funext q ν
  simp [restrictGMFamily]

/-- `Q = B ∈ ℱ(T)`: `𝒫^T(T) = {T}` and `Q(T) = B`, so `c^B_T = c_B`. -/
theorem restrictLeviFamily_borel (ν : ℝ →L[ℝ] ℝ) : ∀ τ, restrictLeviFamily
    (κR := fun _ : Unit => Empty) LinearMap.id (rankOneCoroot true) (ContinuousLinearMap.id ℝ ℝ)
      LinearMap.id rankOneCoroot (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ => Empty.elim) rankOneFamily
      τ () ν = (ν 1 : ℂ) := by
  intro τ
  simp only [restrictLeviFamily]
  generalize τ () = p
  obtain ⟨b, hb, -⟩ := p
  cases b
  · exact absurd hb not_isSubparabolic_opposite
  · rfl

/-- `Q = G ∈ ℱ(T)`: `𝒫^G(T) = 𝒫(T)` and `Q(B̄) = B̄`, so `c^G_{B̄} = c_{B̄} = 0`. -/
theorem restrictLeviFamily_whole (ν : ℝ →L[ℝ] ℝ) : ∀ τ, restrictLeviFamily
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Empty.elim : Empty → ℝ) (0 : ℝ →L[ℝ] ℝ) LinearMap.id
      rankOneCoroot (LinearMap.id : ℝ →ₗ[ℝ] ℝ) rankOneCoroot rankOneFamily τ false ν = 0 := by
  intro τ
  simp only [restrictLeviFamily]
  generalize τ false = p
  obtain ⟨b, -, hb⟩ := p
  cases b
  · rfl
  · obtain ⟨α, hα⟩ := hb 0
    norm_num [rankOneCoroot] at hα

/-- `(λ₁, λ₂) ∈ 𝔞_M^* ⊕ 𝔞_M^*` restricts to `λ₁ + λ₂` on the diagonal. -/
theorem coprod_comp_diagonalEmbedding (ν₁ ν₂ : E →L[ℝ] ℝ) :
    (ν₁.coprod ν₂).comp (diagonalEmbedding E) = ν₁ + ν₂ := by
  ext H
  simp [diagonalEmbedding]

/-- `diagonalEmbedding` is the pairing `ContinuousLinearMap.prod id id`, `1 ↦ (1, 1)` on `ℝ`. -/
theorem diagonalEmbedding_eq_prod : diagonalEmbedding ℝ =
    ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) ∧
      diagonalEmbedding ℝ 1 = (1, 1) :=
  ⟨rfl, by simp [diagonalEmbedding]⟩

/-- `c * d` of the rank-one families `c_B = ν(1)`, `c_B̄ = 0` and `d_B = 1`, `d_B̄ = 1 + ν(1)` is
a `(G,T)`-family, with `(cd)_B(iν) = ν(1)`. -/
theorem isGMFamily_mul : IsGMFamily (LinearMap.id : ℝ →ₗ[ℝ] ℝ) rankOneCoroot
    (rankOneFamily * rankOneFamily') ∧
      (rankOneFamily * rankOneFamily') true = fun ν => (ν 1 : ℂ) := by
  have hc : ContDiff ℝ ∞ (fun ν : ℝ →L[ℝ] ℝ => (ν 1 : ℂ)) :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))).contDiff
  refine ⟨⟨fun p => ?_, fun p p' α α' _ ν hν => ?_⟩, ?_⟩
  · cases p
    · show ContDiff ℝ ∞ (fun ν : ℝ →L[ℝ] ℝ => (0 : ℂ) * (1 + (ν 1 : ℂ)))
      exact contDiff_const.mul (contDiff_const.add hc)
    · show ContDiff ℝ ∞ (fun ν : ℝ →L[ℝ] ℝ => (ν 1 : ℂ) * 1)
      exact hc.mul contDiff_const
  · cases p <;> cases p' <;> simp [rankOneCoroot] at hν <;>
      simp [rankOneFamily, rankOneFamily', hν]
  · funext ν
    simp [rankOneFamily, rankOneFamily']

/-- `µ_{B|B̄} = µ_{B̄|B} = (J_{B̄|B} J_{B|B̄})⁻¹ = 1/2` (and `µ_{P|P} = 1`) for `scalarJ`. -/
theorem isMuFunction_scalar : IsMuFunction scalarJ (fun p q _ => if p = q then 1 else 1 / 2) := by
  intro p q ν _ _ _
  cases p <;> cases q <;> simp [scalarJ, smul_smul]

/-- The uninverted `µ = J_{P|Q} J_{Q|P} = 2` is not the µ-function of `scalarJ`. -/
theorem not_isMuFunction_uninverted :
    ¬ IsMuFunction scalarJ (fun p q _ => if p = q then 1 else 2) := by
  intro h
  have hu : IsUnit (scalarJ false true 0 * scalarJ true false 0) := by
    have e : scalarJ false true 0 * scalarJ true false 0 = algebraMap ℂ (Module.End ℂ ℂ) 2 := by
      ext; simp [scalarJ]
    rw [e]; exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).map _
  have h1 := LinearMap.congr_fun (h true false 0 (fun _ => by simp) (fun _ _ =>
    ⟨by simp only [scalarJ]; exact analyticAt_const,
      by simp only [scalarJ]; exact analyticAt_const⟩) hu) 1
  norm_num [scalarJ] at h1

/-- At a pole of `µ` on `i𝔞_T^*` the value of `µ` is free: for `poleJ`
(`J_{B̄|B}(π_λ) J_{B|B̄}(π_λ) = λ`, both operators entire), `µ_{B|B̄}(π_λ) = µ_{B̄|B}(π_λ) = λ⁻¹`
for `λ ≠ 0`, `µ_{P|P} = 1`, and any value `c` at the pole `λ = 0` is admitted. Without the
invertibility hypothesis no `µ` would qualify (at `λ = 0` the product is `0`). -/
theorem isMuFunction_poleJ (c : ℂ) : IsMuFunction poleJ
    (fun p q ν => if p = q then 1 else if ν 0 = 0 then c else (ν 0)⁻¹) := by
  intro p q ν _ _ hu
  cases p <;> cases q <;> simp only [poleJ, mul_one, one_mul] at hu ⊢
  · simp
  · have h0 : ν 0 ≠ 0 := by
      rintro h; rw [h, zero_smul] at hu; exact not_isUnit_zero hu
    simp [smul_smul, h0]
  · have h0 : ν 0 ≠ 0 := by
      rintro h; rw [h, zero_smul] at hu; exact not_isUnit_zero hu
    simp [smul_smul, h0]
  · simp

/-- `J_{Q|P}(π_Λ) = 2 + Λ` gives `J_Q(2, π, P) = 4/2 = 2`. -/
theorem intertwiningRatioFamily_affine :
    intertwiningRatioFamily (fun (_ : Unit) (Λ : ℂ) => 2 + Λ) () 2 = 2 := by
  norm_num [intertwiningRatioFamily, Ring.inverse_eq_inv']

/-- `J_Q(Λ, π, P) = Ring.inverse (J_{Q|P}(π)) J_{Q|P}(π_Λ)` on the affine example. -/
theorem intertwiningRatioFamily_eq_ringInverse (Λ : ℂ) :
    intertwiningRatioFamily (fun (_ : Unit) (Λ : ℂ) => 2 + Λ) () Λ = Ring.inverse 2 * (2 + Λ) := by
  simp [intertwiningRatioFamily]

/-- `J_Q(0, π, P) = 1` when `J_{Q|P}(π)` is invertible. -/
theorem intertwiningRatioFamily_zero {Q X A : Type*} [Zero X] [MonoidWithZero A]
    (J : Q → X → A) (q : Q) (h : IsUnit (J q 0)) : intertwiningRatioFamily J q 0 = 1 :=
  Ring.inverse_mul_cancel _ h

/-- The junk value `0` outside general position: `J_{Q|P}(π)` not invertible. -/
theorem intertwiningRatioFamily_not_unit {Q X A : Type*} [Zero X] [MonoidWithZero A]
    (J : Q → X → A) (q : Q) (h : ¬ IsUnit (J q 0)) (x : X) :
    intertwiningRatioFamily J q x = 0 := by
  rw [intertwiningRatioFamily, Ring.inverse_non_unit _ h, zero_mul]

/-- `J_{Q|P}(π_Λ) = !![1, 1 - Λ; 0, 1 + Λ]`: `J_Q(1, π, P) = J(0)⁻¹ J(1)`, not `J(1) J(0)⁻¹`
(`!![1, -1; 0, 2]`); this pins the factor order. -/
theorem intertwiningRatioFamily_matrix :
    intertwiningRatioFamily (fun (_ : Unit) (Λ : ℚ) => !![1, 1 - Λ; 0, 1 + Λ]) () 1 =
      !![1, -2; 0, 2] := by
  simp only [intertwiningRatioFamily, sub_zero, add_zero, ringInverse_unipotent]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- With `µ = 1`, `M_Q(Λ, π, P) = µ_Q J_Q` (`muFamily`) is `J_Q(Λ, π, P)`. -/
theorem muFamily_one {V Q ι : Type*} [AddCommGroup V] [Module ℂ V]
    (J : Q → (ι → ℂ) → Module.End ℂ V) (q : Q) (Λ : ι → ℂ) :
    muFamily J (fun _ _ => 1) q Λ = intertwiningRatioFamily J q Λ := by
  simp [muFamily, intertwiningRatioFamily]

/-- In the intertwining model `M(s, λ) φ = e^{λ(1)} φ` is the continuation. -/
theorem isIntertwiningContinuation_point : IsIntertwiningContinuation ⊥ ⊥ 1 pointMass pointHeight
    (fun _ _ _ => rfl) 0 0 0 (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (fun (_ : Fin 1) _ => (1 : ℝ)) ⊤
    (fun z (φ : Unit → ℂ) x => Complex.exp (z 0) • φ x) := by
  intro φ _ hφ x
  refine ⟨univ, isOpen_univ, isPreconnected_univ, subset_univ _, subset_univ _, fun z _ => ?_,
    fun z _ => (langlandsIntertwining_point z φ hφ x).symm⟩
  exact ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt z).cexp'.smul
    analyticAt_const

/-- The constant family `φ ↦ φ` is not the continuation: it misses `e^{λ(1)}` on the cone. -/
theorem not_isIntertwiningContinuation_const : ¬ IsIntertwiningContinuation ⊥ ⊥ 1 pointMass
    pointHeight (fun _ _ _ => rfl) 0 0 0 (LinearEquiv.refl ℝ (Fin 1 → ℝ))
    (fun (_ : Fin 1) _ => (1 : ℝ)) ⊤ (fun _ (φ : Unit → ℂ) x => φ x) := by
  intro h
  obtain ⟨U, -, -, -, -, -, hT⟩ := h (fun _ => 1) Submodule.mem_top (fun _ _ _ => rfl) ()
  have h1 := hT (fun _ => 1) (fun _ => by simp)
  rw [langlandsIntertwining_point] at h1
  simp only [smul_eq_mul, mul_one] at h1
  exact cexp_one_ne_one h1.symm

/-- In the second intertwining model (`N_Q = ℤ`, counting measure), `M(s, λ) φ = e^{λ} φ(1)` is
the continuation on `H_P^0 = ℂ δ₁`: the predicate holds at a datum where (7.2) can diverge. -/
theorem isIntertwiningContinuation_int : IsIntertwiningContinuation ⊥ ⊤ 1
    (Measure.count : Measure IntQuotient) intHeight intHeight_inv 0 0 0
    (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (fun (_ : Fin 1) _ => (1 : ℝ)) (ℂ ∙ intDelta)
    (fun z (φ : Multiplicative ℤ → ℂ) _ => Complex.exp (z 0) • φ (Multiplicative.ofAdd 1)) := by
  intro φ hmem hφ x
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hmem
  refine ⟨univ, isOpen_univ, isPreconnected_univ, subset_univ _, subset_univ _, fun z _ => ?_,
    fun z _ => ?_⟩
  · exact ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt z).cexp'.smul
      analyticAt_const
  · rw [langlandsIntertwining_intDelta]
    simp [intDelta]

/-- On every left-`N_P`-invariant `φ` (`HP = ⊤`) the second model has no continuation:
`intDecay`, outside `H_P^0`, has (7.2) divergent (Bochner value `0`) on `0 < Re λ < 5` but
nonzero at `λ = 6`. -/
theorem not_isIntertwiningContinuation_int_top : intDecay ∉ (ℂ ∙ intDelta) ∧
    ¬ ∃ T : (Fin 1 → ℂ) → (Multiplicative ℤ → ℂ) → Multiplicative ℤ → ℂ,
      IsIntertwiningContinuation ⊥ ⊤ 1 (Measure.count : Measure IntQuotient) intHeight
        intHeight_inv 0 0 0 (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (fun (_ : Fin 1) _ => (1 : ℝ)) ⊤
        T := by
  refine ⟨fun hmem => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    have := congrFun hc 1
    simp [intDecay, intDelta] at this
  rintro ⟨T, hT⟩
  obtain ⟨U, -, hUc, -, hCone, hA, hEq⟩ :=
    hT intDecay Submodule.mem_top (fun n hn y => by rw [Subgroup.mem_bot.1 hn, one_mul]) 1
  have cone : ∀ z : Fin 1 → ℂ, 0 < (z 0).re →
      ∀ α : Fin 1, (0 : Module.Dual ℝ (Fin 1 → ℝ)) ((fun (_ : Fin 1) _ => (1 : ℝ)) α) <
        (∑ i, z i * (((fun (_ : Fin 1) _ => (1 : ℝ)) α i : ℝ) : ℂ)).re := by
    intro z hz α
    simpa using hz
  have hopen : IsOpen {z : Fin 1 → ℂ | 0 < (z 0).re ∧ (z 0).re < 5} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))).inter
      (isOpen_lt (Complex.continuous_re.comp (continuous_apply 0)) continuous_const)
  have hev : (fun z => T z intDecay 1) =ᶠ[𝓝 (fun _ => (1 : ℂ))] 0 := by
    filter_upwards [hopen.mem_nhds (by norm_num)] with z hz
    rw [hEq z (cone z hz.1), langlandsIntertwining_intDecay,
      integral_undef (not_integrable_intDecayIntegrand z hz.2)]
    rfl
  have h1 : (fun _ => (1 : ℂ)) ∈ U := hCone (cone _ (by norm_num))
  have h6 : (fun _ => (6 : ℂ)) ∈ U := hCone (cone _ (by norm_num))
  have h := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h1 hev h6
  simp only [Pi.zero_apply] at h
  rw [hEq _ (cone _ (by norm_num)), langlandsIntertwining_intDecay] at h
  exact integral_intDecayIntegrand_six_ne h

/-- `M_P(s, 0)` of `M(s, λ) = e^{λ(1)}` is the identity. -/
theorem intertwiningAtZero_point (φ : Unit → ℂ) (x : Unit) :
    intertwiningAtZero (fun z : Fin 1 → ℂ => Complex.exp (z 0) • φ x) = φ x := by
  simp [intertwiningAtZero]

/-- Every continuation in the intertwining model has `M_P(s, 0) = 1`: the value at `0`, outside
the cone of convergence, is forced by analytic continuation. -/
theorem intertwiningAtZero_of_isIntertwiningContinuation
    (T : (Fin 1 → ℂ) → (Unit → ℂ) → Unit → ℂ)
    (hT : IsIntertwiningContinuation ⊥ ⊥ 1 pointMass pointHeight (fun _ _ _ => rfl) 0 0 0
      (LinearEquiv.refl ℝ (Fin 1 → ℝ)) (fun (_ : Fin 1) _ => (1 : ℝ)) ⊤ T)
    (φ : Unit → ℂ) (x : Unit) : intertwiningAtZero T φ x = φ x := by
  obtain ⟨U, -, hUc, hIm, hCone, hAn, hAgree⟩ := hT φ Submodule.mem_top (fun _ _ _ => rfl) x
  have hopen : IsOpen {z : Fin 1 → ℂ | 0 < (z 0).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))
  have hev : (fun z => T z φ x) =ᶠ[𝓝 (fun _ => (1 : ℂ))]
      fun z => Complex.exp (z 0) • φ x := by
    filter_upwards [hopen.mem_nhds (x := fun _ => (1 : ℂ)) (by simp)] with z hz
    rw [hAgree z (fun _ => by simpa using hz), langlandsIntertwining_point]
  have hg : AnalyticOnNhd ℂ (fun z : Fin 1 → ℂ => Complex.exp (z 0) • φ x) U := fun z _ =>
    ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt z).cexp'.smul
      analyticAt_const
  have h1 : (fun _ => (1 : ℂ)) ∈ U := hCone fun _ => by simp
  have h0 : (0 : Fin 1 → ℂ) ∈ U := hIm fun _ => by simp
  simpa [intertwiningAtZero] using hAn.eqOn_of_preconnected_of_eventuallyEq hg hUc h1 hev h0

end TraceFormula.GMFamilyOperationsSanity
