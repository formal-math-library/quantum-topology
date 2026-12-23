import Canon.NumberTheory.Automorphic.TraceFormula.InnerFormMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Tactic.LinearCombination

noncomputable section

open MeasureTheory Measure Representation

namespace InnerFormMatchingSanity

abbrev P3 := Equiv.Perm (Fin 3)

instance : TopologicalSpace P3 := ⊥
instance : DiscreteTopology P3 := ⟨rfl⟩
instance : MeasurableSpace P3 := ⊤
instance : BorelSpace P3 := ⟨borel_eq_top_of_discrete.symm⟩
instance : DiscreteMeasurableSpace P3 := ⟨fun _ => trivial⟩
instance : MeasurableMul P3 := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P3) : Fintype S := Fintype.ofFinite _
instance (S : Subgroup P3) : DiscreteMeasurableSpace S := ⟨fun s => s.toFinite.measurableSet⟩
instance (S : Subgroup P3) : MeasurableMul S := ⟨fun _ => .of_discrete, fun _ => .of_discrete⟩
instance (S : Subgroup P3) : Fintype (Quotient (QuotientGroup.rightRel S)) := Fintype.ofFinite _
instance (S : Subgroup P3) : DiscreteMeasurableSpace (Quotient (QuotientGroup.rightRel S)) :=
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

/-- `(S \ X) × S ≃ X`, `(q, t) ↦ t · q.out`, for right cosets `S x`. -/
def rightCosetProdEquiv {X : Type*} [Group X] (S : Subgroup X) :
    Quotient (QuotientGroup.rightRel S) × S ≃ X :=
  Equiv.ofBijective (fun p => (p.2 : X) * p.1.out) <| by
    refine ⟨fun ⟨q₁, t₁⟩ ⟨q₂, t₂⟩ h => ?_, fun x => ?_⟩
    · have key : ∀ (q : Quotient (QuotientGroup.rightRel S)) (t : S),
          Quotient.mk _ ((t : X) * q.out) = q := fun q t => by
        conv_rhs => rw [← q.out_eq]
        refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
        simp [mul_inv_rev, S.inv_mem t.2]
      have hq : q₁ = q₂ := by rw [← key q₁ t₁, ← key q₂ t₂]; exact congr_arg _ h
      subst hq
      exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
    · let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ x
      refine ⟨(q, ⟨x * q.out⁻¹, QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)⟩), ?_⟩
      simp

/-- Weil's formula for counting measures on a finite group. -/
theorem sum_eq_sum_rightCoset {X : Type*} [Group X] [Fintype X] (S : Subgroup X) [Fintype S]
    [Fintype (Quotient (QuotientGroup.rightRel S))] (φ : X → ℂ) :
    ∑ x, φ x = ∑ q : Quotient (QuotientGroup.rightRel S), ∑ t : S, φ (t * q.out) := by
  rw [← Fintype.sum_prod_type', ← (rightCosetProdEquiv S).sum_comp]
  rfl

/-- Quotient Haar data on `S \ S₃` with all three measures counting measures. -/
def haarDataCount (S : Subgroup P3) : QuotientHaarData P3 S where
  dh := count
  isHaarMeasure_dh := isHaarMeasure_count P3
  dt := count
  isHaarMeasure_dt := isHaarMeasure_count _
  quot := count
  weil φ _ _ := by
    simp only [integral_count_fin]
    exact sum_eq_sum_rightCoset S φ

theorem natCard_P3 : Nat.card P3 = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-- `|S\S₃| · |S| = 6`. -/
theorem natCard_quot_mul (S : Subgroup P3) :
    Nat.card (Quotient (QuotientGroup.rightRel S)) * Nat.card S = 6 := by
  rw [← Nat.card_prod (Quotient (QuotientGroup.rightRel S)) S,
    Nat.card_congr (rightCosetProdEquiv S), natCard_P3]

/-- The representatives `q.out` of the right cosets `S x` form a fundamental domain for `S`
acting on `S₃` by left multiplication. -/
theorem isFundamentalDomain_range_out (S : Subgroup P3) :
    IsFundamentalDomain S (Set.range (Quotient.out : Quotient (QuotientGroup.rightRel S) → P3))
      (count : Measure P3) := by
  refine .mk' (MeasurableSet.of_discrete).nullMeasurableSet fun x => ?_
  let q : Quotient (QuotientGroup.rightRel S) := Quotient.mk _ x
  have hx : x * q.out⁻¹ ∈ S := QuotientGroup.rightRel_apply.1 (Quotient.mk_out x)
  refine ⟨⟨(x * q.out⁻¹)⁻¹, S.inv_mem hx⟩, ⟨q, ?_⟩, fun g ⟨q', hq'⟩ => ?_⟩
  · show q.out = (x * q.out⁻¹)⁻¹ * x
    group
  · have hmk : q' = q := by
      rw [← q'.out_eq, hq']
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      show x * ((g : P3) * x)⁻¹ ∈ S
      simp [mul_inv_rev, S.inv_mem g.2]
    subst hmk
    apply Subtype.ext
    show (g : P3) = (x * q.out⁻¹)⁻¹
    rw [hq', Subgroup.smul_def, smul_eq_mul, mul_inv_rev, inv_inv, mul_inv_cancel_right]

/-- The 3-cycle `c₃ = (0 1)(1 2)` of `S₃`. -/
def c3 : P3 := Equiv.swap 0 1 * Equiv.swap 1 2

theorem rank_eq_of_forall_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {p : Submodule ℂ M}
    (h : ∀ x, x ∈ p) : Module.rank ℂ p = Module.rank ℂ M := by
  rw [Submodule.eq_top_iff'.2 h, rank_top]

theorem rank_eq_zero_of_forall_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {p : Submodule ℂ M} (h : ∀ x ∈ p, x = 0) : Module.rank ℂ p = 0 := by
  rw [(Submodule.eq_bot_iff p).2 h, rank_bot]

/-- The sign representation `u ↦ u · id` of `ℤˣ = {±1}` on `ℂ`. -/
def sgnRep : Representation ℂ ℤˣ ℂ where
  toFun u := ((u : ℤ) : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

section Cocycle

variable {Γ A B : Type*} [Group Γ] [Group A] [Group B] [MulDistribMulAction Γ A]
  [MulDistribMulAction Γ B]

/-- `α(σ)(y) = ψ(σ • ψ⁻¹(σ⁻¹ • y))`. -/
theorem innerTwistCocycle_apply (ψ : A ≃* B) (σ : Γ) (y : B) :
    ψ.innerTwistCocycle σ y = ψ (σ • ψ.symm (σ⁻¹ • y)) := rfl

/-- The cocycle relation `α(στ) = α(σ) ∘ σ(α(τ))`, where `σ(φ) = σ ∘ φ ∘ σ⁻¹`. -/
theorem innerTwistCocycle_mul (ψ : A ≃* B) (σ τ : Γ) (y : B) :
    ψ.innerTwistCocycle (σ * τ) y =
      ψ.innerTwistCocycle σ (σ • ψ.innerTwistCocycle τ (σ⁻¹ • y)) := by
  simp only [innerTwistCocycle_apply, mul_smul, mul_inv_rev, inv_smul_smul,
    MulEquiv.symm_apply_apply]

/-- For the inner twist `ψ = Int(g)` of `G*` with itself, `α(σ) = Int(g σ(g)⁻¹)`: the cocycle of an
inner automorphism is inner, given by the coboundary of `g`. -/
theorem innerTwistCocycle_conj (g : B) (σ : Γ) :
    MulEquiv.innerTwistCocycle (MulAut.conj g) σ = MulAut.conj (g * (σ • g)⁻¹) := by
  ext y
  simp only [innerTwistCocycle_apply, MulAut.conj_apply, MulAut.conj_symm_apply, smul_mul',
    smul_inv', smul_inv_smul, mul_inv_rev, inv_inv, mul_assoc]

end Cocycle

/-- On `S₃` with `Γ = Aut(S₃)`, `ψ = Int((0 1))`, `σ = Int((1 2))`: `α(σ) = Int((0 1)(0 2))` sends
`(0 1)` to `(0 2)` (not to `(0 1)`, as the trivial cocycle would). -/
theorem innerTwistCocycle_S3 :
    MulEquiv.innerTwistCocycle (MulAut.conj (Equiv.swap (0 : Fin 3) 1))
      (MulAut.conj (Equiv.swap (1 : Fin 3) 2)) (Equiv.swap 0 1) = Equiv.swap 0 2 := by
  rw [innerTwistCocycle_conj]
  simp only [MulAut.smul_def, MulAut.conj_apply]
  decide

/-- With counting measures, `f_G(γ)` is the sum of `f(x⁻¹γx)` over the cosets `Sx`. -/
theorem centralizerOrbitalIntegral_count (S : Subgroup P3) (γ : P3)
    (hS : S ≤ Subgroup.centralizer {γ}) (f : P3 → ℂ) :
    (haarDataCount S).centralizerOrbitalIntegral γ hS f =
      ∑ q : Quotient (QuotientGroup.rightRel S), f (q.out⁻¹ * γ * q.out) := by
  unfold QuotientHaarData.centralizerOrbitalIntegral
  rw [show (haarDataCount S).quot = count from rfl, integral_count_fin]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- For `S = H_γ` the full centraliser, `f_G(γ)` is §1's `f_H(γ)`, `conjOrbitalIntegral`. -/
theorem centralizerOrbitalIntegral_centralizer {H : Type*} [Group H] [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {γ : H} (μ : QuotientHaarData H (Subgroup.centralizer {γ}))
    (f : H → ℂ) : μ.centralizerOrbitalIntegral γ le_rfl f = μ.conjOrbitalIntegral f := by
  unfold QuotientHaarData.centralizerOrbitalIntegral QuotientHaarData.conjOrbitalIntegral
  congr 1
  funext q
  conv_lhs => rw [← Quotient.out_eq q]
  rfl

/-- On `S₃` with `S = 1` and counting measures, the orbital integral of the indicator of `c₃` at
`c₃` counts the `x` with `x⁻¹ c₃ x = c₃`: `|Z(c₃)| = 3` (not `|S₃| · 1_{c₃}(c₃) = 6`). -/
theorem centralizerOrbitalIntegral_cycle :
    (haarDataCount ⊥).centralizerOrbitalIntegral c3 bot_le
      (fun x => if x = c3 then 1 else 0) = 3 := by
  rw [centralizerOrbitalIntegral_count]
  have hb : ∀ t : (⊥ : Subgroup P3), (t : P3) = 1 := fun t => Subgroup.mem_bot.mp t.2
  have h := sum_eq_sum_rightCoset (⊥ : Subgroup P3)
    (fun x : P3 => if x⁻¹ * c3 * x = c3 then (1 : ℂ) else 0)
  simp only [hb, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
    one_smul] at h
  rw [← h, Finset.sum_boole]
  norm_cast

theorem covolume_count (S : Subgroup P3) :
    (haarDataCount S).covolume = Nat.card (Quotient (QuotientGroup.rightRel S)) := by
  rw [QuotientHaarData.covolume, show (haarDataCount S).quot = count from rfl, count_univ,
    ENat.card_eq_coe_natCard]
  simp

/-- `vol(S₃\S₃) = 1` for counting measures: a single coset (not `|S₃| = 6`, the mass of `dh`). -/
theorem covolume_top : (haarDataCount ⊤).covolume = 1 := by
  have h := natCard_quot_mul ⊤
  rw [Subgroup.card_top, natCard_P3] at h
  rw [covolume_count, show Nat.card (Quotient (QuotientGroup.rightRel (⊤ : Subgroup P3))) = 1 by
    omega]
  simp

/-- `vol(1\S₃) = 6` for counting measures. -/
theorem covolume_bot : (haarDataCount ⊥).covolume = 6 := by
  have h := natCard_quot_mul ⊥
  rw [Subgroup.card_bot, mul_one] at h
  rw [covolume_count, h]
  rfl

/-- `vol(S\S₃) = |S\S₃|` agrees with Mathlib's `MeasureTheory.covolume S S₃ dh`, the `dh`-volume
of a fundamental domain of `S` acting on `S₃` by left multiplication (orbits the right cosets
`S x`), for EVERY subgroup `S`, with counting measures (`dt = count`). At `S = ⊤` both sides are
`1`, not the mass `6` of `dh`. -/
theorem covolume_eq_covolume (S : Subgroup P3) :
    (haarDataCount S).covolume = MeasureTheory.covolume S P3 (haarDataCount S).dh := by
  rw [QuotientHaarData.covolume, show (haarDataCount S).quot = count from rfl,
    show (haarDataCount S).dh = count from rfl,
    (isFundamentalDomain_range_out S).covolume_eq_volume, count_univ, ← Set.image_univ,
    count_apply MeasurableSet.of_discrete, Quotient.out_injective.encard_image, Set.encard_univ]

/-- The trivial representation occurs in itself with multiplicity `dim_ℂ ℂ`. -/
theorem continuousMultiplicity_trivial :
    (trivial ℂ ℤˣ ℂ).continuousMultiplicity (trivial ℂ ℤˣ ℂ) = Module.rank ℂ ℂ := by
  unfold Representation.continuousMultiplicity
  rw [rank_eq_of_forall_mem fun T => ?_]
  · exact (ContinuousLinearMap.toSpanSingletonLE ℂ ℂ ℂ).rank_eq.symm
  · exact fun h v => by simp

/-- The trivial representation occurs once in itself. -/
theorem continuousMultiplicity_trivial_eq_one :
    (trivial ℂ ℤˣ ℂ).continuousMultiplicity (trivial ℂ ℤˣ ℂ) = 1 := by
  rw [continuousMultiplicity_trivial, Module.rank_self]

/-- The trivial representation does not occur in the sign representation of `ℤˣ`. -/
theorem continuousMultiplicity_sgn : (trivial ℂ ℤˣ ℂ).continuousMultiplicity sgnRep = 0 := by
  unfold Representation.continuousMultiplicity
  refine rank_eq_zero_of_forall_eq_zero fun T hT => ContinuousLinearMap.ext fun v => ?_
  have h := hT (-1) v
  simp only [sgnRep, MonoidHom.coe_mk, OneHom.coe_mk, trivial_apply, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_smul, one_smul, LinearMap.neg_apply, LinearMap.id_apply] at h
  show T v = 0
  linear_combination h / 2

/-- The toy transfer `n ↦ 2n`: `f'(m) = m/2` on even `m`, `0` on odd `m`, matches `f(n) = n`
with `ell = range`, as in (3.3). -/
theorem isMatchingFunction_double :
    TraceFormula.IsMatchingFunction (fun n : ℕ => 2 * n) (Set.range fun n : ℕ => 2 * n) Set.univ
      (fun n => (n : ℂ)) (fun m => if Even m then ((m / 2 : ℕ) : ℂ) else 0) := by
  intro m _
  refine ⟨fun n hn => ?_, fun hm => ?_⟩
  · subst hn
    dsimp only
    rw [if_pos (even_two_mul n), Nat.mul_div_cancel_left n two_pos]
  · have : ¬ Even m := fun ⟨k, hk⟩ => hm ⟨k, show 2 * k = m by omega⟩
    dsimp only
    rw [if_neg this]

/-- A function agreeing with the transfer on its image but `1` off it does not match. -/
theorem not_isMatchingFunction_one_off_range :
    ¬ TraceFormula.IsMatchingFunction (fun n : ℕ => 2 * n) (Set.range fun n : ℕ => 2 * n)
      Set.univ (fun n => (n : ℂ)) (fun m => if Even m then ((m / 2 : ℕ) : ℂ) else 1) := by
  intro h
  have h1 := (h 1 trivial).2 (fun ⟨k, hk⟩ => by have : 2 * k = 1 := hk; omega)
  simp at h1

/-- At an unramified place ((3.1′), `reg = ell = univ`, `star` a bijection), matching is
`f*(γ*) = f(γ)` for every `γ`. -/
theorem isMatchingFunction_univ_iff {C C' : Type*} (e : C ≃ C') (fG : C → ℂ) (fG' : C' → ℂ) :
    TraceFormula.IsMatchingFunction e Set.univ Set.univ fG fG' ↔ ∀ γ, fG' (e γ) = fG γ := by
  constructor
  · intro h γ
    exact (h (e γ) trivial).1 γ rfl
  · intro h γ' _
    refine ⟨fun γ hγ => ?_, fun h' => absurd (Set.mem_univ γ') h'⟩
    subst hγ
    exact h γ

/-- `∏_{v ∈ {0,1}} f_v(x_v) = (2 · 3)(4 + 1) = 30`. -/
theorem productFunction_fin_two :
    TraceFormula.productFunction (G := fun _ : Fin 2 => ℂ) ![fun z => 2 * z, fun z => z + 1]
      ![3, 4] = 30 := by
  rw [TraceFormula.productFunction, finprod_eq_prod_of_fintype, Fin.prod_univ_two]
  norm_num

/-- Over infinitely many places, with all factors but one equal to `1`, the product is that one
factor. -/
theorem productFunction_almost_all_one :
    TraceFormula.productFunction (G := fun _ : ℕ => ℂ) (fun _ z => z)
      (fun v => if v = 0 then 5 else 1) = 5 := by
  rw [TraceFormula.productFunction, finprod_eq_single _ 0 (fun v hv => if_neg hv)]
  simp

/-- Over infinitely many places, with every factor `2` (infinitely many factors `≠ 1`, outside
`G*(𝔸)`), the `∏ᶠ` convention gives `1` (not `0`, nor a divergent product). -/
theorem productFunction_infinite_mulSupport :
    TraceFormula.productFunction (G := fun _ : ℕ => ℂ) (fun _ z => z) (fun _ => 2) = 1 := by
  rw [TraceFormula.productFunction]
  refine finprod_of_infinite_mulSupport ?_
  rw [Function.mulSupport_const (by norm_num)]
  exact Set.infinite_univ

end InnerFormMatchingSanity
