import Canon.NumberTheory.LocalField.UnitFiltration
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Complex

open ValuativeRel WithZero Polynomial MeasureTheory NumberField
open scoped NNReal Pointwise

noncomputable section

/-- On `ℝ` the normalised absolute value is the usual absolute value `|a|`.
Catalogue: nt-def-normalized-absolute-value. -/
theorem MeasureTheory.normalizedAbs_real (a : ℝ) : (normalizedAbs ℝ a : ℝ) = |a| := by
  by_cases h : a = 0
  · simp [normalizedAbs, h]
  rw [normalizedAbs, dif_neg h]
  have key : distribHaarChar ℝ (Units.mk0 a h) = Real.toNNReal |a| := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Set.Icc (0 : ℝ) 1)
      (by simp) (by simp) ?_
    have hset : (Units.mk0 a h) • Set.Icc (0 : ℝ) 1 = a • Set.Icc (0 : ℝ) 1 := by
      rfl
    rw [hset, Measure.addHaar_smul, Module.finrank_self, pow_one]
    rfl
  rw [key, Real.coe_toNNReal _ (abs_nonneg a)]

/-- On `ℂ` the normalised absolute value is the square `‖z‖²` of the usual absolute value.
Catalogue: nt-def-normalized-absolute-value. -/
theorem MeasureTheory.normalizedAbs_complex (z : ℂ) : (normalizedAbs ℂ z : ℝ) = ‖z‖ ^ 2 := by
  by_cases h : z = 0
  · simp [normalizedAbs, h]
  rw [normalizedAbs, dif_neg h]
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ z) = Complex.normSq z := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have key : distribHaarChar ℂ (Units.mk0 z h) = Real.toNNReal (Complex.normSq z) := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume)
      (s := Metric.closedBall (0 : ℂ) 1) (Metric.measure_closedBall_pos _ _ one_pos).ne'
      measure_closedBall_lt_top.ne ?_
    have hset : (Units.mk0 z h) • Metric.closedBall (0 : ℂ) 1 =
        (LinearMap.mulLeft ℝ z) '' Metric.closedBall (0 : ℂ) 1 := by
      rfl
    rw [hset, Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (Complex.normSq_nonneg z)]
    rfl
  rw [key, Real.coe_toNNReal _ (Complex.normSq_nonneg z), Complex.normSq_eq_norm_sq]

/-- On `ℚ_p` the normalised absolute value of `p` is `1/p`. (`ℤ_p` is the disjoint union of
the `p` translates `j + pℤ_p`, `0 ≤ j < p`, so `μ(p • ℤ_p) = μ(ℤ_p) / p`.)
Catalogue: nt-def-normalized-absolute-value. -/
theorem MeasureTheory.normalizedAbs_padic_p (p : ℕ) [Fact p.Prime] :
    (normalizedAbs ℚ_[p] (p : ℚ_[p]) : ℝ) = (p : ℝ)⁻¹ := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : MeasurableSpace ℚ_[p] := borel _
  have _ : BorelSpace ℚ_[p] := ⟨rfl⟩
  set μ : Measure ℚ_[p] := Measure.addHaar
  set B : Set ℚ_[p] := Metric.closedBall 0 1
  set C : Set ℚ_[p] := Metric.closedBall 0 (p : ℝ)⁻¹
  have hC : (Units.mk0 (p : ℚ_[p]) hp) • B = C := by
    change (p : ℚ_[p]) • B = C
    rw [_root_.smul_closedBall _ _ zero_le_one, smul_zero, Padic.norm_p, mul_one]
  have hle : ∀ y : ℚ_[p], ‖y‖ < 1 → ‖y‖ ≤ (p : ℝ)⁻¹ := fun y hy => by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one y (-1)).mpr (by simpa using hy)
    simpa using this
  have hcover : B = ⋃ j ∈ Finset.range p, ((j : ℚ_[p]) +ᵥ C) := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_vadd_set, vadd_eq_add, B, C,
      Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨n, hn, hmem⟩ := PadicInt.exists_mem_range (⟨x, hx⟩ : ℤ_[p])
      refine ⟨n, hn, x - n, hle _ ?_, by ring⟩
      exact (PadicInt.mem_nonunits).mp hmem
    · rintro ⟨j, -, y, hy, rfl⟩
      refine (Padic.nonarchimedean _ _).trans
        (max_le (by simpa using Padic.norm_int_le_one (p := p) j)
          (hy.trans (inv_le_one_of_one_le₀ hp1.le)))
  have hdisj : (Finset.range p : Set ℕ).PairwiseDisjoint (fun j : ℕ => (j : ℚ_[p]) +ᵥ C) := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    simp only [vadd_eq_add, C, Metric.mem_closedBall, dist_zero_right] at hy hz hyz
    have h1 : ‖(((i : ℤ) - j : ℤ) : ℚ_[p])‖ < 1 := by
      have : (((i : ℤ) - j : ℤ) : ℚ_[p]) = z - y := by push_cast; linear_combination -hyz
      rw [this, sub_eq_add_neg]
      refine lt_of_le_of_lt ((Padic.nonarchimedean _ _).trans ?_) (inv_lt_one_of_one_lt₀ hp1)
      rw [norm_neg]
      exact max_le hz hy
    rw [Padic.norm_intCast_lt_one_iff] at h1
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    omega
  have hB0 : μ B ≠ 0 := (Metric.measure_closedBall_pos μ 0 one_pos).ne'
  have hBtop : μ B ≠ ⊤ := (isCompact_closedBall (0 : ℚ_[p]) 1).measure_lt_top.ne
  have hsum : μ B = p * μ C := by
    rw [hcover, measure_biUnion_finset hdisj
      (fun j _ => Metric.isClosed_closedBall.measurableSet.const_vadd _)]
    simp only [measure_vadd, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [normalizedAbs, dif_neg hp]
  have key : distribHaarChar ℚ_[p] (Units.mk0 (p : ℚ_[p]) hp) = (p : ℝ≥0)⁻¹ := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := μ) hB0 hBtop ?_
    rw [hC, hsum, ← mul_assoc, ENNReal.coe_inv (by exact_mod_cast (Fact.out : p.Prime).ne_zero),
      ENNReal.coe_natCast, ENNReal.inv_mul_cancel (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      (ENNReal.natCast_ne_top p), one_mul]
  rw [key]
  push_cast
  rfl

namespace IsNonarchimedeanLocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Degenerate index: `𝔭^0 = 𝒪`.
Catalogue: nt-def-valuation-filtration-of-a-local-field. -/
theorem mem_valuationFiltration_zero_iff (x : K) : x ∈ valuationFiltration K 0 ↔ x ∈ 𝒪[K] := by
  change valuation K x ≤ (valueGroupWithZeroIsoInt K).symm (exp (-(0 : ℤ))) ↔ valuation K x ≤ 1
  rw [neg_zero, exp_zero, map_one]

/-- The filtration decreases: `𝔭^n ⊆ 𝔭^m` for `m ≤ n`.
Catalogue: nt-def-valuation-filtration-of-a-local-field. -/
theorem valuationFiltration_antitone {m n : ℤ} (h : m ≤ n) :
    valuationFiltration K n ≤ valuationFiltration K m := by
  intro x hx
  change valuation K x ≤ _ at hx ⊢
  exact hx.trans (OrderHomClass.mono (valueGroupWithZeroIsoInt K).symm
    (exp_le_exp.mpr (neg_le_neg h)))

/-- `𝔭^1` is the maximal ideal: `x ∈ 𝔭^1` iff `|x| < 1`.
Catalogue: nt-def-valuation-filtration-of-a-local-field. -/
theorem mem_valuationFiltration_one_iff (x : K) :
    x ∈ valuationFiltration K 1 ↔ valuation K x < 1 := by
  set e := valueGroupWithZeroIsoInt K
  change valuation K x ≤ e.symm (exp (-1)) ↔ _
  rw [← map_le_map_iff e, OrderMonoidIso.apply_symm_apply, ← map_lt_map_iff e, map_one,
    ← lt_mul_exp_iff_le exp_ne_zero, ← exp_add]
  norm_num

/-- Degenerate index: every unit of `𝒪` lies in `U^(0)`, i.e. `U^(0) = 𝒪ˣ`.
Catalogue: nt-def-principal-units-higher-unit-groups. -/
theorem units_mem_unitFiltration_zero (u : 𝒪[K]ˣ) :
    Units.map (𝒪[K].subtype.toMonoidHom) u ∈ unitFiltration K 0 := by
  refine Subgroup.mem_map_of_mem _ ?_
  rw [IsLocalRing.higherUnitGroup, MonoidHom.mem_ker]
  have : Subsingleton (𝒪[K] ⧸ 𝓂[K] ^ 0) :=
    Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
  exact Units.ext (Subsingleton.elim _ _)

/-- The unit filtration decreases: `U^(n+1) ⊆ U^(n)`.
Catalogue: nt-def-principal-units-higher-unit-groups. -/
theorem unitFiltration_succ_le (n : ℕ) : unitFiltration K (n + 1) ≤ unitFiltration K n := by
  refine Subgroup.map_mono ?_
  intro u hu
  rw [IsLocalRing.higherUnitGroup, MonoidHom.mem_ker, Units.ext_iff] at hu ⊢
  change Ideal.Quotient.mk (𝓂[K] ^ (n + 1)) (u : 𝒪[K]) = 1 at hu
  change Ideal.Quotient.mk (𝓂[K] ^ n) (u : 𝒪[K]) = 1
  rw [← map_one (Ideal.Quotient.mk (𝓂[K] ^ (n + 1))), Ideal.Quotient.eq] at hu
  rw [← map_one (Ideal.Quotient.mk (𝓂[K] ^ n)), Ideal.Quotient.eq]
  exact Ideal.pow_le_pow_right (Nat.le_succ n) hu

/-- Agreement with Canon's higher unit groups of a local ring: `U^(n)` is the image in `Kˣ` of
`IsLocalRing.higherUnitGroup 𝒪[K] n = ker(𝒪ˣ → (𝒪/𝔪^n)ˣ)`.
Catalogue: nt-def-principal-units-higher-unit-groups. -/
theorem unitFiltration_eq_map_higherUnitGroup (n : ℕ) :
    unitFiltration K n =
      (IsLocalRing.higherUnitGroup 𝒪[K] n).map (Units.map 𝒪[K].subtype.toMonoidHom) :=
  rfl

/-- `U^(1) = 1 + 𝔭`: a unit `u` of `K` lies in `U^(1)` iff `u - 1 ∈ 𝔭^1`. (For `n = 0` the
analogue fails: `U^(0) = 𝒪ˣ`, while `1 + 𝔭^0 = 1 + 𝒪` contains non-units.)
Catalogue: nt-def-principal-units-higher-unit-groups. -/
theorem mem_unitFiltration_one_iff (u : Kˣ) :
    u ∈ unitFiltration K 1 ↔ (u : K) - 1 ∈ valuationFiltration K 1 := by
  have hv := Valuation.integer.integers (valuation K)
  have hmem : ∀ x : 𝒪[K], x ∈ 𝓂[K] ↔ valuation K (x : K) < 1 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one]
    exact ⟨fun h => lt_of_le_of_ne (hv.map_le_one x) h, ne_of_lt⟩
  have hker : ∀ w : 𝒪[K]ˣ, w ∈ IsLocalRing.higherUnitGroup 𝒪[K] 1 ↔
      valuation K ((w : K) - 1) < 1 := fun w => by
    rw [IsLocalRing.higherUnitGroup, MonoidHom.mem_ker, Units.ext_iff]
    change Ideal.Quotient.mk (𝓂[K] ^ 1) (w : 𝒪[K]) = Ideal.Quotient.mk (𝓂[K] ^ 1) 1 ↔ _
    rw [Ideal.Quotient.eq, pow_one, hmem]
    rfl
  rw [mem_valuationFiltration_one_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hker w).mp hw
  · intro h
    have hu : valuation K (u : K) = 1 := by
      have := Valuation.map_add_eq_of_lt_right (valuation K) (x := (u : K) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    have hint : (u : K) ∈ 𝒪[K] := (Valuation.mem_integer_iff _ _).mpr hu.le
    obtain ⟨w, hw⟩ := hv.isUnit_of_one' (x := ⟨u, hint⟩) hu
    refine ⟨w, (hker w).mpr ?_, Units.ext ?_⟩
    · rw [hw]; exact h
    · change ((w : 𝒪[K]) : K) = u
      rw [hw]

/-- An unramified quasi-character (trivial on `𝒪ˣ = U^(0)`) has conductor exponent `0`.
Catalogue: nt-def-conductor-exponent-of-a-local-quasi-character,
nt-def-conductor-exponent-of-a-character. -/
theorem conductorExponent_eq_zero_of_unramified (ω : ContinuousMonoidHom Kˣ ℂˣ)
    (h : unitFiltration K 0 ≤ ω.toMonoidHom.ker) : conductorExponent K ω = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl h)

/-- A quasi-character trivial on `U^(1)` but not on `U^(0)` (tamely ramified) has conductor
exponent exactly `1`.
Catalogue: nt-def-conductor-exponent-of-a-local-quasi-character,
nt-def-conductor-exponent-of-a-character. -/
theorem conductorExponent_eq_one (ω : ContinuousMonoidHom Kˣ ℂˣ)
    (h1 : unitFiltration K 1 ≤ ω.toMonoidHom.ker) (h0 : ¬ unitFiltration K 0 ≤ ω.toMonoidHom.ker) :
    conductorExponent K ω = 1 := by
  unfold conductorExponent
  refine le_antisymm (Nat.sInf_le h1) ?_
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.sInf_eq_zero]
  rintro (h | h)
  · exact h0 h
  · have h1' : (1 : ℕ) ∈ {n | unitFiltration K n ≤ ω.toMonoidHom.ker} := h1
    rw [h] at h1'
    simp at h1'

/-- Minimality is attained: if `ω` is trivial on some `U^(n)`, it is trivial on `U^(m(ω))`.
Catalogue: nt-def-conductor-exponent-of-a-local-quasi-character,
nt-def-conductor-exponent-of-a-character. -/
theorem unitFiltration_conductorExponent_le (ω : ContinuousMonoidHom Kˣ ℂˣ) {n : ℕ}
    (h : unitFiltration K n ≤ ω.toMonoidHom.ker) :
    unitFiltration K (conductorExponent K ω) ≤ ω.toMonoidHom.ker :=
  Nat.sInf_mem (s := {m | unitFiltration K m ≤ ω.toMonoidHom.ker}) ⟨n, h⟩

end IsNonarchimedeanLocalField

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)]

/-- The Teichmüller representative reduces to the residue class it represents.
Catalogue: nt-con-teichmuller-representative. -/
theorem residue_teichmullerRep (a : ResidueField R) : residue R (teichmullerRep R a) = a := by
  have : Fact (ringChar (ResidueField R)).Prime :=
    ⟨CharP.char_is_prime (ResidueField R) (ringChar (ResidueField R))⟩
  have : CharP (R ⧸ maximalIdeal R) (ringChar (ResidueField R)) := ringChar.charP (ResidueField R)
  have : PerfectRing (R ⧸ maximalIdeal R) (ringChar (ResidueField R)) :=
    inferInstanceAs (PerfectRing (ResidueField R) (ringChar (ResidueField R)))
  exact Perfection.mk_teichmuller₀
    ((PerfectionMap.id (ringChar (ResidueField R)) (R ⧸ maximalIdeal R)).equiv a)

/-- Every Teichmüller representative is a root of `X^q - X`, `q = |k|`.
Catalogue: nt-con-teichmuller-representative. -/
theorem teichmullerRep_pow_card (a : ResidueField R) :
    teichmullerRep R a ^ Nat.card (ResidueField R) = teichmullerRep R a := by
  have : Fintype (ResidueField R) := Fintype.ofFinite _
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

end IsLocalRing

/-- The residue field `ℤ_[p] ⧸ 𝔪` of the `p`-adic integers is finite (it is `𝔽_p`, by Mathlib's
`PadicInt.residueField`); needed to evaluate `teichmullerRep ℤ_[p]`.
Catalogue: nt-con-teichmuller-representative. -/
instance PadicInt.finite_residueField (p : ℕ) [Fact p.Prime] :
    Finite (IsLocalRing.ResidueField ℤ_[p]) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv

/-- For `K = ℚ_p` (`k = 𝔽_p`) the Teichmüller representatives are roots of `X^p - X`,
i.e. `0` and the `(p-1)`-st roots of unity.
Catalogue: nt-con-teichmuller-representative. -/
theorem IsLocalRing.padicInt_teichmullerRep_pow (p : ℕ) [Fact p.Prime]
    (a : IsLocalRing.ResidueField ℤ_[p]) :
    IsLocalRing.teichmullerRep ℤ_[p] a ^ p = IsLocalRing.teichmullerRep ℤ_[p] a := by
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]
  simpa [hcard] using IsLocalRing.teichmullerRep_pow_card a

/-- For `K = ℚ_p` the set `S` of Teichmüller representatives is exactly `0` together with
the `(p-1)`-st roots of unity of `ℤ_p` (and `teichmullerRep` is a bijection of `𝔽_p` onto it).
Catalogue: nt-con-teichmuller-representative. -/
theorem IsLocalRing.padicInt_range_teichmullerRep (p : ℕ) [Fact p.Prime] :
    Set.range (IsLocalRing.teichmullerRep ℤ_[p]) = {0} ∪ {x | x ^ (p - 1) = 1} := by
  have hp := (Fact.out : p.Prime)
  set t := IsLocalRing.teichmullerRep ℤ_[p]
  have hcard : Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
    rw [Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]
  have : Fintype (IsLocalRing.ResidueField ℤ_[p]) := Fintype.ofFinite _
  have hpow : ∀ a, a ≠ 0 → t a ^ (p - 1) = 1 := fun a ha => by
    have h1 : a ^ (p - 1) = 1 := by
      simpa only [← hcard, Nat.card_eq_fintype_card] using FiniteField.pow_card_sub_one_eq_one a ha
    rw [← map_pow, h1, map_one]
  have hinj : Function.Injective t := fun a b h => by
    rw [← IsLocalRing.residue_teichmullerRep a, ← IsLocalRing.residue_teichmullerRep b]
    exact congrArg _ h
  have hsub : t '' {a | a ≠ 0} ⊆ {x | x ^ (p - 1) = 1} := by
    rintro _ ⟨a, ha, rfl⟩
    exact hpow a ha
  have hS : {x : ℤ_[p] | x ^ (p - 1) = 1} = ↑(nthRootsFinset (p - 1) (1 : ℤ_[p])) := by
    ext x
    rw [Finset.mem_coe, mem_nthRootsFinset (Nat.sub_pos_of_lt hp.one_lt)]
    rfl
  have hne : ({a | a ≠ 0} : Set (IsLocalRing.ResidueField ℤ_[p])) = Set.univ \ {0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
  have hle : ({x : ℤ_[p] | x ^ (p - 1) = 1}).ncard ≤ (t '' {a | a ≠ 0}).ncard := by
    classical
    rw [Set.ncard_image_of_injective _ hinj, hne,
      Set.ncard_sdiff_singleton_of_mem (Set.mem_univ 0), Set.ncard_univ, hcard, hS,
      Set.ncard_coe_finset, nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have heq := Set.eq_of_subset_of_ncard_le hsub hle (by rw [hS]; exact Finset.finite_toSet _)
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = 0
    · left
      rw [ha, map_zero]
      rfl
    · right
      exact hpow a ha
  · rintro (hx | hx)
    · rw [Set.mem_singleton_iff.mp hx]
      exact ⟨0, map_zero t⟩
    · rw [← heq] at hx
      obtain ⟨a, -, rfl⟩ := hx
      exact ⟨a, rfl⟩

/-- Compatibility of the projections `evalₐ` of an adic completion with the reductions
`R ⧸ I ^ n → R ⧸ I ^ m`, `m ≤ n`.
Catalogue: nt-def-tame-ramification. -/
theorem AdicCompletion.factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have hx : AdicCompletion.eval I R m x =
      AdicCompletion.transitionMap I R hle (AdicCompletion.eval I R n x) := (x.property hle).symm
  have h : ∀ k, (I ^ k • ⊤ : Ideal R) = I ^ k := fun k => by ext; simp
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
  have hm : AdicCompletion.eval I R m x = Submodule.Quotient.mk y := by rw [hx, ← hy]; rfl
  show Ideal.Quotient.factorPow I hle (Ideal.quotientEquivAlgOfEq R (h n)
    (AdicCompletion.eval I R n x)) =
      Ideal.quotientEquivAlgOfEq R (h m) (AdicCompletion.eval I R m x)
  rw [hm, ← hy]
  rfl

/-- `ℤ ⧸ (p)^n ≃+* ZMod (p^n)`.
Catalogue: nt-def-tame-ramification. -/
noncomputable def Int.quotientSpanPowEquivZMod (p n : ℕ) :
    ℤ ⧸ Ideal.span {(p : ℤ)} ^ n ≃+* ZMod (p ^ n) :=
  (Ideal.quotEquivOfEq (by rw [Ideal.span_singleton_pow]; push_cast; rfl)).trans
    (Int.quotientSpanNatEquivZMod (p ^ n))

/-- The `(p)`-adic completion of `ℤ` is `ℤ_p`: the two universal properties (`PadicInt.lift`,
`AdicCompletion.liftRingHom`) give mutually inverse ring maps.
Catalogue: nt-def-tame-ramification. -/
noncomputable def Int.adicCompletionSpanEquivPadicInt (p : ℕ) [Fact p.Prime] :
    AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ≃+* ℤ_[p] := by
  set I := Ideal.span {(p : ℤ)}
  let φ : AdicCompletion I ℤ →+* ℤ_[p] :=
    PadicInt.lift (f := fun k => (Int.quotientSpanPowEquivZMod p k).toRingHom.comp
      (AdicCompletion.evalₐ I k).toRingHom) (fun k1 k2 hk => by
        refine RingHom.ext fun x => ?_
        change ZMod.castHom (pow_dvd_pow p hk) _
            (Int.quotientSpanPowEquivZMod p k2 (AdicCompletion.evalₐ I k2 x)) =
          Int.quotientSpanPowEquivZMod p k1 (AdicCompletion.evalₐ I k1 x)
        rw [← AdicCompletion.factorPow_evalₐ I hk x]
        generalize AdicCompletion.evalₐ I k2 x = y
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        simp [Int.quotientSpanPowEquivZMod, Int.quotientSpanNatEquivZMod])
  let ψ : ℤ_[p] →+* AdicCompletion I ℤ :=
    AdicCompletion.liftRingHom I (fun n => (Int.quotientSpanPowEquivZMod p n).symm.toRingHom.comp
      (PadicInt.toZModPow n)) (fun {m n} hle => by
        rw [← PadicInt.zmod_cast_comp_toZModPow m n hle, ← RingHom.comp_assoc,
          ← RingHom.comp_assoc]
        congr 1
        exact Subsingleton.elim _ _)
  refine RingEquiv.ofRingHom φ ψ ?_ ?_
  · ext x
    refine PadicInt.ext_of_toZModPow.mp fun n => ?_
    change (PadicInt.toZModPow n).comp φ (ψ x) = _
    rw [PadicInt.lift_spec]
    change Int.quotientSpanPowEquivZMod p n (AdicCompletion.evalₐ I n (ψ x)) =
      PadicInt.toZModPow n x
    simp only [ψ]
    rw [AdicCompletion.evalₐ_liftRingHom]
    simp
  · refine RingHom.ext fun x => ?_
    refine AdicCompletion.ext_evalₐ fun n => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, ψ,
      AdicCompletion.evalₐ_liftRingHom]
    change (Int.quotientSpanPowEquivZMod p n).symm ((PadicInt.toZModPow n).comp φ x) = _
    rw [PadicInt.lift_spec]
    simp

/-- Degenerate case: no prime contains `1`, so every ring is tame at `q = 1`.
Catalogue: nt-def-tame-ramification. -/
theorem isTameAt_one (A : Type*) [CommRing A] : IsTameAt A 1 := by
  refine ⟨one_pos, fun p _ P hP h1 _ => ?_⟩
  rw [Nat.cast_one] at h1
  exact absurd ((Ideal.eq_top_iff_one P).mpr h1) hP.ne_top

/-- Degenerate case: `q` must be positive, so no ring is tame at `0`.
Catalogue: nt-def-tame-ramification. -/
theorem not_isTameAt_zero (A : Type*) [CommRing A] : ¬ IsTameAt A 0 :=
  fun h => lt_irrefl 0 h.1

/-- At `K = ℚ` (`𝒪_ℚ = ℤ`): `ℤ` is tame at every `q > 0`. The only prime containing `q`
and `p` is `(p)`, and `lim ℤ/(p)^m = ℤ_p ≅ ℤ_p[X]/(X - q)` (`R = ℤ_p`, `e = 1`, `u = 1`).
Catalogue: nt-def-tame-ramification. -/
theorem isTameAt_int {q : ℕ} (hq : 0 < q) : IsTameAt ℤ q := by
  refine ⟨hq, fun p _ P hP _ hpP => ?_⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp Fact.out).irreducible
  obtain rfl : Ideal.span {(p : ℤ)} = P :=
    hmax.eq_of_le hP.ne_top ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
  refine ⟨ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, 1, 1, one_pos, (Fact.out : p.Prime).not_dvd_one, ⟨?_⟩⟩
  refine (Int.adicCompletionSpanEquivPadicInt p).trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (q : ℤ_[p])).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq ?_))
  rw [pow_one, Units.val_one, one_mul]

/-- Non-vacuous non-instance: `𝔽_2` is not tame at `2`. The prime `(0)` contains `2`, and the
completion `𝔽_2` has characteristic `2`, while `R[X]/(X^e - 2u)` (`R` free over `ℤ_2`, `e > 0`)
does not: `2` is not a multiple of the monic `X^e - 2u` of positive degree.
Catalogue: nt-def-tame-ramification. -/
theorem not_isTameAt_zmod_two : ¬ IsTameAt (ZMod 2) 2 := by
  rintro ⟨-, h⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 : ((2 : ℕ) : ZMod 2) = 0 := rfl
  obtain ⟨R, _, _, _, _, _, _, e, u, he, -, ⟨f⟩⟩ :=
    h 2 ⊥ Ideal.isPrime_bot (by rw [h0]; exact Ideal.zero_mem _)
      (by rw [h0]; exact Ideal.zero_mem _)
  have h2 : (2 : AdicCompletion (⊥ : Ideal (ZMod 2)) (ZMod 2)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (AdicCompletion (⊥ : Ideal (ZMod 2)) (ZMod 2))) 2,
      show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]
  have h2' :
      Ideal.Quotient.mk (Ideal.span {X ^ e - C ((u : R) * ((2 : ℕ) : R))}) (2 : R[X]) = 0 := by
    rw [map_ofNat, ← map_ofNat f 2, h2, map_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2'
  obtain ⟨g, hg⟩ := h2'
  have hR2 : (2 : R) ≠ 0 := by
    intro h2R
    have := FaithfulSMul.algebraMap_injective ℤ_[2] R
    exact two_ne_zero (this (by rw [map_ofNat, h2R, map_zero]))
  have hC : (2 : R[X]) ≠ 0 := fun h => hR2 (by simpa using congrArg (coeff · 0) h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hC (by rw [hg, mul_zero])
  have := congrArg natDegree hg
  rw [natDegree_mul (X_pow_sub_C_ne_zero he _) hg0, natDegree_X_pow_sub_C, natDegree_ofNat] at this
  omega

/-- The trivial extension is unramified.
Catalogue: nt-def-unramified-extension-3. -/
theorem Algebra.isUnramifiedAtNonzeroPrimes_self (R : Type*) [CommRing R] :
    Algebra.IsUnramifiedAtNonzeroPrimes R R := fun P hP _ => by
  have := hP
  exact Ideal.ramificationIdx_eq_one P R

/-- `ℚ(ζ₃)/ℚ` is ramified: the prime `(ζ₃ - 1)` above `3` has ramification index `2`.
Catalogue: nt-def-unramified-extension-3. -/
theorem Algebra.not_isUnramifiedAtNonzeroPrimes_of_isCyclotomicExtension_three (K : Type*)
    [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] :
    ¬ Algebra.IsUnramifiedAtNonzeroPrimes ℤ (𝓞 K) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ K := by
    rw [zero_add, pow_one]; infer_instance
  have : NeZero (3 ^ (0 + 1) : ℕ) := ⟨by norm_num⟩
  have hζ := IsCyclotomicExtension.zeta_spec (3 ^ (0 + 1)) ℚ K
  intro h
  have h1 := h _ (IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 3 0 hζ)
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hζ.zeta_sub_one_prime.ne_zero)
  rw [IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one 3 0 hζ] at h1
  norm_num at h1

/-- Agreement with Mathlib's `Algebra.Unramified` for a finite torsion-free extension `S` of a
characteristic-zero domain `R` with finite quotients by nonzero ideals (e.g. `ℤ`, `𝓞 K`): the
residue fields at nonzero primes are finite, hence perfect, so `e = 1` iff `IsUnramifiedAt`
(`Ideal.ramificationIdx_eq_one_iff`), and the zero prime is unramified in characteristic zero.
Catalogue: nt-def-unramified-extension-3. -/
theorem Algebra.isUnramifiedAtNonzeroPrimes_iff_unramified (R S : Type*) [CommRing R] [IsDomain R]
    [CharZero R] [Ring.HasFiniteQuotients R] [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Finite R S] [Module.IsTorsionFree R S] :
    Algebra.IsUnramifiedAtNonzeroPrimes R S ↔ Algebra.Unramified R S := by
  rw [Algebra.unramified_iff_forall]
  constructor
  · rintro h ⟨P, hP⟩
    rcases eq_or_ne P ⊥ with rfl | hPbot
    · exact Algebra.isUnramifiedAt_bot
    · have : Finite (R ⧸ P.under R) :=
        Ring.HasFiniteQuotients.finiteQuotient (Ideal.under_ne_bot R hPbot)
      have := Fintype.ofFinite (P.under R).ResidueField
      exact Ideal.ramificationIdx_eq_one_iff.mp (h P hP hPbot)
  · intro h P hP _
    have := h ⟨P, hP⟩
    exact Ideal.ramificationIdx_eq_one P R

/-- Agreement with Mathlib's `Algebra.Unramified` for an extension of number fields `L/K`.
Catalogue: nt-def-unramified-extension-3. -/
theorem Algebra.isUnramifiedAtNonzeroPrimes_ringOfIntegers_iff (K L : Type*) [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    Algebra.IsUnramifiedAtNonzeroPrimes (𝓞 K) (𝓞 L) ↔ Algebra.Unramified (𝓞 K) (𝓞 L) :=
  Algebra.isUnramifiedAtNonzeroPrimes_iff_unramified _ _

/-- Test (Minkowski): `ℚ` has no nontrivial extension unramified at every finite prime.
Catalogue: nt-def-unramified-extension-3. -/
theorem Algebra.finrank_eq_one_of_isUnramifiedAtNonzeroPrimes (L : Type*) [Field L]
    [NumberField L] (h : Algebra.IsUnramifiedAtNonzeroPrimes ℤ (𝓞 L)) :
    Module.finrank ℚ L = 1 :=
  have := (Algebra.isUnramifiedAtNonzeroPrimes_iff_unramified ℤ (𝓞 L)).mp h
  NumberField.finrank_eq_one_of_unramified (𝒪 := 𝓞 L)

/-- Degenerate case: the zero polynomial has an empty Newton polygon.
Catalogue: nt-con-newton-polygon. -/
theorem Polynomial.newtonPolygon_zero {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) :
    (0 : K[X]).newtonPolygon v = ∅ := by
  unfold Polynomial.newtonPolygon
  dsimp only
  have hpts : {P : ℝ × ℝ | ∃ i ≤ (0 : K[X]).natDegree, ∃ m : ℤ,
      v ((0 : K[X]).coeff ((0 : K[X]).natDegree - i)) = m ∧ P = ((i : ℝ), (m : ℝ))} = ∅ := by
    ext P
    simp
  rw [hpts, convexHull_empty]
  simp

/-- For `f = X² - p` over `ℚ_p` the Newton polygon is the single segment from `(0, 0)`
to `(2, 1)` (slope `1/2`: both roots have valuation `1/2`).
Catalogue: nt-con-newton-polygon. -/
theorem Polynomial.newtonPolygon_X_sq_sub_p (p : ℕ) [Fact p.Prime] :
    (X ^ 2 - C (p : ℚ_[p])).newtonPolygon Padic.addValuation =
      segment ℝ ((0 : ℝ), (0 : ℝ)) ((2 : ℝ), (1 : ℝ)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdeg : (X ^ 2 - C (p : ℚ_[p])).natDegree = 2 := natDegree_X_pow_sub_C
  have hc2 : (X ^ 2 - C (p : ℚ_[p])).coeff 2 = 1 := by simp [coeff_X_pow]
  have hc1 : (X ^ 2 - C (p : ℚ_[p])).coeff 1 = 0 := by simp [coeff_X_pow]
  have hc0 : (X ^ 2 - C (p : ℚ_[p])).coeff 0 = -(p : ℚ_[p]) := by simp [coeff_X_pow]
  have e0 : Padic.addValuation ((X ^ 2 - C (p : ℚ_[p])).coeff (2 - 0)) = ((0 : ℤ) : WithTop ℤ) := by
    rw [Nat.sub_zero, hc2, AddValuation.map_one]
    rfl
  have e1 : Padic.addValuation ((X ^ 2 - C (p : ℚ_[p])).coeff (2 - 1)) = ⊤ := by
    rw [show (2 : ℕ) - 1 = 1 from rfl, hc1, AddValuation.map_zero]
  have e2 : Padic.addValuation ((X ^ 2 - C (p : ℚ_[p])).coeff (2 - 2)) = ((1 : ℤ) : WithTop ℤ) := by
    rw [Nat.sub_self, hc0, AddValuation.map_neg, Padic.addValuation.apply hp0, Padic.valuation_p]
  have hpts : {P : ℝ × ℝ | ∃ i ≤ (2 : ℕ), ∃ m : ℤ,
      Padic.addValuation ((X ^ 2 - C (p : ℚ_[p])).coeff (2 - i)) = m ∧ P = ((i : ℝ), (m : ℝ))} =
      {((0 : ℝ), (0 : ℝ)), ((2 : ℝ), (1 : ℝ))} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, m, hv, rfl⟩
      interval_cases i
      · obtain rfl : m = 0 := WithTop.coe_injective (hv.symm.trans e0)
        left; simp
      · exact absurd (hv.symm.trans e1) WithTop.coe_ne_top
      · obtain rfl : m = 1 := WithTop.coe_injective (hv.symm.trans e2)
        right; norm_num
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, 0, e0, by simp⟩
      · exact ⟨2, le_rfl, 1, e2, by norm_num⟩
  unfold Polynomial.newtonPolygon
  dsimp only
  rw [hdeg, hpts, convexHull_pair]
  ext P
  refine ⟨fun h => h.1, fun hP => ⟨hP, fun Q hQ hQP => ?_⟩⟩
  obtain ⟨a, b, -, -, -, rfl⟩ := hP
  obtain ⟨a', b', -, -, -, rfl⟩ := hQ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    zero_add, mul_one] at hQP ⊢
  linarith

namespace LaurentSeries

variable {K k : Type*} [Field K] [Field k] (φ : K ≃+* LaurentSeries k)

/-- `res(t⁻¹) = 1`.
Catalogue: nt-def-residue-map. -/
theorem residueMap_single_neg_one : residueMap φ (φ.symm (HahnSeries.single (-1) 1)) = 1 := by
  change (φ (φ.symm (HahnSeries.single (-1 : ℤ) (1 : k)))).coeff (-1) = 1
  rw [RingEquiv.apply_symm_apply, HahnSeries.coeff_single_same]

/-- `res(t^i) = 0` for `i ≠ -1`.
Catalogue: nt-def-residue-map. -/
theorem residueMap_single_of_ne {i : ℤ} (hi : i ≠ -1) :
    residueMap φ (φ.symm (HahnSeries.single i 1)) = 0 := by
  change (φ (φ.symm (HahnSeries.single i (1 : k)))).coeff (-1) = 0
  rw [RingEquiv.apply_symm_apply, HahnSeries.coeff_single_of_ne (Ne.symm hi)]

end LaurentSeries
