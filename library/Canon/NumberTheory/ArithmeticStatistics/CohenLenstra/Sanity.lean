import Canon.NumberTheory.ArithmeticStatistics.CohenLenstra
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Aut
import Mathlib.Data.Nat.Totient

open MeasureTheory FiniteAbelianPGroup

namespace NumberTheory.CohenLenstra.Sanity

/-- A prime is nonzero (instance form). -/
instance neZero_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- A power of a prime is nonzero (instance form). -/
instance neZero_prime_pow (p n : ℕ) [hp : Fact p.Prime] : NeZero (p ^ n) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- The automorphism group of `ℤ/n` has `φ(n)` elements. -/
theorem natCard_addAut_zmod (n : ℕ) [NeZero n] : Nat.card (AddAut (ZMod n)) = n.totient := by
  rw [Nat.card_congr (ZMod.AddAutEquivUnits n).toEquiv, Nat.card_congr Additive.toMul,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- For a prime `p`, `0 ≤ p⁻¹ < 1` in `ℝ`. -/
theorem inv_prime_mem (p : ℕ) [hp : Fact p.Prime] : 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)⟩

/-- For `0 ≤ x < 1` the series `∑_{i ≥ 0} log (1 - x^{i+1})` converges. -/
theorem summable_log_one_sub_pow {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun i : ℕ => Real.log (1 - x ^ (i + 1)) := by
  have hg : Summable fun i : ℕ => x ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  simpa only [← sub_eq_add_neg] using Real.summable_log_one_add_of_summable hg.neg

/-- The cyclic group `ℤ/p^n` as a finite abelian `p`-group. -/
def cyclic (p n : ℕ) [Fact p.Prime] : FiniteAbelianPGroup p where
  carrier := ZMod (p ^ n)
  isPGroup := IsPGroup.of_card (n := n) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])

/-- The elementary abelian group `(ℤ/p)²` as a finite abelian `p`-group. -/
def elemSq (p : ℕ) [Fact p.Prime] : FiniteAbelianPGroup p where
  carrier := ZMod p × ZMod p
  isPGroup := IsPGroup.of_card (n := 2)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq])

/-- `ℤ/4` as a finite abelian `2`-group. -/
def cyclicFour : FiniteAbelianPGroup 2 := cyclic 2 2

/-- `ℤ/p^n` has `p^n` elements. -/
theorem card_cyclic (p n : ℕ) [Fact p.Prime] : Nat.card (cyclic p n) = p ^ n :=
  Nat.card_zmod _

/-- `Aut(ℤ/p^n)` has `φ(p^n)` elements. -/
theorem natCard_addAut_cyclic (p n : ℕ) [Fact p.Prime] :
    Nat.card (AddAut (cyclic p n)) = (p ^ n).totient :=
  natCard_addAut_zmod (p ^ n)

/-- Every finite abelian `p`-group has order a power of `p`. -/
theorem card_eq_prime_pow {p : ℕ} [Fact p.Prime] (G : FiniteAbelianPGroup p) :
    ∃ n : ℕ, Nat.card G = p ^ n := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := Multiplicative G)).mp G.isPGroup
  exact ⟨n, (Nat.card_congr Multiplicative.toAdd).symm.trans hn⟩

/-- No finite abelian `2`-group has order `6`. -/
theorem card_ne_six (G : FiniteAbelianPGroup 2) : Nat.card G ≠ 6 := by
  obtain ⟨n, hn⟩ := card_eq_prime_pow G
  rw [hn]
  intro h
  have hn3 : n < 3 := by
    by_contra h'
    have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h] at h8
    norm_num at h8
  interval_cases n <;> simp_all

/-- Two finite abelian `p`-groups have the same class exactly when they are isomorphic groups. -/
theorem isoClass_eq_iff {p : ℕ} (G H : FiniteAbelianPGroup p) :
    (⟦G⟧ : IsoClass p) = ⟦H⟧ ↔ Nonempty (G ≃+ H) :=
  Quotient.eq

/-- `ℤ/p²` and `(ℤ/p)²` are not isomorphic: their isomorphism classes in `IsoClass p` differ. -/
theorem isoClass_cyclic_sq_ne_elemSq {p : ℕ} [hp : Fact p.Prime] :
    (⟦cyclic p 2⟧ : IsoClass p) ≠ ⟦elemSq p⟧ := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  have e' : ZMod (p ^ 2) ≃+ ZMod p × ZMod p := e
  have h1 : e' ((p : ℕ) • (1 : ZMod (p ^ 2))) = 0 := by
    rw [map_nsmul]
    ext <;> simp [nsmul_eq_mul]
  have h2 : (p : ℕ) • (1 : ZMod (p ^ 2)) = 0 := e'.injective (h1.trans (map_zero e').symm)
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h2
  have h3 := Nat.le_of_dvd hp.out.pos h2
  nlinarith [hp.out.two_le]

/-- For `p = 2`, `ℤ/2` is not in the trivial class, although both groups have a trivial
automorphism group. -/
theorem isoClass_trivial_ne_cyclic_two : (⟦cyclic 2 0⟧ : IsoClass 2) ≠ ⟦cyclic 2 1⟧ := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  have hc := Nat.card_congr e.toEquiv
  rw [card_cyclic, card_cyclic] at hc
  norm_num at hc

/-- The product `∏_{i ≥ 1} (1 - p^{-i})` converges: it is `exp ∑_{i ≥ 1} log (1 - p^{-i})`. -/
theorem cohenLenstraConstant_eq_exp {p : ℕ} [Fact p.Prime] :
    cohenLenstraConstant p = Real.exp (∑' i : ℕ, Real.log (1 - (p : ℝ)⁻¹ ^ (i + 1))) := by
  obtain ⟨h0, h1⟩ := inv_prime_mem p
  have hpos : ∀ i : ℕ, 0 < 1 - (p : ℝ)⁻¹ ^ (i + 1) := fun i =>
    sub_pos.mpr (pow_lt_one₀ h0 h1 (Nat.succ_ne_zero i))
  exact (Real.rexp_tsum_eq_tprod hpos (summable_log_one_sub_pow h0 h1)).symm

/-- The Cohen–Lenstra constant is positive. -/
theorem cohenLenstraConstant_pos {p : ℕ} [Fact p.Prime] : 0 < cohenLenstraConstant p := by
  rw [cohenLenstraConstant_eq_exp]
  exact Real.exp_pos _

/-- The Cohen–Lenstra constant is at most its first factor `1 - 1/p`. -/
theorem cohenLenstraConstant_le {p : ℕ} [Fact p.Prime] :
    cohenLenstraConstant p ≤ 1 - (p : ℝ)⁻¹ := by
  obtain ⟨h0, h1⟩ := inv_prime_mem p
  have key := (summable_log_one_sub_pow h0 h1).tsum_eq_zero_add
  have hT : ∑' i : ℕ, Real.log (1 - (p : ℝ)⁻¹ ^ (i + 1 + 1)) ≤ 0 :=
    tsum_nonpos fun i => Real.log_nonpos (sub_nonneg.mpr (pow_le_one₀ h0 h1.le))
      (by linarith [pow_nonneg h0 (i + 1 + 1)])
  have hpos : 0 < 1 - (p : ℝ)⁻¹ ^ (0 + 1) := by rw [zero_add, pow_one]; linarith
  rw [cohenLenstraConstant_eq_exp, key]
  calc Real.exp (Real.log (1 - (p : ℝ)⁻¹ ^ (0 + 1)) +
          ∑' i : ℕ, Real.log (1 - (p : ℝ)⁻¹ ^ (i + 1 + 1)))
      ≤ Real.exp (Real.log (1 - (p : ℝ)⁻¹ ^ (0 + 1))) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 - (p : ℝ)⁻¹ := by rw [Real.exp_log hpos, zero_add, pow_one]

/-- `η_∞(2) = 0.2887…` lies in `(0, 1/2]`; neither `0` nor the junk value `1`. -/
theorem cohenLenstraConstant_two :
    0 < cohenLenstraConstant 2 ∧ cohenLenstraConstant 2 ≤ 1 / 2 := by
  refine ⟨cohenLenstraConstant_pos, ?_⟩
  have h := cohenLenstraConstant_le (p := 2)
  norm_num at h ⊢
  linarith

/-- The class of `G` has mass `η_∞(p) / |Aut G|`. -/
theorem cohenLenstraMeasure_singleton {p : ℕ} [Fact p.Prime] (G : FiniteAbelianPGroup p) :
    cohenLenstraMeasure p {⟦G⟧} =
      ENNReal.ofReal (cohenLenstraConstant p / Nat.card (AddAut G)) := by
  rw [cohenLenstraMeasure, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single ⟦G⟧]
  · simp
  · intro c hc
    simp [hc]

/-- Degenerate case: the trivial group has mass `η_∞(p)`, the largest of all. -/
theorem cohenLenstraMeasure_trivial {p : ℕ} [Fact p.Prime] :
    cohenLenstraMeasure p {⟦cyclic p 0⟧} = ENNReal.ofReal (cohenLenstraConstant p) := by
  rw [cohenLenstraMeasure_singleton, natCard_addAut_cyclic, pow_zero, Nat.totient_one,
    Nat.cast_one, div_one]

/-- For `p = 2` the class of `ℤ/4` has mass `η_∞(2) / 2` (`|Aut ℤ/4| = 2`, not `4`). -/
theorem cohenLenstraMeasure_two_cyclicFour :
    cohenLenstraMeasure 2 {⟦cyclicFour⟧} = ENNReal.ofReal (cohenLenstraConstant 2 / 2) := by
  rw [cyclicFour, cohenLenstraMeasure_singleton, natCard_addAut_cyclic,
    Nat.totient_prime_pow Nat.prime_two two_pos]
  norm_num

/-- The class of `ℤ/p` has mass `η_∞(p) / (p - 1)`. -/
theorem cohenLenstraMeasure_cyclic_prime {p : ℕ} [hp : Fact p.Prime] :
    cohenLenstraMeasure p {⟦cyclic p 1⟧} =
      ENNReal.ofReal (cohenLenstraConstant p / ((p : ℝ) - 1)) := by
  rw [cohenLenstraMeasure_singleton, natCard_addAut_cyclic, pow_one, Nat.totient_prime hp.out,
    Nat.cast_sub hp.out.one_le, Nat.cast_one]

/-- Agreement with `Measure.sum`: on the classes of `0` and `ℤ/p` the Cohen–Lenstra measure is
the sum of the point masses `η_∞(p) δ_0 + η_∞(p)/(p - 1) δ_{ℤ/p}`. -/
theorem cohenLenstraMeasure_restrict_eq_sum {p : ℕ} [hp : Fact p.Prime] :
    (cohenLenstraMeasure p).restrict {⟦cyclic p 0⟧, ⟦cyclic p 1⟧} =
      Measure.sum ![ENNReal.ofReal (cohenLenstraConstant p) •
          Measure.dirac (⟦cyclic p 0⟧ : IsoClass p),
        ENNReal.ofReal (cohenLenstraConstant p / ((p : ℝ) - 1)) •
          Measure.dirac (⟦cyclic p 1⟧ : IsoClass p)] := by
  have hne : (⟦cyclic p 0⟧ : IsoClass p) ≠ ⟦cyclic p 1⟧ := by
    intro h
    obtain ⟨e⟩ := Quotient.exact h
    have hc := Nat.card_congr e.toEquiv
    rw [card_cyclic, card_cyclic, pow_zero, pow_one] at hc
    exact hp.out.one_lt.ne hc
  have key : ∀ (s : Set (IsoClass p)) (x : IsoClass p),
      cohenLenstraMeasure p (s ∩ {x}) = cohenLenstraMeasure p {x} * s.indicator 1 x := by
    intro s x
    by_cases hx : x ∈ s
    · simp [hx, Set.inter_singleton_of_mem hx]
    · simp [hx, Set.inter_singleton_eq_empty.mpr hx]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.sum_apply _ hs, tsum_fintype, Fin.sum_univ_two,
    Set.insert_eq, Set.inter_union_distrib_left,
    measure_union ((Set.disjoint_singleton.mpr hne).mono Set.inter_subset_right
      Set.inter_subset_right) (hs.inter MeasurableSet.of_discrete),
    key, key, cohenLenstraMeasure_trivial, cohenLenstraMeasure_cyclic_prime]
  simp

end NumberTheory.CohenLenstra.Sanity
