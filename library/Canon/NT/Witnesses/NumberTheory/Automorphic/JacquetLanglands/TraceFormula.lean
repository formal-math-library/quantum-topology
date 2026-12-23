import Canon.NumberTheory.Automorphic.JacquetLanglands.TraceFormula
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace

namespace NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.TraceFormula

open IsDedekindDomain NumberField
open scoped RestrictedProduct

/-- `p` is prime for the prime `p` of a height-one prime `v` of `ℤ`. -/
instance primesEquiv_fact (v : HeightOneSpectrum ℤ) :
    Fact (Rat.HeightOneSpectrum.primesEquiv v).1.Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

/-- `ℚ_v` is locally compact, through the continuous isomorphism `ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletion_locallyCompactSpace (v : HeightOneSpectrum ℤ) :
    LocallyCompactSpace (v.adicCompletion ℚ) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph
    |>.isClosedEmbedding.locallyCompactSpace

/-- `z ∈ ℤ_v` iff its image in `ℚ_[p]` under `ℚ_v ≃ ℚ_[p]` has norm at most `1`. -/
theorem mem_ratAdicCompletionIntegers_iff (v : HeightOneSpectrum ℤ) (z : v.adicCompletion ℚ) :
    z ∈ v.adicCompletionIntegers ℚ ↔ ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv v z‖ ≤ 1 := by
  have hb := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  refine ⟨fun hz => hb.mapsTo hz, fun hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hb.surjOn (show _ ∈ PadicInt.subring _ from hz)
  rwa [← (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).injective hzy]

/-- `ℤ_v` is compact: it is the preimage of the closed unit ball of `ℚ_[p]` under `ℚ_v ≃ ℚ_[p]`. -/
instance ratAdicCompletionIntegers_compactSpace (v : HeightOneSpectrum ℤ) :
    CompactSpace (v.adicCompletionIntegers ℚ) := by
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  have hs : (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) =
      e.toHomeomorph ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact mem_ratAdicCompletionIntegers_iff v x
  have hc : IsCompact (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) := by
    rw [hs]
    exact e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 1)
  exact isCompact_iff_compactSpace.mp hc

/-- The finite adèles `𝔸ᶠ_ℚ` are locally compact. -/
instance ratFiniteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
  haveI : Fact (∀ v : HeightOneSpectrum ℤ,
      IsOpen (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    ⟨fun _ ↦ Valued.isOpen_valuationSubring _⟩
  haveI : WeaklyLocallyCompactSpace (FiniteAdeleRing ℤ ℚ) :=
    inferInstanceAs (WeaklyLocallyCompactSpace
      (Πʳ v : HeightOneSpectrum ℤ, [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]))
  inferInstance

/-- The adèles `𝔸_ℚ = 𝔸_{ℚ,∞} × 𝔸ᶠ_ℚ` are locally compact. -/
instance ratAdeleRing_locallyCompactSpace : LocallyCompactSpace (AdeleRing ℤ ℚ) :=
  inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

/-- In `ℚ_[p]` every `x` is within `1` of some `m / p ^ n` with `m ∈ ℤ`. -/
theorem padic_exists_sub_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ m : ℤ, ∃ n : ℕ, ‖x - ((m / (p : ℚ) ^ n : ℚ) : ℚ_[p])‖ ≤ 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set n := (-x.valuation).toNat
  have hy : ‖x * (p : ℚ_[p]) ^ n‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx, ← zpow_add₀
      (by positivity)]
    exact zpow_le_one_of_nonpos₀ hp.le (by omega)
  let y : ℤ_[p] := ⟨_, hy⟩
  refine ⟨(PadicInt.appr y n : ℤ), n, ?_⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n y)
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hxz : x - (((PadicInt.appr y n : ℤ) / (p : ℚ) ^ n : ℚ) : ℚ_[p]) = (z : ℚ_[p]) := by
    have h := congrArg (fun w : ℤ_[p] => (w : ℚ_[p])) hz
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at h
    push_cast
    field_simp
    linear_combination -h
  rw [hxz]
  exact z.2

/-- For primes `p ≠ q`, `m / p ^ n` is a `q`-adic integer. -/
theorem padic_norm_div_pow_le_one {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hpq : p ≠ q)
    (m : ℤ) (n : ℕ) : ‖((m / (p : ℚ) ^ n : ℚ) : ℚ_[q])‖ ≤ 1 := by
  have h1 : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hpq.symm)
  push_cast
  rw [norm_div, norm_pow, h1, one_pow, div_one]
  exact Padic.norm_int_le_one m

/-- The image of `r ∈ ℚ` in `ℚ_v` goes to `r ∈ ℚ_[p]`. -/
theorem padicEquiv_algebraMap (v : HeightOneSpectrum ℤ) (r : ℚ) :
    Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (algebraMap ℚ (v.adicCompletion ℚ) r) =
      (r : ℚ_[Rat.HeightOneSpectrum.primesEquiv v]) := by
  exact ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).commutes r).trans
    (eq_ratCast _ r)

/-- Strong approximation for `ℚ`, by induction on the finite set of places where `x` is not
integral: if `x_w ∈ ℤ_w` off `S`, then `x - r` is integral everywhere for some `r ∈ ℚ`. -/
theorem finiteAdele_exists_sub_mem_aux (S : Finset (HeightOneSpectrum ℤ)) :
    ∀ x : FiniteAdeleRing ℤ ℚ, (∀ w ∉ S, x w ∈ w.adicCompletionIntegers ℚ) →
      ∃ r : ℚ, ∀ w, x w - algebraMap ℚ _ r ∈ w.adicCompletionIntegers ℚ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    exact ⟨0, fun w => by simpa using hx w (Finset.notMem_empty w)⟩
  | insert v S hv ih =>
    intro x hx
    obtain ⟨m, n, hmn⟩ := padic_exists_sub_norm_le_one _
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (x v))
    set r₀ : ℚ := m / ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℚ) ^ n
    obtain ⟨r, hr⟩ := ih (x - algebraMap ℚ _ r₀) fun w hw => by
      change x w - algebraMap ℚ (w.adicCompletion ℚ) r₀ ∈ _
      by_cases hwv : w = v
      · subst hwv
        rw [mem_ratAdicCompletionIntegers_iff, map_sub, padicEquiv_algebraMap]
        exact hmn
      · refine sub_mem (hx w (by simp [hwv, hw])) ?_
        rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]
        exact padic_norm_div_pow_le_one (Rat.HeightOneSpectrum.primesEquiv v).2
          (fun h => hwv ((Rat.HeightOneSpectrum.primesEquiv).injective
            (Nat.Primes.coe_nat_injective h)).symm) m n
    refine ⟨r₀ + r, fun w => ?_⟩
    have := hr w
    change x w - algebraMap ℚ (w.adicCompletion ℚ) r₀ - algebraMap ℚ _ r ∈ _ at this
    rwa [map_add, ← sub_sub]

/-- **Strong approximation for `ℚ`**: `𝔸ᶠ_ℚ = ℚ + ∏_p ℤ_p`. -/
theorem finiteAdele_exists_sub_mem (x : FiniteAdeleRing ℤ ℚ) :
    ∃ r : ℚ, ∀ w, x w - algebraMap ℚ _ r ∈ w.adicCompletionIntegers ℚ := by
  have hfin : {w | x w ∉ w.adicCompletionIntegers ℚ}.Finite := Filter.eventually_cofinite.1 x.2
  exact finiteAdele_exists_sub_mem_aux hfin.toFinset x fun w hw => by
    simpa using hw

/-- `ℚ ∩ ∏_p ℤ_p = ℤ`: a rational number integral at every finite place is an integer. -/
theorem rat_mem_range_intCast_of_forall_mem (r : ℚ)
    (h : ∀ w : HeightOneSpectrum ℤ, algebraMap ℚ (w.adicCompletion ℚ) r ∈
      w.adicCompletionIntegers ℚ) : ∃ m : ℤ, (m : ℚ) = r := by
  obtain ⟨m, hm⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ r fun w => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (R := ℤ) (v := w) r]
    exact h w
  exact ⟨m, by simpa using hm⟩

section SelfDual

open MeasureTheory Set
open scoped ENNReal

/-- The real place of `ℚ` as a ring homomorphism `𝔸_{ℚ,∞} → ℝ`. -/
noncomputable def infiniteAdeleToReal : InfiniteAdeleRing ℚ →+* ℝ :=
  (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
    (Pi.evalRingHom (fun v : InfinitePlace ℚ => v.Completion) default)

/-- The real place of `ℚ` as a homeomorphism `𝔸_{ℚ,∞} ≃ₜ ℝ`. -/
noncomputable def infiniteAdeleHomeomorphReal : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
  (Homeomorph.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph

theorem infiniteAdeleHomeomorphReal_apply (x : InfiniteAdeleRing ℚ) :
    infiniteAdeleHomeomorphReal x = infiniteAdeleToReal x := rfl

theorem infiniteAdeleToReal_algebraMap (r : ℚ) :
    infiniteAdeleToReal (algebraMap ℚ (InfiniteAdeleRing ℚ) r) = r :=
  eq_ratCast (infiniteAdeleToReal.comp (algebraMap ℚ (InfiniteAdeleRing ℚ))) r

/-- The integral finite adèles `∏_p ℤ_p ⊆ 𝔸ᶠ_ℚ`. -/
def finiteIntegralAdeles : Set (FiniteAdeleRing ℤ ℚ) :=
  {y | ∀ w, y w ∈ w.adicCompletionIntegers ℚ}

theorem isOpen_finiteIntegralAdeles : IsOpen finiteIntegralAdeles :=
  RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (fun _ ↦ Valued.isOpen_valuationSubring _)

theorem isCompact_finiteIntegralAdeles : IsCompact finiteIntegralAdeles := by
  have : ∀ v : HeightOneSpectrum ℤ,
      CompactSpace (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)) :=
    fun v => ratAdicCompletionIntegers_compactSpace v
  have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
    (R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ)
    (A := fun v => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (𝓕 := Filter.cofinite)).continuous
  rwa [RestrictedProduct.range_structureMap] at h

/-- The fundamental domain `[0, 1) × ∏_p ℤ_p` for `ℚ` in `𝔸_ℚ`. -/
def adeleFundamentalDomain : Set (AdeleRing ℤ ℚ) :=
  {x | infiniteAdeleToReal x.1 ∈ Ico 0 1 ∧ x.2 ∈ finiteIntegralAdeles}

/-- Two points of the fundamental domain differing by `q ∈ ℚ` coincide: `ℚ ∩ ∏_p ℤ_p = ℤ` and
`ℤ ∩ (-1, 1) = 0`. -/
theorem eq_zero_of_mem_adeleFundamentalDomain (q : ℚ) {y : AdeleRing ℤ ℚ}
    (hy : y ∈ adeleFundamentalDomain) (hqy : algebraMap ℚ _ q + y ∈ adeleFundamentalDomain) :
    q = 0 := by
  obtain ⟨m, rfl⟩ := rat_mem_range_intCast_of_forall_mem q fun w => by
    have h := sub_mem (hqy.2 w) (hy.2 w)
    change algebraMap ℚ (w.adicCompletion ℚ) q + y.2 w - y.2 w ∈ _ at h
    rwa [add_sub_cancel_right] at h
  have h1 := hqy.1
  change infiniteAdeleToReal (algebraMap ℚ _ (m : ℚ) + y.1) ∈ Ico 0 1 at h1
  rw [map_add, infiniteAdeleToReal_algebraMap] at h1
  have h2 := hy.1
  have hlt : ((m : ℚ) : ℝ) < 1 := by linarith [h1.2, h2.1]
  have hgt : -1 < ((m : ℚ) : ℝ) := by linarith [h1.1, h2.2]
  push_cast at hlt hgt ⊢
  have : m = 0 := by
    have := (Int.cast_lt (R := ℝ)).1 (by simpa using hlt : (m : ℝ) < ((1 : ℤ) : ℝ))
    have := (Int.cast_lt (R := ℝ)).1 (by simpa using hgt : ((-1 : ℤ) : ℝ) < (m : ℝ))
    omega
  simp [this]

theorem existsUnique_vadd_mem_adeleFundamentalDomain (x : AdeleRing ℤ ℚ) :
    ∃! g : (algebraMap ℚ (AdeleRing ℤ ℚ)).range.toAddSubgroup,
      g +ᵥ x ∈ adeleFundamentalDomain := by
  obtain ⟨r, hr⟩ := finiteAdele_exists_sub_mem x.2
  set n : ℤ := ⌊infiniteAdeleToReal x.1 - r⌋
  set q₀ : ℚ := -(r + n)
  have hg₀ : algebraMap ℚ _ q₀ + x ∈ adeleFundamentalDomain := by
    refine ⟨?_, fun w => ?_⟩
    · change infiniteAdeleToReal (algebraMap ℚ _ q₀ + x.1) ∈ Ico 0 1
      rw [map_add, infiniteAdeleToReal_algebraMap]
      have h0 := Int.fract_nonneg (infiniteAdeleToReal x.1 - r)
      have h1 := Int.fract_lt_one (infiniteAdeleToReal x.1 - r)
      rw [Int.fract] at h0 h1
      simp only [q₀]
      push_cast
      constructor <;> linarith
    · change algebraMap ℚ (w.adicCompletion ℚ) q₀ + x.2 w ∈ _
      have : algebraMap ℚ (w.adicCompletion ℚ) q₀ + x.2 w =
          (x.2 w - algebraMap ℚ _ r) - (n : w.adicCompletion ℚ) := by
        simp only [q₀]
        rw [map_neg, map_add, map_intCast]; ring
      rw [this]
      exact sub_mem (hr w) (intCast_mem _ n)
  refine ⟨⟨algebraMap ℚ _ q₀, q₀, rfl⟩, hg₀, ?_⟩
  rintro ⟨_, q, rfl⟩ hq
  have key := eq_zero_of_mem_adeleFundamentalDomain (q - q₀) hg₀ (by
    change algebraMap ℚ _ q + x ∈ _ at hq
    convert hq using 1
    rw [map_sub]; abel)
  exact Subtype.ext (by rw [sub_eq_zero.1 key])

/-- The Borel σ-algebra on `𝔸_ℚ`. -/
noncomputable abbrev ratAdeleMeasurableSpace : MeasurableSpace (AdeleRing ℤ ℚ) := borel _

attribute [local instance] ratAdeleMeasurableSpace

instance ratAdele_borelSpace : BorelSpace (AdeleRing ℤ ℚ) := ⟨rfl⟩

theorem measurableSet_adeleFundamentalDomain : MeasurableSet adeleFundamentalDomain := by
  have hc : Continuous fun x : AdeleRing ℤ ℚ => infiniteAdeleToReal x.1 :=
    infiniteAdeleHomeomorphReal.continuous.comp continuous_fst
  have ho : IsOpen {x : AdeleRing ℤ ℚ | x.2 ∈ finiteIntegralAdeles} :=
    isOpen_finiteIntegralAdeles.preimage continuous_snd
  exact (hc.measurable measurableSet_Ico).inter ho.measurableSet

theorem adeleFundamentalDomain_measure_pos_lt_top (μ : Measure (AdeleRing ℤ ℚ))
    [μ.IsAddHaarMeasure] : 0 < μ adeleFundamentalDomain ∧ μ adeleFundamentalDomain < ∞ := by
  have hc : Continuous fun x : AdeleRing ℤ ℚ => infiniteAdeleToReal x.1 :=
    infiniteAdeleHomeomorphReal.continuous.comp continuous_fst
  constructor
  · have hO : IsOpen ({x : AdeleRing ℤ ℚ | infiniteAdeleToReal x.1 ∈ Ioo 0 1} ∩
        {x | x.2 ∈ finiteIntegralAdeles}) :=
      (isOpen_Ioo.preimage hc).inter (isOpen_finiteIntegralAdeles.preimage continuous_snd)
    refine lt_of_lt_of_le (hO.measure_pos μ ⟨(infiniteAdeleHomeomorphReal.symm (1 / 2), 0),
      ?_, fun w => zero_mem _⟩) (measure_mono fun x hx => ⟨Ioo_subset_Ico_self hx.1, hx.2⟩)
    change infiniteAdeleHomeomorphReal (infiniteAdeleHomeomorphReal.symm (1 / 2)) ∈ Ioo 0 1
    rw [Homeomorph.apply_symm_apply]
    norm_num
  · have hK : IsCompact ((infiniteAdeleHomeomorphReal ⁻¹' Icc 0 1) ×ˢ finiteIntegralAdeles) :=
      (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
        isCompact_finiteIntegralAdeles
    have hK' : IsCompact ({x : AdeleRing ℤ ℚ | infiniteAdeleToReal x.1 ∈ Icc 0 1 ∧
        x.2 ∈ finiteIntegralAdeles}) := hK
    have hsub : adeleFundamentalDomain ⊆ {x : AdeleRing ℤ ℚ |
        infiniteAdeleToReal x.1 ∈ Icc 0 1 ∧ x.2 ∈ finiteIntegralAdeles} :=
      fun x hx => ⟨Ico_subset_Icc_self hx.1, hx.2⟩
    exact lt_of_le_of_lt (measure_mono hsub) (hK'.measure_lt_top (μ := μ))

/-- The normalisation of §16.1 for `F = ℚ`, `A = 𝔸_ℚ`: the Haar measure `dn` on `𝔸_ℚ` for which
`ℚ\𝔸_ℚ` (fundamental domain `[0, 1) × ∏_p ℤ_p`) has measure `1`. -/
noncomputable def ratAdeleSelfDualMeasure : Measure (AdeleRing ℤ ℚ) :=
  (Measure.addHaar adeleFundamentalDomain)⁻¹ • Measure.addHaar

instance : ratAdeleSelfDualMeasure.IsAddHaarMeasure := by
  obtain ⟨h0, h1⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 h1.ne) (ENNReal.inv_ne_top.2 h0.ne')

/-- `dn_quotient` at `F = ℚ`, `A = 𝔸_ℚ`. -/
theorem ratAdeleSelfDualMeasure_quotient :
    ∃ D, IsAddFundamentalDomain (algebraMap ℚ (AdeleRing ℤ ℚ)).range.toAddSubgroup D
      ratAdeleSelfDualMeasure ∧ ratAdeleSelfDualMeasure D = 1 := by
  obtain ⟨h0, h1⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  refine ⟨adeleFundamentalDomain, IsAddFundamentalDomain.mk'
    measurableSet_adeleFundamentalDomain.nullMeasurableSet
    existsUnique_vadd_mem_adeleFundamentalDomain, ?_⟩
  rw [ratAdeleSelfDualMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

end SelfDual

instance ratAdicCompletion_t2Space (v : HeightOneSpectrum ℤ) : T2Space (v.adicCompletion ℚ) :=
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isEmbedding.t2Space

instance ratAdicCompletion_secondCountableTopology (v : HeightOneSpectrum ℤ) :
    SecondCountableTopology (v.adicCompletion ℚ) :=
  haveI := secondCountable_of_proper (α := ℚ_[Rat.HeightOneSpectrum.primesEquiv v])
  (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toHomeomorph.isEmbedding
    |>.secondCountableTopology

instance ratInfiniteAdeleRing_t2Space : T2Space (InfiniteAdeleRing ℚ) :=
  infiniteAdeleHomeomorphReal.isEmbedding.t2Space

instance ratInfiniteAdeleRing_secondCountableTopology :
    SecondCountableTopology (InfiniteAdeleRing ℚ) :=
  infiniteAdeleHomeomorphReal.isEmbedding.secondCountableTopology

instance ratFiniteAdeleRing_t2Space : T2Space (FiniteAdeleRing ℤ ℚ) :=
  T2Space.of_injective_continuous (f := fun x : FiniteAdeleRing ℤ ℚ =>
    (x : ∀ v : HeightOneSpectrum ℤ, v.adicCompletion ℚ))
    (fun _ _ h => RestrictedProduct.ext _ _ (congrFun h)) RestrictedProduct.continuous_coe

instance ratAdeleRing_t2Space : T2Space (AdeleRing ℤ ℚ) :=
  inferInstanceAs (T2Space (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

instance heightOneSpectrumInt_countable : Countable (HeightOneSpectrum ℤ) :=
  Countable.of_equiv _ (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm

theorem cofinite_le_principal_compl (S : Finset (HeightOneSpectrum ℤ)) :
    Filter.cofinite ≤ Filter.principal ((S : Set (HeightOneSpectrum ℤ))ᶜ) :=
  Filter.le_principal_iff.2 S.finite_toSet.compl_mem_cofinite

instance ratFiniteAdeleRing_secondCountableTopology :
    SecondCountableTopology (FiniteAdeleRing ℤ ℚ) := by
  let R := fun v : HeightOneSpectrum ℤ => v.adicCompletion ℚ
  let A := fun v : HeightOneSpectrum ℤ => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))
  have hA : ∀ v, IsOpen (A v) := fun v => Valued.isOpen_valuationSubring _
  let U : Finset (HeightOneSpectrum ℤ) → Set (Πʳ v, [R v, A v]) := fun S =>
    Set.range (RestrictedProduct.inclusion R A (cofinite_le_principal_compl S))
  have hU : ∀ S, SecondCountableTopology (U S) := fun S => by
    have : SecondCountableTopology (Πʳ v, [R v, A v]_[Filter.principal ((S : Set _)ᶜ)]) :=
      RestrictedProduct.isEmbedding_coe_of_principal.secondCountableTopology
    exact (RestrictedProduct.isOpenEmbedding_inclusion_principal hA
      (cofinite_le_principal_compl S)).isEmbedding.toHomeomorph.symm.isEmbedding
      |>.secondCountableTopology
  change SecondCountableTopology (Πʳ v, [R v, A v])
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun S => (RestrictedProduct.isOpenEmbedding_inclusion_principal hA
      (cofinite_le_principal_compl S)).isOpen_range) ?_
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  have hfin : {v | x v ∉ A v}.Finite := Filter.eventually_cofinite.1 x.2
  refine ⟨hfin.toFinset, ⟨fun v => x v, Filter.eventually_principal.2 fun v hv => ?_⟩, rfl⟩
  by_contra h
  exact hv (by simpa using h)

instance ratAdeleRing_secondCountableTopology : SecondCountableTopology (AdeleRing ℤ ℚ) :=
  inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing ℚ × FiniteAdeleRing ℤ ℚ))

section Idele

open MeasureTheory

local notation "padicE" => Rat.HeightOneSpectrum.adicCompletion.padicEquiv

theorem norm_padicEquiv_algebraMap_mul (v : HeightOneSpectrum ℤ) (r : ℚ) (z : v.adicCompletion ℚ) :
    ‖padicE v (algebraMap ℚ _ r * z)‖ =
      ‖(r : ℚ_[Rat.HeightOneSpectrum.primesEquiv v])‖ * ‖padicE v z‖ := by
  rw [map_mul, padicEquiv_algebraMap, norm_mul]

theorem padic_norm_prime_zpow_eq_one {p q : ℕ} [Fact q.Prime] (hp : p.Prime) (hpq : p ≠ q)
    (n : ℤ) : ‖(((p : ℚ) ^ n : ℚ) : ℚ_[q])‖ = 1 := by
  have h1 : ‖(p : ℚ_[q])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hpq.symm)
  push_cast
  rw [norm_zpow, h1, one_zpow]

theorem finiteAdele_exists_rat_norm_eq_one_aux (S : Finset (HeightOneSpectrum ℤ)) :
    ∀ x : FiniteAdeleRing ℤ ℚ, (∀ w, x w ≠ 0) → (∀ w ∉ S, ‖padicE w (x w)‖ = 1) →
      ∃ q : ℚ, q ≠ 0 ∧ ∀ w, ‖padicE w (algebraMap ℚ _ q * x w)‖ = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hx
    exact ⟨1, one_ne_zero, fun w => by simpa using hx w (Finset.notMem_empty w)⟩
  | insert v S hv ih =>
    intro x hx0 hx
    set p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
    set n := (padicE v (x v)).valuation
    set r₀ : ℚ := (p : ℚ) ^ (-n)
    have hr₀ : r₀ ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv v).2.ne_zero)
    obtain ⟨r, hr0, hr⟩ := ih (algebraMap ℚ _ r₀ * x) (fun w => by
      change algebraMap ℚ (w.adicCompletion ℚ) r₀ * x w ≠ 0
      exact mul_ne_zero ((map_ne_zero _).2 hr₀) (hx0 w)) fun w hw => by
      change ‖padicE w (algebraMap ℚ (w.adicCompletion ℚ) r₀ * x w)‖ = 1
      rw [norm_padicEquiv_algebraMap_mul]
      by_cases hwv : w = v
      · subst hwv
        have hxv : padicE w (x w) ≠ 0 := by simpa using hx0 w
        rw [Padic.norm_eq_zpow_neg_valuation hxv]
        simp only [r₀]
        push_cast
        rw [norm_zpow, Padic.norm_p, ← zpow_neg_one, ← zpow_mul, ← zpow_add₀]
        · simp [n]
        · exact_mod_cast (Rat.HeightOneSpectrum.primesEquiv w).2.ne_zero
      · rw [padic_norm_prime_zpow_eq_one (Rat.HeightOneSpectrum.primesEquiv v).2
          (fun h => hwv ((Rat.HeightOneSpectrum.primesEquiv).injective
            (Nat.Primes.coe_nat_injective h)).symm), one_mul]
        exact hx w (by simp [hwv, hw])
    refine ⟨r * r₀, mul_ne_zero hr0 hr₀, fun w => ?_⟩
    have := hr w
    change ‖padicE w (algebraMap ℚ (w.adicCompletion ℚ) r * (algebraMap ℚ _ r₀ * x w))‖ = 1 at this
    rwa [← mul_assoc, ← map_mul] at this

theorem finiteAdele_exists_rat_norm_eq_one (x : FiniteAdeleRing ℤ ℚ) (hx0 : ∀ w, x w ≠ 0)
    (hfin : ∀ᶠ w in Filter.cofinite, ‖padicE w (x w)‖ = 1) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ w, ‖padicE w (algebraMap ℚ _ q * x w)‖ = 1 := by
  have h : {w | ¬ ‖padicE w (x w)‖ = 1}.Finite := Filter.eventually_cofinite.1 hfin
  exact finiteAdele_exists_rat_norm_eq_one_aux h.toFinset x hx0 fun w hw => by
    by_contra hc; exact hw (by simpa using hc)

/-- The idèle fundamental domain `ℝ_{>0} × ∏_p ℤ_pˣ`. -/
def ideleDomain : Set (AdeleRing ℤ ℚ)ˣ :=
  {t | 0 < infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ∧
    (t : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles ∧ ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 ∈
      finiteIntegralAdeles}

theorem idele_snd_inv_mul (t : (AdeleRing ℤ ℚ)ˣ) (w : HeightOneSpectrum ℤ) :
    ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w * (t : AdeleRing ℤ ℚ).2 w = 1 :=
  congrArg (fun y : AdeleRing ℤ ℚ => y.2 w) (Units.inv_mul t)

theorem idele_fst_inv_mul (t : (AdeleRing ℤ ℚ)ˣ) :
    infiniteAdeleToReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 *
      infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 = 1 := by
  rw [← map_mul]
  exact (congrArg (fun y : AdeleRing ℤ ℚ => infiniteAdeleToReal y.1) (Units.inv_mul t)).trans
    (map_one _)

theorem mem_ideleDomain_iff (t : (AdeleRing ℤ ℚ)ˣ) : t ∈ ideleDomain ↔
    0 < infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ∧
      ∀ w, ‖padicE w ((t : AdeleRing ℤ ℚ).2 w)‖ = 1 := by
  have key : ∀ w, ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ *
      ‖padicE w ((t : AdeleRing ℤ ℚ).2 w)‖ = 1 := fun w => by
    rw [← norm_mul, ← map_mul, idele_snd_inv_mul, map_one, norm_one]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ w => ?_, fun h => ⟨fun w => ?_, fun w => ?_⟩⟩
  · have a := (mem_ratAdicCompletionIntegers_iff w _).1 (h1 w)
    have b := (mem_ratAdicCompletionIntegers_iff w _).1 (h2 w)
    have := key w
    nlinarith [norm_nonneg (padicE w ((t : AdeleRing ℤ ℚ).2 w)),
      norm_nonneg (padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w))]
  · exact (mem_ratAdicCompletionIntegers_iff w _).2 (h w).le
  · have := key w
    rw [h w, mul_one] at this
    exact (mem_ratAdicCompletionIntegers_iff w _).2 this.le

/-- `ℚˣ` inside `𝔸_ℚˣ`. -/
noncomputable abbrev ratIdeleUnits : Subgroup (AdeleRing ℤ ℚ)ˣ :=
  (Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom).range

theorem ratUnits_mul_fst (u : ℚˣ) (t : (AdeleRing ℤ ℚ)ˣ) :
    infiniteAdeleToReal ((Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * t :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
        (u : ℚ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
  change infiniteAdeleToReal (algebraMap ℚ (InfiniteAdeleRing ℚ) u * (t : AdeleRing ℤ ℚ).1) = _
  rw [map_mul, infiniteAdeleToReal_algebraMap]

theorem ratUnits_mul_snd (u : ℚˣ) (t : (AdeleRing ℤ ℚ)ˣ) (w : HeightOneSpectrum ℤ) :
    ((Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * t :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w =
        algebraMap ℚ (w.adicCompletion ℚ) u * (t : AdeleRing ℤ ℚ).2 w := rfl

theorem eq_one_of_mem_ideleDomain (u : ℚˣ) {y : (AdeleRing ℤ ℚ)ˣ} (hy : y ∈ ideleDomain)
    (huy : Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom u * y ∈ ideleDomain) : u = 1 := by
  rw [mem_ideleDomain_iff] at hy huy
  have hnorm : ∀ w, ‖((u : ℚ) : ℚ_[Rat.HeightOneSpectrum.primesEquiv w])‖ = 1 := fun w => by
    have := huy.2 w
    rw [ratUnits_mul_snd, norm_padicEquiv_algebraMap_mul, hy.2 w, mul_one] at this
    exact this
  obtain ⟨m, hm⟩ := rat_mem_range_intCast_of_forall_mem (u : ℚ) fun w => by
    rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]; exact (hnorm w).le
  obtain ⟨m', hm'⟩ := rat_mem_range_intCast_of_forall_mem ((u : ℚ)⁻¹) fun w => by
    rw [mem_ratAdicCompletionIntegers_iff, padicEquiv_algebraMap]
    push_cast; rw [norm_inv, hnorm w, inv_one]
  have hpos : (0 : ℝ) < (u : ℚ) := by
    have := huy.1
    rw [ratUnits_mul_fst] at this
    exact pos_of_mul_pos_left this hy.1.le
  have hmm : m * m' = 1 := by
    have : ((m * m' : ℤ) : ℚ) = 1 := by push_cast; rw [hm, hm']; exact mul_inv_cancel₀ u.ne_zero
    exact_mod_cast this
  have hm0 : 0 < m := by
    have : (0 : ℚ) < m := by rw [hm]; exact_mod_cast hpos
    exact_mod_cast this
  have : m = 1 := Int.eq_one_of_mul_eq_one_right hm0.le hmm
  ext; rw [← hm, this]; rfl

theorem existsUnique_smul_mem_ideleDomain (t : (AdeleRing ℤ ℚ)ˣ) :
    ∃! g : ratIdeleUnits, g • t ∈ ideleDomain := by
  set x := (t : AdeleRing ℤ ℚ).2
  have hx0 : ∀ w, x w ≠ 0 := fun w h => by
    have := idele_snd_inv_mul t w
    rw [show (t : AdeleRing ℤ ℚ).2 w = 0 from h, mul_zero] at this
    exact zero_ne_one this
  have hfin : ∀ᶠ w in Filter.cofinite, ‖padicE w (x w)‖ = 1 := by
    filter_upwards [(t : AdeleRing ℤ ℚ).2.2, ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2.2]
      with w h1 h2
    have a : ‖padicE w (x w)‖ ≤ 1 := (mem_ratAdicCompletionIntegers_iff w (x w)).1 h1
    have b : ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ ≤ 1 :=
      (mem_ratAdicCompletionIntegers_iff w _).1 h2
    have key :
        ‖padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ * ‖padicE w (x w)‖ = 1 := by
      rw [← norm_mul, ← map_mul, idele_snd_inv_mul, map_one, norm_one]
    nlinarith [norm_nonneg (padicE w (x w)),
      norm_nonneg (padicE w (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w))]
  obtain ⟨q, hq0, hq⟩ := finiteAdele_exists_rat_norm_eq_one x hx0 hfin
  have htinf : infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ≠ 0 := fun h => by
    have := idele_fst_inv_mul t; rw [h, mul_zero] at this; exact zero_ne_one this
  set q' : ℚ := if 0 < (q : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 then q else -q
  have hq'0 : q' ≠ 0 := by simp only [q']; split_ifs <;> simp [hq0]
  have hq'pos : 0 < (q' : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
    simp only [q']
    split_ifs with h
    · exact h
    · push_cast
      have : (q : ℝ) * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 ≠ 0 :=
        mul_ne_zero (by exact_mod_cast hq0) htinf
      rw [neg_mul]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) this)
  have hq'n : ∀ w, ‖padicE w (algebraMap ℚ _ q' * x w)‖ = 1 := fun w => by
    simp only [q']; split_ifs
    · exact hq w
    · rw [map_neg, neg_mul, map_neg, norm_neg]; exact hq w
  have hmem : Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom (Units.mk0 q' hq'0) * t ∈
      ideleDomain := by
    rw [mem_ideleDomain_iff, ratUnits_mul_fst]
    exact ⟨hq'pos, fun w => by rw [ratUnits_mul_snd]; exact hq'n w⟩
  refine ⟨⟨_, Units.mk0 q' hq'0, rfl⟩, hmem, ?_⟩
  rintro ⟨_, u, rfl⟩ hu
  have h1 : u * (Units.mk0 q' hq'0)⁻¹ = 1 := by
    refine eq_one_of_mem_ideleDomain _ hmem ?_
    rw [← mul_assoc, ← map_mul, inv_mul_cancel_right]
    exact hu
  exact Subtype.ext (by rw [mul_inv_eq_one.1 h1])

/-- The Borel σ-algebra on `𝔸_ℚˣ`. -/
noncomputable abbrev ratIdeleMeasurableSpace : MeasurableSpace (AdeleRing ℤ ℚ)ˣ := borel _

attribute [local instance] ratIdeleMeasurableSpace

instance ratIdele_borelSpace : BorelSpace (AdeleRing ℤ ℚ)ˣ := ⟨rfl⟩

theorem isOpen_ideleDomain : IsOpen ideleDomain := by
  have h1 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ => (t : AdeleRing ℤ ℚ) := Units.continuous_val
  have h2 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ => ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) :=
    Units.continuous_coe_inv
  have hc1 : Continuous fun t : (AdeleRing ℤ ℚ)ˣ => infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 :=
    (infiniteAdeleHomeomorphReal.continuous.comp continuous_fst).comp h1
  exact (isOpen_Ioi.preimage hc1).inter ((isOpen_finiteIntegralAdeles.preimage
    (continuous_snd.comp h1)).inter (isOpen_finiteIntegralAdeles.preimage (continuous_snd.comp h2)))

theorem ideleDomain_isFundamentalDomain (μ : Measure (AdeleRing ℤ ℚ)ˣ) :
    IsFundamentalDomain ratIdeleUnits ideleDomain μ :=
  IsFundamentalDomain.mk' isOpen_ideleDomain.measurableSet.nullMeasurableSet
    existsUnique_smul_mem_ideleDomain

end Idele

section Content

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

attribute [local instance] ratAdeleMeasurableSpace

/-- `x ↦ x_∞ ∈ ℝ` on `𝔸_ℚ`. -/
noncomputable def adeleReal (x : AdeleRing ℤ ℚ) : ℝ := infiniteAdeleToReal x.1

theorem continuous_adeleReal : Continuous adeleReal :=
  infiniteAdeleHomeomorphReal.continuous.comp continuous_fst

/-- The adèles with integral finite part, `ℝ × ∏_p ℤ_p`. -/
def adeleIntegralSet : Set (AdeleRing ℤ ℚ) := {x | x.2 ∈ finiteIntegralAdeles}

theorem isOpen_adeleIntegralSet : IsOpen adeleIntegralSet :=
  isOpen_finiteIntegralAdeles.preimage continuous_snd

/-- The `ℝ`-marginal `B ↦ μ(B × ∏_p ℤ_p)` of a Haar measure `μ` on `𝔸_ℚ`. -/
noncomputable def adeleRealMarginal (μ : Measure (AdeleRing ℤ ℚ)) : Measure ℝ :=
  (μ.restrict adeleIntegralSet).map adeleReal

theorem adeleRealMarginal_apply (μ : Measure (AdeleRing ℤ ℚ)) {B : Set ℝ}
    (hB : MeasurableSet B) :
    adeleRealMarginal μ B = μ {x | adeleReal x ∈ B ∧ x.2 ∈ finiteIntegralAdeles} := by
  rw [adeleRealMarginal, Measure.map_apply continuous_adeleReal.measurable hB,
    Measure.restrict_apply (continuous_adeleReal.measurable hB)]
  rfl

instance (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    (adeleRealMarginal μ).IsAddLeftInvariant := by
  refine ⟨fun r => ?_⟩
  set a : AdeleRing ℤ ℚ := (infiniteAdeleHomeomorphReal.symm r, 0)
  have hπ : ∀ x, adeleReal (a + x) = r + adeleReal x := fun x => by
    change infiniteAdeleToReal (a.1 + x.1) = _
    rw [map_add, ← infiniteAdeleHomeomorphReal_apply, Homeomorph.apply_symm_apply]; rfl
  have hpre : (a + ·) ⁻¹' adeleIntegralSet = adeleIntegralSet := by
    ext x; change (0 + x.2) ∈ finiteIntegralAdeles ↔ x.2 ∈ finiteIntegralAdeles; rw [zero_add]
  have hinv : (μ.restrict adeleIntegralSet).map (a + ·) = μ.restrict adeleIntegralSet := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_const_add a) isOpen_adeleIntegralSet.measurableSet,
      map_add_left_eq_self]
  rw [adeleRealMarginal, Measure.map_map (measurable_const_add r)
    continuous_adeleReal.measurable]
  conv_rhs => rw [← hinv]
  rw [Measure.map_map continuous_adeleReal.measurable (measurable_const_add a)]
  congr 1
  funext x
  exact (hπ x).symm

instance (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    IsFiniteMeasureOnCompacts (adeleRealMarginal μ) := by
  refine ⟨fun K hK => ?_⟩
  rw [adeleRealMarginal_apply μ hK.isClosed.measurableSet]
  have hC : IsCompact ((infiniteAdeleHomeomorphReal ⁻¹' K) ×ˢ finiteIntegralAdeles) :=
    (infiniteAdeleHomeomorphReal.isCompact_preimage.2 hK).prod isCompact_finiteIntegralAdeles
  have hC' : IsCompact {x : AdeleRing ℤ ℚ | adeleReal x ∈ K ∧ x.2 ∈ finiteIntegralAdeles} := hC
  exact hC'.measure_lt_top

theorem adeleRealMarginal_eq_smul (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] :
    adeleRealMarginal μ = (adeleRealMarginal μ).addHaarScalarFactor volume • volume :=
  Measure.isAddLeftInvariant_eq_smul _ _

theorem measure_adeleReal_Ico (μ : Measure (AdeleRing ℤ ℚ)) [μ.IsAddHaarMeasure] (r : ℝ) :
    μ {x | adeleReal x ∈ Ico 0 r ∧ x.2 ∈ finiteIntegralAdeles} =
      ((adeleRealMarginal μ).addHaarScalarFactor volume : ℝ≥0∞) * ENNReal.ofReal r := by
  rw [← adeleRealMarginal_apply μ measurableSet_Ico]
  refine (congrArg (fun ν : Measure ℝ => ν (Ico 0 r)) (adeleRealMarginal_eq_smul μ)).trans ?_
  simp only [Measure.smul_apply, Real.volume_Ico, sub_zero, ENNReal.smul_def, smul_eq_mul]

/-- The content of an idèle of `ℝ_{>0} × ∏_p ℤ_pˣ` is its real component. -/
theorem distribHaarChar_of_mem_ideleDomain {t : (AdeleRing ℤ ℚ)ˣ} (ht : t ∈ ideleDomain) :
    (distribHaarChar (AdeleRing ℤ ℚ) t : ℝ) = infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 := by
  obtain ⟨h0, h1, h2⟩ := ht
  set s := {x : AdeleRing ℤ ℚ | adeleReal x ∈ Ico 0 1 ∧ x.2 ∈ finiteIntegralAdeles}
  have hs : s = adeleFundamentalDomain := rfl
  set T := infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1
  have hts : t • s = {x | adeleReal x ∈ Ico 0 T ∧ x.2 ∈ finiteIntegralAdeles} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, Units.smul_def]
    have hT : infiniteAdeleToReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 = T⁻¹ :=
      eq_inv_of_mul_eq_one_left (idele_fst_inv_mul t)
    change (infiniteAdeleToReal (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 * x.1) ∈ Ico 0 1 ∧
      _) ↔ _
    rw [map_mul, hT]
    refine and_congr ?_ ⟨fun h w => ?_, fun h w => ?_⟩
    · change T⁻¹ * adeleReal x ∈ Ico 0 1 ↔ adeleReal x ∈ Ico 0 T
      simp only [mem_Ico, ← div_eq_inv_mul, le_div_iff₀ h0, div_lt_iff₀ h0, zero_mul, one_mul]
    · have := mul_mem (h1 w) (h w)
      change (t : AdeleRing ℤ ℚ).2 w * (((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w *
        x.2 w) ∈ _ at this
      rwa [← mul_assoc, mul_comm ((t : AdeleRing ℤ ℚ).2 w), idele_snd_inv_mul, one_mul] at this
    · exact mul_mem (h2 w) (h w)
  obtain ⟨hp, hf⟩ := adeleFundamentalDomain_measure_pos_lt_top
    (Measure.addHaar : Measure (AdeleRing ℤ ℚ))
  have key := distribHaarChar_eq_of_measure_smul_eq_mul (g := t) (μ := Measure.addHaar)
    (s := s) hp.ne' hf.ne (r := T.toNNReal) (by
      have hs1 : Measure.addHaar s = _ := measure_adeleReal_Ico Measure.addHaar 1
      rw [hts, measure_adeleReal_Ico, hs1, ENNReal.ofReal_one, mul_one, mul_comm]
      rfl)
  rw [key, Real.coe_toNNReal _ h0.le]

attribute [local instance] ratIdeleMeasurableSpace

theorem infiniteAdeleToReal_injective : Function.Injective infiniteAdeleToReal := fun a b h => by
  rw [← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply] at h
  exact infiniteAdeleHomeomorphReal.injective h

/-- The idèle `(r, 1, 1, …)` for `r ≠ 0`. -/
noncomputable def realIdele (r : ℝ) (hr : r ≠ 0) : (AdeleRing ℤ ℚ)ˣ where
  val := (infiniteAdeleHomeomorphReal.symm r, 1)
  inv := (infiniteAdeleHomeomorphReal.symm r⁻¹, 1)
  val_inv := Prod.ext (infiniteAdeleToReal_injective (by
    change infiniteAdeleToReal (infiniteAdeleHomeomorphReal.symm r *
      infiniteAdeleHomeomorphReal.symm r⁻¹) = infiniteAdeleToReal 1
    rw [map_mul, ← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, mul_inv_cancel₀ hr, map_one]))
    (mul_one _)
  inv_val := Prod.ext (infiniteAdeleToReal_injective (by
    change infiniteAdeleToReal (infiniteAdeleHomeomorphReal.symm r⁻¹ *
      infiniteAdeleHomeomorphReal.symm r) = infiniteAdeleToReal 1
    rw [map_mul, ← infiniteAdeleHomeomorphReal_apply, ← infiniteAdeleHomeomorphReal_apply,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, inv_mul_cancel₀ hr, map_one]))
    (mul_one _)

theorem realIdele_fst (r : ℝ) (hr : r ≠ 0) :
    infiniteAdeleToReal ((realIdele r hr : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 = r := by
  change infiniteAdeleHomeomorphReal (infiniteAdeleHomeomorphReal.symm r) = r
  exact Homeomorph.apply_symm_apply _ _

theorem realIdele_mem_ideleDomain {r : ℝ} (hr : 0 < r) : realIdele r hr.ne' ∈ ideleDomain := by
  rw [mem_ideleDomain_iff, realIdele_fst]
  refine ⟨hr, fun w => ?_⟩
  change ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w (1 : w.adicCompletion ℚ)‖ = 1
  rw [map_one, norm_one]

theorem mul_mem_ideleDomain_iff {d : (AdeleRing ℤ ℚ)ˣ} (hd : d ∈ ideleDomain)
    (t : (AdeleRing ℤ ℚ)ˣ) : d * t ∈ ideleDomain ↔ t ∈ ideleDomain := by
  rw [mem_ideleDomain_iff] at hd
  rw [mem_ideleDomain_iff, mem_ideleDomain_iff]
  have h1 : infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
      infiniteAdeleToReal (d : AdeleRing ℤ ℚ).1 * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 :=
    map_mul _ _ _
  have h2 : ∀ w, ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
      (((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 w)‖ =
      ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w ((t : AdeleRing ℤ ℚ).2 w)‖ := fun w => by
    change ‖Rat.HeightOneSpectrum.adicCompletion.padicEquiv w
      ((d : AdeleRing ℤ ℚ).2 w * (t : AdeleRing ℤ ℚ).2 w)‖ = _
    rw [map_mul, norm_mul, hd.2 w, one_mul]
  simp only [h1, h2]
  exact and_congr_left' (mul_pos_iff_of_pos_left hd.1)

/-- `L(t) = log t_∞ / 2`; it agrees with `log |t|^{1/2}` on the idèle domain. -/
noncomputable def ideleLog (t : (AdeleRing ℤ ℚ)ˣ) : ℝ :=
  Real.log (infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1) / 2

theorem measurable_ideleLog : Measurable ideleLog :=
  (Real.measurable_log.comp (continuous_adeleReal.comp Units.continuous_val).measurable).div_const _

theorem measurableSet_ideleDomain : MeasurableSet ideleDomain := isOpen_ideleDomain.measurableSet

/-- The pushforward of a Haar measure of `𝔸_ℚˣ`, restricted to the idèle domain, along `L`. -/
noncomputable def ideleLogMeasure (μ : Measure (AdeleRing ℤ ℚ)ˣ) : Measure ℝ :=
  (μ.restrict ideleDomain).map ideleLog

instance (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    (ideleLogMeasure μ).IsAddLeftInvariant := by
  refine ⟨fun r => ?_⟩
  have hd := realIdele_mem_ideleDomain (Real.exp_pos (2 * r))
  set d := realIdele _ (Real.exp_pos (2 * r)).ne'
  have hpre : (d * ·) ⁻¹' ideleDomain = ideleDomain := by
    ext t; exact mul_mem_ideleDomain_iff hd t
  have hinv : (μ.restrict ideleDomain).map (d * ·) = μ.restrict ideleDomain := by
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map (measurable_const_mul d) measurableSet_ideleDomain,
      map_mul_left_eq_self]
  rw [ideleLogMeasure, Measure.map_map (measurable_const_add r) measurable_ideleLog]
  conv_rhs => rw [← hinv]
  rw [Measure.map_map measurable_ideleLog (measurable_const_mul d)]
  refine Measure.map_congr ((ae_restrict_iff' measurableSet_ideleDomain).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  have ht0 := ht.1
  change r + Real.log _ / 2 = Real.log (infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) :
    AdeleRing ℤ ℚ).1) / 2
  rw [show infiniteAdeleToReal ((d * t : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 =
      infiniteAdeleToReal (d : AdeleRing ℤ ℚ).1 * infiniteAdeleToReal (t : AdeleRing ℤ ℚ).1 from
      map_mul _ _ _, realIdele_fst, Real.log_mul (Real.exp_pos _).ne' ht0.ne', Real.log_exp]
  ring

theorem isCompact_ideleBox (a b : ℝ) : IsCompact {t : (AdeleRing ℤ ℚ)ˣ |
    (adeleReal t ∈ Icc a b ∧ (t : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles) ∧
    (adeleReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) ∈ Icc b⁻¹ a⁻¹ ∧
      ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).2 ∈ finiteIntegralAdeles)} := by
  have hC : ∀ a b : ℝ, IsCompact {x : AdeleRing ℤ ℚ | adeleReal x ∈ Icc a b ∧
      x.2 ∈ finiteIntegralAdeles} := fun a b =>
    (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
      isCompact_finiteIntegralAdeles
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    ((hC a b).prod ((hC b⁻¹ a⁻¹).image MulOpposite.continuous_op))
  refine this.of_isClosed_subset ?_ ?_
  · have hv := Units.continuous_val (M := AdeleRing ℤ ℚ)
    have hi := Units.continuous_coe_inv (M := AdeleRing ℤ ℚ)
    have hZ := isCompact_finiteIntegralAdeles.isClosed
    exact ((isClosed_Icc.preimage (continuous_adeleReal.comp hv)).inter
      (hZ.preimage (continuous_snd.comp hv))).inter ((isClosed_Icc.preimage
      (continuous_adeleReal.comp hi)).inter (hZ.preimage (continuous_snd.comp hi)))
  · intro t ht
    exact ⟨ht.1, ⟨_, ht.2, rfl⟩⟩

instance (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    IsFiniteMeasureOnCompacts (ideleLogMeasure μ) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨a, ha⟩ := hK.bddBelow
  obtain ⟨b, hb⟩ := hK.bddAbove
  rw [ideleLogMeasure, Measure.map_apply measurable_ideleLog hK.isClosed.measurableSet,
    Measure.restrict_apply (measurable_ideleLog hK.isClosed.measurableSet)]
  refine lt_of_le_of_lt (measure_mono fun t ht => ?_)
    ((isCompact_ideleBox (Real.exp (2 * a)) (Real.exp (2 * b))).measure_lt_top (μ := μ))
  obtain ⟨htK, h0, h1, h2⟩ := ht
  have hL : Real.exp (2 * ideleLog t) = adeleReal t := by
    rw [ideleLog, mul_div_cancel₀ _ two_ne_zero, Real.exp_log h0]; rfl
  have hinv : adeleReal ((t⁻¹ : (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ) = (adeleReal t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (idele_fst_inv_mul t)
  have hla := ha htK
  have hlb := hb htK
  have e1 : Real.exp (2 * a) ≤ adeleReal t := hL ▸ Real.exp_le_exp.2 (by linarith)
  have e2 : adeleReal t ≤ Real.exp (2 * b) := hL ▸ Real.exp_le_exp.2 (by linarith)
  refine ⟨⟨⟨e1, e2⟩, h1⟩, ⟨?_, ?_⟩, h2⟩ <;> rw [hinv]
  · exact inv_anti₀ h0 e2
  · exact inv_anti₀ (Real.exp_pos _) e1

theorem ideleLogMeasure_Ioo_pos (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    0 < ideleLogMeasure μ (Ioo 0 1) := by
  rw [ideleLogMeasure, Measure.map_apply measurable_ideleLog measurableSet_Ioo,
    Measure.restrict_apply (measurable_ideleLog measurableSet_Ioo)]
  have hO : IsOpen (ideleDomain ∩ {t : (AdeleRing ℤ ℚ)ˣ | adeleReal t ∈ Ioo 1 (Real.exp 2)}) :=
    isOpen_ideleDomain.inter (isOpen_Ioo.preimage (continuous_adeleReal.comp Units.continuous_val))
  have hmem := realIdele_mem_ideleDomain (Real.exp_pos 1)
  refine lt_of_lt_of_le (hO.measure_pos μ ⟨_, hmem, ?_⟩) (measure_mono fun t ht => ⟨?_, ht.1⟩)
  · show infiniteAdeleToReal ((realIdele (Real.exp 1) (Real.exp_pos 1).ne' :
      (AdeleRing ℤ ℚ)ˣ) : AdeleRing ℤ ℚ).1 ∈ Ioo 1 (Real.exp 2)
    rw [realIdele_fst]
    exact ⟨by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero], Real.exp_lt_exp.2 one_lt_two⟩
  · obtain ⟨h1, h2⟩ := ht.2
    change Real.log (adeleReal t) / 2 ∈ Ioo 0 1
    have := Real.log_lt_log (by linarith) h2
    rw [Real.log_exp] at this
    exact ⟨by linarith [Real.log_pos h1], by linarith⟩

/-- The idèle Haar scale: `L_*(μ|_D) = k_μ · Lebesgue`. -/
noncomputable def ideleLogScale (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] : ℝ≥0 :=
  (ideleLogMeasure μ).addHaarScalarFactor volume

theorem ideleLogScale_ne_zero (μ : Measure (AdeleRing ℤ ℚ)ˣ) [μ.IsHaarMeasure] :
    ideleLogScale μ ≠ 0 := fun h => by
  have h1 := Measure.isAddLeftInvariant_eq_smul (ideleLogMeasure μ) volume
  have h2 := ideleLogMeasure_Ioo_pos μ
  rw [h1, show (ideleLogMeasure μ).addHaarScalarFactor volume = 0 from h, zero_smul] at h2
  exact lt_irrefl _ h2

/-- The measure `da` on `Z_A\A_A ≅ 𝔸_ℚˣ` of §16.1. -/
noncomputable def ratIdeleMeasure : Measure (AdeleRing ℤ ℚ)ˣ :=
  ((ideleLogScale Measure.haar : ℝ≥0∞))⁻¹ • Measure.haar

instance : ratIdeleMeasure.IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
    (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (ideleLogScale_ne_zero _)))

theorem ideleLogMeasure_ratIdeleMeasure : ideleLogMeasure ratIdeleMeasure = volume := by
  have h1 := Measure.isAddLeftInvariant_eq_smul (ideleLogMeasure (Measure.haar :
    Measure (AdeleRing ℤ ℚ)ˣ)) volume
  rw [ratIdeleMeasure, ideleLogMeasure, Measure.restrict_smul, Measure.map_smul,
    ← ideleLogMeasure, h1, ← ideleLogScale]
  ext s hs
  rw [Measure.smul_apply, Measure.coe_nnreal_smul_apply, smul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 (ideleLogScale_ne_zero _)) ENNReal.coe_ne_top,
    one_mul]

/-- `da_quotient` at `F = ℚ`, `A = 𝔸_ℚ`. -/
theorem ratIdeleMeasure_quotient :
    ∃ D, IsFundamentalDomain (Units.map (algebraMap ℚ (AdeleRing ℤ ℚ)).toMonoidHom).range D
      ratIdeleMeasure ∧
    (ratIdeleMeasure.restrict D).map
        (fun t : (AdeleRing ℤ ℚ)ˣ => Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) =
      if Set.range (fun t : (AdeleRing ℤ ℚ)ˣ =>
          Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) = Set.univ then volume
      else Measure.count.restrict
        (Set.range fun t : (AdeleRing ℤ ℚ)ˣ =>
          Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) := by
  have hrange : Set.range (fun t : (AdeleRing ℤ ℚ)ˣ =>
      Real.log (distribHaarChar (AdeleRing ℤ ℚ) t) / 2) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ⟨realIdele _ (Real.exp_pos (2 * y)).ne', ?_⟩
    change Real.log (distribHaarChar (AdeleRing ℤ ℚ) (realIdele _ _) : ℝ) / 2 = y
    rw [distribHaarChar_of_mem_ideleDomain (realIdele_mem_ideleDomain (Real.exp_pos _)),
      realIdele_fst, Real.log_exp]
    ring
  refine ⟨ideleDomain, ideleDomain_isFundamentalDomain _, ?_⟩
  rw [if_pos hrange, ← ideleLogMeasure_ratIdeleMeasure, ideleLogMeasure]
  refine Measure.map_congr ((ae_restrict_iff' measurableSet_ideleDomain).2
    (Filter.Eventually.of_forall fun t ht => ?_))
  change Real.log (distribHaarChar (AdeleRing ℤ ℚ) t : ℝ) / 2 = ideleLog t
  rw [distribHaarChar_of_mem_ideleDomain ht]; rfl

end Content

section Iwasawa

open MeasureTheory Set Matrix
open scoped ENNReal NNReal

/-- `∏_p ℤ_p` as a subring of `𝔸ᶠ_ℚ`. -/
def finiteIntegralSubring : Subring (FiniteAdeleRing ℤ ℚ) where
  carrier := finiteIntegralAdeles
  mul_mem' ha hb := fun w => mul_mem (ha w) (hb w)
  one_mem' := fun _ => one_mem _
  add_mem' ha hb := fun w => add_mem (ha w) (hb w)
  zero_mem' := fun _ => zero_mem _
  neg_mem' ha w := neg_mem (ha w)

/-- `x ↦ x_∞` as a ring homomorphism `𝔸_ℚ → ℝ`. -/
noncomputable def adeleRealHom : AdeleRing ℤ ℚ →+* ℝ :=
  infiniteAdeleToReal.comp (RingHom.fst _ _)

/-- `x ↦ x_f` as a ring homomorphism `𝔸_ℚ → 𝔸ᶠ_ℚ`. -/
noncomputable def adeleFiniteHom : AdeleRing ℤ ℚ →+* FiniteAdeleRing ℤ ℚ := RingHom.snd _ _

/-- A matrix over `𝔸_ℚ` with all finite parts of entries in `∏_p ℤ_p`. -/
def IsIntegralMatrix (M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) : Prop :=
  ∀ i j, adeleFiniteHom (M i j) ∈ finiteIntegralSubring

theorem IsIntegralMatrix.mul {M N : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)}
    (hM : IsIntegralMatrix M) (hN : IsIntegralMatrix N) : IsIntegralMatrix (M * N) := fun i j => by
  rw [Matrix.mul_apply, map_sum]
  exact Subring.sum_mem _ fun k _ => by rw [map_mul]; exact mul_mem (hM i k) (hN k j)

theorem isIntegralMatrix_one : IsIntegralMatrix 1 := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · rw [map_one]; exact one_mem _
  · rw [map_zero]; exact zero_mem _

/-- The real component of a matrix over `𝔸_ℚ`. -/
noncomputable abbrev adeleRealMatrix (M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) :
    Matrix (Fin 2) (Fin 2) ℝ := M.map adeleRealHom

theorem realPart_mul (M N : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) :
    adeleRealMatrix (M * N) = adeleRealMatrix M * adeleRealMatrix N := Matrix.map_mul

theorem adeleRealMatrix_inv_eq_transpose {g : GL (Fin 2) (AdeleRing ℤ ℚ)}
    (h : (adeleRealMatrix g)ᵀ * adeleRealMatrix g = 1) :
    adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) :
      Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) = (adeleRealMatrix g)ᵀ := by
  have h1 : adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) : Matrix (Fin 2) (Fin 2) _) *
      adeleRealMatrix g = 1 := by
    rw [← realPart_mul, Units.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have h2 : adeleRealMatrix g * (adeleRealMatrix g)ᵀ = 1 := mul_eq_one_comm.1 h
  calc _ = adeleRealMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) : Matrix (Fin 2) (Fin 2) _) *
        (adeleRealMatrix g * (adeleRealMatrix g)ᵀ) := by rw [h2, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The maximal compact subgroup `K = O(2) × ∏_p GL₂(ℤ_p)` of `GL₂(𝔸_ℚ)`. -/
def ratAdelicMaximalCompact : Subgroup (GL (Fin 2) (AdeleRing ℤ ℚ)) where
  carrier := {g | IsIntegralMatrix g ∧ IsIntegralMatrix ((g⁻¹ : GL (Fin 2) (AdeleRing ℤ ℚ)) :
    Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ)) ∧ (adeleRealMatrix g)ᵀ * adeleRealMatrix g = 1}
  one_mem' := ⟨isIntegralMatrix_one, by rw [inv_one]; exact isIntegralMatrix_one, by
    change (Matrix.map 1 adeleRealHom)ᵀ * Matrix.map 1 adeleRealHom = 1
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mul]⟩
  mul_mem' := by
    rintro g h ⟨hg1, hg2, hg3⟩ ⟨hh1, hh2, hh3⟩
    refine ⟨hg1.mul hh1, ?_, ?_⟩
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact hh2.mul hg2
    · rw [Units.val_mul, realPart_mul, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (adeleRealMatrix g)ᵀ, hg3, Matrix.one_mul, hh3]
  inv_mem' := by
    rintro g ⟨hg1, hg2, hg3⟩
    refine ⟨hg2, by rw [inv_inv]; exact hg1, ?_⟩
    rw [adeleRealMatrix_inv_eq_transpose hg3, Matrix.transpose_transpose]
    exact mul_eq_one_comm.1 hg3

theorem orthogonal_entry_le {O : Matrix (Fin 2) (Fin 2) ℝ} (h : Oᵀ * O = 1) (i j : Fin 2) :
    O i j ∈ Icc (-1 : ℝ) 1 := by
  have hj := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    at hj
  have : O i j ^ 2 ≤ 1 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (O 0 j), sq_nonneg (O 1 j)]
  exact ⟨by nlinarith [sq_nonneg (O i j + 1)], by nlinarith [sq_nonneg (O i j - 1)]⟩

theorem continuous_adeleRealMatrix : Continuous adeleRealMatrix :=
  continuous_id.matrix_map continuous_adeleReal

theorem isClosed_isIntegralMatrix : IsClosed {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) |
    IsIntegralMatrix M} := by
  simp only [IsIntegralMatrix, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isCompact_finiteIntegralAdeles.isClosed.preimage
      (continuous_snd.comp ((continuous_apply j).comp (continuous_apply i)))

theorem isClosed_ratAdelicMaximalCompact :
    IsClosed (ratAdelicMaximalCompact : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) := by
  have hv := Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ))
  have hi := Units.continuous_coe_inv (M := Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ))
  have ho : Continuous fun g : GL (Fin 2) (AdeleRing ℤ ℚ) =>
      (adeleRealMatrix g)ᵀ * adeleRealMatrix g :=
    ((continuous_adeleRealMatrix.comp hv).matrix_transpose).matrix_mul
      (continuous_adeleRealMatrix.comp hv)
  exact (isClosed_isIntegralMatrix.preimage hv).inter
    ((isClosed_isIntegralMatrix.preimage hi).inter (isClosed_singleton.preimage ho))

/-- The box `[-1, 1] × ∏_p ℤ_p` in `𝔸_ℚ`. -/
def adeleUnitBox : Set (AdeleRing ℤ ℚ) :=
  {x | adeleReal x ∈ Icc (-1) 1 ∧ x.2 ∈ finiteIntegralAdeles}

theorem isCompact_adeleUnitBox : IsCompact adeleUnitBox :=
  (infiniteAdeleHomeomorphReal.isCompact_preimage.2 isCompact_Icc).prod
    isCompact_finiteIntegralAdeles

theorem isCompact_matrixUnitBox : IsCompact {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) |
    ∀ i j, M i j ∈ adeleUnitBox} := by
  have h : {M : Matrix (Fin 2) (Fin 2) (AdeleRing ℤ ℚ) | ∀ i j, M i j ∈ adeleUnitBox} =
      Set.univ.pi fun _ => Set.univ.pi fun _ => adeleUnitBox := by
    ext M; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_adeleUnitBox

theorem isCompact_ratAdelicMaximalCompact :
    IsCompact (ratAdelicMaximalCompact : Set (GL (Fin 2) (AdeleRing ℤ ℚ))) := by
  have hS := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (isCompact_matrixUnitBox.prod (isCompact_matrixUnitBox.image MulOpposite.continuous_op))
  refine hS.of_isClosed_subset isClosed_ratAdelicMaximalCompact ?_
  rintro g ⟨hg1, hg2, hg3⟩
  have hg3' : (adeleRealMatrix g)ᵀᵀ * (adeleRealMatrix g)ᵀ = 1 := by
    rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.1 hg3
  refine ⟨fun i j => ⟨orthogonal_entry_le hg3 i j, hg1 i j⟩, ⟨_, fun i j => ⟨?_, hg2 i j⟩, rfl⟩⟩
  have := orthogonal_entry_le hg3' i j
  rwa [← adeleRealMatrix_inv_eq_transpose hg3] at this

/-- The Borel σ-algebra on `GL₂(𝔸_ℚ)`. -/
noncomputable abbrev ratAdelicGLMeasurableSpace : MeasurableSpace (GL (Fin 2) (AdeleRing ℤ ℚ)) :=
  borel _

attribute [local instance] ratAdelicGLMeasurableSpace

instance ratAdelicGL_borelSpace : BorelSpace (GL (Fin 2) (AdeleRing ℤ ℚ)) := ⟨rfl⟩

instance ratAdelicMaximalCompact_compactSpace : CompactSpace ratAdelicMaximalCompact :=
  isCompact_iff_compactSpace.1 isCompact_ratAdelicMaximalCompact

/-- The normalised Haar measure `dk` on `K = O(2) × ∏_p GL₂(ℤ_p)`. -/
noncomputable def ratAdelicMaximalCompactMeasure : Measure ratAdelicMaximalCompact :=
  Measure.haarMeasure ⊤

instance : ratAdelicMaximalCompactMeasure.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure ratAdelicMaximalCompactMeasure :=
  ⟨by
    show Measure.haarMeasure ⊤ univ = 1
    simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts
      ratAdelicMaximalCompact))⟩

attribute [local instance] ratAdeleMeasurableSpace ratIdeleMeasurableSpace

instance mulOpposite_secondCountableTopology {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mᵐᵒᵖ :=
  MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology

instance units_secondCountableTopology {M : Type*} [Monoid M] [TopologicalSpace M]
    [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  Units.isEmbedding_embedProduct.secondCountableTopology

theorem continuous_gl2Diagonal_one : Continuous fun t : (AdeleRing ℤ ℚ)ˣ =>
    AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![t, 1] := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [AutomorphicForm.gl2Diagonal, Matrix.diagonal] <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [AutomorphicForm.gl2Diagonal, Matrix.diagonal] <;> fun_prop

theorem continuous_upperRightHom : Continuous fun x : AdeleRing ℤ ℚ =>
    (Matrix.GeneralLinearGroup.upperRightHom x : GL (Fin 2) (AdeleRing ℤ ℚ)) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom] <;> fun_prop
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom] <;> fun_prop

/-- The Iwasawa map `(t, x, κ) ↦ diag(t, 1) n(x) κ`. -/
noncomputable def iwasawaMap (p : (AdeleRing ℤ ℚ)ˣ × AdeleRing ℤ ℚ × ratAdelicMaximalCompact) :
    GL (Fin 2) (AdeleRing ℤ ℚ) :=
  AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![p.1, 1] *
    Matrix.GeneralLinearGroup.upperRightHom p.2.1 * p.2.2

theorem continuous_iwasawaMap : Continuous iwasawaMap :=
  ((continuous_gl2Diagonal_one.comp continuous_fst).mul
    (continuous_upperRightHom.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

/-- The product measure `da ⊗ dn ⊗ dk` on `𝔸_ℚˣ × 𝔸_ℚ × K`. -/
noncomputable def iwasawaProductMeasure :
    Measure ((AdeleRing ℤ ℚ)ˣ × AdeleRing ℤ ℚ × ratAdelicMaximalCompact) :=
  ratIdeleMeasure.prod (ratAdeleSelfDualMeasure.prod ratAdelicMaximalCompactMeasure)

/-- The measure `ω₀` on `Z_A\G_A` that the Iwasawa coordinates define: the image of
`da ⊗ dn ⊗ dk` under `(t, x, κ) ↦ Z_A · diag(t, 1) n(x) κ`, so that `c = 1`. -/
noncomputable def ratAdelicIwasawaMeasure : Measure (Quotient (QuotientGroup.rightRel
    (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))) :=
  (iwasawaProductMeasure.map iwasawaMap).map Quotient.mk''

theorem lintegral_ratAdelicIwasawaMeasure (f : GL (Fin 2) (AdeleRing ℤ ℚ) → ℝ≥0∞)
    (hf : Measurable f)
    (hZ : ∀ z ∈ Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)), ∀ g, f (z * g) = f g) :
    ∫⁻ q, f (Quotient.out q) ∂ratAdelicIwasawaMeasure =
      1 * ∫⁻ t, ∫⁻ x, ∫⁻ κ, f (AutomorphicForm.gl2Diagonal (AdeleRing ℤ ℚ) ![t, 1] *
        Matrix.GeneralLinearGroup.upperRightHom x * κ)
          ∂ratAdelicMaximalCompactMeasure ∂ratAdeleSelfDualMeasure ∂ratIdeleMeasure := by
  have hout : (fun g => f (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))))) = f := by
    funext g
    have h := Quotient.mk_out (s := QuotientGroup.rightRel
      (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) g
    rw [QuotientGroup.rightRel_apply] at h
    have := hZ _ h (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ))))))
    rw [inv_mul_cancel_right] at this
    exact this.symm
  have hmeas : Measurable fun q : Quotient (QuotientGroup.rightRel
      (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) => f (Quotient.out q) :=
    measurable_from_quotient.2 (by
      rw [show ((fun q : Quotient (QuotientGroup.rightRel
        (Subgroup.center (GL (Fin 2) (AdeleRing ℤ ℚ)))) => f (Quotient.out q)) ∘ Quotient.mk'') =
          f from hout]
      exact hf)
  rw [one_mul, ratAdelicIwasawaMeasure, lintegral_map hmeas measurable_quotient_mk'', hout,
    lintegral_map hf continuous_iwasawaMap.measurable, iwasawaProductMeasure,
    lintegral_prod (fun p => f (iwasawaMap p))
      (hf.comp continuous_iwasawaMap.measurable).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [lintegral_prod (fun p => f (iwasawaMap (t, p))) (hf.comp (continuous_iwasawaMap.comp
    (Continuous.prodMk_right t)).measurable).aemeasurable]
  rfl

/-- **The §16.1 normalisation at `F = ℚ`, `A = 𝔸_ℚ`, `K = O(2) × ∏_p GL₂(ℤ_p)`**: `dn` gives
`ℚ\𝔸_ℚ` measure `1`, `dk` is the normalised Haar measure of `K`, `da` is the Haar measure of
`𝔸_ℚˣ` with `L_*(da|_D) = dx` on the fundamental domain `D = ℝ_{>0} × ∏_p ℤ_pˣ` of `ℚˣ`
(`L = log |·|^{1/2}`, onto `ℝ`), `ω₀` is the measure the Iwasawa coordinates define and `c = 1`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §16.1, unnumbered, pp. 273-274.
Catalogue: nt-con-normalisation-of-the-haar-measures-on-na-k-h-and-the-constan. -/
noncomputable def ratIwasawaNormalisation :
    AutomorphicForm.IwasawaNormalisation ℚ (AdeleRing ℤ ℚ) ratAdelicMaximalCompact
      ratAdelicIwasawaMeasure where
  dn := ratAdeleSelfDualMeasure
  dn_haar := inferInstance
  dn_quotient := ratAdeleSelfDualMeasure_quotient
  dk := ratAdelicMaximalCompactMeasure
  dk_haar := inferInstance
  dk_prob := inferInstance
  da := ratIdeleMeasure
  da_haar := inferInstance
  da_quotient := ratIdeleMeasure_quotient
  c := 1
  lintegral_eq := lintegral_ratAdelicIwasawaMeasure

end Iwasawa

open MeasureTheory in
/-- With these instances the binder block of `IwasawaNormalisation` elaborates at `F = ℚ`,
`A = 𝔸_ℚ` (for any measurable structures, `K` and `ω₀`). -/
abbrev RatAdelicIwasawaNormalisation [MeasurableSpace (AdeleRing ℤ ℚ)]
    [MeasurableSpace (AdeleRing ℤ ℚ)ˣ]
    [MeasurableSpace (Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ))]
    (Kc : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ)))
    (ω₀ : Measure (Quotient (QuotientGroup.rightRel
      (Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (AdeleRing ℤ ℚ)))))) : Type :=
  AutomorphicForm.IwasawaNormalisation ℚ (AdeleRing ℤ ℚ) Kc ω₀

end NT.Witnesses.NumberTheory.Automorphic.JacquetLanglands.TraceFormula
