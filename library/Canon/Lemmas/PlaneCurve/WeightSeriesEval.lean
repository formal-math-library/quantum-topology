/-
The weight series of nested punctual Hilbert schemes at `t = -1`.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.PlaneCurve.LowColength
import Canon.Lemmas.PlaneCurve.Truncation
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.PlaneCurve.HilbertSeries
import Canon.PlaneCurve.Germ
import Canon.PlaneCurve.WeightSeries

/-!
# Weight series at `t = -1`

At `t = -1` a weight polynomial becomes the alternating sum of the dimensions of the degrees,
whatever the finite filtrations are, so the weight series of the nested punctual Hilbert schemes
becomes the series of their Euler characteristics, coefficient by coefficient.

## Main results

* `IncreasingFiltration.eval_neg_one_weightPolynomial`.
* `PlaneCurve.eval_neg_one_weightPolynomial_nestedHilbertSpace`.
* `PlaneCurve.le_finrank_truncation_of_nonempty_nestedPairs`: for each colength only finitely
  many nested schemes have points.
* `PlaneCurve.eval_neg_one_nestedWeightSum_normalized`.
* `PlaneCurve.oblomkovShende_identity_of_eval`: the identity of Euler characteristics follows
  from the one of weight polynomials.
-/

universe u v

open Module
open LaurentPolynomial (T C)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace IncreasingFiltration

variable {K : Type u} [Field K] {U : Type v} [AddCommGroup U] [Module K U]

/-- The step below is a part of the step. -/
theorem below_le (F : IncreasingFiltration K U) (k : ℕ) : F.below k ≤ F k := by
  cases k with
  | zero => exact bot_le
  | succ k => exact F.monotone (Nat.le_succ k)

/-- The dimensions of the graded pieces up to an index add up to that of the step. -/
theorem sum_finrank_gr [FiniteDimensional K U] (F : IncreasingFiltration K U) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), finrank K (F.gr j) = finrank K (F k) := by
  have h : ∀ j, finrank K (F.gr j) + finrank K ↥(F.below j) = finrank K (F j) := fun j => by
    rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe (below_le F j))]
    exact Submodule.finrank_quotient_add_finrank _
  induction k with
  | zero =>
    have h0 : finrank K ↥(F.below 0) = 0 := finrank_bot K U
    rw [Finset.sum_range_one, ← h 0, h0, add_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, ← h (k + 1), add_comm]
    rfl

/-- Above an index where the filtration is everything the graded pieces vanish. -/
theorem finrank_gr_eq_zero_of_eq_top (F : IncreasingFiltration K U) {M k : ℕ} (hM : F M = ⊤)
    (hk : M < k) : finrank K (F.gr k) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : F j = ⊤ := top_le_iff.1 (hM.ge.trans (F.monotone (by omega)))
  have : Subsingleton (F.gr (j + 1)) := by
    refine Submodule.Quotient.subsingleton_iff.2 ?_
    rw [show F.below (j + 1) = F j from rfl, hj]
    exact Submodule.comap_top _
  exact finrank_zero_of_subsingleton

variable {V : ℕ → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- At `t = -1` the weight polynomial is the alternating sum of the dimensions, for any finite
filtrations of finitely many finite-dimensional degrees. -/
theorem eval_neg_one_weightPolynomial [∀ i, FiniteDimensional K (V i)]
    (W : ∀ i, IncreasingFiltration K (V i)) (N : ℕ) (hN : ∀ i, N ≤ i → Subsingleton (V i))
    (hW : ∀ i, ∃ k, W i k = ⊤) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (weightPolynomial W) =
      ∑ i ∈ Finset.range N, (-1) ^ i * (finrank K (V i) : ℤ) := by
  choose c hc using hW
  set M := (Finset.range N).sup c
  have hM : ∀ i ∈ Finset.range N, W i M = ⊤ := fun i hi =>
    top_le_iff.1 ((hc i).ge.trans ((W i).monotone (Finset.le_sup hi)))
  have hz : ∀ i k, N ≤ i ∨ M < k → finrank K ((W i).gr k) = 0 := by
    intro i k h
    by_cases hi : i < N
    · exact finrank_gr_eq_zero_of_eq_top _ (hM i (Finset.mem_range.2 hi))
        (h.resolve_left (by omega))
    · have := hN i (by omega)
      exact finrank_zero_of_subsingleton
  rw [weightPolynomial, finsum_eq_finsetSum_of_support_subset _
    (s := Finset.range N ×ˢ Finset.range (M + 1)) ?_, Finset.sum_product, map_sum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hs : (finrank K (V i) : ℤ) =
        ∑ k ∈ Finset.range (M + 1), (finrank K ((W i).gr k) : ℤ) := by
      rw [← Nat.cast_sum, sum_finrank_gr, hM i hi, finrank_top]
    rw [hs, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, LaurentPolynomial.eval₂_T, smul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, pow_add]
    have : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
    linear_combination ((-1 : ℤ) ^ i * (finrank K ((W i).gr k) : ℤ)) * this
  · rintro ⟨i, k⟩ hp
    by_contra hc
    refine hp ?_
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, not_and_or,
      not_lt] at hc
    simp [hz i k (hc.imp id (by omega))]

end IncreasingFiltration

namespace PlaneCurve

open AlgebraicTopology

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingWeight (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable (f : convergentSeries)

/-- The rational cohomology of a nested punctual Hilbert scheme is of finite type and computes
the Euler characteristic. -/
theorem exists_isHomologyFinite_nestedHilbertSpace (l m : ℕ) :
    ∃ N, IsHomologyFinite (nestedHilbertSpace f l m) N := by
  have := finite_truncation f (l + m)
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) l
  let _ := Grassmannian.classicalTopology ℂ (Truncation f (l + m)) (l + m)
  exact (isZariskiClosedPair_nestedHilbertImage (f := f) (l := l) (m := m)
    le_rfl).exists_isHomologyFinite

/-- At `t = -1` the weight polynomial of a nested punctual Hilbert scheme is its Euler
characteristic, for any finite filtrations of its cohomology. -/
theorem eval_neg_one_weightPolynomial_nestedHilbertSpace (l m : ℕ)
    (W : ∀ i : ℕ, IncreasingFiltration ℚ (singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i))
    (hW : ∀ i, ∃ k, W i k = ⊤) :
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (IncreasingFiltration.weightPolynomial W) =
      eulerCharacteristic (nestedHilbertSpace f l m) := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_nestedHilbertSpace f l m
  have := fun i => hN.finite_singularCohomologyB_rat i
  rw [hN.eulerCharacteristic_eq_sum_finrank_rat, IncreasingFiltration.eval_neg_one_weightPolynomial
    W N (fun i hi => hN.subsingleton_singularCohomologyB_rat hi) hW]

/-- The nested pairs of colengths `l` and `l + m` exist only for `m` at most the dimension of
`R/𝔪^(l+1)`: the smaller ideal contains `𝔪^(l+1)`. -/
theorem le_finrank_truncation_of_nonempty_nestedPairs {l m : ℕ}
    (h : (nestedPairs f l m).Nonempty) : m ≤ finrank ℂ (Truncation f (l + 1)) := by
  obtain ⟨⟨I, J⟩, -, hmul, hI, hJ⟩ := h
  have := finite_truncation f (l + 1)
  have hle : RingHom.ker (toTruncation f (l + 1)) ≤ J := by
    rw [ker_toTruncation, pow_succ']
    exact (Ideal.mul_mono_right (maximalIdeal_pow_le_of_rank_eq hI)).trans hmul
  let φ : Truncation f (l + 1) →ₗ[ℂ] LocalRing f ⧸ J :=
    ((Ideal.Quotient.factorₐ ℂ hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (toTruncation_surjective f (l + 1))).symm.toAlgHom
      ).toLinearMap
  have hφ : Function.Surjective φ :=
    (Ideal.Quotient.factor_surjective hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (toTruncation_surjective f (l + 1))).symm.surjective
  have h1 := LinearMap.finrank_le_finrank_of_surjective hφ
  have h2 : finrank ℂ (LocalRing f ⧸ J) = l + m := finrank_eq_of_rank_eq hJ
  omega

/-- Outside that bound the nested punctual Hilbert scheme is empty. -/
theorem isEmpty_nestedHilbertSpace_of_finrank_lt {l m : ℕ}
    (hm : finrank ℂ (Truncation f (l + 1)) < m) : IsEmpty (nestedHilbertSpace f l m) :=
  ⟨fun ⟨_, p, hp, _⟩ =>
    absurd (le_finrank_truncation_of_nonempty_nestedPairs f ⟨p, hp⟩) (by omega)⟩

variable {f}
variable (W : ∀ l m i : ℕ, IncreasingFiltration ℚ
  (singularCohomologyB ℚ (nestedHilbertSpace f l m) ℚ i))

/-- At `t = -1` each coefficient of the weight series is that of the series of Euler
characteristics. -/
theorem eval_neg_one_nestedWeightSum (hW : ∀ l m i, ∃ k, W l m i k = ⊤) (j : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((nestedWeightSum f W).coeff j) = (nestedHilbertSeries f).coeff j := by
  rw [nestedWeightSum, nestedHilbertSeries, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hj
  · exact map_zero _
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with he
  swap; · exact map_zero _
  set l := j.natAbs / 2
  set s := Finset.range (finrank ℂ (Truncation f (l + 1)) + 1) with hs
  have hempty : ∀ m ∉ s, IsEmpty (nestedHilbertSpace f l m) := fun m hm =>
    isEmpty_nestedHilbertSpace_of_finrank_lt f (by simpa [hs] using hm)
  rw [finsum_eq_finsetSum_of_support_subset _ (s := s) ?_,
    finsum_eq_finsetSum_of_support_subset _ (s := s) ?_, map_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hev : (LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)).comp
        (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ))) =
          (Int.castRingHom (LaurentPolynomial ℤ)).comp
            (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)) := by
      refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) fun n => ?_
      · simp
      · rw [RingHom.comp_apply, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, map_one]
        show LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1) (T n) =
          Int.castRingHom (LaurentPolynomial ℤ) (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (T n))
        rw [LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_T]
        rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]
    rw [map_mul, map_mul, show LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        (AddMonoidAlgebra.mapRingHom (M := ℤ) (Int.castRingHom (LaurentPolynomial ℤ))
          (IncreasingFiltration.weightPolynomial (W l m))) = _ from RingHom.congr_fun hev _,
      RingHom.comp_apply, eval_neg_one_weightPolynomial_nestedHilbertSpace f l m _ (hW l m),
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply,
      ← Nat.cast_pow, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      eq_intCast, neg_pow (T 2 : LaurentPolynomial ℤ), LaurentPolynomial.T_pow]
    have hsign : ((-1 : LaurentPolynomial ℤ)) ^ (m ^ 2) = (-1) ^ m := by
      rcases Nat.even_or_odd m with h | h
      · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
      · rw [h.neg_one_pow, h.pow.neg_one_pow]
    rw [hsign, mul_comm (2 : ℤ)]
    ring
  · intro m hm
    by_contra hms
    have := hempty m hms
    exact hm (by simp [eulerCharacteristic_of_isEmpty])
  · intro m hm
    by_contra hms
    have := hempty m hms
    exact hm (by simp [weightPolynomial_of_isEmpty])

/-- At `t = -1` each coefficient of `(a/q)^μ (1 - q²)` times the weight series is that of the
same multiple of the series of Euler characteristics. -/
theorem eval_neg_one_nestedWeightSum_normalized (hW : ∀ l m i, ∃ k, W l m i k = ⊤)
    (μ j : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((HahnSeries.single (-μ) (C (T μ)) * (1 - HahnSeries.single 2 1) *
          nestedWeightSum f W).coeff j) =
      (HahnSeries.single (-μ) (T μ) * (1 - HahnSeries.single 2 1) *
        nestedHilbertSeries f).coeff j := by
  simp only [mul_assoc, sub_mul, one_mul, mul_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul,
    map_sub, map_mul, LaurentPolynomial.eval₂_C, RingHom.id_apply,
    eval_neg_one_nestedWeightSum W hW]

/-- If `(1 + a² t) P = (a/q)^μ (1 - q²) ∑ q^(2l) a^(2m) t^(m²) 𝔴(t)` coefficient by coefficient
and `P` becomes `H` at `t = -1`, then
`(1 - a²) H = (a/q)^μ (1 - q²) ∑ q^(2l) (-a²)^m χ`. -/
theorem oblomkovShende_identity_of_eval (hW : ∀ l m i, ∃ k, W l m i k = ⊤) (μ : ℤ)
    (P : ℤ → LaurentPolynomial (LaurentPolynomial ℤ))
    (H : LaurentSeries (LaurentPolynomial ℤ))
    (hP : ∀ j, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1) (P j) = H.coeff j)
    (h : ∀ j, (1 + C (T 2) * T 1) * P j =
      (HahnSeries.single (-μ) (C (T μ)) * (1 - HahnSeries.single 2 1) *
        nestedWeightSum f W).coeff j) :
    HahnSeries.C (1 - T 2) * H =
      HahnSeries.single (-μ) (T μ) * (1 - HahnSeries.single 2 1) * nestedHilbertSeries f := by
  ext1
  funext j
  rw [← eval_neg_one_nestedWeightSum_normalized W hW μ j, ← h j, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul, map_mul, hP, map_add, map_one, map_mul,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  simp [sub_eq_add_neg]

end PlaneCurve
