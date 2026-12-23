import Canon.NumberTheory.LSeries.GeneralizedRiemannHypothesis
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta

open Complex

namespace Real

/-- `g(2) = 1 - 1/2 = 1/2` and `g(7) = (1/2)(2/3)(4/5)(6/7) = 8/35`.
Catalogue: nt-not-g-m-product-of-1-1-p-over-primes-p-m. -/
theorem mertensProduct_test : mertensProduct 2 = 1 / 2 ∧ mertensProduct 7 = 8 / 35 := by
  have h2 : Nat.primesLE 2 = {2} := by decide
  have h7 : Nat.primesLE 7 = {2, 3, 5, 7} := by decide
  refine ⟨?_, ?_⟩
  · rw [mertensProduct, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num, h2]
    norm_num
  · rw [mertensProduct, show ⌊(7 : ℝ)⌋₊ = 7 by norm_num, h7]
    norm_num [Finset.prod_insert]

/-- Degenerate range: for `x < 2` (in particular every negative `x`) there is no prime `p ≤ x`
and `g(x)` is the empty product `1`.
Catalogue: nt-not-g-m-product-of-1-1-p-over-primes-p-m. -/
theorem mertensProduct_of_lt_two {x : ℝ} (hx : x < 2) : mertensProduct x = 1 := by
  have h : ⌊x⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).2 (by exact_mod_cast hx)
  have he : Nat.primesLE ⌊x⌋₊ = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨h1, h2⟩ := Nat.mem_primesLE.mp hp
    have := h2.two_le
    omega
  rw [mertensProduct, he, Finset.prod_empty]

/-- Every factor `1 - 1/p` with `p ≥ 2` is positive, so `g(x) > 0` for every `x`.
Catalogue: nt-not-g-m-product-of-1-1-p-over-primes-p-m. -/
theorem mertensProduct_pos (x : ℝ) : 0 < mertensProduct x := by
  refine Finset.prod_pos fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
  exact sub_pos.2 (inv_lt_one_of_one_lt₀ (by linarith))

end Real

namespace Complex

/-- Non-instance: `f = s - 3/4` on `Re s > 1` (and `1` elsewhere) never vanishes, but its
continuation `s - 3/4` vanishes at `3/4`, so `f` has no zero-free continuation to `Re s > 1/2`.
Catalogue: nt-def-generalized-riemann-hypothesis. -/
theorem not_hasZeroFreeContinuation_of_continued_zero :
    ¬ HasZeroFreeContinuation (fun s => if 1 < s.re then s - 3 / 4 else 1) (1 / 2) := by
  intro h
  refine h (fun s => s - 3 / 4) (by fun_prop) (fun s hs => ?_) (3 / 4) (by norm_num)
    (by norm_num) (by simp)
  show s - 3 / 4 = if 1 < s.re then s - 3 / 4 else 1
  rw [if_pos (show 1 < s.re from hs)]

/-- Instance: `s - 1/2` has a zero-free continuation to `Re s > 1/2`; its zero `1/2` lies on the
boundary line, which the hypothesis does not test.
Catalogue: nt-def-generalized-riemann-hypothesis. -/
theorem hasZeroFreeContinuation_sub_half :
    HasZeroFreeContinuation (fun s => s - 1 / 2) (1 / 2) := by
  intro F hF hEq s hs hs1 hzero
  have hre : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
  have hUo : IsOpen {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := hre.inter isOpen_compl_singleton
  have hUeq : {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} =
      (({s : ℂ | 1 < s.re} ∪ ({s | 1 / 2 < s.re} ∩ {s | 0 < s.im})) ∪
        ({s | 1 / 2 < s.re} ∩ {s | s.im < 0})) ∪ ({s | 1 / 2 < s.re} ∩ {s | s.re < 1}) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨h1, hi⟩)
      · rcases lt_trichotomy s.re 1 with hr | hr | hr
        · exact Or.inr ⟨h1, hr⟩
        · exact absurd (Complex.ext (by simp [hr]) (by simp [hi])) h2
        · exact Or.inl (Or.inl (Or.inl hr))
      · exact Or.inl (Or.inl (Or.inr ⟨h1, hi⟩))
    · rintro (((h | ⟨h, hi⟩) | ⟨h, hi⟩) | ⟨h, hr⟩)
      · exact ⟨by linarith, by rintro rfl; norm_num at h⟩
      · exact ⟨h, by rintro rfl; norm_num at hi⟩
      · exact ⟨h, by rintro rfl; norm_num at hi⟩
      · exact ⟨h, by rintro rfl; norm_num at hr⟩
  have hUc : IsPreconnected {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
    rw [hUeq]
    have hA := (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
    have hB := ((convex_halfSpace_re_gt (1 / 2 : ℝ)).inter
      (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
    have hC := ((convex_halfSpace_re_gt (1 / 2 : ℝ)).inter
      (convex_halfSpace_im_lt (0 : ℝ))).isPreconnected
    have hD := ((convex_halfSpace_re_gt (1 / 2 : ℝ)).inter
      (convex_halfSpace_re_lt (1 : ℝ))).isPreconnected
    refine IsPreconnected.union (⟨3 / 4, 1⟩ : ℂ) (Or.inl (Or.inr ⟨?_, ?_⟩)) ⟨?_, ?_⟩
      (IsPreconnected.union (⟨2, -1⟩ : ℂ) (Or.inl ?_) ⟨?_, ?_⟩
        (IsPreconnected.union (⟨2, 1⟩ : ℂ) ?_ ⟨?_, ?_⟩ hA hB) hC) hD <;>
      norm_num
  have hEqU : Set.EqOn F (fun s => s - 1 / 2) {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} := by
    refine (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      ((by fun_prop : DifferentiableOn ℂ (fun s : ℂ => s - 1 / 2) _).analyticOnNhd hUo) hUc
      (z₀ := 2) ⟨by norm_num, by norm_num⟩ ?_
    have h2 : IsOpen {s : ℂ | (1 : ℝ) < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [h2.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hEq hz
  rw [hEqU ⟨hs, hs1⟩, sub_eq_zero] at hzero
  rw [hzero] at hs
  norm_num at hs

end Complex

namespace NumberField

open scoped Real

/-- `𝓞 ℚ` has exactly one ideal of each norm `n ≥ 1`. -/
private lemma natCard_ideal_rat {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  have hN : Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
    simp
  have huniq : ∀ I : Ideal (𝓞 ℚ), Ideal.absNorm I = n → I = Ideal.span {(n : 𝓞 ℚ)} := by
    intro I hI
    have hle : Ideal.span {(n : 𝓞 ℚ)} ≤ I := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      have := Ideal.absNorm_mem I
      rwa [hI] at this
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ1 : Ideal.absNorm J = 1 := by
      have := congrArg Ideal.absNorm hJ
      rw [map_mul, hN, hI] at this
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (this.symm.trans (mul_one n).symm)
    rw [Ideal.absNorm_eq_one_iff] at hJ1
    rw [hJ, hJ1, Ideal.mul_top]
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun I J => Subtype.ext ((huniq I I.2).trans (huniq J J.2).symm)⟩, ⟨⟨_, hN⟩⟩⟩

/-- `ζ_ℚ = ζ` on `Re s > 1`. -/
private lemma dedekindZeta_rat_eq {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [dedekindZeta, ← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp [natCard_ideal_rat hn]

/-- `K = ℚ`: the generalized Riemann hypothesis gives the zero-free half-plane `Re s > 1/2` of the
Riemann zeta function (continued to `ℂ \ {1}`).
Catalogue: nt-def-generalized-riemann-hypothesis. -/
theorem GeneralizedRiemannHypothesis.riemannZeta_ne_zero (h : GeneralizedRiemannHypothesis)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
  h ℚ riemannZeta (fun _ hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt)
    (fun _ hz => (dedekindZeta_rat_eq hz).symm) s hs hs1

/-- The generalized Riemann hypothesis implies Mathlib's `RiemannHypothesis`: a non-trivial zero
`s ≠ 1` of `ζ` with `Re s < 1/2` reflects by the functional equation to a zero `1 - s` with
`Re > 1/2`, or else `s` is `0` or a trivial zero.
Catalogue: nt-def-generalized-riemann-hypothesis. -/
theorem GeneralizedRiemannHypothesis.riemannHypothesis (h : GeneralizedRiemannHypothesis) :
    RiemannHypothesis := by
  intro s hz hnt hs1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hwre : 1 / 2 < (1 - s).re := by
      rw [sub_re, one_re]
      linarith
    have hw1 : 1 - s ≠ 1 := fun e => hs0 (by linear_combination -e)
    have hwn : ∀ n : ℕ, 1 - s ≠ -n := by
      intro n e
      have h' : (1 - s).re = -(n : ℝ) := by rw [e]; simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have key := riemannZeta_one_sub hwn hw1
    rw [sub_sub_cancel, hz, eq_comm] at key
    simp only [mul_eq_zero] at key
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    rcases key with (((h2 | h2) | h2) | h2) | h2
    · exact two_ne_zero h2
    · exact (cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero two_ne_zero hpi))) h2
    · exact Gamma_ne_zero_of_re_pos (by linarith) h2
    · obtain ⟨k, hk⟩ := cos_eq_zero_iff.mp h2
      have hsk' : (π : ℂ) * (s + 2 * k) = 0 := by linear_combination (-2) * hk
      have hsk : s = -2 * k := by
        rcases mul_eq_zero.mp hsk' with h0 | h0
        · exact absurd h0 hpi
        · linear_combination h0
      have hre : s.re = -2 * k := by rw [hsk]; simp
      have hk0 : (-1 : ℝ) < k := by linarith
      have hk0' : 0 ≤ k := by
        have : (-1 : ℤ) < k := by exact_mod_cast hk0
        omega
      rcases eq_or_ne k 0 with rfl | hk1
      · exact hs0 (by simpa using hsk)
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨(k - 1).toNat, by omega⟩
        push_cast at hsk
        exact hnt ⟨n, hsk⟩
    · exact h.riemannZeta_ne_zero hwre hw1 h2
  · exact heq
  · exact absurd hz (h.riemannZeta_ne_zero hgt hs1)

end NumberField
