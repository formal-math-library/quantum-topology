import Canon.Lemmas.VonNeumann.DominatedTrace
import Canon.Lemmas.VonNeumann.CornerIdeal

/-!
# Positive tracial functionals on a factor with a trace

Let `M` be a factor with a faithful normal trace `τ` (`VonNeumannAlgebra.IsTrace`). Every positive
tracial linear functional on `M` is a multiple of `τ`; neither normality nor continuity of the
functional is assumed. In particular a star-isomorphism between two such factors carries the trace
of one to the trace of the other.

## Main statements

* `VonNeumannAlgebra.exists_isStarProjection_add_self_sub`: a positive contraction `a` of a
  von Neumann algebra is the average of a projection `p` and a positive contraction `a + a - p`
  of the algebra.
* `VonNeumannAlgebra.IsTrace.le_two_mul_of_isStarProjection`: a positive tracial functional `φ`
  satisfies `φ p ≤ 2 * φ 1 * τ p` on projections, by comparison of projections.
* `VonNeumannAlgebra.IsTrace.le_two_mul_of_le_one`: the same bound on positive contractions, by
  the dyadic expansion that the first statement gives.
* `VonNeumannAlgebra.IsTrace.eq_smul_of_star_mul_self_nonneg`: a positive tracial linear
  functional `χ` on `M` equals `χ 1 • τ`.
* `VonNeumannAlgebra.IsTrace.apply_starAlgEquiv`: a star-isomorphism of `M` onto a von Neumann
  algebra with a trace `τ'` satisfies `τ' (θ x) = τ x`.
-/

open ContinuousLinearMap Filter Topology
open scoped ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The difference of `b - p` and `u + (e - p - w)` does not depend on `p`. -/
private theorem sub_sub_add_sub_sub {G : Type*} [AddCommGroup G] (b p u e w : G) :
    b - p - (u + (e - p - w)) = b - e - (u - w) := by
  abel

/-- The difference of `b - p` and `e - (p - u + w)` does not depend on `p`. -/
private theorem sub_sub_sub_sub_add {G : Type*} [AddCommGroup G] (b p u e w : G) :
    b - p - (e - (p - u + w)) = b - e - (u - w) := by
  abel

/-- **Halving a positive contraction.** A positive contraction `a` of a von Neumann algebra `M`
is the average of a projection of `M` and a positive contraction of `M`: some projection `p` of
`M` has `0 ≤ a + a - p ≤ 1`. The projection is the range projection of the positive part of
`a + a - 1`. -/
theorem exists_isStarProjection_add_self_sub (M : VonNeumannAlgebra H) {a : H →L[ℂ] H}
    (ha : a ∈ M) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∃ p ∈ M, IsStarProjection p ∧ 0 ≤ a + a - p ∧ a + a - p ≤ 1 := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg h0
  have hspec : ∀ t ∈ spectrum ℝ a, 0 ≤ t ∧ t ≤ 1 := fun t ht =>
    ⟨spectrum_nonneg_of_nonneg h0 ht, by
      have h := (le_algebraMap_iff_spectrum_le (R := ℝ) (r := 1) (a := a) hsa).1
        (by simpa using h1)
      exact h t ht⟩
  set u : H →L[ℂ] H := cfc (fun t : ℝ => max (t + t - 1) 0) a with hu
  set w : H →L[ℂ] H := cfc (fun t : ℝ => max (1 - (t + t)) 0) a with hw
  have huM : u ∈ M := cfc_mem M ha _
  have hu0 : 0 ≤ u := cfc_nonneg fun t _ => le_max_right _ _
  have hu1 : u ≤ 1 := cfc_le_one _ _ fun t ht => max_le (by linarith [(hspec t ht).2]) zero_le_one
  have hw0 : 0 ≤ w := cfc_nonneg fun t _ => le_max_right _ _
  have hw1 : w ≤ 1 := cfc_le_one _ _ fun t ht => max_le (by linarith [(hspec t ht).1]) zero_le_one
  have huw : u - w = a + a - 1 := by
    rw [hu, hw, ← cfc_sub (fun t : ℝ => max (t + t - 1) 0) (fun t : ℝ => max (1 - (t + t)) 0) a]
    have h : cfc (fun t : ℝ => max (t + t - 1) 0 - max (1 - (t + t)) 0) a =
        cfc (fun t : ℝ => t + t - 1) a := by
      apply cfc_congr
      intro t _
      dsimp only
      rcases le_total (t + t) 1 with h | h
      · rw [max_eq_right (show t + t - 1 ≤ 0 by linarith),
          max_eq_left (show 0 ≤ 1 - (t + t) by linarith)]
        ring
      · rw [max_eq_left (show 0 ≤ t + t - 1 by linarith),
          max_eq_right (show 1 - (t + t) ≤ 0 by linarith)]
        ring
    rw [h, cfc_sub (fun t : ℝ => t + t) (fun _ : ℝ => (1 : ℝ)) a,
      cfc_add (a := a) (fun t : ℝ => t) (fun t : ℝ => t), cfc_id' ℝ a, cfc_const_one ℝ a]
  have hwu : w * u = 0 := by
    rw [hu, hw, ← cfc_mul (fun t : ℝ => max (1 - (t + t)) 0) (fun t : ℝ => max (t + t - 1) 0) a]
    have h : cfc (fun t : ℝ => max (1 - (t + t)) 0 * max (t + t - 1) 0) a =
        cfc (fun _ : ℝ => (0 : ℝ)) a := by
      apply cfc_congr
      intro t _
      dsimp only
      rcases le_total (t + t) 1 with h | h
      · rw [max_eq_right (show t + t - 1 ≤ 0 by linarith), mul_zero]
      · rw [max_eq_right (show 1 - (t + t) ≤ 0 by linarith), zero_mul]
    rw [h, cfc_const_zero ℝ a]
  -- the range projection of `u`
  set S : Submodule ℂ H := LinearMap.range (u : H →ₗ[ℂ] H) with hS
  set p : H →L[ℂ] H := S.topologicalClosure.starProjection with hp
  have hpM : p ∈ M := closureProj_mem S M fun y hy ξ hξ => by
    obtain ⟨η, rfl⟩ := hξ
    refine ⟨y η, ?_⟩
    have h := mem_commutant_iff.1 hy u huM
    exact (congrArg (fun T : H →L[ℂ] H => T η) h)
  have hpp : IsStarProjection p := isStarProjection_closureProj S
  have hpu : p * u = u := closureProj_mul_eq_self S fun ξ => ⟨ξ, rfl⟩
  have hwp : w * p = 0 := mul_closureProj_eq_zero S fun ξ hξ => by
    obtain ⟨η, rfl⟩ := hξ
    exact congrArg (fun T : H →L[ℂ] H => T η) hwu
  have hup : u * p = u := by
    have h := congrArg star hpu
    rwa [star_mul, hpp.isSelfAdjoint.star_eq, (IsSelfAdjoint.of_nonneg hu0).star_eq] at h
  have hpw : p * w = 0 := by
    have h := congrArg star hwp
    rwa [star_mul, hpp.isSelfAdjoint.star_eq, (IsSelfAdjoint.of_nonneg hw0).star_eq,
      star_zero] at h
  have hule : u ≤ p := by
    have h := hpp.isSelfAdjoint.conjugate_le_conjugate hu1
    rwa [hpu, hup, mul_one, hpp.isIdempotentElem.eq] at h
  have hwle : w ≤ 1 - p := by
    have h := hpp.one_sub.isSelfAdjoint.conjugate_le_conjugate hw1
    rwa [sub_mul, one_mul, hpw, sub_zero, mul_sub, mul_one, hwp, sub_zero, mul_one,
      hpp.one_sub.isIdempotentElem.eq] at h
  refine ⟨p, hpM, hpp, ?_, ?_⟩
  · have h : a + a - p = u + (1 - p - w) := by
      rw [← sub_eq_zero]
      rw [sub_sub_add_sub_sub, huw, sub_self]
    rw [h]
    exact add_nonneg hu0 (sub_nonneg.2 hwle)
  · have h : a + a - p = 1 - (p - u + w) := by
      rw [← sub_eq_zero]
      rw [sub_sub_sub_sub_add, huw, sub_self]
    rw [h]
    exact sub_le_self _ (add_nonneg (sub_nonneg.2 hule) hw0)

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- The real part of a trace is nonnegative on the positive elements of the algebra. -/
theorem IsTrace.re_nonneg (hτ : M.IsTrace τ) {a : H →L[ℂ] H} (ha : a ∈ M) (h0 : 0 ≤ a) :
    0 ≤ (τ a).re :=
  (Complex.nonneg_iff.1 (hτ.nonneg ha h0)).1

/-- **Orthogonal copies of a projection.** Let `M` be a factor with trace `τ`, let `φ` be an
additive function on `M` with `φ (star x * x) = φ (x * star x)`, and let `p` be a projection of
`M`. For every natural number `j` with `j * τ p ≤ 1` some projection `q` of `M`, the sum of `j`
pairwise orthogonal projections equivalent to `p`, has `τ q = j * τ p` and `φ q = j * φ p`. -/
theorem IsTrace.exists_isStarProjection_nsmul (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (φ : (H →L[ℂ] H) → ℝ) (hadd : ∀ x ∈ M, ∀ y ∈ M, φ (x + y) = φ x + φ y)
    (htr : ∀ x ∈ M, φ (star x * x) = φ (x * star x))
    {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) (j : ℕ)
    (hj : j * (τ p).re ≤ 1) :
    ∃ q ∈ M, IsStarProjection q ∧ (τ q).re = j * (τ p).re ∧ φ q = j * φ p := by
  have ht : 0 ≤ (τ p).re := hτ.re_nonneg hp hpp.nonneg
  induction j with
  | zero =>
    refine ⟨0, zero_mem M, IsStarProjection.zero _, by simp [hτ.map_zero], ?_⟩
    have h := hadd 0 (zero_mem M) 0 (zero_mem M)
    rw [add_zero] at h
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    obtain ⟨q, hqM, hqq, hτq, hφq⟩ := ih (by linarith)
    have hq'M : 1 - q ∈ M := sub_mem (one_mem M) hqM
    obtain ⟨v, hvM, hv, hvp, hqv, hcase⟩ :=
      exists_partialIsometry_comparison M hM hp hq'M hpp hqq.one_sub
    have heM : star v * v ∈ M := mul_mem (star_mem hvM) hvM
    have hfM : v * star v ∈ M := mul_mem hvM (star_mem hvM)
    have he : IsStarProjection (star v * v) := isStarProjection_star_mul_self_of_partialIsometry hv
    have hf : IsStarProjection (v * star v) := by
      refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
      calc v * star v * (v * star v) = v * star v * v * star v := by simp only [mul_assoc]
        _ = v * star v := by rw [hv]
    have hτef : τ (star v * v) = τ (v * star v) := hτ.mul_comm (star_mem hvM) hvM
    -- the initial projection of `v` is all of `p`
    have hvv : star v * v = p := by
      rcases hcase with h | h
      · exact h
      · have hep : star v * v * p = star v * v := by rw [mul_assoc, hvp]
        have hg : IsStarProjection (p - star v * v) := he.sub_of_mul_eq_left hpp hep
        by_contra hne
        have hne' : p - star v * v ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
        have hpos := hτ.re_pos_of_isStarProjection (sub_mem hp heM) hg hne'
        rw [hτ.map_sub hp heM, hτef, h, hτ.map_sub (one_mem M) hqM, hτ.map_one, Complex.sub_re,
          Complex.sub_re, Complex.one_re, hτq] at hpos
        linarith
    have hqf : q * (v * star v) = 0 := by
      have h : q * v = 0 := by
        rw [sub_mul, one_mul, sub_eq_self] at hqv
        exact hqv
      rw [← mul_assoc, h, zero_mul]
    refine ⟨q + v * star v, add_mem hqM hfM, hqq.add hf hqf, ?_, ?_⟩
    · rw [hτ.map_add hqM hfM, ← hτef, hvv, Complex.add_re, hτq]
      push_cast
      ring
    · rw [hadd _ hqM _ hfM, ← htr v hvM, hvv, hφq]
      push_cast
      ring

/-- **A positive tracial functional is dominated by the trace on projections.** Let `M` be a
factor with trace `τ` and `φ` an additive function on `M`, nonnegative on projections, with
`φ (star x * x) = φ (x * star x)`. Then `φ p ≤ 2 * φ 1 * τ p` for every projection `p` of `M`:
the unit dominates `⌊1 / τ p⌋` orthogonal copies of `p`. -/
theorem IsTrace.le_two_mul_of_isStarProjection (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (φ : (H →L[ℂ] H) → ℝ) (hadd : ∀ x ∈ M, ∀ y ∈ M, φ (x + y) = φ x + φ y)
    (htr : ∀ x ∈ M, φ (star x * x) = φ (x * star x))
    (hpos : ∀ e ∈ M, IsStarProjection e → 0 ≤ φ e)
    {p : H →L[ℂ] H} (hp : p ∈ M) (hpp : IsStarProjection p) :
    φ p ≤ 2 * φ 1 * (τ p).re := by
  by_cases h0 : p = 0
  · have h := hadd 0 (zero_mem M) 0 (zero_mem M)
    rw [add_zero] at h
    rw [h0, hτ.map_zero, Complex.zero_re, mul_zero]
    linarith
  have ht : 0 < (τ p).re := hτ.re_pos_of_isStarProjection hp hpp h0
  set t := (τ p).re with htdef
  have ht1 : t ≤ 1 := by
    have h := hτ.re_nonneg (sub_mem (one_mem M) hp) hpp.one_sub.nonneg
    rw [hτ.map_sub (one_mem M) hp, hτ.map_one, Complex.sub_re, Complex.one_re] at h
    linarith
  set j := ⌊1 / t⌋₊ with hjdef
  have hj : (j : ℝ) * t ≤ 1 := by
    have h := Nat.floor_le (show 0 ≤ 1 / t by positivity)
    rwa [le_div_iff₀ ht] at h
  have hj' : 1 < ((j : ℝ) + 1) * t := by
    have h := Nat.lt_floor_add_one (1 / t)
    rwa [div_lt_iff₀ ht] at h
  have hj1 : (1 : ℝ) ≤ j := by
    have h : 1 ≤ j := by
      rw [hjdef, Nat.one_le_floor_iff, le_div_iff₀ ht, one_mul]
      exact ht1
    exact_mod_cast h
  obtain ⟨q, hqM, hqq, -, hφq⟩ := hτ.exists_isStarProjection_nsmul hM φ hadd htr hp hpp j hj
  have h1 : φ 1 = φ q + φ (1 - q) := by
    rw [← hadd _ hqM _ (sub_mem (one_mem M) hqM), add_sub_cancel]
  have h2 : 0 ≤ φ (1 - q) := hpos _ (sub_mem (one_mem M) hqM) hqq.one_sub
  have h3 : 0 ≤ φ p := hpos p hp hpp
  have hjP : (j : ℝ) * φ p ≤ φ 1 := by linarith
  nlinarith [mul_nonneg h3 (sub_nonneg.2 hj'.le), mul_nonneg (mul_nonneg h3 ht.le)
    (sub_nonneg.2 hj1), mul_nonneg ht.le (sub_nonneg.2 hjP)]

/-- **A positive tracial functional is dominated by the trace on positive contractions.** Let `M`
be a factor with trace `τ` and `φ` an additive function on `M`, nonnegative on positive elements,
with `φ (star x * x) = φ (x * star x)`. Then `φ a ≤ 2 * φ 1 * τ a` for `0 ≤ a ≤ 1` in `M`: halving
`n` times writes `a` as a dyadic combination of projections up to a remainder of size `2⁻ⁿ`. -/
theorem IsTrace.le_two_mul_of_le_one (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (φ : (H →L[ℂ] H) → ℝ) (hadd : ∀ x ∈ M, ∀ y ∈ M, φ (x + y) = φ x + φ y)
    (htr : ∀ x ∈ M, φ (star x * x) = φ (x * star x))
    (hpos : ∀ a ∈ M, 0 ≤ a → 0 ≤ φ a)
    {a : H →L[ℂ] H} (ha : a ∈ M) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    φ a ≤ 2 * φ 1 * (τ a).re := by
  have h5 : 0 ≤ φ 1 := hpos 1 (one_mem M) zero_le_one
  have key : ∀ n : ℕ, ∀ a ∈ M, 0 ≤ a → a ≤ 1 → φ a ≤ 2 * φ 1 * (τ a).re + φ 1 / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro a ha h0 h1
      have h2 : φ 1 = φ a + φ (1 - a) := by
        rw [← hadd _ ha _ (sub_mem (one_mem M) ha), add_sub_cancel]
      have h3 := hpos _ (sub_mem (one_mem M) ha) (sub_nonneg.2 h1)
      have h4 := hτ.re_nonneg ha h0
      rw [pow_zero, div_one]
      nlinarith [mul_nonneg h5 h4]
    | succ n ih =>
      intro a ha h0 h1
      obtain ⟨p, hpM, hpp, hb0, hb1⟩ := exists_isStarProjection_add_self_sub M ha h0 h1
      have hbM : a + a - p ∈ M := sub_mem (add_mem ha ha) hpM
      have hφ : φ a + φ a = φ (a + a - p) + φ p := by
        rw [← hadd _ ha _ ha, ← hadd _ hbM _ hpM, sub_add_cancel]
      have hτ2 : (τ a).re + (τ a).re = (τ (a + a - p)).re + (τ p).re := by
        rw [← Complex.add_re, ← Complex.add_re, ← hτ.map_add ha ha, ← hτ.map_add hbM hpM,
          sub_add_cancel]
      have hb := ih _ hbM hb0 hb1
      have hp := hτ.le_two_mul_of_isStarProjection hM φ hadd htr
        (fun e he hee => hpos e he hee.nonneg) hpM hpp
      have h6 : φ 1 / 2 ^ (n + 1) = φ 1 / 2 ^ n / 2 := by
        rw [pow_succ, div_div]
      have h7 : 2 * φ 1 * ((τ a).re + (τ a).re) =
          2 * φ 1 * (τ (a + a - p)).re + 2 * φ 1 * (τ p).re := by
        rw [hτ2, mul_add]
      rw [h6]
      linarith
  have hlim : Tendsto (fun n : ℕ => 2 * φ 1 * (τ a).re + φ 1 / 2 ^ n) atTop
      (𝓝 (2 * φ 1 * (τ a).re + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => key n a ha h0 h1

/-- **A positive tracial functional on a factor with a trace is a multiple of the trace.** Let
`M` be a factor with trace `τ` and `χ` a linear functional on `M` with `χ (x * y) = χ (y * x)`
and `0 ≤ χ (x⋆ x)`. Then `χ = χ 1 • τ` on `M`; neither normality nor continuity of `χ` is
assumed. -/
theorem IsTrace.eq_smul_of_star_mul_self_nonneg (hM : M.IsFactorB) (hτ : M.IsTrace τ)
    (χ : M.toStarSubalgebra →ₗ[ℂ] ℂ) (hχ : ∀ x y, χ (x * y) = χ (y * x))
    (hpos : ∀ x : M.toStarSubalgebra, 0 ≤ χ (star x * x)) :
    ∀ x : M.toStarSubalgebra, χ x = χ 1 * τ x := by
  classical
  -- the real part of `χ` as a function on operators
  let φ : (H →L[ℂ] H) → ℝ := fun a => if h : a ∈ M then (χ ⟨a, h⟩).re else 0
  have hφ : ∀ a (h : a ∈ M), φ a = (χ ⟨a, h⟩).re := fun a h => dif_pos h
  have hadd : ∀ x ∈ M, ∀ y ∈ M, φ (x + y) = φ x + φ y := by
    intro x hx y hy
    rw [hφ _ (add_mem hx hy), hφ _ hx, hφ _ hy, ← Complex.add_re, ← _root_.map_add]
    rfl
  have htr : ∀ x ∈ M, φ (star x * x) = φ (x * star x) := by
    intro x hx
    rw [hφ _ (mul_mem (star_mem hx) hx), hφ _ (mul_mem hx (star_mem hx))]
    exact congrArg Complex.re (hχ ⟨star x, star_mem hx⟩ ⟨x, hx⟩)
  have hnn : ∀ a (h : a ∈ M), 0 ≤ a → 0 ≤ χ ⟨a, h⟩ := by
    intro a h h0
    obtain ⟨s, hs, hsa, hss⟩ := exists_mem_isSelfAdjoint_mul_self_eq M h h0
    have h1 := hpos ⟨s, hs⟩
    have e : star (⟨s, hs⟩ : M.toStarSubalgebra) * ⟨s, hs⟩ = ⟨a, h⟩ :=
      Subtype.ext (by
        change star s * s = a
        rw [hsa.star_eq, hss])
    rwa [e] at h1
  have hφpos : ∀ a ∈ M, 0 ≤ a → 0 ≤ φ a := fun a h h0 => by
    rw [hφ a h]
    exact (Complex.nonneg_iff.1 (hnn a h h0)).1
  have hφ1 : φ 1 = (χ 1).re := hφ 1 (one_mem M)
  have hφ0 : φ 0 = 0 := by
    have h := hadd 0 (zero_mem M) 0 (zero_mem M)
    rw [add_zero] at h
    linarith
  -- domination by a multiple of the trace
  set C : ℝ := 2 * (χ 1).re + 1 with hC
  have hC0 : 0 < C := by
    have h := hφpos 1 (one_mem M) zero_le_one
    rw [hφ1] at h
    linarith
  have hdom : ∀ x : M.toStarSubalgebra,
      (χ (star x * x)).re ≤ C * (τ (star (x : H →L[ℂ] H) * x)).re := by
    intro x
    set a : H →L[ℂ] H := star (x : H →L[ℂ] H) * x with ha
    have haM : a ∈ M := mul_mem (star_mem x.2) x.2
    have ha0 : 0 ≤ a := _root_.star_mul_self_nonneg _
    have hχa : (χ (star x * x)).re = φ a := (hφ a haM).symm
    have hτa := hτ.re_nonneg haM ha0
    rw [hχa]
    by_cases hz : a = 0
    · rw [hz, hφ0, hτ.map_zero, Complex.zero_re, mul_zero]
    · have hc : 0 < ‖a‖ := norm_pos_iff.2 hz
      have hc' : (0 : ℂ) ≤ ((‖a‖⁻¹ : ℝ) : ℂ) := Complex.zero_le_real.2 (inv_nonneg.2 hc.le)
      set b : H →L[ℂ] H := ((‖a‖⁻¹ : ℝ) : ℂ) • a with hb
      have hbM : b ∈ M := M.smul_mem _ haM
      have hb0 : 0 ≤ b := smul_nonneg hc' ha0
      have hb1 : b ≤ 1 := by
        have h1 : a ≤ ((‖a‖ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
          have h := (IsSelfAdjoint.of_nonneg ha0).le_algebraMap_norm_self
          rwa [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul] at h
        have h2 := smul_le_smul_of_nonneg_left h1 hc'
        rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
          one_smul] at h2
      have h3 := hτ.le_two_mul_of_le_one hM φ hadd htr hφpos hbM hb0 hb1
      have e1 : φ b = ‖a‖⁻¹ * φ a := by
        rw [hφ b hbM, hφ a haM]
        have e : (⟨b, hbM⟩ : M.toStarSubalgebra) = ((‖a‖⁻¹ : ℝ) : ℂ) • ⟨a, haM⟩ := rfl
        rw [e, _root_.map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have e2 : (τ b).re = ‖a‖⁻¹ * (τ a).re := by
        rw [hb, hτ.map_smul _ haM, Complex.re_ofReal_mul]
      rw [e1, e2, hφ1] at h3
      have h4 : φ a ≤ 2 * (χ 1).re * (τ a).re := by
        have h5 := mul_le_mul_of_nonneg_left h3 hc.le
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h5
        calc φ a ≤ ‖a‖ * (2 * (χ 1).re * (‖a‖⁻¹ * (τ a).re)) := h5
          _ = 2 * (χ 1).re * (τ a).re := by
            field_simp
      rw [hC]
      linarith
  -- the dominated case, for `C⁻¹ • χ`
  have hCc : ((C : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC0.ne'
  have key := hτ.eq_smul_of_le hM (((C⁻¹ : ℝ) : ℂ) • χ)
    (fun x y => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hχ x y])
    (fun x => ⟨C⁻¹ * (χ (star x * x)).re,
      mul_nonneg (inv_nonneg.2 hC0.le) (Complex.nonneg_iff.1 (hpos x)).1, by
        rw [inv_mul_le_iff₀ hC0]
        exact hdom x, by
        rw [LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        congr 1
        exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 (hpos x)).2.symm)⟩)
  intro x
  have h := key x
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] at h
  exact mul_left_cancel₀ (by rw [Complex.ofReal_inv]; exact inv_ne_zero hCc) h

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Q : VonNeumannAlgebra K} {τ' : (K →L[ℂ] K) → ℂ}

attribute [local instance 10000] Algebra.toModule

/-- **A star-homomorphism of a factor preserves the trace.** Let `M` be a factor with trace `τ`
and `Q` a von Neumann algebra with trace `τ'`. Every unital homomorphism `θ` of star-algebras
from `M` to `Q`, in particular every star-isomorphism of `M` onto `Q`, satisfies
`τ' (θ x) = τ x`; no continuity of `θ` is assumed. -/
theorem IsTrace.apply_starAlgHom {F : Type*} [FunLike F M.toStarSubalgebra Q.toStarSubalgebra]
    [AlgHomClass F ℂ M.toStarSubalgebra Q.toStarSubalgebra]
    [StarHomClass F M.toStarSubalgebra Q.toStarSubalgebra] (hM : M.IsFactorB)
    (hτ : M.IsTrace τ) (hτ' : Q.IsTrace τ') (θ : F) (x : M.toStarSubalgebra) :
    τ' (θ x) = τ x := by
  let χ : M.toStarSubalgebra →ₗ[ℂ] ℂ :=
    { toFun := fun x => τ' (θ x)
      map_add' := fun x y => by
        rw [_root_.map_add]
        exact hτ'.map_add (θ x).2 (θ y).2
      map_smul' := fun c x => by
        rw [_root_.map_smul]
        exact hτ'.map_smul c (θ x).2 }
  have hχ : ∀ x, χ x = τ' (θ x) := fun x => rfl
  have h := hτ.eq_smul_of_star_mul_self_nonneg hM χ
    (fun x y => by
      rw [hχ, hχ, map_mul, map_mul]
      exact hτ'.mul_comm (θ x).2 (θ y).2)
    (fun x => by
      rw [hχ, map_mul, StarHomClass.map_star θ x]
      exact hτ'.star_mul_self_nonneg (θ x).2) x
  rw [hχ, hχ, _root_.map_one] at h
  rw [h]
  change τ' 1 * τ x = τ x
  rw [hτ'.map_one, one_mul]

/-- A star-isomorphism between factors carries the trace of one to the trace of the other. -/
theorem IsTrace.apply_starAlgEquiv (hM : M.IsFactorB) (hτ : M.IsTrace τ) (hτ' : Q.IsTrace τ')
    (θ : M.toStarSubalgebra ≃⋆ₐ[ℂ] Q.toStarSubalgebra) (x : M.toStarSubalgebra) :
    τ' (θ x) = τ x :=
  hτ.apply_starAlgHom hM hτ' θ x

end VonNeumannAlgebra
