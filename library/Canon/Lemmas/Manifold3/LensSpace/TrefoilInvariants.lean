/-
The invariants `a c` and `a³ + c³` of the symmetric group on three letters acting on `ℂ²`, and
their weighted normalisation.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Norm

/-!
# The invariants `a c` and `a³ + c³`

The symmetric group on three letters acts on `ℂ²` by `(a, c) ↦ (ω a, ω⁻¹ c)` for the cube roots
of unity `ω`, and by the exchange `(a, c) ↦ (c, a)`.  The polynomials `P = a c` and
`Q = a³ + c³` are invariant, and the map `(a, c) ↦ (P, Q)` identifies the quotient of `ℂ²` by the
group with `ℂ²`.  Scalar multiplication by `s > 0` becomes `(P, Q) ↦ (s² P, s³ Q)`, and each
orbit of this action of the positive reals on `ℂ² ∖ {0}` contains exactly one point
`(nu P Q, conj (nv P Q))`-normalised to the unit sphere: the point
`(2 √|P| P, conj Q) / √(4 |P|³ + |Q|²)`.

## Main results

* `Manifold3.TrefoilCover.exists_cubeRoot_of_invariants_eq`: two points of `ℂ²` with the same
  invariants lie in one orbit of the group.
* `Manifold3.TrefoilCover.exists_invariants_eq`: every pair `(P, Q)` is the pair of invariants
  of a point.
* `Manifold3.TrefoilCover.exists_cubeRoot_of_normalized_eq`: two unit vectors of `ℂ²` whose
  invariants have the same normalisation lie in one orbit of the group.
* `Manifold3.TrefoilCover.exists_normalized_eq`: every point of the unit sphere of `ℂ²` is the
  normalisation of the invariants of a unit vector.
-/

open scoped ComplexConjugate

noncomputable section

namespace Manifold3.TrefoilCover

/-! ### The fibres and the image of the invariants -/

/-- Two points `(a, c)` and `(a', c')` of `ℂ²` with `a c = a' c'`, `a'³ = a³` and `c'³ = c³`
differ by `(a, c) ↦ (ω a, ω⁻¹ c)` for a cube root of unity `ω`. -/
theorem exists_cubeRoot_of_pow_eq {a c a' c' : ℂ} (hP : a * c = a' * c') (ha : a' ^ 3 = a ^ 3)
    (hc : c' ^ 3 = c ^ 3) : ∃ ω : ℂ, ω ^ 3 = 1 ∧ a' = ω * a ∧ c' = ω⁻¹ * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have ha' : a' = 0 := by
      rw [zero_pow (by norm_num)] at ha
      exact pow_eq_zero_iff (by norm_num) |>.1 ha
    subst ha'
    by_cases hc0 : c = 0
    · subst hc0
      have hc' : c' = 0 := by
        rw [zero_pow (by norm_num)] at hc
        exact pow_eq_zero_iff (by norm_num) |>.1 hc
      exact ⟨1, one_pow 3, by simp, by simp [hc']⟩
    · have hc'0 : c' ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num)] at hc
        exact hc0 (pow_eq_zero_iff (by norm_num) |>.1 hc.symm)
      refine ⟨c / c', ?_, by simp, ?_⟩
      · rw [div_pow, hc, div_self (pow_ne_zero 3 hc0)]
      · rw [inv_div, div_mul_cancel₀ _ hc0]
  · have ha'0 : a' ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num)] at ha
      exact ha0 (pow_eq_zero_iff (by norm_num) |>.1 ha.symm)
    refine ⟨a' / a, ?_, ?_, ?_⟩
    · rw [div_pow, ha, div_self (pow_ne_zero 3 ha0)]
    · rw [div_mul_cancel₀ _ ha0]
    · rw [inv_div]
      field_simp
      linear_combination (-1 : ℂ) * hP

/-- **The fibres of the invariants.**  Two points `(a, c)` and `(a', c')` of `ℂ²` with the same
invariants `a c` and `a³ + c³` lie in one orbit of the symmetric group on three letters: for some
cube root of unity `ω`, either `(a', c') = (ω a, ω⁻¹ c)` or `(a', c') = (ω c, ω⁻¹ a)`. -/
theorem exists_cubeRoot_of_invariants_eq {a c a' c' : ℂ} (hP : a * c = a' * c')
    (hQ : a ^ 3 + c ^ 3 = a' ^ 3 + c' ^ 3) :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ ((a' = ω * a ∧ c' = ω⁻¹ * c) ∨ (a' = ω * c ∧ c' = ω⁻¹ * a)) := by
  have hP3 : a ^ 3 * c ^ 3 = a' ^ 3 * c' ^ 3 := by rw [← mul_pow, ← mul_pow, hP]
  have key : (a' ^ 3 - a ^ 3) * (a' ^ 3 - c ^ 3) = 0 := by
    linear_combination (-a' ^ 3) * hQ + hP3
  rcases mul_eq_zero.1 key with h | h
  · have ha : a' ^ 3 = a ^ 3 := sub_eq_zero.1 h
    have hc : c' ^ 3 = c ^ 3 := by linear_combination (-1 : ℂ) * hQ - ha
    obtain ⟨ω, hω, h1, h2⟩ := exists_cubeRoot_of_pow_eq hP ha hc
    exact ⟨ω, hω, Or.inl ⟨h1, h2⟩⟩
  · have ha : a' ^ 3 = c ^ 3 := sub_eq_zero.1 h
    have hc : c' ^ 3 = a ^ 3 := by linear_combination (-1 : ℂ) * hQ - ha
    obtain ⟨ω, hω, h1, h2⟩ := exists_cubeRoot_of_pow_eq ((mul_comm c a).trans hP) ha hc
    exact ⟨ω, hω, Or.inr ⟨h1, h2⟩⟩

/-- **The image of the invariants.**  Every pair `(P, Q)` of complex numbers is the pair of
invariants `(a c, a³ + c³)` of a point `(a, c)` of `ℂ²`. -/
theorem exists_invariants_eq (P Q : ℂ) : ∃ a c : ℂ, a * c = P ∧ a ^ 3 + c ^ 3 = Q := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (Q ^ 2 - 4 * P ^ 3) zero_lt_two
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((Q + s) / 2) zero_lt_three
  have hα : a ^ 3 * (Q - a ^ 3) = P ^ 3 := by
    rw [ha]
    linear_combination (-1 / 4 : ℂ) * hs
  by_cases h0 : a = 0
  · subst h0
    have hP : P = 0 := by
      rw [zero_pow (by norm_num), zero_mul] at hα
      exact pow_eq_zero_iff (by norm_num) |>.1 hα.symm
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq Q zero_lt_three
    exact ⟨0, c, by rw [hP, zero_mul], by rw [hc, zero_pow (by norm_num), zero_add]⟩
  · refine ⟨a, P / a, mul_div_cancel₀ _ h0, ?_⟩
    rw [div_pow, ← hα, mul_div_cancel_left₀ _ (pow_ne_zero 3 h0)]
    ring

/-- The invariants `a c` and `a³ + c³` vanish together only at the origin. -/
theorem eq_zero_of_invariants_eq_zero {a c : ℂ} (hP : a * c = 0) (hQ : a ^ 3 + c ^ 3 = 0) :
    a = 0 ∧ c = 0 := by
  rcases mul_eq_zero.1 hP with h | h
  · subst h
    rw [zero_pow (by norm_num), zero_add] at hQ
    exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.1 hQ⟩
  · subst h
    rw [zero_pow (by norm_num), add_zero] at hQ
    exact ⟨pow_eq_zero_iff (by norm_num) |>.1 hQ, rfl⟩

/-- On the unit sphere of `ℂ²`, where `a c = 0` the invariant `a³ + c³` has modulus `1`. -/
theorem norm_invariant_of_mul_eq_zero {a c : ℂ} (hP : a * c = 0)
    (hn : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1) : ‖a ^ 3 + c ^ 3‖ = 1 := by
  rcases mul_eq_zero.1 hP with h | h
  · subst h
    have hc : ‖c‖ = 1 := by
      rw [norm_zero, zero_pow (by norm_num), zero_add] at hn
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 hn
    rw [zero_pow (by norm_num), zero_add, norm_pow, hc, one_pow]
  · subst h
    have ha : ‖a‖ = 1 := by
      rw [norm_zero, zero_pow (by norm_num), add_zero] at hn
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) two_ne_zero).1 hn
    rw [zero_pow (by norm_num), add_zero, norm_pow, ha, one_pow]

/-! ### The weighted normalisation -/

/-- The weighted modulus `√(4 |P|³ + |Q|²)` of a pair `(P, Q)` of complex numbers: it is
multiplied by `s³` under `(P, Q) ↦ (s² P, s³ Q)`. -/
def wnorm (P Q : ℂ) : ℝ := Real.sqrt (4 * ‖P‖ ^ 3 + ‖Q‖ ^ 2)

/-- The square of the weighted modulus. -/
theorem wnorm_sq (P Q : ℂ) : wnorm P Q ^ 2 = 4 * ‖P‖ ^ 3 + ‖Q‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The weighted modulus is positive away from the origin. -/
theorem wnorm_pos {P Q : ℂ} (h : P ≠ 0 ∨ Q ≠ 0) : 0 < wnorm P Q := by
  apply Real.sqrt_pos.2
  rcases h with h | h
  · have := norm_pos_iff.2 h
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- The first coordinate `2 √|P| P / √(4 |P|³ + |Q|²)` of the normalisation of `(P, Q)`. -/
def nu (P Q : ℂ) : ℂ := ((2 * Real.sqrt ‖P‖ / wnorm P Q : ℝ) : ℂ) * P

/-- The second coordinate `conj Q / √(4 |P|³ + |Q|²)` of the normalisation of `(P, Q)`. -/
def nv (P Q : ℂ) : ℂ := (((wnorm P Q)⁻¹ : ℝ) : ℂ) * conj Q

/-- The normalisation of a pair `(P, Q)` other than the origin lies on the unit sphere. -/
theorem norm_nu_sq_add_norm_nv_sq {P Q : ℂ} (h : P ≠ 0 ∨ Q ≠ 0) :
    ‖nu P Q‖ ^ 2 + ‖nv P Q‖ ^ 2 = 1 := by
  have hD := wnorm_pos h
  have hD2 := wnorm_sq P Q
  have hs : Real.sqrt ‖P‖ ^ 2 = ‖P‖ := Real.sq_sqrt (norm_nonneg P)
  unfold nu nv
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, RCLike.norm_conj,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  field_simp
  rw [hs, hD2]
  ring

/-- The weighted modulus of `(s² P, s³ Q)` is `s³` times that of `(P, Q)`. -/
theorem wnorm_smul {t : ℝ} (ht : 0 < t) (P Q : ℂ) :
    wnorm ((t : ℂ) ^ 2 * P) ((t : ℂ) ^ 3 * Q) = t ^ 3 * wnorm P Q := by
  unfold wnorm
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    show 4 * (t ^ 2 * ‖P‖) ^ 3 + (t ^ 3 * ‖Q‖) ^ 2 = (t ^ 3) ^ 2 * (4 * ‖P‖ ^ 3 + ‖Q‖ ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The first coordinate of the normalisation does not change under `(P, Q) ↦ (s² P, s³ Q)`. -/
theorem nu_smul {t : ℝ} (ht : 0 < t) (P Q : ℂ) :
    nu ((t : ℂ) ^ 2 * P) ((t : ℂ) ^ 3 * Q) = nu P Q := by
  unfold nu
  rw [wnorm_smul ht, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
    Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  by_cases hD : wnorm P Q = 0
  · simp [hD]
  · have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hD' : (wnorm P Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
    push_cast
    field_simp

/-- The second coordinate of the normalisation does not change under
`(P, Q) ↦ (s² P, s³ Q)`. -/
theorem nv_smul {t : ℝ} (ht : 0 < t) (P Q : ℂ) :
    nv ((t : ℂ) ^ 2 * P) ((t : ℂ) ^ 3 * Q) = nv P Q := by
  unfold nv
  rw [wnorm_smul ht]
  by_cases hD : wnorm P Q = 0
  · simp [hD]
  · have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hD' : (wnorm P Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
    rw [map_mul, map_pow, Complex.conj_ofReal]
    push_cast
    field_simp

/-- The normalisation on the diagonal: for `|a|² = 1/2`, the invariants `(a², 2 a³)` of the point
`(a, a)` have first normalised coordinate `√2 a²`. -/
theorem nu_diag {a : ℂ} (ha : ‖a‖ ^ 2 = 1 / 2) :
    nu (a * a) (a ^ 3 + a ^ 3) = (Real.sqrt 2 : ℂ) * a ^ 2 := by
  have h6 : ‖a‖ ^ 6 = 1 / 8 := by
    have : ‖a‖ ^ 6 = (‖a‖ ^ 2) ^ 3 := by ring
    rw [this, ha]
    norm_num
  have hw : wnorm (a * a) (a ^ 3 + a ^ 3) = 1 := by
    unfold wnorm
    rw [← two_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
      show 4 * (‖a‖ * ‖a‖) ^ 3 + (2 * ‖a‖ ^ 3) ^ 2 = 8 * ‖a‖ ^ 6 by ring, h6]
    norm_num
  have hP : ‖a * a‖ = 1 / 2 := by rw [norm_mul, ← sq, ha]
  have h2 : 2 * Real.sqrt (1 / 2) = Real.sqrt 2 := by
    rw [show (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 by rw [Real.mul_self_sqrt (by norm_num)],
      mul_assoc, ← Real.sqrt_mul (by norm_num)]
    norm_num
  unfold nu
  rw [hw, hP, div_one, h2, sq]

/-- The normalisation on the diagonal: for `|a|² = 1/2`, the invariants `(a², 2 a³)` of the point
`(a, a)` have second normalised coordinate `2 conj(a)³`. -/
theorem nv_diag {a : ℂ} (ha : ‖a‖ ^ 2 = 1 / 2) :
    nv (a * a) (a ^ 3 + a ^ 3) = 2 * conj a ^ 3 := by
  have h6 : ‖a‖ ^ 6 = 1 / 8 := by
    have : ‖a‖ ^ 6 = (‖a‖ ^ 2) ^ 3 := by ring
    rw [this, ha]
    norm_num
  have hw : wnorm (a * a) (a ^ 3 + a ^ 3) = 1 := by
    unfold wnorm
    rw [← two_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
      show 4 * (‖a‖ * ‖a‖) ^ 3 + (2 * ‖a‖ ^ 3) ^ 2 = 8 * ‖a‖ ^ 6 by ring, h6]
    norm_num
  unfold nv
  rw [hw, inv_one, Complex.ofReal_one, one_mul, ← two_mul, map_mul, map_pow, Complex.conj_ofNat]

/-! ### The normalisation separates the orbits on the unit sphere -/

/-- The first normalised coordinate vanishes only for `P = 0`. -/
theorem nu_eq_zero_iff {P Q : ℂ} (h : P ≠ 0 ∨ Q ≠ 0) : nu P Q = 0 ↔ P = 0 := by
  constructor
  · intro h0
    by_contra hP
    have hD := wnorm_pos h
    have hp : 0 < Real.sqrt ‖P‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hP)
    unfold nu at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have h2 : 2 * Real.sqrt ‖P‖ / wnorm P Q = 0 := Complex.ofReal_eq_zero.1 h1
      have h3 : 0 < 2 * Real.sqrt ‖P‖ / wnorm P Q := by positivity
      exact h3.ne' h2
    · exact hP h1
  · rintro rfl
    simp [nu]

/-- **Unit vectors with the same normalised invariants lie in one orbit.**  Let `(a, c)` and
`(a', c')` be unit vectors of `ℂ²` whose invariants `(a c, a³ + c³)` and `(a' c', a'³ + c'³)`
have the same normalisation.  Then, for some cube root of unity `ω`, either
`(a', c') = (ω a, ω⁻¹ c)` or `(a', c') = (ω c, ω⁻¹ a)`. -/
theorem exists_cubeRoot_of_normalized_eq {a c a' c' : ℂ} (hn : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1)
    (hn' : ‖a'‖ ^ 2 + ‖c'‖ ^ 2 = 1)
    (hu : nu (a * c) (a ^ 3 + c ^ 3) = nu (a' * c') (a' ^ 3 + c' ^ 3))
    (hv : nv (a * c) (a ^ 3 + c ^ 3) = nv (a' * c') (a' ^ 3 + c' ^ 3)) :
    ∃ ω : ℂ, ω ^ 3 = 1 ∧ ((a' = ω * a ∧ c' = ω⁻¹ * c) ∨ (a' = ω * c ∧ c' = ω⁻¹ * a)) := by
  have hne : a * c ≠ 0 ∨ a ^ 3 + c ^ 3 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_invariants_eq_zero h.1 h.2
    rw [h1, h2] at hn
    simp at hn
  have hne' : a' * c' ≠ 0 ∨ a' ^ 3 + c' ^ 3 ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_invariants_eq_zero h.1 h.2
    rw [h1, h2] at hn'
    simp at hn'
  have hD := wnorm_pos hne
  have hD' := wnorm_pos hne'
  -- the second coordinates: `Q' = (D' / D) Q`
  have hQQ : a' ^ 3 + c' ^ 3 =
      ((wnorm (a' * c') (a' ^ 3 + c' ^ 3) / wnorm (a * c) (a ^ 3 + c ^ 3) : ℝ) : ℂ)
        * (a ^ 3 + c ^ 3) := by
    have h1 := congrArg (starRingEnd ℂ) hv
    unfold nv at h1
    rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_conj,
      Complex.conj_conj] at h1
    have hDc : (wnorm (a * c) (a ^ 3 + c ^ 3) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
    have hDc' : (wnorm (a' * c') (a' ^ 3 + c' ^ 3) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD'.ne'
    push_cast at h1 ⊢
    field_simp at h1 ⊢
    linear_combination (-1 : ℂ) * h1
  by_cases hP : a * c = 0
  · -- both products vanish, both weighted moduli are `1`
    have hP' : a' * c' = 0 := by
      rw [← nu_eq_zero_iff hne', ← hu, nu_eq_zero_iff hne]
      exact hP
    have hQ1 := norm_invariant_of_mul_eq_zero hP hn
    have hQ1' := norm_invariant_of_mul_eq_zero hP' hn'
    have hw : wnorm (a * c) (a ^ 3 + c ^ 3) = 1 := by
      unfold wnorm
      rw [hP, hQ1]
      simp
    have hw' : wnorm (a' * c') (a' ^ 3 + c' ^ 3) = 1 := by
      unfold wnorm
      rw [hP', hQ1']
      simp
    rw [hw, hw', div_one, Complex.ofReal_one, one_mul] at hQQ
    exact exists_cubeRoot_of_invariants_eq (hP.trans hP'.symm) hQQ.symm
  · have hP' : a' * c' ≠ 0 := by
      intro h0
      apply hP
      rw [← nu_eq_zero_iff hne, hu, nu_eq_zero_iff hne']
      exact h0
    set D := wnorm (a * c) (a ^ 3 + c ^ 3) with hDdef
    set D' := wnorm (a' * c') (a' ^ 3 + c' ^ 3) with hD'def
    set p := Real.sqrt ‖a * c‖ with hpdef
    set p' := Real.sqrt ‖a' * c'‖ with hp'def
    have hp : 0 < p := Real.sqrt_pos.2 (norm_pos_iff.2 hP)
    have hp' : 0 < p' := Real.sqrt_pos.2 (norm_pos_iff.2 hP')
    have hp2 : p ^ 2 = ‖a * c‖ := Real.sq_sqrt (norm_nonneg _)
    have hp2' : p' ^ 2 = ‖a' * c'‖ := Real.sq_sqrt (norm_nonneg _)
    have hu' : ((2 * p / D : ℝ) : ℂ) * (a * c) = ((2 * p' / D' : ℝ) : ℂ) * (a' * c') := hu
    -- the moduli of the first coordinates: `p³ D' = p'³ D`
    have h3 : p ^ 3 * D' = p' ^ 3 * D := by
      have h4 := congrArg norm hu'
      rw [norm_mul ((2 * p / D : ℝ) : ℂ) (a * c), norm_mul ((2 * p' / D' : ℝ) : ℂ) (a' * c'),
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), ← hp2, ← hp2'] at h4
      field_simp at h4
      linarith
    set s := p' / p with hsdef
    have hs : 0 < s := div_pos hp' hp
    have hPs : a' * c' = (s : ℂ) ^ 2 * (a * c) := by
      have hcoef : 2 * p / D = 2 * p' / D' * s ^ 2 := by
        rw [hsdef]
        field_simp
        linarith
      rw [hcoef] at hu'
      have hne0 : ((2 * p' / D' : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (by positivity)
      apply mul_left_cancel₀ hne0
      rw [← hu']
      push_cast
      ring
    have hQs : a' ^ 3 + c' ^ 3 = (s : ℂ) ^ 3 * (a ^ 3 + c ^ 3) := by
      have hcoef : D' / D = s ^ 3 := by
        rw [hsdef]
        field_simp
        linarith
      rw [hQQ, hcoef]
      push_cast
      ring
    obtain ⟨ω, hω, h⟩ := exists_cubeRoot_of_invariants_eq (a := (s : ℂ) * a) (c := (s : ℂ) * c)
      (a' := a') (c' := c') (by rw [hPs]; ring) (by rw [hQs]; ring)
    have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω (by norm_num)
    have hωn' : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hωn, inv_one]
    have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
    have hs1 : s = 1 := by
      have hs2 : s ^ 2 = 1 := by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, norm_mul, norm_mul, norm_mul, norm_mul, hωn, hωn', hsn] at hn'
          nlinarith
        · rw [h1, h2, norm_mul, norm_mul, norm_mul, norm_mul, hωn, hωn', hsn] at hn'
          nlinarith
      exact (pow_eq_one_iff_of_nonneg hs.le two_ne_zero).1 hs2
    rw [hs1, Complex.ofReal_one, one_mul, one_mul] at h
    exact ⟨ω, hω, h⟩

/-- **Every point of the unit sphere is a normalisation.**  For complex numbers `u`, `v` with
`|u|² + |v|² = 1` there is a unit vector `(a, c)` of `ℂ²` whose invariants `(a c, a³ + c³)` have
the normalisation `(u, v)`. -/
theorem exists_normalized_eq {u v : ℂ} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    ∃ a c : ℂ, ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧ nu (a * c) (a ^ 3 + c ^ 3) = u ∧
      nv (a * c) (a ^ 3 + c ^ 3) = v := by
  -- a pair `(P₀, Q₀)`, not the origin, with normalisation `(u, v)`
  obtain ⟨P₀, Q₀, hne, hu₀, hv₀⟩ : ∃ P₀ Q₀ : ℂ, (P₀ ≠ 0 ∨ Q₀ ≠ 0) ∧ nu P₀ Q₀ = u ∧
      nv P₀ Q₀ = v := by
    by_cases hu0 : u = 0
    · subst hu0
      have hv1 : ‖v‖ = 1 := by
        rw [norm_zero, zero_pow (by norm_num), zero_add] at huv
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 huv
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at hv1
      have hw : wnorm 0 (conj v) = 1 := by
        unfold wnorm
        rw [RCLike.norm_conj, hv1]
        simp
      refine ⟨0, conj v, Or.inr ((map_ne_zero _).2 hv0), by simp [nu], ?_⟩
      unfold nv
      rw [hw, Complex.conj_conj]
      simp
    · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have hP₀ : ‖(‖u‖ : ℂ) * u‖ = ‖u‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, norm_norm, sq]
      have hw : wnorm ((‖u‖ : ℂ) * u) ((2 * ‖u‖ ^ 2 : ℝ) * conj v) = 2 * ‖u‖ ^ 2 := by
        unfold wnorm
        rw [hP₀, norm_mul, Complex.norm_real, RCLike.norm_conj,
          Real.norm_of_nonneg (by positivity),
          show 4 * (‖u‖ ^ 2) ^ 3 + (2 * ‖u‖ ^ 2 * ‖v‖) ^ 2
            = (2 * ‖u‖ ^ 2) ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) by ring, huv, mul_one,
          Real.sqrt_sq (by positivity)]
      have hunc : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hun.ne'
      refine ⟨(‖u‖ : ℂ) * u, (2 * ‖u‖ ^ 2 : ℝ) * conj v, Or.inl (mul_ne_zero hunc hu0), ?_, ?_⟩
      · unfold nu
        rw [hw, hP₀, Real.sqrt_sq hun.le]
        push_cast
        field_simp
      · unfold nv
        rw [hw, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        push_cast
        field_simp
  obtain ⟨a₀, c₀, hPa, hQa⟩ := exists_invariants_eq P₀ Q₀
  have hr0 : 0 < ‖a₀‖ ^ 2 + ‖c₀‖ ^ 2 := by
    by_contra h
    have h1 : ‖a₀‖ ^ 2 + ‖c₀‖ ^ 2 = 0 := le_antisymm (not_lt.1 h) (by positivity)
    have ha : a₀ = 0 := by
      have : ‖a₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a₀‖, sq_nonneg ‖c₀‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have hc : c₀ = 0 := by
      have : ‖c₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖a₀‖, sq_nonneg ‖c₀‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [ha, hc] at hPa hQa
    rcases hne with h2 | h2
    · exact h2 (by rw [← hPa]; simp)
    · exact h2 (by rw [← hQa]; simp)
  set r := Real.sqrt (‖a₀‖ ^ 2 + ‖c₀‖ ^ 2) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hr0
  have hr2 : r ^ 2 = ‖a₀‖ ^ 2 + ‖c₀‖ ^ 2 := Real.sq_sqrt hr0.le
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have ht : 0 < r⁻¹ := inv_pos.2 hr
  refine ⟨((r⁻¹ : ℝ) : ℂ) * a₀, ((r⁻¹ : ℝ) : ℂ) * c₀, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    field_simp
    linarith
  · have h1 : ((r⁻¹ : ℝ) : ℂ) * a₀ * (((r⁻¹ : ℝ) : ℂ) * c₀) = ((r⁻¹ : ℝ) : ℂ) ^ 2 * P₀ := by
      rw [← hPa]
      ring
    have h2 : (((r⁻¹ : ℝ) : ℂ) * a₀) ^ 3 + (((r⁻¹ : ℝ) : ℂ) * c₀) ^ 3
        = ((r⁻¹ : ℝ) : ℂ) ^ 3 * Q₀ := by
      rw [← hQa]
      ring
    rw [h1, h2, nu_smul ht, hu₀]
  · have h1 : ((r⁻¹ : ℝ) : ℂ) * a₀ * (((r⁻¹ : ℝ) : ℂ) * c₀) = ((r⁻¹ : ℝ) : ℂ) ^ 2 * P₀ := by
      rw [← hPa]
      ring
    have h2 : (((r⁻¹ : ℝ) : ℂ) * a₀) ^ 3 + (((r⁻¹ : ℝ) : ℂ) * c₀) ^ 3
        = ((r⁻¹ : ℝ) : ℂ) ^ 3 * Q₀ := by
      rw [← hQa]
      ring
    rw [h1, h2, nv_smul ht, hv₀]

end Manifold3.TrefoilCover
