import Canon.Homfly.HalfPowerExpansion
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The substitution of `-v ^ 2` for `q` and of `a² v²` for `t`

A Laurent series in `q` has an image under a ring map of the coefficients together with
`q ↦ -v ^ 2` (`Homfly.signedDouble`).  A series over the Laurent polynomials in `t` whose degrees
in `t` are bounded is a finite sum of powers of `t` times series over `ℤ`, and its image under the
substitution is then the corresponding sum.

## Main results

* `Homfly.signedDouble_coeff_two_mul`, `Homfly.signedDouble_coeff_of_odd`: the coefficients.
* `Homfly.isMonomialSubstitution_of_forall_coeff`: the image of a series with bounded degrees
  in `t`.
-/

noncomputable section

namespace Homfly

open HahnSeries

variable {R : Type*} [CommRing R] (g : R →+* RatFunc ℚ)

/-- The coefficients of a series multiplied by alternating signs and mapped by `g`. -/
def alternate : LaurentSeries R →+* LaurentSeries (RatFunc ℚ) where
  toFun φ :=
    { coeff := fun n => (((n.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * g (φ.coeff n)
      isPWO_support' := φ.isPWO_support'.mono fun n hn h => hn (by simp [h]) }
  map_one' := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp
    · simp [HahnSeries.coeff_one, hn]
  map_zero' := by ext n; simp
  map_add' φ ψ := by
    ext n
    simp [mul_add]
  map_mul' φ ψ := by
    classical
    ext n
    rw [HahnSeries.coeff_mul]
    change _ * g ((φ * ψ).coeff n) = _
    rw [HahnSeries.coeff_mul, map_sum, Finset.mul_sum]
    symm
    refine (Finset.sum_subset ?_ ?_).trans (Finset.sum_congr rfl fun x hx => ?_)
    · intro x hx
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hx ⊢
      exact ⟨fun h => hx.1 (by simp [h]), fun h => hx.2.1 (by simp [h]), hx.2.2⟩
    · intro x hx hx'
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hx hx'
      by_contra h
      exact hx' ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, hx.2.2⟩
    · simp only [Finset.mem_antidiagonal] at hx
      rw [← hx.2.2, Int.negOnePow_add, map_mul]
      push_cast
      ring

/-- The image of a series under `q ↦ -v ^ 2`, the coefficients mapped by `g`. -/
def signedDouble : LaurentSeries R →+* LaurentSeries (RatFunc ℚ) :=
  (HahnSeries.embDomainRingHom doubleExponent (fun _ _ h => mul_left_cancel₀ two_ne_zero h)
    (fun x y => by simp [doubleExponent])).comp (alternate g)

/-- The coefficients of even degree. -/
theorem signedDouble_coeff_two_mul (φ : LaurentSeries R) (n : ℤ) :
    (signedDouble g φ).coeff (2 * n) =
      (((n.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * g (φ.coeff n) := by
  rw [show (2 * n : ℤ) = doubleExponent n from rfl]
  exact HahnSeries.embDomain_coeff

/-- The coefficients of odd degree vanish. -/
theorem signedDouble_coeff_of_odd (φ : LaurentSeries R) {e : ℤ} (he : ¬ 2 ∣ e) :
    (signedDouble g φ).coeff e = 0 := by
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, rfl⟩
  exact he ⟨n, rfl⟩

/-- The image is injective if `g` is. -/
theorem signedDouble_injective (hg : Function.Injective g) :
    Function.Injective (signedDouble g) := by
  refine (injective_iff_map_eq_zero _).2 fun φ h => HahnSeries.ext (funext fun n => ?_)
  have := congrArg (fun S => HahnSeries.coeff S (2 * n)) h
  simp only [signedDouble_coeff_two_mul, HahnSeries.coeff_zero, mul_eq_zero] at this
  rcases this with h' | h'
  · exact absurd h' (by exact_mod_cast (n.negOnePow).ne_zero)
  · exact hg (by simpa using h')

/-- **The substitution in a series with bounded degrees in `t`.**  If the coefficient of
`q ^ j t ^ k` in `χ` is the `(j - k)`-th coefficient of `c (-k)` for `-k ∈ s` and zero otherwise,
then the sum over `l ∈ s` of the image of the series `c l` times `(-1) ^ l a ^ (-2 l) v ^ (-4 l)`
is the result of substituting `-v ^ 2` for `q` and `a² v²` for `t`. -/
theorem isMonomialSubstitution_of_forall_coeff (χ : LaurentSeries (LaurentPolynomial ℤ))
    (s : Finset ℤ) (c : ℤ → LaurentSeries ℤ)
    (hc : ∀ j k, (χ.coeff j).coeff k = if -k ∈ s then (c (-k)).coeff (j - k) else 0) :
    IsMonomialSubstitution (-1, 0, 2) (1, 2, 2) χ
      (∑ l ∈ s, single (-4 * l)
          ((((l.negOnePow : ℤˣ) : ℤ) : RatFunc ℚ) * RatFunc.X ^ (-2 * l)) *
        signedDouble (Int.castRingHom (RatFunc ℚ)) (c l)) := by
  classical
  intro e
  set T : Finset (ℤ × ℤ) :=
    (s.filter fun l => 2 ∣ e + 4 * l).image fun l => ((e + 4 * l) / 2 - l, -l) with hT
  have hmem : ∀ p : ℤ × ℤ, 2 * p.1 + 2 * p.2 = e → (χ.coeff p.1).coeff p.2 ≠ 0 → p ∈ T := by
    rintro ⟨j, k⟩ h1 h2
    rw [hc] at h2
    rw [hT, Finset.mem_image]
    refine ⟨-k, Finset.mem_filter.2 ⟨by by_contra hl; simp [hl] at h2, ⟨j - k, by omega⟩⟩, ?_⟩
    simp only [Prod.mk.injEq, neg_neg, and_true]
    omega
  refine ⟨T.finite_toSet.subset fun p hp => hmem p hp.1 hp.2, ?_⟩
  rw [HahnSeries.coeff_sum, finsum_cond_eq_sum_of_cond_iff (t := T) _ ?_]
  · rw [hT, Finset.sum_image fun l _ l' _ h => neg_injective (congrArg Prod.snd h),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [HahnSeries.coeff_single_mul, show e - -4 * l = e + 4 * l by ring]
    split_ifs with hd
    · obtain ⟨j, hj⟩ := hd
      rw [hj, signedDouble_coeff_two_mul, show 2 * j / 2 = j by omega, hc, neg_neg, if_pos hl,
        show j - l - -l = j by ring, show (0 : ℤ) * (j - l) + 2 * -l = -2 * l by ring]
      have h1 : ((-1 : ℤˣ) ^ (j - l) * 1 ^ (-l) : ℤˣ) = l.negOnePow * j.negOnePow := by
        rw [one_zpow, mul_one, ← Int.negOnePow_def, Int.negOnePow_sub, mul_comm]
      simp only [h1, eq_intCast]
      push_cast
      ring
    · rw [signedDouble_coeff_of_odd _ _ hd, mul_zero]
  · intro p hp
    constructor
    · intro h
      refine hmem p h fun h0 => hp ?_
      simp [h0]
    · intro h
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨-, j, hj⟩ := Finset.mem_filter.1 hl
      dsimp only
      omega

end Homfly
