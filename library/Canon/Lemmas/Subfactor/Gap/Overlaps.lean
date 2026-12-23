import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# The triple point obstruction as a statement on traces

The last step of the triple point obstruction, freed from the λ-lattice: in a complex
star-algebra with a positive trace there are no four projections `πP`, `πQ`, `πP'`, `πQ'` whose
overlaps `tr (πC * πB')` take the values that two opposite vanishing corners of a triple point
would force, as soon as the parameter `τ = d⁻²` is below `1 / 4`.

* `Subfactor.Gap.normSq_tr_star_mul_le`: the Cauchy-Schwarz inequality for a positive hermitian
  functional.
* `Subfactor.Gap.false_of_overlaps`: the obstruction.
-/

open Complex

namespace Subfactor.Gap

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The Cauchy-Schwarz inequality for a hermitian linear functional that is non-negative on the
elements `star x * x`: `|tr (star x * y)|² ≤ tr (star x * x) * tr (star y * y)`. -/
theorem normSq_tr_star_mul_le (tr : A →ₗ[ℂ] ℂ)
    (hpos : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = r)
    (hstar : ∀ x, tr (star x) = (starRingEnd ℂ) (tr x)) (x y : A) :
    normSq (tr (star x * y)) ≤ (tr (star x * x)).re * (tr (star y * y)).re := by
  obtain ⟨a, ha, hxa⟩ := hpos x
  obtain ⟨b, hb, hyb⟩ := hpos y
  rw [hxa, hyb, ofReal_re, ofReal_re]
  set c : ℂ := tr (star x * y) with hc
  have hc' : tr (star y * x) = (starRingEnd ℂ) c := by
    rw [hc, ← hstar, star_mul, star_star]
  have key : ∀ t : ℝ, 0 ≤ t ^ 2 * normSq c * a - 2 * t * normSq c + b := by
    intro t
    obtain ⟨r, hr, hrx⟩ := hpos (((t : ℂ) * c) • x - y)
    have e : star (((t : ℂ) * c) • x - y) * (((t : ℂ) * c) • x - y) =
        ((starRingEnd ℂ) ((t : ℂ) * c) * ((t : ℂ) * c)) • (star x * x) -
          ((starRingEnd ℂ) ((t : ℂ) * c)) • (star x * y) - ((t : ℂ) * c) • (star y * x) +
          star y * y := by
      rw [star_sub, star_smul, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, Complex.star_def]
      abel
    rw [e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, hxa, hyb, hc', ← hc] at hrx
    have h1 := congrArg Complex.re hrx
    rw [ofReal_re] at h1
    have h2 : (((starRingEnd ℂ) ((t : ℂ) * c) * ((t : ℂ) * c)) • (a : ℂ) -
        ((starRingEnd ℂ) ((t : ℂ) * c)) • c - ((t : ℂ) * c) • (starRingEnd ℂ) c + (b : ℂ)).re =
        t ^ 2 * normSq c * a - 2 * t * normSq c + b := by
      simp only [smul_eq_mul, map_mul, conj_ofReal, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
        conj_re, conj_im, mul_im, normSq_apply]
      ring
    rw [← h2, h1]
    exact hr
  rcases ha.eq_or_lt with h0 | hpos'
  · rw [← h0, zero_mul]
    by_contra hB
    have hB' : 0 < normSq c := lt_of_le_of_ne (normSq_nonneg _) (fun h => hB h.symm.le)
    have := key ((b + 1) / (2 * normSq c))
    rw [← h0, mul_zero, zero_sub] at this
    have e : 2 * ((b + 1) / (2 * normSq c)) * normSq c = b + 1 := by
      field_simp
    rw [e] at this
    linarith
  · have := key (1 / a)
    have e : (1 / a) ^ 2 * normSq c * a - 2 * (1 / a) * normSq c + b = b - normSq c / a := by
      field_simp
      ring
    rw [e] at this
    have h3 : normSq c / a ≤ b := by linarith
    rw [div_le_iff₀ hpos'] at h3
    linarith

/-- **The triple point obstruction on traces.** Let `tr` be a positive hermitian trace on a
complex star-algebra and `πP`, `πQ`, `πP'`, `πQ'` projections, the last two of trace `τ φ` and
minimal against `πQ`. Suppose the overlaps `tr (πP * πP')` and `tr (πQ * πQ')` have the extreme
values `tP sP / φ` and `tQ sQ / φ`, the sums of overlaps along the rows of `πP`, `πQ` and along
the column of `πP'` are `τ φ - τ φ₀ t / φ`, and `πP (πP' + πQ') πQ = -(φ₀ / φ) πP e πQ` for a
self-adjoint `e` with `tr (πP e πQ e) = τ tP tQ / φ`. If `tP + tQ = sP + sQ = φ - τ φ₀` and
`τ < 1 / 4`, this is contradictory. -/
theorem false_of_overlaps (tr : A →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x))
    (hpos : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = r)
    (hstar : ∀ x, tr (star x) = (starRingEnd ℂ) (tr x))
    {πP πQ πP' πQ' e : A} (hP : IsStarProjection πP) (hQ : IsStarProjection πQ)
    (hP' : IsStarProjection πP') (hQ' : IsStarProjection πQ') (he : star e = e)
    {τ φ φ₀ tP tQ sP sQ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4) (hφ : 0 < φ) (hφ₀ : 0 < φ₀)
    (htP : 0 < tP) (htQ : 0 < tQ) (ht : tP + tQ = φ - τ * φ₀) (hs : sP + sQ = φ - τ * φ₀)
    (htrP' : tr πP' = ((τ * φ : ℝ) : ℂ)) (htrQ' : tr πQ' = ((τ * φ : ℝ) : ℂ))
    (hminP' : ∃ c : ℂ, πP' * πQ * πP' = c • πP') (hminQ' : ∃ c : ℂ, πQ' * πQ * πQ' = c • πQ')
    (hPP' : tr (πP * πP') = ((tP * sP / φ : ℝ) : ℂ))
    (hQQ' : tr (πQ * πQ') = ((tQ * sQ / φ : ℝ) : ℂ))
    (hrowP : tr (πP * (πP' + πQ')) = ((τ * φ - τ * φ₀ * tP / φ : ℝ) : ℂ))
    (hrowQ : tr (πQ * (πP' + πQ')) = ((τ * φ - τ * φ₀ * tQ / φ : ℝ) : ℂ))
    (hcolP' : tr ((πP + πQ) * πP') = ((τ * φ - τ * φ₀ * sP / φ : ℝ) : ℂ))
    (hS : πP * (πP' + πQ') * πQ = ((-(φ₀ / φ) : ℝ) : ℂ) • (πP * e * πQ))
    (hε : tr (πP * e * πQ * e) = ((τ * tP * tQ / φ : ℝ) : ℂ)) : False := by
  have hPi := hP.isIdempotentElem.eq
  have hQi := hQ.isIdempotentElem.eq
  have hP'i := hP'.isIdempotentElem.eq
  have hQ'i := hQ'.isIdempotentElem.eq
  have hPs : star πP = πP := hP.isSelfAdjoint.star_eq
  have hQs : star πQ = πQ := hQ.isSelfAdjoint.star_eq
  have hP's : star πP' = πP' := hP'.isSelfAdjoint.star_eq
  have hQ's : star πQ' = πQ' := hQ'.isSelfAdjoint.star_eq
  have hτφ : τ * φ ≠ 0 := (mul_pos hτ hφ).ne'
  -- the remaining overlaps
  have hPQ' : tr (πP * πQ') = ((τ * φ - τ * φ₀ * tP / φ - tP * sP / φ : ℝ) : ℂ) := by
    have := hrowP
    rw [mul_add, map_add, hPP'] at this
    rw [ofReal_sub, ← this]
    ring
  have hQP' : tr (πQ * πP') = ((τ * φ - τ * φ₀ * tQ / φ - tQ * sQ / φ : ℝ) : ℂ) := by
    have := hrowQ
    rw [mul_add, map_add, hQQ'] at this
    rw [ofReal_sub, ← this]
    ring
  -- the column of `πP'` forces `sP = tQ`
  have hsP : sP = tQ := by
    have := hcolP'
    rw [add_mul, map_add, hPP', hQP', ← ofReal_add, ofReal_inj] at this
    have h1 : φ * (tQ - sP) = 0 := by
      have hsQ : sQ = φ - τ * φ₀ - sP := by linarith
      have htP' : tP = φ - τ * φ₀ - tQ := by linarith
      rw [hsQ, htP'] at this
      field_simp at this
      linarith
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hφ.ne'
    · linarith
  have hsQ : sQ = tP := by linarith
  subst hsP
  subst hsQ
  -- the constants of minimality
  obtain ⟨cP, hcP⟩ := hminP'
  obtain ⟨cQ, hcQ⟩ := hminQ'
  have hcP' : cP * ((τ * φ : ℝ) : ℂ) = ((τ * φ - τ * φ₀ * sP / φ - sP * sQ / φ : ℝ) : ℂ) := by
    have := congrArg tr hcP
    rw [map_smul, htrP', smul_eq_mul, htr, ← mul_assoc, hP'i, htr, hQP'] at this
    rw [← this]
  have hcQ' : cQ * ((τ * φ : ℝ) : ℂ) = ((sP * sQ / φ : ℝ) : ℂ) := by
    have := congrArg tr hcQ
    rw [map_smul, htrQ', smul_eq_mul, htr, ← mul_assoc, hQ'i, htr, hQQ'] at this
    rw [← this]
  have hcP'' : cP = ((((τ * φ - τ * φ₀ * sP / φ - sP * sQ / φ) / (τ * φ) : ℝ)) : ℂ) := by
    rw [ofReal_div, eq_div_iff (ofReal_ne_zero.2 hτφ)]
    exact hcP'
  have hcQ'' : cQ = (((sP * sQ / φ) / (τ * φ) : ℝ) : ℂ) := by
    rw [ofReal_div, eq_div_iff (ofReal_ne_zero.2 hτφ)]
    exact hcQ'
  -- the two vectors
  set x : A := πQ * πP' * πP with hx
  set y : A := πQ * πQ' * πP with hy
  have hxs : star x = πP * πP' * πQ := by
    rw [hx, star_mul, star_mul, hPs, hP's, hQs, mul_assoc]
  have hys : star y = πP * πQ' * πQ := by
    rw [hy, star_mul, star_mul, hPs, hQ's, hQs, mul_assoc]
  have hxx : tr (star x * x) = cP * ((sQ * sP / φ : ℝ) : ℂ) := by
    have e : star x * x = cP • (πP * πP' * πP) := by
      rw [hxs, hx]
      calc πP * πP' * πQ * (πQ * πP' * πP) = πP * (πP' * (πQ * πQ) * πP') * πP := by
            noncomm_ring
        _ = πP * (πP' * πQ * πP') * πP := by rw [hQi]
        _ = cP • (πP * πP' * πP) := by
            rw [hcP, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [e, map_smul, smul_eq_mul, htr, ← mul_assoc, hPi, hPP']
  have hyy : tr (star y * y) =
      cQ * ((τ * φ - τ * φ₀ * sQ / φ - sQ * sP / φ : ℝ) : ℂ) := by
    have e : star y * y = cQ • (πP * πQ' * πP) := by
      rw [hys, hy]
      calc πP * πQ' * πQ * (πQ * πQ' * πP) = πP * (πQ' * (πQ * πQ) * πQ') * πP := by
            noncomm_ring
        _ = πP * (πQ' * πQ * πQ') * πP := by rw [hQi]
        _ = cQ • (πP * πQ' * πP) := by
            rw [hcQ, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [e, map_smul, smul_eq_mul, htr, ← mul_assoc, hPi, hPQ']
  have hyx : tr (star y * x) = (starRingEnd ℂ) (tr (star x * y)) := by
    rw [← hstar, star_mul (star x) y, star_star]
  -- the Wenzl identity, squared
  have hsum : star x + star y = ((-(φ₀ / φ) : ℝ) : ℂ) • (πP * e * πQ) := by
    rw [hxs, hys, ← hS]
    noncomm_ring
  have hsum' : x + y = ((-(φ₀ / φ) : ℝ) : ℂ) • (πQ * e * πP) := by
    have := congrArg star hsum
    rw [star_add, star_star, star_star, star_smul, star_mul, star_mul, hPs, hQs, he,
      Complex.star_def, conj_ofReal, ← mul_assoc] at this
    exact this
  have hE : tr (star x * x) + tr (star x * y) + (starRingEnd ℂ) (tr (star x * y)) +
      tr (star y * y) = (((φ₀ / φ) ^ 2 * (τ * sQ * sP / φ) : ℝ) : ℂ) := by
    have e1 : (star x + star y) * (x + y) =
        star x * x + star x * y + star y * x + star y * y := by
      noncomm_ring
    have e2 : (star x + star y) * (x + y) =
        (((-(φ₀ / φ) : ℝ) : ℂ) * ((-(φ₀ / φ) : ℝ) : ℂ)) • (πP * e * πQ * e * πP) := by
      rw [hsum, hsum', smul_mul_smul_comm]
      congr 1
      calc πP * e * πQ * (πQ * e * πP) = πP * e * (πQ * πQ) * e * πP := by noncomm_ring
        _ = πP * e * πQ * e * πP := by rw [hQi]
    have e4 : tr (πP * e * πQ * e * πP) = tr (πP * e * πQ * e) := by
      rw [htr, ← mul_assoc, ← mul_assoc, ← mul_assoc, hPi]
    have e3 := congrArg tr e2
    rw [e1, map_add, map_add, map_add, hyx, map_smul, smul_eq_mul, e4, hε] at e3
    rw [e3]
    push_cast
    ring
  -- Cauchy-Schwarz and the final count
  have hCS := normSq_tr_star_mul_le tr hpos hstar x y
  rw [hxx, hyy, hcP'', hcQ'', ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re] at hCS
  rw [hxx, hyy, hcP'', hcQ'', ← ofReal_mul, ← ofReal_mul] at hE
  have hre := congrArg Complex.re hE
  simp only [add_re, ofReal_re, conj_re] at hre
  set r : ℝ := (tr (star x * y)).re with hr
  have hr2 : r ^ 2 ≤ normSq (tr (star x * y)) := by
    rw [normSq_apply, ← hr]
    nlinarith [mul_self_nonneg (tr (star x * y)).im]
  obtain rfl : sQ = φ - τ * φ₀ - sP := by linarith
  have h2r : 2 * r = (φ₀ / φ) ^ 2 * (τ * (φ - τ * φ₀ - sP) * sP / φ) -
      (τ * φ - τ * φ₀ * sP / φ - sP * (φ - τ * φ₀ - sP) / φ) / (τ * φ) *
        ((φ - τ * φ₀ - sP) * sP / φ) -
      sP * (φ - τ * φ₀ - sP) / φ / (τ * φ) *
        (τ * φ - τ * φ₀ * (φ - τ * φ₀ - sP) / φ - (φ - τ * φ₀ - sP) * sP / φ) := by
    linarith
  have key : (2 * r) ^ 2 - 4 * ((τ * φ - τ * φ₀ * sP / φ - sP * (φ - τ * φ₀ - sP) / φ) / (τ * φ) *
        ((φ - τ * φ₀ - sP) * sP / φ) *
      (sP * (φ - τ * φ₀ - sP) / φ / (τ * φ) *
        (τ * φ - τ * φ₀ * (φ - τ * φ₀ - sP) / φ - (φ - τ * φ₀ - sP) * sP / φ))) =
      (sP * (φ - τ * φ₀ - sP)) ^ 2 * φ₀ ^ 2 * (1 - 4 * τ) / φ ^ 4 := by
    rw [h2r]
    field_simp
    ring
  have hpos' : 0 < (sP * (φ - τ * φ₀ - sP)) ^ 2 * φ₀ ^ 2 * (1 - 4 * τ) / φ ^ 4 := by
    have h1 : 0 < sP * (φ - τ * φ₀ - sP) := mul_pos htQ htP
    have h2 : 0 < 1 - 4 * τ := by linarith
    positivity
  nlinarith

end Subfactor.Gap
