import Canon.Lemmas.Subfactor.Gap.Overlaps

/-!
# Overlaps of two pairs of rank-one corners

The unitarity step of the triple point inequality, freed from the λ-lattice. In a complex
star-algebra with a positive trace, let `πP`, `πQ`, `π`, `π'` be projections, `π` and `π'` of
trace `m` and minimal against `πQ`. If `πP (π + π') πQ` is `s` times `πP e πQ`, then the three
numbers `√(aP aQ)`, `√(bP bQ)`, `√(m s² E)` built from the overlaps are the sides of a triangle
(`SmallIndexSubfactors.sq_sub_le_of_overlaps`).
-/

namespace SmallIndexSubfactors

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
/-- The squared length of `πQ * π * πP`, for a projection `π` minimal against `πQ`, is the
product of the two overlaps of `π` divided by its trace. -/
private theorem tr_star_mul_self_corner (tr : A →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x))
    {πP πQ π : A} (hP : IsStarProjection πP) (hQ : IsStarProjection πQ) (hπ : IsStarProjection π)
    {m aP aQ : ℝ} (hm : m ≠ 0) (hmtr : tr π = (m : ℂ)) (hmin : ∃ c : ℂ, π * πQ * π = c • π)
    (haP : tr (πP * π) = (aP : ℂ)) (haQ : tr (πQ * π) = (aQ : ℂ)) :
    tr (star (πQ * π * πP) * (πQ * π * πP)) = ((aP * aQ / m : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := hmin
  have hπi := hπ.isIdempotentElem.eq
  have hPi := hP.isIdempotentElem.eq
  have hcm : c * (m : ℂ) = (aQ : ℂ) := by
    have := congrArg tr hc
    rw [map_smul, hmtr, smul_eq_mul, htr, ← mul_assoc, hπi, htr, haQ] at this
    exact this.symm
  have e : star (πQ * π * πP) * (πQ * π * πP) = c • (πP * π * πP) := by
    rw [star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      hπ.isSelfAdjoint.star_eq]
    calc πP * (π * πQ) * (πQ * π * πP) = πP * (π * (πQ * πQ) * π) * πP := by noncomm_ring
      _ = c • (πP * π * πP) := by
        rw [hQ.isIdempotentElem.eq, hc, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
  rw [e, map_smul, smul_eq_mul, htr, ← mul_assoc, hPi, haP]
  push_cast
  rw [eq_div_iff hm', mul_right_comm, hcm, mul_comm]

/-- **The triangle of overlaps.** Let `tr` be a positive hermitian trace, `π` and `π'` projections
of trace `m` that are minimal against the projection `πQ`, with overlaps `aP`, `bP` with `πP` and
`aQ`, `bQ` with `πQ`. If `πP (π + π') πQ = s • πP e πQ` for a self-adjoint `e` with
`tr (πP e πQ e) = E`, then `(m s² E - aP aQ - bP bQ)² ≤ 4 (aP aQ) (bP bQ)`. -/
theorem sq_sub_le_of_overlaps (tr : A →ₗ[ℂ] ℂ) (htr : ∀ x y, tr (x * y) = tr (y * x))
    (hpos : ∀ x, ∃ r : ℝ, 0 ≤ r ∧ tr (star x * x) = r)
    (hstar : ∀ x, tr (star x) = (starRingEnd ℂ) (tr x))
    {πP πQ π π' e : A} (hP : IsStarProjection πP) (hQ : IsStarProjection πQ)
    (hπ : IsStarProjection π) (hπ' : IsStarProjection π') (he : star e = e)
    {m aP aQ bP bQ s E : ℝ} (hm : 0 < m) (hmtr : tr π = (m : ℂ)) (hmtr' : tr π' = (m : ℂ))
    (hmin : ∃ c : ℂ, π * πQ * π = c • π) (hmin' : ∃ c : ℂ, π' * πQ * π' = c • π')
    (haP : tr (πP * π) = (aP : ℂ)) (haQ : tr (πQ * π) = (aQ : ℂ))
    (hbP : tr (πP * π') = (bP : ℂ)) (hbQ : tr (πQ * π') = (bQ : ℂ))
    (hS : πP * (π + π') * πQ = (s : ℂ) • (πP * e * πQ))
    (hE : tr (πP * e * πQ * e) = (E : ℂ)) :
    (m * s ^ 2 * E - aP * aQ - bP * bQ) ^ 2 ≤ 4 * (aP * aQ) * (bP * bQ) := by
  have hxx := tr_star_mul_self_corner tr htr hP hQ hπ hm.ne' hmtr hmin haP haQ
  have hyy := tr_star_mul_self_corner tr htr hP hQ hπ' hm.ne' hmtr' hmin' hbP hbQ
  set x : A := πQ * π * πP with hx
  set y : A := πQ * π' * πP with hy
  have hPs : star πP = πP := hP.isSelfAdjoint.star_eq
  have hQs : star πQ = πQ := hQ.isSelfAdjoint.star_eq
  have hxy : star (x + y) = (s : ℂ) • (πP * e * πQ) := by
    rw [← hS, star_add, hx, hy]
    simp only [star_mul, hPs, hQs, hπ.isSelfAdjoint.star_eq, hπ'.isSelfAdjoint.star_eq]
    noncomm_ring
  have hxy' : x + y = (s : ℂ) • (πQ * e * πP) := by
    have := congrArg star hxy
    rw [star_star, star_smul, star_mul, star_mul, hPs, hQs, he, Complex.star_def,
      Complex.conj_ofReal, ← mul_assoc] at this
    exact this
  have hyx : tr (star y * x) = (starRingEnd ℂ) (tr (star x * y)) := by
    rw [← hstar, star_mul (star x) y, star_star]
  have hsum : tr (star x * x) + tr (star x * y) + (starRingEnd ℂ) (tr (star x * y)) +
      tr (star y * y) = ((s ^ 2 * E : ℝ) : ℂ) := by
    have e1 : star (x + y) * (x + y) =
        star x * x + star x * y + star y * x + star y * y := by
      rw [star_add]
      noncomm_ring
    have e2 : star (x + y) * (x + y) = ((s : ℂ) * (s : ℂ)) • (πP * e * πQ * e * πP) := by
      rw [hxy, hxy', smul_mul_smul_comm]
      congr 1
      calc πP * e * πQ * (πQ * e * πP) = πP * e * (πQ * πQ) * e * πP := by noncomm_ring
        _ = πP * e * πQ * e * πP := by rw [hQ.isIdempotentElem.eq]
    have e3 : tr (πP * e * πQ * e * πP) = tr (πP * e * πQ * e) := by
      rw [htr, ← mul_assoc, ← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]
    have := congrArg tr e2
    rw [e1, map_add, map_add, map_add, hyx, map_smul, smul_eq_mul, e3, hE] at this
    rw [this]
    push_cast
    ring
  have hCS := Subfactor.Gap.normSq_tr_star_mul_le tr hpos hstar x y
  rw [hxx, hyy, Complex.ofReal_re, Complex.ofReal_re, Complex.normSq_apply] at hCS
  have hre := congrArg Complex.re hsum
  rw [hxx, hyy] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re] at hre
  set z : ℂ := tr (star x * y) with hz
  have h2 : m * s ^ 2 * E - aP * aQ - bP * bQ = m * (2 * z.re) := by
    have h2z : 2 * z.re = s ^ 2 * E - aP * aQ / m - bP * bQ / m := by linarith
    rw [h2z]
    field_simp
  have h3 : m ^ 2 * (aP * aQ / m * (bP * bQ / m)) = aP * aQ * (bP * bQ) := by
    field_simp
  have h4 : z.re * z.re ≤ aP * aQ / m * (bP * bQ / m) :=
    le_trans (le_add_of_nonneg_right (mul_self_nonneg z.im)) hCS
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg m)
  rw [h3] at h5
  rw [h2]
  linarith [show (m * (2 * z.re)) ^ 2 = 4 * (m ^ 2 * (z.re * z.re)) by ring]

end SmallIndexSubfactors
