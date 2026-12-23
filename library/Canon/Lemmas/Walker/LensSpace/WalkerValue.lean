/-
Walker's invariant of a lens space, from the surgery formula.
-/
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Casson.WalkerValues
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.NumberTheory.DedekindReciprocity

/-!
# Walker's invariant of a lens space

The lens space `L(p, q)` is the surgery with coefficient `-p / q` on a great circle.  So every
function that satisfies Walker's surgery formula and vanishes on the 3-sphere has the value
`s(q, p)` there, a Dedekind sum.

## Main results

* `ComparisonTheorems.Walker.eq_dedekindSum_of_isOrientedLensSpace`
* `ComparisonTheorems.Walker.dedekindSum_sub_one`: the value for `L(p, p - 1)`.
-/

open Casson.IsWalkerInvariant
open scoped Manifold

namespace ComparisonTheorems.Walker

variable {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
  Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}

/-- **Walker's invariant of the lens space `L(p, q)`** is the Dedekind sum `s(q, p)`. -/
theorem eq_dedekindSum_of_isOrientedLensSpace (h : Casson.IsWalkerInvariant lam)
    {N : BordismB.ClosedOrientedManifold 3} (hN) {p : ℕ} {q : ℤ}
    (hL : Manifold3.IsOrientedLensSpace p q N.orientation) : lam N hN = dedekindSum q p := by
  have h1 : Alexander.IsAlexanderPolynomial ↥Knot.SphereTube.greatCircle.complement 1 := by
    rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere]
    exact (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one
  obtain ⟨φ, hφ, -, hΔ⟩ := h1.forall_basepoint ((Knot.SphereTube.tube 0).basePoint 0)
  have hs := FarFloer.LensSpace.isOrientedDehnSurgery_tube_zero hL
  have e (x : ℤ) : (![x] : Fin 1 → ℤ) = fun _ => x := funext fun i => by fin_cases i; rfl
  rw [e, e] at hs
  rw [eq_surgeryJump_of_isZeroFramed h ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl) φ hφ hΔ
    (p, -q) N hN hs]
  have hg : gamma 1 = 0 := by
    rw [gamma, AddMonoidAlgebra.one_def]
    simp only [AddMonoidAlgebra.coeff_single]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp)]
    norm_num
  have h0 : dedekindSum 0 1 = 0 := by simp [dedekindSum]
  rw [hg]
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum_neg, h0,
    Int.sign_natCast_of_ne_zero hL.1.ne']

/-- The Dedekind sum `s(p - 1, p)`. -/
theorem dedekindSum_sub_one {p : ℕ} (hp : 0 < p) :
    dedekindSum (p - 1) p = -((p - 1) * (p - 2) / (12 * p)) := by
  have h := dedekindSum_reciprocity one_pos hp (Nat.coprime_one_left p)
  have h1 : dedekindSum p 1 = 0 := by simp [dedekindSum]
  have h2 := dedekindSum_add_intCast_mul (-1) 1 p
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [one_mul, dedekindSum_neg, neg_add_eq_sub] at h2
  rw [h2, neg_inj]
  rw [h1] at h
  push_cast at h
  field_simp at h ⊢
  linear_combination h

end ComparisonTheorems.Walker
