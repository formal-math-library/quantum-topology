/-
Walker's invariant of two opposite surgeries on a knot.
-/
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.Walker.TriangleSurgery

/-!
# Walker's invariant of two opposite surgeries

The surgeries with coefficients `1` and `-1` on one tube of a knot and the manifold itself are
the fillings along `(1, 1)`, `(1, -1)` and `(1, 0)`.  Where all three are rational homology spheres,
their Walker invariants, weighted with the orders of the first homology groups, satisfy a linear
relation: it comes from two triangles of slopes with the common corner `(0, 1)`.

## Main results

* `ComparisonTheorems.Walker.walker_line`: the relation.
-/

open scoped Manifold
open Casson.IsWalkerInvariant Manifold3

noncomputable section

namespace ComparisonTheorems.Walker

/-- The signs of two triangles with the common corner `(0, 1)`. -/
private theorem sign_line {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0) (ha : u + v ≠ 0) (hb : u - v ≠ 0) :
    u * Int.sign (u * (u + v)) - v * Int.sign (v * (u + v)) -
      ((u - v) * Int.sign ((u - v) * u) - v * Int.sign (v * u)) =
        Int.sign u * (|u + v| - |u - v|) - v := by
  simp only [Int.sign_mul]
  rcases lt_or_gt_of_ne hu with h1 | h1 <;> rcases lt_or_gt_of_ne hv with h2 | h2 <;>
    rcases lt_or_gt_of_ne ha with h3 | h3 <;> rcases lt_or_gt_of_ne hb with h4 | h4 <;>
    simp only [Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, abs_of_pos, abs_of_neg, *] <;>
    omega

/-- **Walker's invariant of two opposite surgeries.**  Let `A` and `B` be the results of the
surgeries with coefficients `1 / q` and `-1 / q`, `q = ±1`, on a knot in a rational homology
sphere `N`, and let them be rational homology spheres.  Let `u` and `v ≠ 0` be integers with
`|H₁(N)| = |u|`, `|H₁(A)| = |u + v|` and `|H₁(B)| = |u - v|`; there are some, since the order is
linear in the slope up to sign.  Then
`(u + v) λ(A) + (u - v) λ(B) = 2 u λ(N) + q (sgn u (|u + v| - |u - v|) / 4 - v / 3)`. -/
theorem walker_line {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (h : Casson.IsWalkerInvariant lam)
    {N A B : BordismB.ClosedOrientedManifold 3}
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hA : IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : IsRationalHomologySphere (𝓡 3) B.carrier)
    {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K} {q : ℤ} (hq : q = 1 ∨ q = -1)
    (ha : IsOrientedDehnSurgery N.orientation T (fun _ => 1) (fun _ => q) A.orientation)
    (hb : IsOrientedDehnSurgery N.orientation T (fun _ => 1) (fun _ => -q) B.orientation)
    {u v : ℤ} (hv : v ≠ 0) (huN : u.natAbs = firstHomologyOrder N.carrier)
    (huA : (u + v).natAbs = firstHomologyOrder A.carrier)
    (huB : (u - v).natAbs = firstHomologyOrder B.carrier) :
    ((u : ℚ) + v) * lam A hA + (u - v) * lam B hB = 2 * u * lam N hN +
      q * ((Int.sign u * (|u + v| - |u - v|) : ℤ) / 4 - v / 3) := by
  wlog hq1 : q = 1 generalizing q A B v
  · have key := this hB hA (q := -q) (by omega) hb (by rwa [neg_neg]) (neg_ne_zero.2 hv)
      (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add]) (by omega)
    rw [← sub_eq_add_neg u v, sub_neg_eq_add u v] at key
    push_cast at key ⊢
    linear_combination key
  subst hq1
  have hne : ∀ {N : BordismB.ClosedOrientedManifold 3},
      IsRationalHomologySphere (𝓡 3) N.carrier → firstHomologyOrder N.carrier ≠ 0 := fun hN => by
    have := hN.2.2.2.2.2
    exact Nat.card_pos.ne'
  have hu0 : u ≠ 0 := Int.natAbs_ne_zero.1 (huN ▸ hne hN)
  have hA0 : u + v ≠ 0 := Int.natAbs_ne_zero.1 (huA ▸ hne hA)
  have hB0 : u - v ≠ 0 := Int.natAbs_ne_zero.1 (huB ▸ hne hB)
  obtain ⟨d, hd, hfill⟩ := FloerTheory.SlopeFillings.exists_slopeOrder hN ha.2.1
  -- the filling along `(0, 1)`
  obtain ⟨Z, hZ⟩ := exists_closed_isOrientedDehnSurgery N T ha.2.1 (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  have e1 : d (1, 1) = d (1, 0) + d (0, 1) := by rw [← map_add]; rfl
  have e2 : d (1, -1) = d (1, 0) - d (0, 1) := by rw [← map_sub]; rfl
  have sN := Int.natAbs_eq_iff_mul_self_eq.1 (huN.trans hd.symm)
  have sA := Int.natAbs_eq_iff_mul_self_eq.1 (huA.trans (hfill _ _ A ha).1)
  have sB := Int.natAbs_eq_iff_mul_self_eq.1 (huB.trans (hfill _ _ B hb).1)
  rw [e1] at sA
  rw [e2] at sB
  have hvd : v.natAbs = (d (0, 1)).natAbs := by
    have h1 : v * v = d (0, 1) * d (0, 1) := by linarith
    exact Int.natAbs_eq_iff_mul_self_eq.2 h1
  obtain ⟨hZ1, hZ2⟩ := hfill _ _ Z hZ
  have hZs := hZ2 (Int.natAbs_ne_zero.1 (hvd ▸ Int.natAbs_ne_zero.2 hv))
  have t1 := walker_triangle h hN hN hZs hA (a := (1, 0)) (b := (0, 1)) (by simp [bracket])
    (isOrientedDehnSurgery_one_zero N.orientation T ha.2.1) hZ ha huN (hvd.trans hZ1.symm) huA
  have t2 := walker_triangle h hN hB hZs hN (a := (1, -1)) (b := (0, 1)) (by simp [bracket])
    hb hZ (isOrientedDehnSurgery_one_zero N.orientation T ha.2.1) huB (hvd.trans hZ1.symm)
    (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at t2
  have key := congrArg (fun z : ℤ => (z : ℚ)) (sign_line hu0 hv hA0 hB0)
  push_cast at t1 t2 key ⊢
  linear_combination t1 - t2 + key / 4

end ComparisonTheorems.Walker
