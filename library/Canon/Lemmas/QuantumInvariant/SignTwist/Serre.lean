/-
The quantum Serre relation at two parameters with the same square.
-/
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# The quantum Serre relation and a change of sign of the parameter

If `x` and `z` satisfy the quantum Serre relation at `v`, then products `x * g` and `z * h` with
elements that commute with `x` and `z` up to scalars satisfy it at `v'`, when `v' ^ 2 = v ^ 2` and
the scalars make up for the quotient `v' / v`, a sign.

## Main results

* `QuantumGroup.qSerre_mul_right_eq_zero_of_sq_eq`: the relation for the products.
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- If `g` commutes with `x` up to `a` and with `z` up to `b`, if `h` commutes with `x` up to `b'`,
and `g` and `h` commute, then the iterated twisted commutator of `x * g` on `z * h` vanishes with
that of `x` on `z` when its twists are multiplied by an `r` with `r * b' = b`. -/
theorem twAd_map_mul_right_eq_zero {x z g h : B} {a b b' r : k} (hgx : g * x = a • (x * g))
    (hgz : g * z = b • (z * g)) (hhx : h * x = b' • (x * h)) (hgh : g * h = h * g)
    (hr : r * b' = b) {ts : List k} (h0 : twAd x ts z = 0) :
    twAd (x * g) (ts.map (r * ·)) (z * h) = 0 := by
  have hg : ∀ ts : List k, g * twAd x ts z = (a ^ ts.length * b) • (twAd x ts z * g) := fun ts =>
    (twAd_mul_right_of_comm hgx hgz (h := 0) (by simp) (by simp) ts).1
  have hgrx : ∀ n : ℕ, g ^ n * x = a ^ n • (x * g ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [pow_succ, mul_assoc, hgx, mul_smul_comm, ← mul_assoc, ihn, smul_mul_assoc, smul_smul,
        mul_assoc, pow_succ, mul_comm a]
  have key : ∀ ts : List k, ∃ s : k,
      twAd (x * g) (ts.map (r * ·)) (z * h) = s • (twAd x ts z * g ^ ts.length * h) := fun ts => by
    induction ts with
    | nil => exact ⟨1, by simp⟩
    | cons t ts ih =>
      obtain ⟨s, ih⟩ := ih
      set W := twAd x ts z with hW
      set n := ts.length with hn
      have hgW : g * W = (a ^ n * b) • (W * g) := hg ts
      have f₁ : x * g * (W * g ^ n * h) = (a ^ n * b) • (x * W * g ^ (n + 1) * h) := by
        calc x * g * (W * g ^ n * h) = x * ((g * W) * g ^ n * h) := by simp only [mul_assoc]
          _ = (a ^ n * b) • (x * W * g ^ (n + 1) * h) := by
            rw [hgW, pow_succ']; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      have f₂ : W * g ^ n * h * (x * g) = (a ^ n * b') • (W * x * g ^ (n + 1) * h) := by
        calc W * g ^ n * h * (x * g) = W * (g ^ n * (h * x)) * g := by simp only [mul_assoc]
          _ = b' • (W * ((g ^ n * x) * h) * g) := by
            rw [hhx]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
          _ = (a ^ n * b') • (W * x * (g ^ n * (h * g))) := by
            rw [hgrx]
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
            rw [mul_comm b']
          _ = (a ^ n * b') • (W * x * g ^ (n + 1) * h) := by
            rw [← hgh, pow_succ]; simp only [mul_assoc]
      refine ⟨s * (a ^ n * b), ?_⟩
      rw [List.map_cons, twAd_cons, twAd_cons, ih, ← hW, List.length_cons, ← hn, mul_smul_comm,
        smul_mul_assoc, f₁, f₂]
      simp only [smul_smul, smul_sub, sub_mul, smul_mul_assoc]
      congr 2
      rw [← hr]
      ring
  obtain ⟨s, hs⟩ := key ts
  rw [hs, h0, zero_mul, zero_mul, smul_zero]

/-- The quantum Serre relation for `x`, `z` at `v` gives the one for `x * g`, `z * h` at a `v'` with
`v' ^ 2 = v ^ 2`, when `g` commutes with `x` up to `a` and with `z` up to `b`, `h` commutes with `x`
up to `b'`, `g` and `h` commute and `v' ^ (1 - n) * b' = v ^ (1 - n) * b`. -/
theorem qSerre_mul_right_eq_zero_of_sq_eq {v v' : kˣ} (hv : v' ^ (2 : ℤ) = v ^ (2 : ℤ)) {n : ℕ}
    {x z g h : B} {a b b' : k} (hgx : g * x = a • (x * g)) (hgz : g * z = b • (z * g))
    (hhx : h * x = b' • (x * h)) (hgh : g * h = h * g)
    (hb : ((v' ^ (1 - (n : ℤ)) : kˣ) : k) * b' = ((v ^ (1 - (n : ℤ)) : kˣ) : k) * b)
    (h0 : qSerre k v n x z = 0) : qSerre k v' n (x * g) (z * h) = 0 := by
  have hmap : ∀ (r c p : k) (n : ℕ),
      serreTwists (r * c) p n = (serreTwists c p n).map (r * ·) := fun r c p n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [serreTwists_succ, serreTwists_succ, List.map_cons, ih, mul_assoc]
  rw [qSerre_eq_twAd] at h0 ⊢
  have hr : ((v' ^ (1 - (n : ℤ)) : kˣ) : k) =
      ((v' ^ (1 - (n : ℤ)) * (v ^ (1 - (n : ℤ)))⁻¹ : kˣ) : k) * ((v ^ (1 - (n : ℤ)) : kˣ) : k) := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  rw [hv, hr, hmap]
  refine twAd_map_mul_right_eq_zero hgx hgz hhx hgh ?_ h0
  rw [Units.val_mul, mul_right_comm, hb, mul_right_comm, Units.mul_inv, one_mul]

end QuantumGroup
