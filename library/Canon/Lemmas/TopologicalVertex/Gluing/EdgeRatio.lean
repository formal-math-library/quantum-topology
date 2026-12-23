/-
An edge of a localisation graph as two legs of framed vertices.
-/
import Canon.Lemmas.TopologicalVertex.Gluing.EdgeFactor
import Canon.Lemmas.TopologicalVertex.Gluing.Geometry
import Canon.Lemmas.TopologicalVertex.HodgeSide.Marking

/-!
# The edge contribution as two legs

The contribution of a degree `d` cover of a curve with normal degrees `n - 1`, `-n - 1` is the
product of the leg factors of the two vertices, times `(-1) ^ (d n + 1) / d` up to a global sign.

## Main results

* `TopologicalVertex.lineBundleFactor_recursion`: the normal factors in the degree.
* `TopologicalVertex.neg_edgeContribution_eq`: the edge as two legs.
* `GromovWitten.ToricTriangulation.neg_edgeContribution_side`: the same on an interior side.
-/

noncomputable section

open Finset GromovWitten Homfly.TorusKnot TopologicalVertex.HodgeSide

namespace TopologicalVertex

variable {K : Type*} [Field K]

/-- The normal factor extended to every integer in place of `l d`: it starts with `1` at `-1`, is
multiplied by `a - n u` from `n` to `n - 1`, and gives the line bundle factor at `l d`. -/
theorem lineBundleFactor_recursion {d : ℕ} (hd : 0 < d) {t a : K}
    (hne : ∀ j : ℤ, a + (j : K) * (t / d) ≠ 0) :
    ∃ g : ℤ → K, g (-1) = 1 ∧ (∀ n : ℤ, g (n - 1) = g n * (a - (n : K) * (t / d))) ∧
      ∀ l : ℤ, g (l * d) = lineBundleFactor t a l d := by
  refine ⟨fun n => if 0 ≤ n then (∏ j ∈ range (n.toNat + 1), (a - (j : K) * t / d))⁻¹
    else ∏ j ∈ Icc 1 ((-n).toNat - 1), (a + (j : K) * t / d), by simp, fun n => ?_, fun l => ?_⟩
  · beta_reduce
    have hsub : ∀ j : ℕ, a - (j : K) * t / d ≠ 0 := fun j => by
      simpa [mul_div_assoc, sub_eq_add_neg] using hne (-j)
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 1) := ⟨((-n) - 1).toNat, by omega⟩
      rw [if_neg (by omega), if_neg (by omega),
        show (-(-((k : ℤ) + 1) - 1)).toNat - 1 = k + 1 by omega,
        show (- -((k : ℤ) + 1)).toNat - 1 = k by omega, prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      push_cast
      ring
    · rw [if_neg (by omega), if_pos le_rfl]
      have h0 := hne 0
      simp only [Int.cast_zero, zero_mul, add_zero] at h0
      simp [inv_mul_cancel₀ h0]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [if_pos (by omega), if_pos (by omega), show ((k : ℤ) + 1 - 1).toNat = k by omega,
        show ((k : ℤ) + 1).toNat = k + 1 by omega, prod_range_succ _ (k + 1), mul_inv, mul_assoc,
        show a - (((k : ℤ) + 1 : ℤ) : K) * (t / d) = a - ((k + 1 : ℕ) : K) * t / d by
          push_cast; ring,
        inv_mul_cancel₀ (hsub (k + 1)), mul_one]
  · simp only [lineBundleFactor]
    rcases le_or_gt 0 l with hl | hl
    · lift l to ℕ using hl
      rw [if_pos (by positivity), if_pos (by positivity), ← Nat.cast_mul, Int.toNat_natCast,
        Int.toNat_natCast]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = -(k : ℤ) := ⟨(-l).toNat, by omega⟩
      have hk : 0 < k := by omega
      rw [if_neg (by rw [not_le]; exact mul_neg_of_neg_of_pos hl (by exact_mod_cast hd)),
        if_neg (by omega), neg_mul, neg_neg, neg_neg, ← Nat.cast_mul, Int.toNat_natCast,
        Int.toNat_natCast]

variable [Algebra ℚ K]

/-- The disc product is a leg factor. -/
theorem discProduct_eq_legFactor (d : ℕ) (hd : 0 < d) {t : K} (ht : t ≠ 0) (x : K) :
    discProduct d x (t / d) =
      (t / d) ^ (d - 1) * ((d - 1).factorial : K) * legFactor (x / t) d := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [legFactor_eq_div, mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), discProduct,
    prod_Ico_eq_prod_range,
    show (t / d) ^ (d - 1) = ∏ _i ∈ range (d - 1), t / (d : K) by rw [prod_const, card_range], ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  field_simp
  push_cast
  ring

/-- **The edge contribution as two legs**: normal weights `a`, `b` at the first end, with
`t + a + b = 0` and degrees `n - 1`, `-n - 1`; the next leg at the other end has the weight
`n t - a`. -/
theorem neg_edgeContribution_eq {d : ℕ} (hd : 0 < d) {t a b : K} (ht : t ≠ 0)
    (hs : t + a + b = 0) (hne : ∀ j : ℤ, a + (j : K) * (t / d) ≠ 0) (n : ℤ) :
    -edgeContribution t a b (n - 1) (-n - 1) d =
      (-1) ^ ((d : ℤ) * n) * (-1) / (d : K) * (legFactor (a / t) d / t) *
        (legFactor (((n : K) * t - a) / -t) d / -t) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  obtain rfl : b = -a - t := by linear_combination hs
  obtain ⟨g, hg1, hg, hgl⟩ := lineBundleFactor_recursion hd hne
  obtain ⟨h, hh1, hh, hhl⟩ := lineBundleFactor_recursion hd (t := t) (a := -a - t) fun j hj =>
    hne (d - j) (by
      push_cast
      field_simp at hj ⊢
      linear_combination -hj)
  have hdu : (d : K) * (t / d) = t := by field_simp
  have key := normalFactor_mul_normalFactor hd (u := t / d) hne hg1 hh1 hg
    (fun m => by rw [hh, hdu]) ((n - 1) * d)
  rw [show -2 * (d : ℤ) - (n - 1) * d = (-n - 1) * d by ring, hgl, hhl,
    discProduct_eq_legFactor d hd ht] at key
  have hfar : discProduct d (a - (((n - 1) * d : ℤ) : K) * (t / d)) (-(t / d)) =
      (-1) ^ (d - 1) * ((-(t / d)) ^ (d - 1) * ((d - 1).factorial : K) *
        legFactor (((n : K) * t - a) / -t) d) := by
    have h1 := discProduct_eq_legFactor d hd (neg_ne_zero.2 ht) ((n : K) * t - a)
    rw [neg_div] at h1
    rw [← h1, ← discProduct_complement]
    congr 1
    field_simp
    push_cast
    ring
  rw [hfar] at key
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hpow : (-1 : K) ^ ((n - 1) * ((e + 1 : ℕ) : ℤ) + 1) =
      (-1) ^ (((e + 1 : ℕ) : ℤ) * n) * (-1) ^ e := by
    rw [← zpow_natCast (-1 : K) e, ← zpow_add₀ (by norm_num)]
    have : (-1 : K) ^ (((e + 1 : ℕ) : ℤ) * n + (e : ℤ)) =
        (-1) ^ ((n - 1) * ((e + 1 : ℕ) : ℤ) + 1) * ((-1) ^ (e : ℤ)) ^ 2 := by
      rw [← zpow_natCast ((-1 : K) ^ (e : ℤ)) 2, ← zpow_mul, ← zpow_add₀ (by norm_num)]
      congr 1
      push_cast
      ring
    rw [this]
    simp [← pow_mul]
  rw [edgeContribution, mul_assoc (_ * _) (lineBundleFactor t a (n - 1) _), key, hpow,
    Nat.add_sub_cancel, Nat.factorial_succ]
  have hf : (e.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsq : (-1 : K) ^ (e * 4) = 1 := by rw [mul_comm, pow_mul]; norm_num
  have hx : (1 + (e : K) * 2 + (e : K) ^ 2) ^ e = (1 + (e : K)) ^ (e * 2) := by
    rw [mul_comm e 2, pow_mul]; congr 1; ring
  rw [neg_pow (t / ((e + 1 : ℕ) : K)) e]
  push_cast
  generalize hA : legFactor (a / t) (e + 1) = A
  generalize hB : legFactor (((n : K) * t - a) / -t) (e + 1) = B
  generalize hS : (-1 : K) ^ (((e : ℤ) + 1) * n) = S
  simp only [pow_succ, pow_mul, div_pow]
  field_simp
  ring_nf
  rw [hsq, hx]
  ring

end TopologicalVertex

namespace GromovWitten.ToricTriangulation

open TopologicalVertex

variable {X : ToricTriangulation}

/-- **An edge over an interior side as two legs**, in the weights of its two triangles. -/
theorem neg_edgeContribution_side (e : X.InteriorSide) {d : ℕ} (hd : 0 < d) :
    -edgeContribution (X.tangentWeight e.source.1 e.source.2)
        (X.tangentWeight e.source.1 (e.source.2 + 1)) (X.tangentWeight e.source.1 (e.source.2 + 2))
        e.normalDegree.1 e.normalDegree.2 d =
      (-1) ^ ((d : ℤ) * e.framing) * (-1) / (d : EquivariantField) *
        legWeight (X.tangentWeight e.source.1) e.source.2 d *
        legWeight (X.tangentWeight e.target.1) e.target.2 d := by
  have ht := X.tangentWeight_ne_zero e.source.1 e.source.2
  have hf := legFraming_sub_legFraming e
  simp only [legFraming, tangentWeight_target e] at hf
  rw [legWeight, legWeight, tangentWeight_target e,
    show X.tangentWeight e.target.1 (e.target.2 + 1) =
      (e.framing : EquivariantField) * X.tangentWeight e.source.1 e.source.2 -
        X.tangentWeight e.source.1 (e.source.2 + 1) by
      field_simp at hf
      linear_combination hf]
  refine neg_edgeContribution_eq hd ht ?_ (fun j hj => ?_) e.framing
  · have h := sum_weights_eq_zero (X.sum_tangentWeight e.source.1) e.source.2
    linear_combination h
  · refine X.legFraming_ne_ratCast e.source.1 e.source.2 (-(j : ℚ) / d) ?_
    have hd0 : (d : EquivariantField) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [legFraming]
    push_cast
    field_simp at hj ⊢
    linear_combination hj

end GromovWitten.ToricTriangulation
