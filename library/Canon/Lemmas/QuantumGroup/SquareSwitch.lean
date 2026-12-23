/-
The general square switch relation from the one with rungs of thickness one.
-/
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.Tilting.RankOneWeights

/-!
# The square switch relation

Two sequences `e r`, `f r` of endomorphisms of a module over a commutative ring with a unit `v`
behave like the divided powers of the generators of quantum `sl₂` on a weight module:
`e 1 ∘ e r = [r + 1] e (r + 1)`, the same for `f`, `e r` raises the weight by `2 r`, `f r` lowers
it by `2 r`, and `e 1 ∘ f 1 - f 1 ∘ e 1` is `[c]` on vectors of weight `c`.  When no quantum
integer `[j + 1]` kills a vector, on vectors of weight `c`

`e r ∘ f s = ∑ₜ [c + r - s choose t] f (s - t) ∘ e (r - t)`,

and the same with `e` and `f` exchanged and `c` negated.  In a diagrammatic calculus of webs
these are the square switch relations for rungs of thickness `r` and `s`, and the hypothesis is
the relation for rungs of thickness one.

* `QuantumGroup.qBinomialInt_succ_succ_add`: the identity of coefficients behind the induction.
* `QuantumGroup.SquareSwitch.IsDividedPair`: the hypothesis.
* `QuantumGroup.SquareSwitch.IsDividedPair.e_f`, `QuantumGroup.SquareSwitch.IsDividedPair.f_e`:
  the two relations.
* `QuantumGroup.SquareSwitch.IsDividedPair.f_f`, `QuantumGroup.SquareSwitch.IsDividedPair.e_e`:
  two rungs in one direction combine into one.
-/

open Finset

namespace QuantumGroup

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Absorption for an integer upper argument, first form:
`[j + 1] [M choose j + 1] = [M - j] [M choose j]`. -/
theorem qInt_mul_qBinomialInt_succ (M : ℤ) (j : ℕ) :
    qInt v ((j : ℤ) + 1) * qBinomialInt v M (j + 1) =
      qInt v (M - j) * qBinomialInt v M j := by
  have h1 := qInt_mul_qBinomialInt_succ_succ v M j
  rw [qBinomialInt_succ_succ] at h1
  have h2 := qInt_add' v (M - j) ((j : ℤ) + 1)
  rw [show M - (j : ℤ) + ((j : ℤ) + 1) = M + 1 by ring] at h2
  have e1 := val_zpow_mul_neg v ((j : ℤ) + 1)
  linear_combination ((v ^ ((j : ℤ) + 1) : Rˣ) : R) * h1 +
    ((v ^ ((j : ℤ) + 1) : Rˣ) : R) * qBinomialInt v M j * h2 -
    (qInt v ((j : ℤ) + 1) * qBinomialInt v M (j + 1) - qInt v (M - j) * qBinomialInt v M j) * e1

/-- `[M choose j + 1] [a - j] + [M choose j] [M + a - j + 1] = [a + 1] [M + 1 choose j + 1]`. -/
theorem qBinomialInt_succ_succ_add (M a : ℤ) (j : ℕ) :
    qBinomialInt v M (j + 1) * qInt v (a - j) +
        qBinomialInt v M j * qInt v (M + a - j + 1) =
      qInt v (a + 1) * qBinomialInt v (M + 1) (j + 1) := by
  have h1 := qInt_mul_qBinomialInt_succ v M j
  have h2 := qInt_add v (a - j) ((j : ℤ) + 1)
  rw [show a - (j : ℤ) + ((j : ℤ) + 1) = a + 1 by ring] at h2
  have h3 := qInt_add' v (M - j) (a + 1)
  rw [show M - (j : ℤ) + (a + 1) = M + a - j + 1 by ring] at h3
  have e1 := val_zpow_mul_neg v ((j : ℤ) + 1)
  have e2 : ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) * ((v ^ (-(a - j)) : Rˣ) : R) =
      ((v ^ (-(a + 1)) : Rˣ) : R) := val_zpow_mul_val_zpow v (by ring)
  rw [qBinomialInt_succ_succ]
  linear_combination (qBinomialInt v M j) * h3 -
    (((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) * qBinomialInt v M (j + 1)) * h2 -
    (qBinomialInt v M (j + 1) * qInt v (a - j)) * e1 -
    ((v ^ (-(a + 1)) : Rˣ) : R) * h1 -
    (qBinomialInt v M (j + 1) * qInt v ((j : ℤ) + 1)) * e2

namespace SquareSwitch

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Two sequences of endomorphisms that behave like the divided powers of the generators of
quantum `sl₂` on the vectors `W c` of weight `c`. -/
structure IsDividedPair (W : ℤ → Set V) (e f : ℕ → V →ₗ[R] V) : Prop where
  e_zero : ∀ x, e 0 x = x
  f_zero : ∀ x, f 0 x = x
  e_succ : ∀ (j : ℕ) x, e 1 (e j x) = qInt v ((j : ℤ) + 1) • e (j + 1) x
  f_succ : ∀ (j : ℕ) x, f 1 (f j x) = qInt v ((j : ℤ) + 1) • f (j + 1) x
  e_mem : ∀ (j : ℕ) {c x}, x ∈ W c → e j x ∈ W (c + 2 * j)
  f_mem : ∀ (j : ℕ) {c x}, x ∈ W c → f j x ∈ W (c - 2 * j)
  commutator : ∀ {c x}, x ∈ W c → e 1 (f 1 x) = f 1 (e 1 x) + qInt v c • x

variable {v} {W : ℤ → Set V} {e f : ℕ → V →ₗ[R] V}

namespace IsDividedPair

/-- The hypothesis is unchanged when `e` and `f` are exchanged and the weights are negated. -/
theorem symm (h : IsDividedPair v W e f) : IsDividedPair v (fun c => W (-c)) f e where
  e_zero := h.f_zero
  f_zero := h.e_zero
  e_succ := h.f_succ
  f_succ := h.e_succ
  e_mem j c x hx := by
    have := h.f_mem j hx
    rwa [show -c - 2 * (j : ℤ) = -(c + 2 * j) by ring] at this
  f_mem j c x hx := by
    have := h.e_mem j hx
    rwa [show -c + 2 * (j : ℤ) = -(c - 2 * j) by ring] at this
  commutator {c x} hx := by
    rw [h.commutator hx, qInt_neg, neg_smul, neg_add_cancel_right]

/-- A rung of thickness one past a rung of thickness `s + 1`. -/
theorem e_one_f_succ (h : IsDividedPair v W e f)
    (hreg : ∀ j : ℕ, IsSMulRegular V (qInt v ((j : ℤ) + 1))) {c : ℤ} {x : V} (hx : x ∈ W c)
    (s : ℕ) : e 1 (f (s + 1) x) = f (s + 1) (e 1 x) + qInt v (c - s) • f s x := by
  induction s with
  | zero => simpa [h.f_zero] using h.commutator hx
  | succ s ih =>
    refine hreg (s + 1) ?_
    show qInt v (((s + 1 : ℕ) : ℤ) + 1) • _ = qInt v (((s + 1 : ℕ) : ℤ) + 1) • _
    rw [← map_smul, ← h.f_succ, h.commutator (h.f_mem _ hx), ih, map_add, map_smul, h.f_succ,
      h.f_succ, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2
    have := qInt_mul_qInt_sub_cyclic v (c - s) (((s + 1 : ℕ) : ℤ) + 1) 1
    have h1 : ((s + 1 : ℕ) : ℤ) + 1 - 1 = (s : ℤ) + 1 := by push_cast; ring
    have h2 : 1 - (c - s) = -(c - (s + 1 : ℕ)) := by push_cast; ring
    have h3 : c - s - (((s + 1 : ℕ) : ℤ) + 1) = c - 2 * ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, h3, qInt_neg, qInt_one] at this
    push_cast at this ⊢
    linear_combination this

/-- The square switch relation: on vectors of weight `c`,
`e r ∘ f s = ∑ₜ [c + r - s choose t] f (s - t) ∘ e (r - t)`. -/
theorem e_f (h : IsDividedPair v W e f)
    (hreg : ∀ j : ℕ, IsSMulRegular V (qInt v ((j : ℤ) + 1))) {c : ℤ} {x : V} (hx : x ∈ W c)
    (r s : ℕ) : e r (f s x) = ∑ t ∈ range (min r s + 1),
      qBinomialInt v (c + r - s) t • f (s - t) (e (r - t) x) := by
  -- the sum over all `t ≤ r`, with the terms `t > s` put to zero
  suffices H : e r (f s x) = ∑ t ∈ range (r + 1),
      if t ≤ s then qBinomialInt v (c + r - s) t • f (s - t) (e (r - t) x) else 0 by
    rw [H, ← sum_filter]
    refine sum_congr (ext fun t => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_range]
    omega
  induction r with
  | zero => simp [h.e_zero, qBinomialInt_zero_right]
  | succ r ih =>
    refine hreg r ?_
    show qInt v ((r : ℤ) + 1) • _ = qInt v ((r : ℤ) + 1) • _
    rw [← h.e_succ, ih, map_sum, smul_sum]
    -- a rung of thickness one past the `t`-th term
    have step : ∀ t ∈ range (r + 1),
        e 1 (if t ≤ s then qBinomialInt v (c + r - s) t • f (s - t) (e (r - t) x) else 0) =
          (if t ≤ s then (qBinomialInt v (c + r - s) t * qInt v ((r : ℤ) + 1 - t)) •
              f (s - t) (e (r + 1 - t) x) else 0) +
            if t + 1 ≤ s then (qBinomialInt v (c + r - s) t *
              qInt v (c + r - s + r - t + 1)) • f (s - (t + 1)) (e (r + 1 - (t + 1)) x) else 0 := by
      intro t ht
      rw [mem_range] at ht
      rcases lt_trichotomy t s with hts | rfl | hts
      · obtain ⟨p, hp⟩ : ∃ p, s - t = p + 1 := ⟨s - t - 1, by omega⟩
        rw [if_pos hts.le, if_pos hts.le, if_pos (Nat.succ_le_of_lt hts), map_smul, hp,
          e_one_f_succ h hreg (h.e_mem (r - t) hx) p, h.e_succ, map_smul, smul_add, smul_smul,
          smul_smul, Nat.add_sub_add_right, show r - t + 1 = r + 1 - t by omega,
          show s - (t + 1) = p by omega]
        congr 1
        · rw [Nat.cast_sub (by omega : t ≤ r)]
          congr 3
          ring
        · congr 3
          have hp' : (p : ℤ) = s - t - 1 := by omega
          rw [Nat.cast_sub (by omega : t ≤ r), hp']
          ring
      · rw [if_pos le_rfl, if_pos le_rfl, if_neg (by omega), map_smul, Nat.sub_self, h.f_zero,
          h.e_succ, h.f_zero, smul_smul, add_zero, Nat.cast_sub (by omega : t ≤ r),
          show r - t + 1 = r + 1 - t by omega]
        congr 3
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero, add_zero]
    rw [sum_congr rfl step, sum_add_distrib, sum_range_succ' _ (r + 1),
      sum_range_succ' _ r, add_right_comm]
    congr 1
    · -- compare the terms with the same rungs
      rw [sum_range_succ (fun t => qInt v ((r : ℤ) + 1) • if t + 1 ≤ s then _ else 0) r,
        sum_range_succ (fun t => if t + 1 ≤ s then _ else 0) r, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun t _ => ?_
        split_ifs with hts
        · rw [smul_smul, ← add_smul]
          congr 1
          have := qBinomialInt_succ_succ_add v (c + r - s) r t
          push_cast
          rw [show c + ((r : ℤ) + 1) - s = c + r - s + 1 by ring, ← this]
          ring_nf
        · simp
      · split_ifs with hts
        · rw [smul_smul]
          congr 1
          have := qBinomialInt_succ_succ_add v (c + r - s) r r
          rw [sub_self, qInt_zero, mul_zero, zero_add] at this
          push_cast
          rw [show c + ((r : ℤ) + 1) - s = c + r - s + 1 by ring, ← this]
        · simp
    · simp [qBinomialInt_zero_right]

/-- The square switch relation with the two kinds of rungs exchanged: on vectors of weight `c`,
`f s ∘ e r = ∑ₜ [s - r - c choose t] e (r - t) ∘ f (s - t)`. -/
theorem f_e (h : IsDividedPair v W e f)
    (hreg : ∀ j : ℕ, IsSMulRegular V (qInt v ((j : ℤ) + 1))) {c : ℤ} {x : V} (hx : x ∈ W c)
    (r s : ℕ) : f s (e r x) = ∑ t ∈ range (min r s + 1),
      qBinomialInt v (s - r - c) t • e (r - t) (f (s - t) x) := by
  have hx' : x ∈ (fun d => W (-d)) (-c) := by simpa using hx
  rw [h.symm.e_f hreg hx' s r, min_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [show -c + (s : ℤ) - r = s - r - c by ring]

/-- Square removal: rungs in one direction combine,
`f r ∘ f s = [r + s choose r] f (r + s)`. -/
theorem f_f (h : IsDividedPair v W e f)
    (hreg : ∀ j : ℕ, IsSMulRegular V (qInt v ((j : ℤ) + 1))) (x : V) (r s : ℕ) :
    f r (f s x) = qBinomial v (r + s) r • f (r + s) x := by
  induction r with
  | zero => rw [h.f_zero, Nat.zero_add, qBinomial_zero_right, one_smul]
  | succ r ih =>
    refine hreg r ?_
    show qInt v ((r : ℤ) + 1) • _ = qInt v ((r : ℤ) + 1) • _
    rw [← h.f_succ, ih, map_smul, h.f_succ, smul_smul, smul_smul, mul_comm,
      ← qInt_mul_qBinomial_succ_succ, Nat.add_right_comm]

/-- Square removal in the other direction: `e r ∘ e s = [r + s choose r] e (r + s)`. -/
theorem e_e (h : IsDividedPair v W e f)
    (hreg : ∀ j : ℕ, IsSMulRegular V (qInt v ((j : ℤ) + 1))) (x : V) (r s : ℕ) :
    e r (e s x) = qBinomial v (r + s) r • e (r + s) x :=
  h.symm.f_f hreg x r s

end IsDividedPair

end SquareSwitch

end QuantumGroup
