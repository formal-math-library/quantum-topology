import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneity of the relations of the categorified quantum group

Both sides of every local relation are combinations of diagrams of one common degree, so the
relations define a graded 2-category. In particular a dotted bubble of index `j`, fake or not, has
degree `j (i · i)`.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X}

namespace CategorifiedQuantumGroup

open Generator SignedIndex
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y : SignedSequence I} {n : ℤ}

lemma slice_mem_homogeneous (l : SignedSequence I) (g : Generator I) (r : SignedSequence I)
    (hx : l ++ g.source ++ r = x) (hy : l ++ g.target ++ r = y)
    (hn : g.degree R (lam + R.seqWeight r) = n) :
    (quiver R).slice k l g r ∈ (quiver R).homogeneousDiagrams k lam x y n := by
  exact slice_mem_homogeneousDiagrams (Q := quiver R) l g r hx hy hn

lemma pow_mem_homogeneousDiagrams {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam x x n) (m : ℕ) :
    a ^ m ∈ (quiver R).homogeneousDiagrams k lam x x (m * n) := by
  simpa using pow_mem_homogeneousDiagrams_nsmul ha m

lemma dotAt_mem_homogeneous (l : SignedSequence I) (s : SignedIndex I) (r : SignedSequence I)
    (h : l ++ [s] ++ r = x) :
    dotAt k R l s r ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot s.index s.index) :=
  slice_mem_homogeneous l _ r h h rfl

lemma clockwiseCircle_mem (lam : X) (i : I) (m : ℕ) :
    clockwiseCircle k R i m ∈ (quiver R).homogeneousDiagrams k lam [] []
      (2 * D.d i * (m + 1 - R.coroot i lam)) := by
  rw [clockwiseCircle]
  refine mul_mem_homogeneousDiagrams
    (mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (cup (pos i)) [] rfl rfl rfl)
      (pow_mem_homogeneousDiagrams (slice_mem_homogeneous [] (dot (pos i)) [neg i] rfl rfl rfl) m)
          rfl)
    (slice_mem_homogeneous [] (cap (pos i)) [] rfl rfl rfl) ?_
  simp [degree, SignedIndex.sign, SignedIndex.index]
  ring

lemma counterclockwiseCircle_mem (lam : X) (i : I) (m : ℕ) :
    counterclockwiseCircle k R i m ∈ (quiver R).homogeneousDiagrams k lam [] []
      (2 * D.d i * (m + 1 + R.coroot i lam)) := by
  rw [counterclockwiseCircle]
  refine mul_mem_homogeneousDiagrams
    (mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (cup (neg i)) [] rfl rfl rfl)
      (pow_mem_homogeneousDiagrams (slice_mem_homogeneous [neg i] (dot (pos i)) [] rfl rfl rfl) m)
          rfl)
    (slice_mem_homogeneous [] (cap (neg i)) [] rfl rfl rfl) ?_
  simp [degree, SignedIndex.sign, SignedIndex.index]
  ring

variable {P : KLRParameters D k}

lemma fakeClockwiseBubble_mem (i : I) (lam : X) (j : ℕ) (h : R.coroot i lam - 1 + j < 0) :
    fakeClockwiseBubble k R i lam j ∈
      (quiver R).homogeneousDiagrams k lam [] [] (j * D.dot i i) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simpa [fakeClockwiseBubble] using one_mem_homogeneousDiagrams lam []
    | succ j =>
      rw [fakeClockwiseBubble]
      refine neg_mem (Submodule.sum_mem _ fun l _ => ?_)
      have hl : (l : ℕ) < j + 1 := l.2
      refine mul_mem_homogeneousDiagrams (ih l hl (by omega))
        (counterclockwiseCircle_mem lam i _) ?_
      rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub hl.le, D.dot_self]
      push_cast
      ring

lemma fakeCounterclockwiseBubble_mem (i : I) (lam : X) (j : ℕ)
    (h : -R.coroot i lam - 1 + j < 0) :
    fakeCounterclockwiseBubble k R i lam j ∈
      (quiver R).homogeneousDiagrams k lam [] [] (j * D.dot i i) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      simpa [fakeCounterclockwiseBubble] using one_mem_homogeneousDiagrams lam []
    | succ j =>
      rw [fakeCounterclockwiseBubble]
      refine neg_mem (Submodule.sum_mem _ fun l _ => ?_)
      have hl : (l : ℕ) < j + 1 := l.2
      refine mul_mem_homogeneousDiagrams (ih l hl (by omega))
        (clockwiseCircle_mem lam i _) ?_
      rw [Int.toNat_of_nonneg (by omega), Nat.cast_sub hl.le, D.dot_self]
      push_cast
      ring

lemma clockwiseBubble_mem (i : I) (lam : X) (j : ℕ) :
    clockwiseBubble k R i lam j ∈ (quiver R).homogeneousDiagrams k lam [] [] (j * D.dot i i) := by
  unfold clockwiseBubble
  split_ifs with h
  · convert clockwiseCircle_mem (k := k) (R := R) lam i _ using 2
    rw [Int.toNat_of_nonneg h, D.dot_self]
    ring
  · exact fakeClockwiseBubble_mem i lam j (by omega)

lemma counterclockwiseBubble_mem (i : I) (lam : X) (j : ℕ) :
    counterclockwiseBubble k R i lam j ∈ (quiver R).homogeneousDiagrams k lam [] [] (j * D.dot i i)
        :=
        by
  unfold counterclockwiseBubble
  split_ifs with h
  · convert counterclockwiseCircle_mem (k := k) (R := R) lam i _ using 2
    rw [Int.toNat_of_nonneg h, D.dot_self]
    ring
  · exact fakeCounterclockwiseBubble_mem i lam j (by omega)

lemma evalPair_mem_homogeneous {i j : I} {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot i i))
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot j j)) :
    KLR.evalPair (P.Q i j) a b ∈ (quiver R).homogeneousDiagrams k lam x x (-2 * D.dot i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [P.Q_self]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  refine mul_mem_homogeneousDiagrams (pow_mem_homogeneousDiagrams ha _)
    (pow_mem_homogeneousDiagrams hb _) ?_
  have h := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at h
  exact h

lemma dividedDiff_mem_homogeneous {i j : I} (hij : i ≠ j) {a b c : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot i i))
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot j j))
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam x x (D.dot i i)) :
    KLR.dividedDiff (P.Q i j) a b c ∈
      (quiver R).homogeneousDiagrams k lam x x (-2 * D.dot i j - D.dot i i) := by
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have h := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at h
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hr' : r < m 0 := Finset.mem_range.1 hr
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (pow_mem_homogeneousDiagrams ha _) (pow_mem_homogeneousDiagrams hc _) rfl)
    (pow_mem_homogeneousDiagrams hb _) ?_
  rw [Nat.cast_sub (by omega : r ≤ m 0 - 1), Nat.cast_sub (by omega : 1 ≤ m 0), ← h]
  simp only [Nat.cast_one]
  ring

lemma crossEF_mem (lam : X) (i j : I) :
    crossEF k R i j ∈ (quiver R).homogeneousDiagrams k lam [pos i, neg j] [neg j, pos i]
      (D.d j * D.a j i - D.dot j i) := by
  rw [crossEF]
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (slice_mem_homogeneous [] (cup (neg j)) [pos i, neg j] rfl rfl rfl)
    (slice_mem_homogeneous [neg j] (crossUp j i) [neg j] rfl rfl rfl) rfl)
    (slice_mem_homogeneous [neg j, pos i] (cap (pos j)) [] rfl rfl rfl) ?_
  simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self, CartanDatum.dot]
  ring

lemma crossFE_mem (lam : X) (i j : I) :
    crossFE k R i j ∈ (quiver R).homogeneousDiagrams k lam [neg i, pos j] [pos j, neg i]
      (D.d i * D.a i j - D.dot j i) := by
  rw [crossFE]
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (slice_mem_homogeneous [neg i, pos j] (cup (pos i)) [] rfl rfl rfl)
    (slice_mem_homogeneous [neg i] (crossUp j i) [neg i] rfl rfl rfl) rfl)
    (slice_mem_homogeneous [] (cap (neg i)) [pos j, neg i] rfl rfl rfl) ?_
  simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self, CartanDatum.dot]
  ring

/-- Both sides of a local relation have one common degree. -/
theorem LocalRelation.homogeneous {w : X} {s t : SignedSequence I}
    {a b : (quiver R).DiagramAlgebra k} (h : LocalRelation R P w s t a b) :
    ∃ n, a ∈ (quiver R).homogeneousDiagrams k w s t n ∧ b ∈ (quiver R).homogeneousDiagrams k w s t n
        := by
  cases h with
  | zigzagLeft s₀ =>
    refine ⟨0, mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (cup s₀) _ rfl rfl rfl)
      (slice_mem_homogeneous [s₀] (cap s₀.swap) [] (by simp [source, target]) (by simp [target])
          rfl) ?_,
      one_mem_homogeneousDiagrams _ _⟩
    cases s₀ <;> simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self] <;>
      ring
  | zigzagRight s₀ =>
    refine ⟨0, mul_mem_homogeneousDiagrams (slice_mem_homogeneous [s₀] (cup s₀.swap) [] rfl rfl rfl)
      (slice_mem_homogeneous [] (cap s₀) [s₀] (by simp [source, target]) rfl rfl) ?_,
      one_mem_homogeneousDiagrams _ _⟩
    cases s₀ <;> simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self] <;>
      ring
  | dotCyclicLeft i =>
    refine ⟨D.dot i i, mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [] (cup (neg i)) [neg i] rfl rfl rfl)
      (dotAt_mem_homogeneous [neg i] (pos i) [neg i] rfl) rfl)
      (slice_mem_homogeneous [neg i] (cap (pos i)) [] rfl rfl rfl) ?_, dotAt_mem_homogeneous []
          (neg i) [] rfl⟩
    simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self]
    ring
  | dotCyclicRight i =>
    refine ⟨D.dot i i, mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [neg i] (cup (pos i)) [] rfl rfl rfl)
      (dotAt_mem_homogeneous [neg i] (pos i) [neg i] rfl) rfl)
      (slice_mem_homogeneous [] (cap (neg i)) [neg i] rfl rfl rfl) ?_, dotAt_mem_homogeneous []
          (neg i) [] rfl⟩
    simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self]
    ring
  | crossCyclicRight i j =>
    refine ⟨-D.dot i j, mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous [neg i, neg j] (cup (pos i)) [] rfl rfl rfl)
        (slice_mem_homogeneous [neg i, neg j, pos i] (cup (pos j)) [neg i] rfl rfl rfl) rfl)
        (slice_mem_homogeneous [neg i, neg j] (crossUp i j) [neg j, neg i] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [neg i] (cap (neg j)) [pos i, neg j, neg i] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [] (cap (neg i)) [neg j, neg i] rfl rfl rfl) ?_,
      Submodule.smul_mem _ _ (slice_mem_homogeneous [] (crossDown i j) [] rfl rfl rfl)⟩
    simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self]
    linear_combination D.symmetrizable j i
  | crossCyclicLeft i j =>
    refine ⟨-D.dot i j, mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (slice_mem_homogeneous [] (cup (neg j)) [neg i, neg j] rfl rfl rfl)
        (slice_mem_homogeneous [neg j] (cup (neg i)) [pos j, neg i, neg j] rfl rfl rfl) rfl)
        (slice_mem_homogeneous [neg j, neg i] (crossUp i j) [neg i, neg j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [neg j, neg i, pos j] (cap (pos i)) [neg j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [neg j, neg i] (cap (pos j)) [] rfl rfl rfl) ?_,
      Submodule.smul_mem _ _ (slice_mem_homogeneous [] (crossDown i j) [] rfl rfl rfl)⟩
    simp [degree, SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self]
    linear_combination D.symmetrizable i j
  | nilHeckeLeft i =>
    refine ⟨0, sub_mem (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [pos i] rfl)
      (slice_mem_homogeneous [] (crossUp i i) [] rfl rfl rfl) ?_)
      (mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (crossUp i i) [] rfl rfl rfl)
        (dotAt_mem_homogeneous [pos i] (pos i) [] rfl) ?_), one_mem_homogeneousDiagrams _ _⟩ <;>
      simp [degree, SignedIndex.index]
  | nilHeckeRight i =>
    refine ⟨0, sub_mem (mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (crossUp i i) [] rfl
        rfl rfl)
      (dotAt_mem_homogeneous [] (pos i) [pos i] rfl) ?_)
      (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [pos i] (pos i) [] rfl)
        (slice_mem_homogeneous [] (crossUp i i) [] rfl rfl rfl) ?_), one_mem_homogeneousDiagrams _
            _⟩ <;>
      simp [degree, SignedIndex.index]
  | @dotSlideLeft i j h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [pos j] rfl)
      (slice_mem_homogeneous [] (crossUp i j) [] rfl rfl rfl) rfl,
      mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (crossUp i j) [] rfl rfl rfl)
      (dotAt_mem_homogeneous [pos j] (pos i) [] rfl) (by simp [degree, SignedIndex.index]; ring)⟩
  | @dotSlideRight i j h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [pos i] (pos j) [] rfl)
      (slice_mem_homogeneous [] (crossUp i j) [] rfl rfl rfl) rfl,
      mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (crossUp i j) [] rfl rfl rfl)
      (dotAt_mem_homogeneous [] (pos j) [pos i] rfl) (by simp [degree, SignedIndex.index]; ring)⟩
  | crossSquare i j =>
    exact ⟨_, mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (crossUp i j) [] rfl rfl rfl)
      (slice_mem_homogeneous [] (crossUp j i) [] rfl rfl rfl)
      (show _ = -2 * D.dot i j by simp [degree, D.dot_comm j i]; ring),
      evalPair_mem_homogeneous (dotAt_mem_homogeneous [] (pos i) [pos j] rfl)
        (dotAt_mem_homogeneous [pos i] (pos j) [] rfl)⟩
  | braid i j l h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [] (crossUp i j) [pos l] rfl rfl rfl)
      (slice_mem_homogeneous [pos j] (crossUp i l) [] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [] (crossUp j l) [pos i] rfl rfl rfl) rfl,
      mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [pos i] (crossUp j l) [] rfl rfl rfl)
      (slice_mem_homogeneous [] (crossUp i l) [pos j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [pos l] (crossUp i j) [] rfl rfl rfl) (by simp [degree]; ring)⟩
  | @braidDifference i j h =>
    refine ⟨_, sub_mem (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [] (crossUp i j) [pos i] rfl rfl rfl)
      (slice_mem_homogeneous [pos j] (crossUp i i) [] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [] (crossUp j i) [pos i] rfl rfl rfl) ?_)
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [pos i] (crossUp j i) [] rfl rfl rfl)
      (slice_mem_homogeneous [] (crossUp i i) [pos j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [pos i] (crossUp i j) [] rfl rfl rfl) ?_),
      dividedDiff_mem_homogeneous h (dotAt_mem_homogeneous [] (pos i) [pos j, pos i] rfl)
        (dotAt_mem_homogeneous [pos i] (pos j) [pos i] rfl)
        (dotAt_mem_homogeneous [pos i, pos j] (pos i) [] rfl)⟩ <;>
      · simp [degree, D.dot_comm j i]
        ring
  | @mixedEF i j h =>
    refine ⟨0, mul_mem_homogeneousDiagrams (crossEF_mem _ i j) (crossFE_mem _ j i) ?_,
      Submodule.smul_mem _ _ (one_mem_homogeneousDiagrams _ _)⟩
    rw [D.dot_comm i j]
    simp [CartanDatum.dot]
  | @mixedFE i j h =>
    refine ⟨0, mul_mem_homogeneousDiagrams (crossFE_mem _ i j) (crossEF_mem _ j i) ?_,
      Submodule.smul_mem _ _ (one_mem_homogeneousDiagrams _ _)⟩
    rw [D.dot_comm j i]
    simp [CartanDatum.dot]
  | clockwiseNegative i m h => exact ⟨_, clockwiseCircle_mem _ i m, zero_mem _⟩
  | counterclockwiseNegative i m h => exact ⟨_, counterclockwiseCircle_mem _ i m, zero_mem _⟩
  | clockwiseDegreeZero i h =>
    refine ⟨0, ?_, one_mem_homogeneousDiagrams _ _⟩
    convert clockwiseCircle_mem (k := k) (R := R) w i _ using 2
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  | counterclockwiseDegreeZero i h =>
    refine ⟨0, ?_, one_mem_homogeneousDiagrams _ _⟩
    convert counterclockwiseCircle_mem (k := k) (R := R) w i _ using 2
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  | curlRight i =>
    refine ⟨-(2 * D.d i * R.coroot i w), mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous [pos i] (cup (pos i)) [] rfl rfl rfl)
      (slice_mem_homogeneous [] (crossUp i i) [neg i] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [pos i] (cap (pos i)) [] rfl rfl rfl) ?_,
      neg_mem (Submodule.sum_mem _ fun f hf => ?_)⟩
    · simp [degree, SignedIndex.sign, SignedIndex.index]
      ring
    · have hf' : f < (1 - R.coroot i w).toNat := Finset.mem_range.1 hf
      have h₂ : (quiver R).whisker k [pos i] [] (clockwiseBubble k R i w
          ((-R.coroot i w).toNat - f))
          ∈
          (quiver R).homogeneousDiagrams k w [pos i] [pos i]
            ((((-R.coroot i w).toNat - f : ℕ) : ℤ) * D.dot i i) := by
        simpa using whisker_mem_homogeneousDiagrams (lam := w) [pos i] [] (by simp)
          (clockwiseBubble_mem i w ((-R.coroot i w).toNat - f))
      refine mul_mem_homogeneousDiagrams
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [] rfl) f) h₂ ?_
      rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg (by omega)]
      simp [SignedIndex.index]
      ring
  | curlLeft i =>
    refine ⟨2 * D.d i * R.coroot i (w + R.root i), mul_mem_homogeneousDiagrams
      (mul_mem_homogeneousDiagrams (slice_mem_homogeneous [] (cup (neg i)) [pos i] rfl rfl rfl)
      (slice_mem_homogeneous [neg i] (crossUp i i) [] rfl rfl rfl) rfl)
      (slice_mem_homogeneous [] (cap (neg i)) [pos i] rfl rfl rfl) ?_,
      Submodule.sum_mem _ fun f hf => ?_⟩
    · simp [degree, SignedIndex.sign, SignedIndex.index]
      ring
    · have hf' : f < (R.coroot i (w + R.root i) + 1).toNat := Finset.mem_range.1 hf
      have h₂ : (quiver R).whisker k [] [pos i] (counterclockwiseBubble k R i (w + R.root i)
            ((R.coroot i (w + R.root i)).toNat - f)) ∈
          (quiver R).homogeneousDiagrams k w [pos i] [pos i]
            ((((R.coroot i (w + R.root i)).toNat - f : ℕ) : ℤ) * D.dot i i) := by
        simpa using whisker_mem_homogeneousDiagrams (lam := w) [] [pos i] (by simp)
          (counterclockwiseBubble_mem i (w + R.root i)
            ((R.coroot i (w + R.root i)).toNat - f))
      refine mul_mem_homogeneousDiagrams
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [] rfl) f) h₂ ?_
      rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg (by omega)]
      simp [SignedIndex.index]
      ring
  | decomposeEF i =>
    refine ⟨0, one_mem_homogeneousDiagrams _ _, add_mem (neg_mem (mul_mem_homogeneousDiagrams
      (crossEF_mem _ i i) (crossFE_mem _ i i) ?_))
      (Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_)⟩
    · simp [CartanDatum.dot]
    · have ha' : a < (R.coroot i w).toNat := Finset.mem_range.1 ha
      have hb' : b < (R.coroot i w).toNat - a := Finset.mem_range.1 hb
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (mul_mem_homogeneousDiagrams
          (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) a)
          (slice_mem_homogeneous [] (cap (pos i)) [] rfl rfl rfl) rfl)
        (counterclockwiseBubble_mem i w _) rfl)
        (slice_mem_homogeneous [] (cup (pos i)) [] rfl rfl rfl) rfl)
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] (pos i) [neg i] rfl) b) ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Int.toNat_of_nonneg (by omega)]
      simp [degree, SignedIndex.sign, SignedIndex.index]
      ring
  | decomposeFE i =>
    refine ⟨0, one_mem_homogeneousDiagrams _ _, add_mem (neg_mem (mul_mem_homogeneousDiagrams
      (crossFE_mem _ i i) (crossEF_mem _ i i) ?_))
      (Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_)⟩
    · simp [CartanDatum.dot]
    · have ha' : a < (-R.coroot i w).toNat := Finset.mem_range.1 ha
      have hb' : b < (-R.coroot i w).toNat - a := Finset.mem_range.1 hb
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (mul_mem_homogeneousDiagrams
          (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) a)
          (slice_mem_homogeneous [] (cap (neg i)) [] rfl rfl rfl) rfl)
        (clockwiseBubble_mem i w _) rfl)
        (slice_mem_homogeneous [] (cup (neg i)) [] rfl rfl rfl) rfl)
        (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [neg i] (pos i) [] rfl) b) ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Int.toNat_of_nonneg (by omega)]
      simp [degree, SignedIndex.sign, SignedIndex.index]
      ring

end CategorifiedQuantumGroup

end Canon
