import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams
import Mathlib.Tactic.LinearCombination

/-!
# Homogeneity of the relations of a 2-Kac–Moody algebra

For homogeneous parameters every relation is a combination of diagrams of one degree between its
two boundaries, so the degrees of the generators grade the 2-category.
-/

noncomputable section

namespace Canon.TwoKacMoody

open Generator SignedIndex
open GradedTwoQuiver hiding degree source target slice

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X}
  {lam : X} {x y : SignedSequence I} {n : ℤ}

lemma slice_mem_homogeneous_degree (l : SignedSequence I) (g : Generator I) (r : SignedSequence I)
    (hx : l ++ g.source ++ r = x) (hy : l ++ g.target ++ r = y)
    (hn : g.degree R (lam + R.seqWeight r) = n) :
    (quiver R.toGeneralized (Generator.degree R)).slice k l g r ∈ (quiver R.toGeneralized
        (Generator.degree R)).homogeneousDiagrams k lam x y n := by
  refine slice_mem_homogeneousDiagrams (Q := (quiver R.toGeneralized (Generator.degree R))) l g r
      hx hy ?_
  rw [← hn, ← R.toGeneralized_seqWeight r]
  rfl

lemma dotAt_mem_homogeneous (l : SignedSequence I) (i : I) (r : SignedSequence I)
    (h : l ++ [pos i] ++ r = x) :
    dotAt k R.toGeneralized (Generator.degree R) l i r ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot i i) :=
  slice_mem_homogeneous_degree l _ r h h rfl

lemma evalPair_mem_homogeneous (P : KLRParameters D k) {i j : I} {a b : (quiver R.toGeneralized
    (Generator.degree R)).DiagramAlgebra k}
    (ha : a ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot i
        i))
    (hb : b ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot j
        j)) :
    KLR.evalPair (P.Q i j) a b ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams
        k lam x x (-2 * D.dot i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [P.Q_self]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  refine mul_mem_homogeneousDiagrams (pow_mem_homogeneousDiagrams_nsmul ha _)
    (pow_mem_homogeneousDiagrams_nsmul hb _) ?_
  have h := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simpa using h

lemma dividedDiff_mem_homogeneous (P : KLRParameters D k) {i j : I} (hij : i ≠ j)
    {a b c : (quiver R.toGeneralized (Generator.degree R)).DiagramAlgebra k} (ha : a ∈ (quiver
        R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot i i))
    (hb : b ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot j
        j))
    (hc : c ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (D.dot i
        i)) :
    KLR.dividedDiff (P.Q i j) a b c ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam x x (-2 * D.dot i j
          - D.dot i i) := by
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have h := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, nsmul_eq_mul] at h
  rw [Finset.sum_mul]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hr' : r < m 0 := Finset.mem_range.1 hr
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (pow_mem_homogeneousDiagrams_nsmul ha _) (pow_mem_homogeneousDiagrams_nsmul hc _) rfl)
    (pow_mem_homogeneousDiagrams_nsmul hb _) ?_
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : r ≤ m 0 - 1), Nat.cast_sub (by omega : 1 ≤ m 0), ← h]
  simp only [Nat.cast_one]
  ring

lemma sigma_mem_homogeneous (lam : X) (i j : I) :
    sigma k R.toGeneralized (Generator.degree R) i j ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam [pos i, neg j] [neg
          j, pos i] 0 := by
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (slice_mem_homogeneous_degree [] (unit j) [pos i, neg j] rfl rfl rfl)
    (slice_mem_homogeneous_degree [neg j] (cross j i) [neg j] rfl rfl rfl) rfl)
    (slice_mem_homogeneous_degree [neg j, pos i] (counit j) [] rfl rfl rfl) ?_
  simp [degree, R.coroot_root, D.a_self, CartanDatum.dot]
  ring

lemma dottedCounit_mem_homogeneous (lam : X) (i : I) (m : ℕ) :
    dottedCounit k R.toGeneralized (Generator.degree R) i m ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam [pos i, neg i] []
        (D.d i * (2 * m + 1 - R.coroot i lam)) := by
  refine mul_mem_homogeneousDiagrams
    (pow_mem_homogeneousDiagrams_nsmul (dotAt_mem_homogeneous [] i [neg i] rfl) m)
    (slice_mem_homogeneous_degree [] (counit i) [] rfl rfl rfl) ?_
  simp [degree]
  ring

lemma dottedUnit_mem_homogeneous (lam : X) (i : I) (m : ℕ) :
    dottedUnit k R.toGeneralized (Generator.degree R) i m ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam [] [neg i, pos i]
        (D.d i * (2 * m + 1 + R.coroot i lam)) := by
  refine mul_mem_homogeneousDiagrams
    (slice_mem_homogeneous_degree [] (unit i) [] rfl rfl rfl)
    (pow_mem_homogeneousDiagrams_nsmul (dotAt_mem_homogeneous [neg i] i [] rfl) m) ?_
  simp [degree]
  ring

lemma crossInv_mem_homogeneous (lam : X) (i j : I) :
    (quiver R.toGeneralized (Generator.degree R)).slice k [] (crossInv i j) [] ∈
      (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k lam [neg j, pos i] [pos
          i, neg j] 0 :=
  slice_mem_homogeneous_degree [] (crossInv i j) [] rfl rfl rfl

/-- For homogeneous parameters a relation is a combination of diagrams from its lower to its upper
boundary, all of the same degree. -/
theorem Relation.homogeneous {P : KLRParameters D k} {w : X} {s t : SignedSequence I}
    {r : (quiver R.toGeneralized (Generator.degree R)).DiagramAlgebra k}
    (h : Relation R.toGeneralized (Generator.degree R) P.Q w s t r) :
    ∃ n, r ∈ (quiver R.toGeneralized (Generator.degree R)).homogeneousDiagrams k w s t n := by
  cases h with
  | zigzagPos i =>
    refine ⟨0, sub_mem (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [pos i] (unit i) [] rfl rfl rfl)
      (slice_mem_homogeneous_degree [] (counit i) [pos i] rfl rfl rfl) ?_)
      (one_mem_homogeneousDiagrams _ _)⟩
    simp [degree, R.coroot_root, D.a_self]
    ring
  | zigzagNeg i =>
    refine ⟨0, sub_mem (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [] (unit i) [neg i] rfl rfl rfl)
      (slice_mem_homogeneous_degree [neg i] (counit i) [] rfl rfl rfl) ?_)
      (one_mem_homogeneousDiagrams _ _)⟩
    simp [degree, R.coroot_root, D.a_self]
    ring
  | nilHeckeLeft i =>
    refine ⟨0, sub_mem (sub_mem (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] i [pos i]
        rfl)
      (slice_mem_homogeneous_degree [] (cross i i) [] rfl rfl rfl) ?_)
      (mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (cross i i) [] rfl rfl rfl)
        (dotAt_mem_homogeneous [pos i] i [] rfl) ?_)) (one_mem_homogeneousDiagrams _ _)⟩ <;>
      simp [degree]
  | nilHeckeRight i =>
    refine ⟨0, sub_mem (sub_mem (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [] (cross i i) [] rfl rfl rfl)
      (dotAt_mem_homogeneous [] i [pos i] rfl) ?_)
      (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [pos i] i [] rfl)
        (slice_mem_homogeneous_degree [] (cross i i) [] rfl rfl rfl) ?_))
      (one_mem_homogeneousDiagrams _ _)⟩ <;>
      simp [degree]
  | @dotSlideLeft i j h =>
    exact ⟨_, sub_mem (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] i [pos j] rfl)
      (slice_mem_homogeneous_degree [] (cross i j) [] rfl rfl rfl) rfl)
      (mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (cross i j) [] rfl rfl rfl)
        (dotAt_mem_homogeneous [pos j] i [] rfl) (by simp [degree]; ring))⟩
  | @dotSlideRight i j h =>
    exact ⟨_, sub_mem (mul_mem_homogeneousDiagrams (dotAt_mem_homogeneous [pos i] j [] rfl)
      (slice_mem_homogeneous_degree [] (cross i j) [] rfl rfl rfl) rfl)
      (mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (cross i j) [] rfl rfl rfl)
        (dotAt_mem_homogeneous [] j [pos i] rfl) (by simp [degree]; ring))⟩
  | crossSquare i j =>
    refine ⟨_, sub_mem (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [] (cross i j) [] rfl rfl rfl)
      (slice_mem_homogeneous_degree [] (cross j i) [] rfl rfl rfl) ?_)
      (evalPair_mem_homogeneous P (dotAt_mem_homogeneous [] i [pos j] rfl)
        (dotAt_mem_homogeneous [pos i] j [] rfl))⟩
    simp [degree, D.dot_comm j i]
    ring
  | braid i j l h =>
    exact ⟨_, sub_mem (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [] (cross i j) [pos l] rfl rfl rfl)
      (slice_mem_homogeneous_degree [pos j] (cross i l) [] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [] (cross j l) [pos i] rfl rfl rfl) rfl)
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [pos i] (cross j l) [] rfl rfl rfl)
      (slice_mem_homogeneous_degree [] (cross i l) [pos j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [pos l] (cross i j) [] rfl rfl rfl) (by simp [degree]; ring))⟩
  | @braidDifference i j h =>
    refine ⟨_, sub_mem (sub_mem (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [] (cross i j) [pos i] rfl rfl rfl)
      (slice_mem_homogeneous_degree [pos j] (cross i i) [] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [] (cross j i) [pos i] rfl rfl rfl) ?_)
      (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
      (slice_mem_homogeneous_degree [pos i] (cross j i) [] rfl rfl rfl)
      (slice_mem_homogeneous_degree [] (cross i i) [pos j] rfl rfl rfl) rfl)
      (slice_mem_homogeneous_degree [pos i] (cross i j) [] rfl rfl rfl) ?_))
      (dividedDiff_mem_homogeneous P h (dotAt_mem_homogeneous [] i [pos j, pos i] rfl)
        (dotAt_mem_homogeneous [pos i] j [pos i] rfl)
        (dotAt_mem_homogeneous [pos i, pos j] i [] rfl))⟩ <;>
      · simp [degree, D.dot_comm j i]
        ring
  | @sigmaInv i j h =>
    exact ⟨0, sub_mem (mul_mem_homogeneousDiagrams (sigma_mem_homogeneous _ i j)
      (crossInv_mem_homogeneous _ i j) (add_zero 0)) (one_mem_homogeneousDiagrams _ _)⟩
  | @invSigma i j h =>
    exact ⟨0, sub_mem (mul_mem_homogeneousDiagrams (crossInv_mem_homogeneous _ i j)
      (sigma_mem_homogeneous _ i j) (add_zero 0)) (one_mem_homogeneousDiagrams _ _)⟩
  | rhoInv i =>
    refine ⟨0, sub_mem (add_mem (mul_mem_homogeneousDiagrams (sigma_mem_homogeneous _ i i)
      (crossInv_mem_homogeneous _ i i) (add_zero 0)) (Submodule.sum_mem _ fun m _ => ?_))
      (one_mem_homogeneousDiagrams _ _)⟩
    refine mul_mem_homogeneousDiagrams (dottedCounit_mem_homogeneous _ i m)
      (slice_mem_homogeneous_degree [] (cupInv i m) [] rfl rfl rfl) ?_
    simp [degree]
    ring
  | invRho i =>
    refine ⟨0, sub_mem (add_mem (mul_mem_homogeneousDiagrams (crossInv_mem_homogeneous _ i i)
      (sigma_mem_homogeneous _ i i) (add_zero 0)) (Submodule.sum_mem _ fun m _ => ?_))
      (one_mem_homogeneousDiagrams _ _)⟩
    refine mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (capInv i m) [] rfl rfl rfl)
      (dottedUnit_mem_homogeneous _ i m) ?_
    simp [degree]
    ring
  | crossInvDottedCounit i m h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (crossInv_mem_homogeneous _ i i)
      (dottedCounit_mem_homogeneous _ i m) rfl⟩
  | cupInvSigma i m h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (cupInv i m) [] rfl rfl
      rfl) (sigma_mem_homogeneous _ i i) rfl⟩
  | cupInvDottedCounit i m l hm hl =>
    refine ⟨_, sub_mem (mul_mem_homogeneousDiagrams (slice_mem_homogeneous_degree [] (cupInv i m)
        []
      rfl rfl rfl) (dottedCounit_mem_homogeneous _ i l) rfl) ?_⟩
    split_ifs with hml
    · subst hml
      convert one_mem_homogeneousDiagrams (k := k) (Q := (quiver R.toGeneralized (Generator.degree
          R))) w [] using 2
      simp [degree]
      ring
    · exact zero_mem _
  | dottedUnitCrossInv i m h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (dottedUnit_mem_homogeneous _ i m)
      (crossInv_mem_homogeneous _ i i) rfl⟩
  | sigmaCapInv i m h =>
    exact ⟨_, mul_mem_homogeneousDiagrams (sigma_mem_homogeneous _ i i)
      (slice_mem_homogeneous_degree [] (capInv i m) [] rfl rfl rfl) rfl⟩
  | dottedUnitCapInv i m l hm hl =>
    refine ⟨_, sub_mem (mul_mem_homogeneousDiagrams (dottedUnit_mem_homogeneous _ i m)
      (slice_mem_homogeneous_degree [] (capInv i l) [] rfl rfl rfl) rfl) ?_⟩
    split_ifs with hml
    · subst hml
      convert one_mem_homogeneousDiagrams (k := k) (Q := (quiver R.toGeneralized (Generator.degree
          R))) w [] using 2
      simp [degree]
      ring
    · exact zero_mem _
  | cupInvOutside i m h =>
    exact ⟨_, slice_mem_homogeneous_degree [] (cupInv i m) [] rfl rfl rfl⟩
  | capInvOutside i m h =>
    exact ⟨_, slice_mem_homogeneous_degree [] (capInv i m) [] rfl rfl rfl⟩

end Canon.TwoKacMoody
