import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.NormalForm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.TripleCrossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.HomogeneousPart

/-!
# Degrees of circles and arcs

Circles of negative degree vanish and those of degree zero are scalars. The degree of an arc
grows linearly with its number of dots.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable {lam : X}

/-- The relations of the categorified quantum group are homogeneous. -/
lemma relation_homogeneous (x : X) (s t : SignedSequence I) (r : (quiver R).DiagramAlgebra k)
    (h : (presentation R P).relation x s t r) :
    ∃ n, r ∈ (quiver R).homogeneousDiagrams k x s t n := by
  obtain ⟨a, b, hab, rfl⟩ := h
  obtain ⟨n, ha, hb⟩ := LocalRelation.homogeneous hab
  exact ⟨n, sub_mem ha hb⟩

variable (R) in
/-- The degree of the circle of `s` with `m` dots in a region of weight `lam`. -/
def circleDegree (lam : X) (s : SignedIndex I) (m : ℕ) : ℤ :=
  2 * D.d s.index * (m + 1 - s.sign * R.coroot s.index lam)

lemma circle_mem_homogeneous (lam : X) (s : SignedIndex I) (m : ℕ) :
    circle k R s m ∈
      (quiver R).homogeneousDiagrams k lam [] [] (circleDegree R lam s m) := by
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (slice_mem_homogeneous [] (Generator.cup s) [] rfl rfl rfl)
    (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous [] s [s.swap] rfl) m) rfl)
    (slice_mem_homogeneous [] (Generator.cap s) [] rfl rfl rfl) ?_
  simp [degree, circleDegree]
  ring

variable (R P) in
/-- The circle of a downward cup is the counterclockwise circle. -/
lemma circle_neg_congr (lam : X) (i : I) (m : ℕ) :
    (presentation R P).Congr lam [] [] (circle k R (.neg i) m) (counterclockwiseCircle k R i m) :=
        by
  have h := Congr.mul_left (S := presentation R P)
    (generator_mem_diagrams [] (Generator.cup (SignedIndex.neg i)) [])
    (dotAt_pow_mul_cap R P lam (SignedIndex.neg i) m).symm
  simpa [circle, counterclockwiseCircle, dotAt, Generator.source, mul_assoc] using h

variable (R P) in
/-- A circle of negative degree vanishes. -/
lemma circle_mem_relations_of_neg (lam : X) (s : SignedIndex I) (m : ℕ)
    (h : circleDegree R lam s m < 0) :
    circle k R s m ∈ (presentation R P).relations lam [] [] := by
  have hd := D.d_pos s.index
  have h' : (m : ℤ) + 1 - s.sign * R.coroot s.index lam < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 hc)))
  cases s with
  | pos i =>
    have := congr_of_localRelation (LocalRelation.clockwiseNegative (R := R) (P := P) lam i m
      (by simp [SignedIndex.sign, SignedIndex.index] at h'; omega))
    simpa [Congr, circle, clockwiseCircle, dotAt] using this
  | neg i =>
    have := (circle_neg_congr R P lam i m).trans
      (congr_of_localRelation (LocalRelation.counterclockwiseNegative (R := R) (P := P) lam i m
        (by simp [SignedIndex.sign, SignedIndex.index] at h'; omega)))
    simpa [Congr] using this

variable (R P) in
/-- A circle of degree zero is a scalar. -/
lemma circle_congr_algebraMap (lam : X) (s : SignedIndex I) (m : ℕ)
    (h : circleDegree R lam s m = 0) :
    ∃ c : k, (presentation R P).Congr lam [] [] (circle k R s m) (algebraMap k _ c) := by
  have hd := D.d_pos s.index
  have h' : (m : ℤ) + 1 - s.sign * R.coroot s.index lam = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · omega
    · exact h
  cases s with
  | pos i =>
    simp [SignedIndex.sign, SignedIndex.index] at h'
    have e : (R.coroot i lam - 1).toNat = m := by omega
    have := congr_of_localRelation (LocalRelation.clockwiseDegreeZero (R := R) (P := P) lam i
        (by omega))
    rw [e] at this
    exact ⟨1, by rw [map_one]; simpa [circle, clockwiseCircle, dotAt] using this⟩
  | neg i =>
    simp [SignedIndex.sign, SignedIndex.index] at h'
    have e : (-R.coroot i lam - 1).toNat = m := by omega
    have := congr_of_localRelation
      (LocalRelation.counterclockwiseDegreeZero (R := R) (P := P) lam i (by omega))
    rw [e] at this
    exact ⟨1, by rw [map_one]; exact (circle_neg_congr R P lam i m).trans this⟩

lemma exists_crossing_mem_homogeneous (lam : X) (s t : SignedIndex I) :
    ∃ n, crossing k R s t ∈ (quiver R).homogeneousDiagrams k lam [s, t] [t, s] n := by
  cases s with
  | pos i =>
    cases t with
    | pos j => exact ⟨_, slice_mem_homogeneous [] _ [] rfl rfl rfl⟩
    | neg j => exact ⟨_, crossEF_mem lam i j⟩
  | neg i =>
    cases t with
    | pos j => exact ⟨_, crossFE_mem lam i j⟩
    | neg j => exact ⟨_, slice_mem_homogeneous [] _ [] rfl rfl rfl⟩

lemma exists_chain_mem_homogeneous (r : SignedIndex I) :
    ∀ (lam : X) (c : SignedSequence I), ∃ n,
      chain k R r c ∈ (quiver R).homogeneousDiagrams k lam ([r] ++ c) (c ++ [r]) n
  | lam, [] => ⟨0, one_mem_homogeneousDiagrams lam _⟩
  | lam, q :: c => by
    obtain ⟨n₁, h₁⟩ := exists_crossing_mem_homogeneous (k := k) (lam + R.seqWeight c) r q
    obtain ⟨n₂, h₂⟩ := exists_chain_mem_homogeneous r lam c
    refine ⟨n₁ + n₂, mul_mem_homogeneousDiagrams (y := [q, r] ++ c) ?_ ?_ rfl⟩
    · simpa using whisker_mem_homogeneousDiagrams [] c rfl h₁
    · simpa using whisker_mem_homogeneousDiagrams [q] [] (by simp) h₂

/-- The degree of an arc grows linearly with its dots. -/
lemma exists_arc_mem_homogeneous (lam : X) (u : SignedSequence I) (s : SignedIndex I)
    (c e : SignedSequence I) :
    ∃ n : ℤ, ∀ j : ℕ, arc k R u s c e j ∈ (quiver R).homogeneousDiagrams k lam (u ++ c ++ e)
      (u ++ [s] ++ c ++ [s.swap] ++ e) (n + j * D.dot s.index s.index) := by
  obtain ⟨n₂, h₂⟩ := exists_chain_mem_homogeneous (k := k) (R := R) s.swap (lam + R.seqWeight e) c
  refine ⟨Generator.degree R (lam + R.seqWeight (c ++ e)) (Generator.cup s) + n₂, fun j => ?_⟩
  refine mul_mem_homogeneousDiagrams (y := u ++ [s] ++ [s.swap] ++ c ++ e)
    (mul_mem_homogeneousDiagrams (y := u ++ [s] ++ [s.swap] ++ c ++ e) (slice_mem_homogeneous u _
      (c ++ e) (by simp [source]) (by simp [target]) rfl)
      (pow_mem_homogeneousDiagrams (dotAt_mem_homogeneous u s ([s.swap] ++ c ++ e) (by simp)) j)
        rfl) (n := n₂) ?_ (by ring)
  simpa using whisker_mem_homogeneousDiagrams (u ++ [s]) e rfl h₂

lemma exists_nestedCup_mem_homogeneous :
    ∀ (lam : X) (x : SignedSequence I), ∃ n, nestedCup k R x ∈
      (quiver R).homogeneousDiagrams k lam [] (x ++ SignedIndex.swapReverse x) n
  | lam, [] => ⟨0, one_mem_homogeneousDiagrams lam _⟩
  | lam, s :: x => by
    obtain ⟨n, h⟩ := exists_nestedCup_mem_homogeneous (lam + R.seqWeight [s.swap]) x
    refine ⟨Generator.degree R (lam + R.seqWeight []) (Generator.cup s) + n,
      mul_mem_homogeneousDiagrams (y := [s, s.swap])
        (slice_mem_homogeneous [] _ [] rfl rfl rfl) ?_ rfl⟩
    simpa using whisker_mem_homogeneousDiagrams [s] [s.swap] rfl h

end CategorifiedQuantumGroup

end Canon
