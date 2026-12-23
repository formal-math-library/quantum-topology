import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Arc
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Generation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Laws

/-!
# Degrees of diagrams between two blocks of strands

Between the idempotents of the divided powers on two blocks, a diagram has degree above the
difference of the shifts of the two products of divided powers, apart from a scalar multiple of
the idempotent, when the weight at the right is at most `b - a` in the direction of the first
block.

## Main statements

* `Canon.CategorifiedQuantumGroup.sandwich_mem_blockPositive`: the bound.
* `Canon.CategorifiedQuantumGroup.sandwich_mem_relations`,
  `Canon.CategorifiedQuantumGroup.exists_sandwich_congr_smul`: consequences in low degree.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {s : SignedIndex I} {a b c d m : ℕ} {x y z : SignedSequence I}
  {f g A A' B B' : (quiver R).DiagramAlgebra k}

/-! ### The idempotents beside a move -/

variable (R P) in
/-- Longest words followed by monomials on two blocks. -/
def longestMonomials (s : SignedIndex I) (a b : ℕ) : Set ((quiver R).DiagramAlgebra k) :=
  {w | ∃ e e', w = blockTensor k R s a b
    ((strandLongest R P s a a * strandMonomial R P s a e :
      (presentation R P).endDiagrams (List.replicate a s)) : (quiver R).DiagramAlgebra k)
    ((strandLongest R P s.swap b b * strandMonomial R P s.swap b e' :
      (presentation R P).endDiagrams (List.replicate b s.swap)) : (quiver R).DiagramAlgebra k)}

variable (R P) in
/-- Monomials followed by longest words on two blocks. -/
def monomialsLongest (s : SignedIndex I) (a b : ℕ) : Set ((quiver R).DiagramAlgebra k) :=
  {w | ∃ e e', w = blockTensor k R s a b
    ((strandMonomial R P s a e * strandLongest R P s a a :
      (presentation R P).endDiagrams (List.replicate a s)) : (quiver R).DiagramAlgebra k)
    ((strandMonomial R P s.swap b e' * strandLongest R P s.swap b b :
      (presentation R P).endDiagrams (List.replicate b s.swap)) : (quiver R).DiagramAlgebra k)}

variable (R P) in
/-- The staircases on two blocks. -/
def blockStair (s : SignedIndex I) (a b : ℕ) : (quiver R).DiagramAlgebra k :=
  blockTensor k R s a b (strandStair R P s a : (presentation R P).endDiagrams (List.replicate a s))
    (strandStair R P s.swap b : (presentation R P).endDiagrams (List.replicate b s.swap))

lemma longestMonomials_subset : longestMonomials R P s a b ⊆
    ((quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) :
      Set ((quiver R).DiagramAlgebra k)) := by
  rintro _ ⟨e, e', rfl⟩
  exact blockTensor_mem (Subtype.coe_prop _) (Subtype.coe_prop _)

lemma monomialsLongest_subset : monomialsLongest R P s a b ⊆
    ((quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) :
      Set ((quiver R).DiagramAlgebra k)) := by
  rintro _ ⟨e, e', rfl⟩
  exact blockTensor_mem (Subtype.coe_prop _) (Subtype.coe_prop _)

lemma blockStair_mem_homogeneous : blockStair R P s a b ∈ (quiver R).homogeneousDiagrams k lam
    (twoBlock s a b) (twoBlock s a b)
    (2 * D.d s.index * (a.choose 2 + b.choose 2)) := by
  have := blockTensor_mem_homogeneous (lam := lam) (s := s) (a := a) (b := b)
    (strandStair_mem_homogeneous (R := R) (P := P)) (strandStair_mem_homogeneous (R := R) (P := P))
  rwa [index_swap, D.dot_self, ← mul_add] at this

lemma blockIdempotent_mul_mem {w : (quiver R).DiagramAlgebra k}
    (hw : w ∈ blockWordTensors R P s a b) :
    blockIdempotent k R s a b * w ∈ Submodule.span k (longestMonomials R P s a b) ⊔
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hw
  refine mem_of_congr (by exact le_sup_right) (blockTensor_mul
    (dividedIdempotentDiagram_mem_diagrams _ _) p.2
    (dividedIdempotentDiagram_mem_diagrams _ _) q.2) ?_
  rw [← coe_strandLongest_mul_strandStair (P := P) (s := s) (m := a),
    ← coe_strandLongest_mul_strandStair (P := P) (s := s.swap) (m := b), ← MulMemClass.coe_mul,
    ← MulMemClass.coe_mul, mul_assoc, mul_assoc]
  refine blockTensor_mem_of_mem_sup
    (strandLongest_mul_mem R P _ (mul_mem strandStair_mem_strandWords hp))
    (strandLongest_mul_mem R P _ (mul_mem strandStair_mem_strandWords hq))
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by exact
      le_sup_right) ?_
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩ _ ⟨_, ⟨e', rfl⟩, rfl⟩
  exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, e', rfl⟩)

lemma mul_blockIdempotent_mem {w : (quiver R).DiagramAlgebra k}
    (hw : w ∈ blockWordTensors R P s a b) :
    w * blockIdempotent k R s a b ∈
      Submodule.span k ((· * blockStair R P s a b) '' monomialsLongest R P s a b) ⊔
        (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hw
  refine mem_of_congr (by exact le_sup_right) ((blockTensor_mul p.2
    (dividedIdempotentDiagram_mem_diagrams _ _) q.2
    (dividedIdempotentDiagram_mem_diagrams _ _)).trans
      ((Congr.of_eq (S := presentation R P) ?_).trans
      (blockTensor_mul (p * strandLongest R P s a a).2 (strandStair R P s a).2
        (q * strandLongest R P s.swap b b).2 (strandStair R P s.swap b).2).symm)) ?_
  · rw [← coe_strandLongest_mul_strandStair (P := P) (s := s) (m := a),
      ← coe_strandLongest_mul_strandStair (P := P) (s := s.swap) (m := b)]
    simp only [MulMemClass.coe_mul, mul_assoc]
  refine mul_mem_of_mem_sup (SB := {blockStair R P s a b})
    (blockTensor_mem_of_mem_sup (mul_strandLongest_mem R P _ hp) (mul_strandLongest_mem R P _ hq)
      (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by rintro _ ⟨z, -, rfl⟩; exact z.2) le_sup_right
      (M := Submodule.span k (monomialsLongest R P s a b) ⊔
        (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b)) ?_)
    (Submodule.mem_sup_left (Submodule.subset_span rfl)) monomialsLongest_subset
    (by rintro _ rfl; exact blockTensor_mem (Subtype.coe_prop _) (Subtype.coe_prop _))
    (by exact le_sup_right) ?_
  · rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩ _ ⟨_, ⟨e', rfl⟩, rfl⟩
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨e, e', rfl⟩)
  · rintro u hu _ rfl
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨u, hu, rfl⟩)

lemma sign_mul_coroot_seqWeight_replicate_swap (lam : X) (s : SignedIndex I) (n : ℕ) :
    s.sign * R.coroot s.index (lam + R.seqWeight (List.replicate n s.swap)) =
      s.sign * R.coroot s.index lam - 2 * n := by
  cases s <;> simp [SignedIndex.sign, SignedIndex.index, R.coroot_root, D.a_self,
    RootDatum.seqWeight_replicate, SignedIndex.swap] <;> ring

/-- A cap between the blocks, between idempotents, is positive. -/
lemma cap_sandwich_mem {v w : (quiver R).DiagramAlgebra k}
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hv : v ∈ blockWordTensors R P s (a + 1) (b + 1)) (hw : w ∈ blockWordTensors R P s a b) :
    blockIdempotent k R s (a + 1) (b + 1) * v *
        (quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) *
        (w * blockIdempotent k R s a b) ∈
      blockPositive R P lam s (a + 1) (b + 1) a b := by
  have hcap := cap_slice_mem (k := k) (R := R) s a b
  set cap := (quiver R).slice k (List.replicate a s) (Generator.cap s)
    (List.replicate b s.swap) with hc
  rw [mul_assoc]
  refine mul_mem_of_mem_sup (blockIdempotent_mul_mem hv)
    (mul_mem_of_mem_sup (SA := {cap}) (M := Submodule.span k
        ((cap * ·) '' ((· * blockStair R P s a b) '' monomialsLongest R P s a b)) ⊔
        (presentation R P).relations lam _ _)
      (Submodule.mem_sup_left (Submodule.subset_span rfl)) (mul_blockIdempotent_mem hw)
      (by rintro _ rfl; exact hcap) ?_ (by exact le_sup_right) ?_)
    longestMonomials_subset ?_ (by exact le_sup_right) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact mul_mem_diagrams (monomialsLongest_subset hu)
      (homogeneousDiagrams_le _ _ _ _ (blockStair_mem_homogeneous (lam := lam)))
  · rintro _ rfl q hq
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨q, hq, rfl⟩)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact mul_mem_diagrams hcap (mul_mem_diagrams (monomialsLongest_subset hu)
      (homogeneousDiagrams_le _ _ _ _ (blockStair_mem_homogeneous (lam := lam))))
  rintro _ ⟨e, e', rfl⟩ _ ⟨_, ⟨_, ⟨g, g', rfl⟩, rfl⟩, rfl⟩
  simp only [hc]
  rw [← mul_assoc ((quiver R).slice k _ _ _), ← mul_assoc]
  refine atLeast_le_blockPositive ?_ (mul_mem_atLeast le_rfl (longest_cap_longest_mem e e' g g')
    (mem_atLeast le_rfl blockStair_mem_homogeneous))
  simp only [shiftGap, Generator.degree, sign_mul_coroot_seqWeight_replicate_swap]
  have hd : (1 : ℤ) ≤ D.d s.index := by have := D.d_pos s.index; omega
  push_cast [Nat.choose_succ_succ', Nat.choose_one_right]
  nlinarith [mul_le_mul_of_nonneg_left hlam (zero_le_one.trans hd), mul_nonneg (zero_le_one.trans
    hd)
    (Int.natCast_nonneg a), mul_nonneg (zero_le_one.trans hd) (Int.natCast_nonneg b)]

/-- A cup between the blocks, between idempotents, is positive. -/
lemma cup_sandwich_mem {v w : (quiver R).DiagramAlgebra k}
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hv : v ∈ blockWordTensors R P s a b) (hw : w ∈ blockWordTensors R P s (a + 1) (b + 1)) :
    blockIdempotent k R s a b * v *
        (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) *
        (w * blockIdempotent k R s (a + 1) (b + 1)) ∈
      blockPositive R P lam s a b (a + 1) (b + 1) := by
  have hcup := cup_slice_mem (k := k) (R := R) s a b
  set cup := (quiver R).slice k (List.replicate a s) (Generator.cup s)
    (List.replicate b s.swap) with hc
  rw [mul_assoc]
  refine mul_mem_of_mem_sup (blockIdempotent_mul_mem hv)
    (mul_mem_of_mem_sup (SA := {cup}) (M := Submodule.span k
        ((cup * ·) '' ((· * blockStair R P s (a + 1) (b + 1)) ''
          monomialsLongest R P s (a + 1) (b + 1))) ⊔
        (presentation R P).relations lam _ _)
      (Submodule.mem_sup_left (Submodule.subset_span rfl)) (mul_blockIdempotent_mem hw)
      (by rintro _ rfl; exact hcup) ?_ (by exact le_sup_right) ?_)
    longestMonomials_subset ?_ (by exact le_sup_right) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact mul_mem_diagrams (monomialsLongest_subset hu)
      (homogeneousDiagrams_le _ _ _ _ (blockStair_mem_homogeneous (lam := lam)))
  · rintro _ rfl q hq
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨q, hq, rfl⟩)
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact mul_mem_diagrams hcup (mul_mem_diagrams (monomialsLongest_subset hu)
      (homogeneousDiagrams_le _ _ _ _ (blockStair_mem_homogeneous (lam := lam))))
  rintro _ ⟨e, e', rfl⟩ _ ⟨_, ⟨_, ⟨g, g', rfl⟩, rfl⟩, rfl⟩
  simp only [hc]
  rw [← mul_assoc ((quiver R).slice k _ _ _), ← mul_assoc, ← mul_assoc]
  refine atLeast_le_blockPositive ?_ (mul_mem_atLeast le_rfl (longest_cup_longest_mem e e' g g')
    (mem_atLeast le_rfl blockStair_mem_homogeneous))
  simp only [shiftGap, Generator.degree, sign_mul_coroot_seqWeight_replicate_swap]
  have hd : (1 : ℤ) ≤ D.d s.index := by have := D.d_pos s.index; omega
  push_cast [Nat.choose_succ_succ', Nat.choose_one_right]
  nlinarith [mul_le_mul_of_nonneg_left hlam (zero_le_one.trans hd), mul_nonneg (zero_le_one.trans
    hd)
    (Int.natCast_nonneg a), mul_nonneg (zero_le_one.trans hd) (Int.natCast_nonneg b)]

/-- A word on each block, between idempotents, is positive. -/
lemma word_sandwich_mem {w : (quiver R).DiagramAlgebra k} (hw : w ∈ blockWordTensors R P s a b) :
    blockIdempotent k R s a b * w * blockIdempotent k R s a b ∈
      blockPositive R P lam s a b a b := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hw
  refine mem_of_congr (by exact le_sup_right)
    (((blockTensor_mul (dividedIdempotentDiagram_mem_diagrams _ _) p.2
      (dividedIdempotentDiagram_mem_diagrams _ _) q.2).mul_right blockIdempotent_mem).trans
      (blockTensor_mul (mul_mem_diagrams (dividedIdempotentDiagram_mem_diagrams _ _) p.2)
        (dividedIdempotentDiagram_mem_diagrams _ _)
        (mul_mem_diagrams (dividedIdempotentDiagram_mem_diagrams _ _) q.2)
        (dividedIdempotentDiagram_mem_diagrams _ _))) ?_
  have hsub : ∀ (t : SignedIndex I) (n : ℕ) (μ : X),
      {f | ∃ j, (1 : ℤ) ≤ j ∧ f ∈ (quiver R).homogeneousDiagrams k μ (List.replicate n t)
        (List.replicate n t) j} ∪ {dividedIdempotentDiagram k R t n} ⊆
      ((quiver R).diagrams k (List.replicate n t) (List.replicate n t) :
        Set ((quiver R).DiagramAlgebra k)) := by
    rintro t n μ f (⟨j, -, hj⟩ | rfl)
    exacts [homogeneousDiagrams_le _ _ _ _ hj, dividedIdempotentDiagram_mem_diagrams _ _]
  refine blockTensor_mem_of_mem_sup (idempotent_word_idempotent_mem hp)
    (idempotent_word_idempotent_mem hq) (hsub _ _ _) (hsub _ _ _) (by exact le_sup_right) ?_
  have h0 : shiftGap D s a b a b = 0 := by simp [shiftGap]
  rintro u (⟨i, hi, hu⟩ | rfl) v (⟨j, hj, hv⟩ | rfl)
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl
      ⟨i + j, by omega, blockTensor_mem_homogeneous hu hv⟩))
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨i + 0, by omega,
      blockTensor_mem_homogeneous hu (dividedIdempotentDiagram_mem R lam _ _)⟩))
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨0 + j, by omega,
      blockTensor_mem_homogeneous (dividedIdempotentDiagram_mem R _ _ _) hv⟩))
  · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨rfl, rfl, rfl⟩))

/-! ### Composites of moves -/

lemma crossing_self (t : SignedIndex I) {m l r : ℕ} (h : l + 2 + r = m) :
    ∃ ε : ℤ, (quiver R).whisker k (List.replicate l t) (List.replicate r t) (crossing k R t t) =
      ε • strandCrossing k R t m l := by
  have e : r = m - 2 - l := by omega
  subst e
  cases t with
  | pos i => exact ⟨1, by simp [crossing, strandCrossing, show l + 1 < m by omega, whisker_slice]⟩
  | neg i => exact ⟨-1, by simp [crossing, strandCrossing, show l + 1 < m by omega, whisker_slice]⟩

/-- A dot or a crossing is a word on the two blocks, up to sign. -/
lemma BlockStep.exists_wordTensor {e : (quiver R).DiagramAlgebra k}
    (h : BlockStep k R s a b c d e) :
    (c = a ∧ d = b ∧ ∃ ε : ℤ, ∃ w ∈ blockWordTensors R P s a b, e = ε • w) ∨
      (c = a ∧ d = b ∧ ∃ t m, e = (quiver R).whisker k (twoBlock s a b) []
        (CategorifiedQuantumGroup.circle k R t m)) ∨
      (a = c + 1 ∧ b = d + 1 ∧
        e = (quiver R).slice k (List.replicate c s) (Generator.cap s) (List.replicate d s.swap)) ∨
      (c = a + 1 ∧ d = b + 1 ∧
        e = (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap))
          := by
  cases h with
  | @dotLeft a b l r h =>
    refine Or.inl ⟨rfl, rfl, 1, _, ⟨_, strandY_mem_strandWords (show l < a by omega), 1,
      one_mem _, rfl⟩, ?_⟩
    rw [one_smul, blockTensor_apply, OneMemClass.coe_one, map_one, mul_one]
    show dotAt k R _ _ _ = (quiver R).whisker k [] _ (strandDot k R s a l)
    simp [strandDot, show l < a by omega, dotAt, whisker_slice, show a - 1 - l = r by omega]
  | @dotRight a b l r h =>
    refine Or.inl ⟨rfl, rfl, 1, _, ⟨1, one_mem _, _, strandY_mem_strandWords (show l < b by omega),
      rfl⟩, ?_⟩
    rw [one_smul, blockTensor_apply, OneMemClass.coe_one, map_one, one_mul]
    show dotAt k R _ _ _ = (quiver R).whisker k _ [] (strandDot k R s.swap b l)
    simp [strandDot, show l < b by omega, dotAt, whisker_slice, show b - 1 - l = r by omega]
  | @crossLeft a b l r h =>
    obtain ⟨ε, hε⟩ := crossing_self (k := k) (R := R) s h
    refine Or.inl ⟨rfl, rfl, ε, _, ⟨_, strandTau_mem_strandWords (show l + 1 < a by omega), 1,
      one_mem _, rfl⟩, ?_⟩
    rw [blockTensor_apply, OneMemClass.coe_one, map_one, mul_one]
    show _ = ε • (quiver R).whisker k [] _ (strandCrossing k R s a l)
    rw [← map_zsmul, ← hε, whisker_whisker]
    rfl
  | @crossRight a b l r h =>
    obtain ⟨ε, hε⟩ := crossing_self (k := k) (R := R) s.swap h
    refine Or.inl ⟨rfl, rfl, ε, _, ⟨1, one_mem _, _,
      strandTau_mem_strandWords (show l + 1 < b by omega), rfl⟩, ?_⟩
    rw [blockTensor_apply, OneMemClass.coe_one, map_one, one_mul]
    show _ = ε • (quiver R).whisker k _ [] (strandCrossing k R s.swap b l)
    rw [← map_zsmul, ← hε, whisker_whisker]
    simp
  | circle a b t m => exact Or.inr (Or.inl ⟨rfl, rfl, t, m, rfl⟩)
  | cap a b => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  | cup a b => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))

/-- A circle to the right of the blocks is positive, zero or a scalar. -/
lemma circle_sandwich_mem {f : (quiver R).DiagramAlgebra k} (t : SignedIndex I) (m : ℕ)
    (hf : f ∈ blockPositive R P lam s a b c d) :
    f * (quiver R).whisker k (twoBlock s c d) [] (CategorifiedQuantumGroup.circle k R t m) ∈
      blockPositive R P lam s a b c d := by
  have hd := blockPositive_subset_diagrams hf
  rcases lt_trichotomy (circleDegree R lam t m) 0 with h | h | h
  · refine Submodule.mem_sup_right (mul_mem_relations_left (S := presentation R P) hd ?_)
    simpa using whisker_mem_relations (S := presentation R P) (twoBlock s c d) [] (by simp)
      (circle_mem_relations_of_neg R P lam t m h)
  · obtain ⟨x, hx⟩ := circle_congr_algebraMap R P lam t m h
    have hx' : (presentation R P).Congr lam (twoBlock s c d) (twoBlock s c d)
        ((quiver R).whisker k (twoBlock s c d) [] (CategorifiedQuantumGroup.circle k R t m))
        ((quiver R).whisker k (twoBlock s c d) [] (algebraMap k _ x)) := by
      have := whisker_mem_relations (S := presentation R P) (lam := lam) (twoBlock s c d) []
        (by simp) hx
      simpa only [Congr, List.append_nil, map_sub] using this
    refine mem_of_congr (by exact le_sup_right) (Congr.mul_left (S := presentation R P) hd hx') ?_
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    exact Submodule.smul_mem _ x hf
  · refine mul_mem_blockPositive hf (Submodule.mem_sup_left (Submodule.subset_span (Or.inl
      ⟨circleDegree R lam t m, by simpa [shiftGap] using h, ?_⟩)))
    simpa using whisker_mem_homogeneousDiagrams (twoBlock s c d) [] (by simp)
      (circle_mem_homogeneous (k := k) lam t m)

/-- One move between idempotents, with words on the blocks beside it, is positive. -/
lemma BlockStep.sandwich_mem {e v w : (quiver R).DiagramAlgebra k}
    (h : BlockStep k R s a b c d e) (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hv : v ∈ blockWordTensors R P s a b) (hw : w ∈ blockWordTensors R P s c d) :
    blockIdempotent k R s a b * v * e * (w * blockIdempotent k R s c d) ∈
      blockPositive R P lam s a b c d := by
  rcases h.exists_wordTensor (P := P) with ⟨rfl, rfl, ε, u, hu, rfl⟩ | ⟨rfl, rfl, t, m, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [mul_smul_comm, smul_mul_assoc]
    refine zsmul_mem ?_ ε
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    obtain ⟨p', hp', q', hq', rfl⟩ := hu
    obtain ⟨p'', hp'', q'', hq'', rfl⟩ := hw
    refine mem_of_congr (by exact le_sup_right) ?_ (word_sandwich_mem
      ⟨p * p' * p'', mul_mem (mul_mem hp hp') hp'', q * q' * q'',
        mul_mem (mul_mem hq hq') hq'', rfl⟩)
    refine (Congr.of_eq (S := presentation R P) ?_).trans ((Congr.mul_left (S := presentation R P)
      blockIdempotent_mem
      (((blockTensor_mul p.2 p'.2 q.2 q'.2).mul_right (blockTensor_mem p''.2 q''.2)).trans
        (blockTensor_mul (p * p').2 p''.2 (q * q').2 q''.2))).mul_right blockIdempotent_mem)
    simp only [mul_assoc]
  · have hw' := mul_mem_diagrams (blockWordTensors_subset hw)
      (blockIdempotent_mem (k := k) (R := R) (s := s) (a := c) (b := d))
    have hs : (presentation R P).Congr lam (twoBlock s c d) (twoBlock s c d)
        ((quiver R).whisker k (twoBlock s c d) [] (CategorifiedQuantumGroup.circle k R t m) *
          (w * blockIdempotent k R s c d))
        ((w * blockIdempotent k R s c d) *
          (quiver R).whisker k (twoBlock s c d) [] (CategorifiedQuantumGroup.circle k R t m)) := by
      simpa [whisker_nil] using (slide (S := presentation R P) (lam := lam) (u := []) (m := [])
        (v := []) hw' (circle_mem_diagrams (k := k) (R := R) t m)).symm
    have hE := mul_mem_diagrams (blockIdempotent_mem (k := k) (R := R) (s := s) (a := c) (b := d))
      (blockWordTensors_subset hv)
    rw [mul_assoc]
    refine mem_of_congr (by exact le_sup_right) (Congr.mul_left (S := presentation R P) hE hs) ?_
    rw [← mul_assoc]
    refine circle_sandwich_mem t m ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := hv
    obtain ⟨p', hp', q', hq', rfl⟩ := hw
    refine mem_of_congr (by exact le_sup_right) ?_ (word_sandwich_mem
      ⟨p * p', mul_mem hp hp', q * q', mul_mem hq hq', rfl⟩)
    refine (Congr.of_eq (S := presentation R P) ?_).trans ((Congr.mul_left (S := presentation R P)
      blockIdempotent_mem
      (blockTensor_mul p.2 p'.2 q.2 q'.2)).mul_right blockIdempotent_mem)
    simp only [mul_assoc]
  · exact cap_sandwich_mem (by push_cast at hlam ⊢; linarith) hv hw
  · exact cup_sandwich_mem hlam hv hw

/-- The identity is a combination of idempotents between words on the blocks. -/
lemma one_mem_span_blockIdempotent (lam : X) (s : SignedIndex I) (a b : ℕ) :
    (1 : (quiver R).DiagramAlgebra k) ∈ Submodule.span k
      {z | ∃ u ∈ blockWordTensors R P s a b, ∃ v ∈ blockWordTensors R P s a b,
        z = u * blockIdempotent k R s a b * v} ⊔
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b) := by
  rw [← blockTensor_one (s := s) (a := a) (b := b)]
  refine blockTensor_mem_of_mem_sup (one_mem_span_strandLongest R P _ s a)
    (one_mem_span_strandLongest R P lam s.swap b)
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by rintro _ ⟨z, -, rfl⟩; exact z.2) (by exact
      le_sup_right) ?_
  rintro _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩ _ ⟨_, ⟨u', hu', v', hv', rfl⟩, rfl⟩
  simp only [MulMemClass.coe_mul]
  rw [← MulMemClass.coe_mul _ (strandLongest R P s a a),
    ← MulMemClass.coe_mul _ (strandLongest R P s.swap b b), coe_strandLongest_mul_strandStair,
    coe_strandLongest_mul_strandStair]
  refine mem_of_congr (by exact le_sup_right) ?_ (Submodule.mem_sup_left (Submodule.subset_span
    ⟨_, ⟨u, hu, u', hu', rfl⟩, _, ⟨v, hv, v', hv', rfl⟩, rfl⟩))
  refine Congr.symm (((blockTensor_mul u.2 (dividedIdempotentDiagram_mem_diagrams _ _) u'.2
    (dividedIdempotentDiagram_mem_diagrams _ _)).mul_right (blockTensor_mem v.2 v'.2)).trans
      (blockTensor_mul (mul_mem_diagrams u.2 (dividedIdempotentDiagram_mem_diagrams _ _)) v.2
        (mul_mem_diagrams u'.2 (dividedIdempotentDiagram_mem_diagrams _ _)) v'.2))

/-- Moves keep the difference of the blocks. -/
lemma Factors.sub_eq (h : Factors k R s a b c d g) : (c : ℤ) - d = (a : ℤ) - b := by
  induction h with
  | one => rfl
  | cons _ he ih => cases he <;> push_cast at * <;> linarith

/-- A composite of moves between idempotents is positive. -/
lemma Factors.sandwich_mem (h : Factors k R s a b c d g)
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a) :
    ∀ p ∈ blockWordTensors R P s c d,
      blockIdempotent k R s a b * g * (p * blockIdempotent k R s c d) ∈
        blockPositive R P lam s a b c d := by
  induction h with
  | one =>
    intro p hp
    simpa [mul_assoc] using word_sandwich_mem (lam := lam) hp
  | @cons c d c' d' g e hg he ih =>
    intro p hp
    have hlam' : s.sign * R.coroot s.index lam ≤ (d : ℤ) - c := by
      have := hg.sub_eq; linarith
    have hX := mul_mem_diagrams (blockIdempotent_mem (k := k) (R := R) (s := s) (a := a) (b := b))
      hg.mem_diagrams
    have hY := mul_mem_diagrams he.mem_diagrams (mul_mem_diagrams (blockWordTensors_subset hp)
      (blockIdempotent_mem (k := k) (R := R) (s := s) (a := c') (b := d')))
    have key : blockIdempotent k R s a b * g * 1 * (e * (p * blockIdempotent k R s c' d')) ∈
        blockPositive R P lam s a b c' d' := by
      refine mul_mul_mem_of_mem_sup (one_mem_span_blockIdempotent lam s c d) hX hY
        (by exact le_sup_right) ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      refine mem_of_congr (by exact le_sup_right) ?_
        (mul_mem_blockPositive (ih u hu) (he.sandwich_mem hlam' hv hp))
      refine (((Congr.mul_left (S := presentation R P) hX
        ((Congr.mul_left (S := presentation R P) (blockWordTensors_subset hu)
          (blockIdempotent_mul_self R P lam s c d).symm).mul_right
            (blockWordTensors_subset hv))).mul_right hY).trans
              (Congr.of_eq (S := presentation R P) ?_))
      simp only [mul_assoc]
    rw [mul_one] at key
    rwa [← mul_assoc (blockIdempotent k R s a b) g e, mul_assoc _ e]

/-- A diagram between the idempotents is a combination of diagrams of degree above the gap of the
shifts and of the idempotent. -/
theorem sandwich_mem_blockPositive [P.IsCyclic]
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hg : g ∈ (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d)) :
    blockIdempotent k R s a b * g * blockIdempotent k R s c d ∈
      blockPositive R P lam s a b c d := by
  refine factored_le (M := (blockPositive R P lam s a b c d).comap
    ((LinearMap.mulRight k (blockIdempotent k R s c d)).comp
      (LinearMap.mulLeft k (blockIdempotent k R s a b)))) (fun g hg => ?_)
    (fun r hr => Submodule.mem_sup_right (mul_mem_relations_right (S := presentation R P)
      (mul_mem_relations_left (S := presentation R P) blockIdempotent_mem hr) blockIdempotent_mem))
    (diagrams_le_factored R P lam s a b c d hg)
  simpa using hg.sandwich_mem (P := P) hlam 1 one_mem_blockWordTensors

/-- A diagram of degree at most the gap of the shifts between the idempotents vanishes, unless
both pairs of blocks agree and the degree is the gap. -/
theorem sandwich_mem_relations [P.IsCyclic] {n : ℤ}
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hg : g ∈ (quiver R).homogeneousDiagrams k lam (twoBlock s a b) (twoBlock s c d) n)
    (hn : n ≤ shiftGap D s a b c d) (h : a ≠ c ∨ b ≠ d ∨ n < shiftGap D s a b c d) :
    blockIdempotent k R s a b * g * blockIdempotent k R s c d ∈
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s c d) := by
  have hE := mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (blockIdempotent_mem_homogeneous (k := k) (s := s) (a := a) (b := b)) hg rfl)
    (blockIdempotent_mem_homogeneous (k := k) (s := s) (a := c) (b := d))
    (show (0 + n) + 0 = n by omega)
  have hS := mem_map_homogeneousPart_sup_relations (S := presentation R P) relation_homogeneous
    (Submodule.span k (positiveSet k R lam s a b c d)) hE
    (sandwich_mem_blockPositive (P := P) hlam (homogeneousDiagrams_le _ _ _ _ hg))
  refine SetLike.le_def.1 (sup_le ((Submodule.map_span_le _ _ _).2 ?_) le_rfl) hS
  rintro f (⟨j, hj, hf⟩ | ⟨rfl, rfl, rfl⟩)
  · rw [homogeneousPart_of_mem hf, if_neg (by omega)]
    exact zero_mem _
  · have h0 : shiftGap D s a b a b = 0 := by simp [shiftGap]
    rw [homogeneousPart_of_mem (blockIdempotent_mem_homogeneous (lam := lam)), if_neg]
    · exact zero_mem _
    · simp at h; omega

/-- Between an idempotent and itself a diagram of degree zero is a multiple of it. -/
theorem exists_sandwich_congr_smul [P.IsCyclic]
    (hlam : s.sign * R.coroot s.index lam ≤ (b : ℤ) - a)
    (hg : g ∈ (quiver R).homogeneousDiagrams k lam (twoBlock s a b) (twoBlock s a b) 0) :
    ∃ x : k, (presentation R P).Congr lam (twoBlock s a b) (twoBlock s a b)
      (blockIdempotent k R s a b * g * blockIdempotent k R s a b)
      (x • blockIdempotent k R s a b) := by
  have h0 : shiftGap D s a b a b = 0 := by simp [shiftGap]
  have hE := mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (blockIdempotent_mem_homogeneous (k := k) (s := s) (a := a) (b := b)) hg rfl)
    (blockIdempotent_mem_homogeneous (k := k) (s := s) (a := a) (b := b))
    (show (0 + 0 : ℤ) + 0 = 0 by omega)
  have hS := mem_map_homogeneousPart_sup_relations (S := presentation R P) relation_homogeneous
    (Submodule.span k (positiveSet k R lam s a b a b)) hE
    (sandwich_mem_blockPositive (P := P) hlam (homogeneousDiagrams_le _ _ _ _ hg))
  have := SetLike.le_def.1 (sup_le (c := Submodule.span k {blockIdempotent k R s a b} ⊔
      (presentation R P).relations lam (twoBlock s a b) (twoBlock s a b))
    ((Submodule.map_span_le _ _ _).2 ?_) le_sup_right) hS
  · obtain ⟨f, hf, r, hr, hfr⟩ := Submodule.mem_sup.1 this
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact ⟨x, by rw [Congr, ← hfr, add_sub_cancel_left]; exact hr⟩
  rintro f (⟨j, hj, hf⟩ | ⟨-, -, rfl⟩)
  · rw [homogeneousPart_of_mem hf, if_neg (by omega)]
    exact zero_mem _
  · rw [homogeneousPart_of_mem (blockIdempotent_mem_homogeneous (lam := lam)), if_pos rfl]
    exact Submodule.mem_sup_left (Submodule.subset_span rfl)

end CategorifiedQuantumGroup

end Canon

end
