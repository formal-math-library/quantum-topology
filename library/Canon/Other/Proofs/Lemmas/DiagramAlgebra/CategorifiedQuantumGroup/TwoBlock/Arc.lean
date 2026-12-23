import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.BlockTensor

/-!
# An arc between two blocks of strands between longest words

A cap or a cup where two blocks of strands meet, with monomials and longest words on both sides,
has high degree: the longest words on the strands and on all but one of them absorb the monomials
of low degree.

## Main statements

* `Canon.CategorifiedQuantumGroup.longest_cap_longest_mem`,
  `Canon.CategorifiedQuantumGroup.longest_cup_longest_mem`: the bounds.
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

/-! ### One block -/

variable (R P) in
/-- Monomials on the strands multiply by adding exponents. -/
lemma strandMonomial_mul (lam : X) (s : SignedIndex I) (m : ℕ) (e e' : ℕ → ℕ) :
    (presentation R P).Congr lam (List.replicate m s) (List.replicate m s)
      ((strandMonomial R P s m e * strandMonomial R P s m e' :
        (presentation R P).endDiagrams (List.replicate m s)) : (quiver R).DiagramAlgebra k)
      (strandMonomial R P s m (e + e') : (presentation R P).endDiagrams (List.replicate m s)) := by
  refine (toEndRing_eq_iff (S := presentation R P)).1 ?_
  simp only [map_mul, strandMonomial, map_dotMonomial]
  exact (nilHeckeRelations_strand R P lam s m).dotMonomial_mul e e' le_rfl

/-- Between the idempotent on both sides, a word is the idempotent or of positive degree. -/
lemma idempotent_word_idempotent_mem {p : (presentation R P).endDiagrams (List.replicate m s)}
    (hp : p ∈ strandWords R P s m) :
    dividedIdempotentDiagram k R s m * (p : (quiver R).DiagramAlgebra k) *
        dividedIdempotentDiagram k R s m ∈
      Submodule.span k ({f | ∃ j, (1 : ℤ) ≤ j ∧ f ∈ (quiver R).homogeneousDiagrams k lam
          (List.replicate m s) (List.replicate m s) j} ∪ {dividedIdempotentDiagram k R s m}) ⊔
        (presentation R P).relations lam (List.replicate m s) (List.replicate m s) := by
  set L := strandLongest R P s m m with hL
  set S := strandStair R P s m with hS
  set M := Submodule.span k ({f | ∃ j, (1 : ℤ) ≤ j ∧ f ∈ (quiver R).homogeneousDiagrams k lam
          (List.replicate m s) (List.replicate m s) j} ∪ {dividedIdempotentDiagram k R s m}) ⊔
        (presentation R P).relations lam (List.replicate m s) (List.replicate m s)
  have h := strandLongest_mul_mem R P lam (s := s)
    (mul_mem strandStair_mem_strandWords hp)
  have hLS : (((L * S : (presentation R P).endDiagrams (List.replicate m s))) :
      (quiver R).DiagramAlgebra k) = dividedIdempotentDiagram k R s m :=
    coe_strandLongest_mul_strandStair
  rw [show dividedIdempotentDiagram k R s m * (p : (quiver R).DiagramAlgebra k) *
      dividedIdempotentDiagram k R s m =
      ((L * (S * p) : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) *
      ((L * S : (presentation R P).endDiagrams (List.replicate m s)) :
        (quiver R).DiagramAlgebra k) by
    rw [← hLS]; simp only [MulMemClass.coe_mul, mul_assoc]]
  refine mul_mem_of_mem_sup h (SB := {((L * S : (presentation R P).endDiagrams _) :
    (quiver R).DiagramAlgebra k)}) (Submodule.mem_sup_left (Submodule.subset_span rfl)) ?_ ?_
    (by exact le_sup_right) ?_
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro _ rfl
    exact (L * S).2
  rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩ _ rfl
  by_cases he : ∑ j ∈ Finset.range m, e j ≤ m.choose 2
  · obtain ⟨c, hc, -⟩ := exists_strandSandwich R P lam s m e he
    refine mem_of_congr (by exact le_sup_right) ((Congr.of_eq (S := presentation R P) ?_).trans
      (hc.mul_right S.2)) ?_
    · simp only [MulMemClass.coe_mul, mul_assoc, hL]
    · rw [SetLike.val_smul_of_tower, smul_mul_assoc, ← MulMemClass.coe_mul, ← hL, hLS]
      exact zsmul_mem (show dividedIdempotentDiagram k R s m ∈ M from
        Submodule.mem_sup_left (Submodule.subset_span (Or.inr rfl))) c
  · refine Submodule.mem_sup_left (Submodule.subset_span (Or.inl
      ⟨D.dot s.index s.index * ((∑ j ∈ Finset.range m, e j : ℕ) - (m.choose 2 : ℕ) : ℤ), ?_, ?_⟩))
    · have := D.d_pos s.index
      rw [D.dot_self]
      have h1 : (1 : ℤ) ≤ ((∑ j ∈ Finset.range m, e j : ℕ) : ℤ) - (m.choose 2 : ℕ) := by omega
      exact le_trans h1 (le_mul_of_one_le_left (by omega) (by omega))
    · simp only [MulMemClass.coe_mul, hL, hS]
      refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (strandLongest_mem_homogeneous m) (strandMonomial_mem_homogeneous e) rfl)
        (mul_mem_homogeneousDiagrams (strandLongest_mem_homogeneous m)
          strandStair_mem_homogeneous rfl) ?_
      push_cast
      ring

/-- The degree bound for monomials between longest words one strand apart. -/
lemma sandwich_succ_mem_atLeast (e : ℕ → ℕ) :
    let L := strandLongest R P s (m + 1) (m + 1)
    let M := strandMonomial R P s (m + 1) e
    let first := strandLongest R P s (m + 1) m
    let last := longestWord (fun p => strandTau R P s (m + 1) (p + 1)) m
    let Z := fun a : (presentation R P).endDiagrams (List.replicate (m + 1) s) =>
      (a : (quiver R).DiagramAlgebra k) ∈ atLeast R P lam (List.replicate (m + 1) s)
        (List.replicate (m + 1) s) (-D.dot s.index s.index * (m + 1).choose 2)
    Z (L * M * first) ∧ Z (first * M * L) ∧ Z (L * M * last) ∧ Z (last * M * L) := by
  intro L M first last Z
  obtain ⟨hfirst, hlast⟩ := strandSandwich_succ R P lam s m e
  have hd : 0 ≤ D.dot s.index s.index := by rw [D.dot_self]; positivity
  have hzero : ∀ z : (presentation R P).endDiagrams (List.replicate (m + 1) s),
      (presentation R P).Congr lam (List.replicate (m + 1) s) (List.replicate (m + 1) s)
        (z : (quiver R).DiagramAlgebra k) 0 → Z z := fun z hz =>
    Submodule.mem_sup_right (by simpa [Congr] using hz)
  have hlastm : (last : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam
      (List.replicate (m + 1) s) (List.replicate (m + 1) s)
      (-D.dot s.index s.index * m.choose 2) := by
    show ((presentation R P).endDiagrams _).val.toRingHom last ∈ _
    rw [map_longestWord]
    exact longestWord_mem_homogeneousDiagrams (R := R)
      (t := fun p => strandCrossing k R s (m + 1) (p + 1)) (δ := D.dot s.index s.index)
      (fun p => strandCrossing_mem_homogeneousDiagrams (k := k) lam s (m + 1) (p + 1)) m
  have key : ∀ o : (presentation R P).endDiagrams (List.replicate (m + 1) s),
      (o : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam
        (List.replicate (m + 1) s) (List.replicate (m + 1) s)
        (-D.dot s.index s.index * m.choose 2) →
      ∀ n : ℕ, n ≤ ∑ j ∈ Finset.range (m + 1), e j → m.choose 2 ≤ n →
        Z (L * M * o) ∧ Z (o * M * L) := by
    intro o ho n hn hle
    have hle' : ((m.choose 2 : ℕ) : ℤ) ≤ ((∑ j ∈ Finset.range (m + 1), e j : ℕ) : ℤ) := by
      exact_mod_cast hle.trans hn
    refine ⟨mem_atLeast ?_ (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
        (strandLongest_mem_homogeneous (m + 1)) (strandMonomial_mem_homogeneous e) rfl) ho rfl),
      mem_atLeast ?_ (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams ho
        (strandMonomial_mem_homogeneous e) rfl) (strandLongest_mem_homogeneous (m + 1)) rfl)⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left hle' hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    [by_cases he : ∑ j ∈ Finset.range m, e j < m.choose 2;
     by_cases he : ∑ j ∈ Finset.range m, e j < m.choose 2;
     by_cases he : ∑ j ∈ Finset.range m, e (j + 1) < m.choose 2;
     by_cases he : ∑ j ∈ Finset.range m, e (j + 1) < m.choose 2]
  · exact hzero _ (hfirst he).1
  · exact (key first (strandLongest_mem_homogeneous m) _
      (Finset.sum_le_sum_of_subset (by simp)) (not_lt.1 he)).1
  · exact hzero _ (hfirst he).2
  · exact (key first (strandLongest_mem_homogeneous m) _
      (Finset.sum_le_sum_of_subset (by simp)) (not_lt.1 he)).2
  · exact hzero _ (hlast he).1
  · refine (key last hlastm _ ?_ (not_lt.1 he)).1
    rw [Finset.sum_range_succ' e m]; exact Nat.le_add_right _ _
  · exact hzero _ (hlast he).2
  · refine (key last hlastm _ ?_ (not_lt.1 he)).2
    rw [Finset.sum_range_succ' e m]; exact Nat.le_add_right _ _

/-- A crossing among `m` strands with one more strand to its right. -/
lemma whisker_right_strandCrossing {i : ℕ} (hi : i + 1 < m) :
    (quiver R).whisker k [] [s] (strandCrossing k R s m i) = strandCrossing k R s (m + 1) i := by
  have e : List.replicate (m - 2 - i) s ++ [s] = List.replicate (m + 1 - 2 - i) s := by
    rw [← List.replicate_succ']; congr 1; omega
  cases s <;> simp [strandCrossing, hi, show i + 1 < m + 1 by omega, whisker_slice, e]

/-- A crossing among `m` strands with one more strand to its left. -/
lemma whisker_left_strandCrossing {i : ℕ} (hi : i + 1 < m) :
    (quiver R).whisker k [s] [] (strandCrossing k R s m i) =
      strandCrossing k R s (m + 1) (i + 1) := by
  have e : m - 1 - (i + 1) = m - 2 - i := by omega
  cases s <;>
    simp [strandCrossing, hi, show i + 1 + 1 < m + 1 by omega, whisker_slice, e,
      List.replicate_succ]

/-- A dot among `m` strands with one more strand to its right. -/
lemma whisker_right_strandDot {i : ℕ} (hi : i < m) :
    (quiver R).whisker k [] [s] (strandDot k R s m i) = strandDot k R s (m + 1) i := by
  have e : List.replicate (m - 1 - i) s ++ [s] = List.replicate (m + 1 - 1 - i) s := by
    rw [← List.replicate_succ']; congr 1; omega
  simp only [Nat.add_sub_cancel] at e
  simp [strandDot, hi, show i < m + 1 by omega, whisker_slice, e]

/-- A dot among `m` strands with one more strand to its left. -/
lemma whisker_left_strandDot {i : ℕ} (hi : i < m) :
    (quiver R).whisker k [s] [] (strandDot k R s m i) = strandDot k R s (m + 1) (i + 1) := by
  have e : m - (i + 1) = m - 1 - i := by omega
  simp [strandDot, hi, whisker_slice, e, List.replicate_succ]

/-- A monomial and the longest word with one more strand to the right. -/
lemma whisker_right_monomial_longest (e : ℕ → ℕ) :
    ∃ e', (quiver R).whisker k [] [s]
        (strandMonomial R P s m e : (presentation R P).endDiagrams (List.replicate m s)) =
        ((strandMonomial R P s (m + 1) e' :
          (presentation R P).endDiagrams (List.replicate (m + 1) s)) :
            (quiver R).DiagramAlgebra k) ∧
      (quiver R).whisker k [] [s]
        (strandLongest R P s m m : (presentation R P).endDiagrams (List.replicate m s)) =
        ((strandLongest R P s (m + 1) m :
          (presentation R P).endDiagrams (List.replicate (m + 1) s)) :
            (quiver R).DiagramAlgebra k) := by
  refine ⟨fun j => if j < m then e j else 0, ?_, ?_⟩
  · show ((quiver R).whisker k [] [s]).toRingHom
      (((presentation R P).endDiagrams _).val.toRingHom (dotMonomial (strandY R P s m) m e)) =
      ((presentation R P).endDiagrams _).val.toRingHom
        (dotMonomial (strandY R P s (m + 1)) (m + 1) _)
    rw [map_dotMonomial, map_dotMonomial, map_dotMonomial, dotMonomial, if_neg (lt_irrefl m),
      pow_zero, mul_one]
    refine dotMonomial_ext (fun j hj => ?_) (fun j hj => by simp [hj])
    exact whisker_right_strandDot hj
  · show ((quiver R).whisker k [] [s]).toRingHom
      (((presentation R P).endDiagrams _).val.toRingHom (longestWord (strandTau R P s m) m)) =
      ((presentation R P).endDiagrams _).val.toRingHom (longestWord (strandTau R P s (m + 1)) m)
    rw [map_longestWord, map_longestWord, map_longestWord]
    exact longestWord_congr fun i hi => whisker_right_strandCrossing hi

/-- A monomial and the longest word with one more strand to the left. -/
lemma whisker_left_monomial_longest (e : ℕ → ℕ) :
    ∃ e', (quiver R).whisker k [s] []
        (strandMonomial R P s m e : (presentation R P).endDiagrams (List.replicate m s)) =
        ((strandMonomial R P s (m + 1) e' :
          (presentation R P).endDiagrams (List.replicate (m + 1) s)) :
            (quiver R).DiagramAlgebra k) ∧
      (quiver R).whisker k [s] []
        (strandLongest R P s m m : (presentation R P).endDiagrams (List.replicate m s)) =
        ((longestWord (fun p => strandTau R P s (m + 1) (p + 1)) m :
          (presentation R P).endDiagrams (List.replicate (m + 1) s)) :
            (quiver R).DiagramAlgebra k) := by
  refine ⟨fun j => if j = 0 then 0 else e (j - 1), ?_, ?_⟩
  · show ((quiver R).whisker k [s] []).toRingHom
      (((presentation R P).endDiagrams _).val.toRingHom (dotMonomial (strandY R P s m) m e)) =
      ((presentation R P).endDiagrams _).val.toRingHom
        (dotMonomial (strandY R P s (m + 1)) (m + 1) _)
    rw [map_dotMonomial, map_dotMonomial, map_dotMonomial, NilHeckeRelations.dotMonomial_succ',
      if_pos rfl, pow_zero, one_mul]
    refine dotMonomial_ext (fun j hj => ?_) (fun j hj => by simp)
    exact whisker_left_strandDot hj
  · show ((quiver R).whisker k [s] []).toRingHom
      (((presentation R P).endDiagrams _).val.toRingHom (longestWord (strandTau R P s m) m)) =
      ((presentation R P).endDiagrams _).val.toRingHom
        (longestWord (fun p => strandTau R P s (m + 1) (p + 1)) m)
    rw [map_longestWord, map_longestWord, map_longestWord]
    exact longestWord_congr fun i hi => whisker_left_strandCrossing hi

/-! ### Moves between the blocks -/

lemma index_swap (s : SignedIndex I) : s.swap.index = s.index := by cases s <;> rfl

lemma cap_slice_mem (s : SignedIndex I) (a b : ℕ) :
    (quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) ∈
      (quiver R).diagrams k (twoBlock s (a + 1) (b + 1)) (twoBlock s a b) :=
  slice_mem_diagrams_of_eq _ _ _
    (by simp [twoBlock, Generator.source, List.replicate_succ, ← replicate_append_singleton])
    (by simp [twoBlock, Generator.target])

lemma cup_slice_mem (s : SignedIndex I) (a b : ℕ) :
    (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s (a + 1) (b + 1)) :=
  slice_mem_diagrams_of_eq _ _ _
    (by simp [twoBlock, Generator.source])
    (by simp [twoBlock, Generator.target, List.replicate_succ, ← replicate_append_singleton])

/-- The cap between the blocks with diagrams moved below it. -/
lemma cap_mul_blockTensor
    (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap)) :
    (presentation R P).Congr lam (twoBlock s (a + 1) (b + 1)) (twoBlock s a b)
      ((quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) *
        blockTensor k R s a b A B)
      (blockTensor k R s (a + 1) (b + 1) ((quiver R).whisker k [] [s] A)
          ((quiver R).whisker k [s.swap] [] B) *
        (quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap)) := by
  have hC := generator_mem_diagrams (R := R) (k := k) [] (Generator.cap s) []
  have ea : List.replicate a s ++ [s] = List.replicate (a + 1) s := by
    rw [← List.replicate_succ']
  have eb : s.swap :: List.replicate b s.swap = List.replicate (b + 1) s.swap := by
    rw [List.replicate_succ]
  have e1 : twoBlock s (a + 1) (b + 1) =
      List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap := by
    simp [twoBlock, ← ea, ← eb]
  have h₁ : (presentation R P).Congr lam
      (List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap) (twoBlock s a b)
      ((quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) *
        (quiver R).whisker k [] (List.replicate b s.swap) A)
      ((quiver R).whisker k [] (s :: List.replicate (b + 1) s.swap) A *
        (quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap)) := by
    simpa [twoBlock, whisker_slice, ← eb, Generator.source, Generator.target] using
      (slide (S := presentation R P) (lam := lam) (u := []) (m := [])
        (v := List.replicate b s.swap) hA hC).symm
  have h₂ : (presentation R P).Congr lam
      (List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap) (twoBlock s a b)
      ((quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) *
        (quiver R).whisker k (List.replicate a s) [] B)
      ((quiver R).whisker k (List.replicate a s ++ [s, s.swap]) [] B *
        (quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap)) := by
    simpa [twoBlock, whisker_slice, Generator.source, Generator.target] using
      slide (S := presentation R P) (lam := lam) (u := List.replicate a s) (m := []) (v := [])
        hC hB
  have hwA : (quiver R).whisker k [] (s :: List.replicate (b + 1) s.swap) A ∈
      (quiver R).diagrams k (twoBlock s (a + 1) (b + 1)) (twoBlock s (a + 1) (b + 1)) := by
    simpa [e1, ← eb] using whisker_mem_diagrams [] (s :: List.replicate (b + 1) s.swap) hA
  have hwB : (quiver R).whisker k (List.replicate a s) [] B ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) := by
    simpa [twoBlock] using whisker_mem_diagrams (List.replicate a s) [] hB
  rw [← e1] at h₁ h₂
  refine (Congr.of_eq (S := presentation R P) ?_).trans ((h₁.mul_right hwB).trans ((Congr.of_eq (S
    := presentation R P) (mul_assoc _ _ _)).trans
    ((Congr.mul_left (S := presentation R P) hwA h₂).trans (Congr.of_eq (S := presentation R P)
      ?_))))
  · simp only [blockTensor_apply, mul_assoc]
  · simp only [blockTensor_apply, whisker_whisker, List.append_nil,
      List.singleton_append, ← ea, List.append_assoc, mul_assoc]

/-- The cup between the blocks with diagrams moved above it. -/
lemma blockTensor_mul_cup
    (hA : A ∈ (quiver R).diagrams k (List.replicate a s) (List.replicate a s))
    (hB : B ∈ (quiver R).diagrams k (List.replicate b s.swap) (List.replicate b s.swap)) :
    (presentation R P).Congr lam (twoBlock s a b) (twoBlock s (a + 1) (b + 1))
      (blockTensor k R s a b A B *
        (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap))
      ((quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) *
        blockTensor k R s (a + 1) (b + 1) ((quiver R).whisker k [] [s] A)
          ((quiver R).whisker k [s.swap] [] B)) := by
  have hC := generator_mem_diagrams (R := R) (k := k) [] (Generator.cup s) []
  have ea : List.replicate a s ++ [s] = List.replicate (a + 1) s := by
    rw [← List.replicate_succ']
  have eb : s.swap :: List.replicate b s.swap = List.replicate (b + 1) s.swap := by
    rw [List.replicate_succ]
  have e1 : twoBlock s (a + 1) (b + 1) =
      List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap := by
    simp [twoBlock, ← ea, ← eb]
  have h₁ : (presentation R P).Congr lam (twoBlock s a b)
      (List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap)
      ((quiver R).whisker k [] (List.replicate b s.swap) A *
        (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap))
      ((quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) *
        (quiver R).whisker k [] (s :: List.replicate (b + 1) s.swap) A) := by
    simpa [twoBlock, whisker_slice, ← eb, Generator.source, Generator.target] using
      slide (S := presentation R P) (lam := lam) (u := []) (m := [])
        (v := List.replicate b s.swap) hA hC
  have h₂ : (presentation R P).Congr lam (twoBlock s a b)
      (List.replicate a s ++ [s, s.swap] ++ List.replicate b s.swap)
      ((quiver R).whisker k (List.replicate a s) [] B *
        (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap))
      ((quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) *
        (quiver R).whisker k (List.replicate a s ++ [s, s.swap]) [] B) := by
    simpa [twoBlock, whisker_slice, Generator.source, Generator.target] using
      (slide (S := presentation R P) (lam := lam) (u := List.replicate a s) (m := []) (v := [])
        hC hB).symm
  have hwA : (quiver R).whisker k [] (List.replicate b s.swap) A ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b) := by
    simpa [twoBlock] using whisker_mem_diagrams [] (List.replicate b s.swap) hA
  have hwB : (quiver R).whisker k (List.replicate a s ++ [s, s.swap]) [] B ∈
      (quiver R).diagrams k (twoBlock s (a + 1) (b + 1)) (twoBlock s (a + 1) (b + 1)) := by
    simpa [e1] using whisker_mem_diagrams (List.replicate a s ++ [s, s.swap]) [] hB
  rw [← e1] at h₁ h₂
  refine (Congr.of_eq (S := presentation R P) ?_).trans ((Congr.mul_left (S := presentation R P)
    hwA h₂).trans
    ((Congr.of_eq (S := presentation R P) (mul_assoc _ _ _).symm).trans ((h₁.mul_right hwB).trans
      (Congr.of_eq (S := presentation R P) ?_))))
  · simp only [blockTensor_apply, mul_assoc]
  · simp only [blockTensor_apply, whisker_whisker, List.append_nil,
      List.singleton_append, ← ea, List.append_assoc, mul_assoc]

/-- Longest words on both blocks, monomials and a cap have high degree. -/
lemma longest_cap_longest_mem (e e' g g' : ℕ → ℕ) :
    blockTensor k R s (a + 1) (b + 1)
        (strandLongest R P s (a + 1) (a + 1) * strandMonomial R P s (a + 1) e :
          (presentation R P).endDiagrams (List.replicate (a + 1) s))
        (strandLongest R P s.swap (b + 1) (b + 1) * strandMonomial R P s.swap (b + 1) e' :
          (presentation R P).endDiagrams (List.replicate (b + 1) s.swap)) *
      ((quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap) *
        blockTensor k R s a b
          (strandMonomial R P s a g * strandLongest R P s a a :
            (presentation R P).endDiagrams (List.replicate a s))
          (strandMonomial R P s.swap b g' * strandLongest R P s.swap b b :
            (presentation R P).endDiagrams (List.replicate b s.swap))) ∈
      atLeast R P lam (twoBlock s (a + 1) (b + 1)) (twoBlock s a b)
        (-(2 * D.d s.index : ℤ) * ((a + 1).choose 2 + (b + 1).choose 2) +
          Generator.degree R (lam + R.seqWeight (List.replicate b s.swap)) (Generator.cap s)) := by
  obtain ⟨f, hf, hfL⟩ := whisker_right_monomial_longest (R := R) (P := P) (s := s) (m := a) g
  obtain ⟨f', hf', hfL'⟩ :=
    whisker_left_monomial_longest (R := R) (P := P) (s := s.swap) (m := b) g'
  set L := strandLongest R P s (a + 1) (a + 1)
  set L' := strandLongest R P s.swap (b + 1) (b + 1)
  set first := strandLongest R P s (a + 1) a
  set last := longestWord (fun p => strandTau R P s.swap (b + 1) (p + 1)) b
  have hA := (strandMonomial R P s a g * strandLongest R P s a a).2
  have hB := (strandMonomial R P s.swap b g' * strandLongest R P s.swap b b).2
  have hA' := (strandMonomial R P s (a + 1) f * first).2
  have hB' := (strandMonomial R P s.swap (b + 1) f' * last).2
  have hu : (quiver R).whisker k [] [s]
      ((strandMonomial R P s a g * strandLongest R P s a a :
        (presentation R P).endDiagrams (List.replicate a s)) : (quiver R).DiagramAlgebra k) =
      ((strandMonomial R P s (a + 1) f * first :
        (presentation R P).endDiagrams (List.replicate (a + 1) s)) :
          (quiver R).DiagramAlgebra k) := by
    simp only [MulMemClass.coe_mul, map_mul, hf, hfL]
  have hu' : (quiver R).whisker k [s.swap] []
      ((strandMonomial R P s.swap b g' * strandLongest R P s.swap b b :
        (presentation R P).endDiagrams (List.replicate b s.swap)) : (quiver R).DiagramAlgebra k) =
      ((strandMonomial R P s.swap (b + 1) f' * last :
        (presentation R P).endDiagrams (List.replicate (b + 1) s.swap)) :
          (quiver R).DiagramAlgebra k) := by
    simp only [MulMemClass.coe_mul, map_mul, hf', hfL']
  have hmove := cap_mul_blockTensor (P := P) (lam := lam) hA hB
  rw [hu, hu'] at hmove
  have hX := blockTensor_mem (L * strandMonomial R P s (a + 1) e).2
    (L' * strandMonomial R P s.swap (b + 1) e').2
  have hjoin := (blockTensor_mul (P := P) (lam := lam)
    (L * strandMonomial R P s (a + 1) e).2 hA'
    (L' * strandMonomial R P s.swap (b + 1) e').2 hB').mul_right (cap_slice_mem s a b)
  refine mem_of_congr (by exact le_sup_right)
    ((Congr.mul_left (S := presentation R P) hX hmove).trans ((Congr.of_eq (S := presentation R P)
      (mul_assoc _ _ _).symm).trans hjoin)) ?_
  have hcap : (quiver R).slice k (List.replicate a s) (Generator.cap s)
      (List.replicate b s.swap) ∈ atLeast R P lam (twoBlock s (a + 1) (b + 1)) (twoBlock s a b)
        (Generator.degree R (lam + R.seqWeight (List.replicate b s.swap)) (Generator.cap s)) :=
    mem_atLeast le_rfl (slice_mem_homogeneous _ _ _
      (by simp [twoBlock, Generator.source, List.replicate_succ, ← replicate_append_singleton])
      (by simp [twoBlock, Generator.target]) rfl)
  refine mul_mem_atLeast le_rfl (blockTensor_mem_atLeast (p := -(2 * D.d s.index : ℤ) * (a +
    1).choose 2)
    (q := -(2 * D.d s.index : ℤ) * (b + 1).choose 2) ?_ ?_ ?_) hcap
  · exact le_of_eq (by ring)
  · refine mem_of_congr (by exact le_sup_right) ?_
      (D.dot_self s.index ▸ (sandwich_succ_mem_atLeast (R := R) (P := P) (m := a) (e + f)).1)
    show (presentation R P).Congr _ _ _ ((L * strandMonomial R P s (a + 1) e) *
        (strandMonomial R P s (a + 1) f * first) :
          (presentation R P).endDiagrams (List.replicate (a + 1) s)).1 _
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (strandMonomial R P s (a + 1) e).1]
    exact Congr.mul_left (S := presentation R P) L.2 ((strandMonomial_mul R P _ s (a + 1) e
      f).mul_right first.2)
  · have h := (sandwich_succ_mem_atLeast (R := R) (P := P) (lam := lam) (s := s.swap) (m := b)
      (e' + f')).2.2.1
    rw [index_swap, D.dot_self] at h
    refine mem_of_congr (by exact le_sup_right) ?_ h
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (strandMonomial R P s.swap (b + 1) e').1]
    exact Congr.mul_left (S := presentation R P) L'.2
      ((strandMonomial_mul R P lam s.swap (b + 1) e' f').mul_right last.2)

/-- Longest words on both blocks, monomials and a cup have high degree. -/
lemma longest_cup_longest_mem (e e' g g' : ℕ → ℕ) :
    blockTensor k R s a b
        (strandLongest R P s a a * strandMonomial R P s a e :
          (presentation R P).endDiagrams (List.replicate a s))
        (strandLongest R P s.swap b b * strandMonomial R P s.swap b e' :
          (presentation R P).endDiagrams (List.replicate b s.swap)) *
      (quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap) *
      blockTensor k R s (a + 1) (b + 1)
        (strandMonomial R P s (a + 1) g * strandLongest R P s (a + 1) (a + 1) :
          (presentation R P).endDiagrams (List.replicate (a + 1) s))
        (strandMonomial R P s.swap (b + 1) g' * strandLongest R P s.swap (b + 1) (b + 1) :
          (presentation R P).endDiagrams (List.replicate (b + 1) s.swap)) ∈
      atLeast R P lam (twoBlock s a b) (twoBlock s (a + 1) (b + 1))
        (Generator.degree R (lam + R.seqWeight (List.replicate b s.swap)) (Generator.cup s) +
          -(2 * D.d s.index : ℤ) * ((a + 1).choose 2 + (b + 1).choose 2)) := by
  obtain ⟨f, hf, hfL⟩ := whisker_right_monomial_longest (R := R) (P := P) (s := s) (m := a) e
  obtain ⟨f', hf', hfL'⟩ :=
    whisker_left_monomial_longest (R := R) (P := P) (s := s.swap) (m := b) e'
  set L := strandLongest R P s (a + 1) (a + 1)
  set L' := strandLongest R P s.swap (b + 1) (b + 1)
  set first := strandLongest R P s (a + 1) a
  set last := longestWord (fun p => strandTau R P s.swap (b + 1) (p + 1)) b
  have hA := (strandLongest R P s a a * strandMonomial R P s a e).2
  have hB := (strandLongest R P s.swap b b * strandMonomial R P s.swap b e').2
  have hA' := (first * strandMonomial R P s (a + 1) f).2
  have hB' := (last * strandMonomial R P s.swap (b + 1) f').2
  have hu : (quiver R).whisker k [] [s]
      ((strandLongest R P s a a * strandMonomial R P s a e :
        (presentation R P).endDiagrams (List.replicate a s)) : (quiver R).DiagramAlgebra k) =
      ((first * strandMonomial R P s (a + 1) f :
        (presentation R P).endDiagrams (List.replicate (a + 1) s)) :
          (quiver R).DiagramAlgebra k) := by
    simp only [MulMemClass.coe_mul, map_mul, hf, hfL]
  have hu' : (quiver R).whisker k [s.swap] []
      ((strandLongest R P s.swap b b * strandMonomial R P s.swap b e' :
        (presentation R P).endDiagrams (List.replicate b s.swap)) : (quiver R).DiagramAlgebra k) =
      ((last * strandMonomial R P s.swap (b + 1) f' :
        (presentation R P).endDiagrams (List.replicate (b + 1) s.swap)) :
          (quiver R).DiagramAlgebra k) := by
    simp only [MulMemClass.coe_mul, map_mul, hf', hfL']
  have hmove := blockTensor_mul_cup (P := P) (lam := lam) hA hB
  rw [hu, hu'] at hmove
  have hX := blockTensor_mem (strandMonomial R P s (a + 1) g * L).2
    (strandMonomial R P s.swap (b + 1) g' * L').2
  have hjoin := Congr.mul_left (S := presentation R P) (cup_slice_mem (k := k) (R := R) s a b)
    (blockTensor_mul (P := P) (lam := lam) hA' (strandMonomial R P s (a + 1) g * L).2
      hB' (strandMonomial R P s.swap (b + 1) g' * L').2)
  refine mem_of_congr (by exact le_sup_right)
    ((hmove.mul_right hX).trans ((Congr.of_eq (S := presentation R P) (mul_assoc _ _ _)).trans
      hjoin)) ?_
  have hcup : (quiver R).slice k (List.replicate a s) (Generator.cup s)
      (List.replicate b s.swap) ∈ atLeast R P lam (twoBlock s a b) (twoBlock s (a + 1) (b + 1))
        (Generator.degree R (lam + R.seqWeight (List.replicate b s.swap)) (Generator.cup s)) :=
    mem_atLeast le_rfl (slice_mem_homogeneous _ _ _ (by simp [twoBlock, Generator.source])
      (by simp [twoBlock, Generator.target, List.replicate_succ, ← replicate_append_singleton]) rfl)
  refine mul_mem_atLeast le_rfl hcup (blockTensor_mem_atLeast (p := -(2 * D.d s.index : ℤ) * (a +
    1).choose 2)
    (q := -(2 * D.d s.index : ℤ) * (b + 1).choose 2) ?_ ?_ ?_)
  · exact le_of_eq (by ring)
  · refine mem_of_congr (by exact le_sup_right) ?_
      (D.dot_self s.index ▸ (sandwich_succ_mem_atLeast (R := R) (P := P) (m := a) (f + g)).2.1)
    show (presentation R P).Congr _ _ _ ((first * strandMonomial R P s (a + 1) f) *
        (strandMonomial R P s (a + 1) g * L) :
          (presentation R P).endDiagrams (List.replicate (a + 1) s)).1 _
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (strandMonomial R P s (a + 1) f).1]
    exact Congr.mul_left (S := presentation R P) first.2 ((strandMonomial_mul R P _ s (a + 1) f
      g).mul_right L.2)
  · have h := (sandwich_succ_mem_atLeast (R := R) (P := P) (lam := lam) (s := s.swap) (m := b)
      (f' + g')).2.2.2
    rw [index_swap, D.dot_self] at h
    refine mem_of_congr (by exact le_sup_right) ?_ h
    simp only [MulMemClass.coe_mul, mul_assoc]
    rw [← mul_assoc (strandMonomial R P s.swap (b + 1) f').1]
    exact Congr.mul_left (S := presentation R P) last.2
      ((strandMonomial_mul R P lam s.swap (b + 1) f' g').mul_right L'.2)

end CategorifiedQuantumGroup

end Canon

end
