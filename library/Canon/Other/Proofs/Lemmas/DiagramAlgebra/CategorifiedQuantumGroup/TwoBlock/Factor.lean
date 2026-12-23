import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Pieces

/-!
# Diagrams between two blocks of parallel strands

Between boundaries made of `a` strands `s` followed by `b` strands `-s` the elementary moves are:
a dot, a crossing of neighbours in one block, a circle at the right, and a cap or cup where the two
blocks meet. `factored` is the span, modulo the relations, of composites of these moves.

## Main definitions

* `Canon.CategorifiedQuantumGroup.twoBlock`: the boundary of two blocks.
* `Canon.CategorifiedQuantumGroup.factored`: the span of the composites of moves.

## Main results

* `Canon.CategorifiedQuantumGroup.whiskerLeft_mem_factored`,
  `whiskerRight_mem_factored`: a further strand outside the blocks keeps diagrams factored.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {s : SignedIndex I} {a b c d a' b' c' d' : ℕ}
  {g e : (quiver R).DiagramAlgebra k}

/-- The boundary of `a` strands `s` followed by `b` strands `-s`. -/
def twoBlock (s : SignedIndex I) (a b : ℕ) : SignedSequence I :=
  List.replicate a s ++ List.replicate b s.swap

variable (k R s) in
/-- The elementary moves between boundaries of two blocks. -/
inductive BlockStep : ℕ → ℕ → ℕ → ℕ → (quiver R).DiagramAlgebra k → Prop
  /-- A dot in the first block. -/
  | dotLeft {a b l r : ℕ} (h : l + 1 + r = a) : BlockStep a b a b
      (dotAt k R (List.replicate l s) s (List.replicate r s ++ List.replicate b s.swap))
  /-- A dot in the second block. -/
  | dotRight {a b l r : ℕ} (h : l + 1 + r = b) : BlockStep a b a b
      (dotAt k R (List.replicate a s ++ List.replicate l s.swap) s.swap (List.replicate r s.swap))
  /-- A crossing in the first block. -/
  | crossLeft {a b l r : ℕ} (h : l + 2 + r = a) : BlockStep a b a b
      ((quiver R).whisker k (List.replicate l s) (List.replicate r s ++ List.replicate b s.swap)
        (crossing k R s s))
  /-- A crossing in the second block. -/
  | crossRight {a b l r : ℕ} (h : l + 2 + r = b) : BlockStep a b a b
      ((quiver R).whisker k (List.replicate a s ++ List.replicate l s.swap)
        (List.replicate r s.swap) (crossing k R s.swap s.swap))
  /-- A circle at the right. -/
  | circle (a b : ℕ) (t : SignedIndex I) (m : ℕ) : BlockStep a b a b
      ((quiver R).whisker k (twoBlock s a b) [] (circle k R t m))
  /-- A cap joining the two blocks. -/
  | cap (a b : ℕ) : BlockStep (a + 1) (b + 1) a b
      ((quiver R).slice k (List.replicate a s) (Generator.cap s) (List.replicate b s.swap))
  /-- A cup between the two blocks. -/
  | cup (a b : ℕ) : BlockStep a b (a + 1) (b + 1)
      ((quiver R).slice k (List.replicate a s) (Generator.cup s) (List.replicate b s.swap))

variable (k R s) in
/-- Composites of elementary moves, the last one on top. -/
inductive Factors : ℕ → ℕ → ℕ → ℕ → (quiver R).DiagramAlgebra k → Prop
  /-- The empty composite. -/
  | one (a b : ℕ) : Factors a b a b 1
  /-- One more move on top. -/
  | cons {a b c d c' d' : ℕ} {g e : (quiver R).DiagramAlgebra k} (hg : Factors a b c d g)
      (he : BlockStep k R s c d c' d' e) : Factors a b c' d' (g * e)

variable (R P) in
/-- The span of the composites of moves from the blocks `a, b` to the blocks `c, d`, modulo the
relations. -/
def factored (lam : X) (s : SignedIndex I) (a b c d : ℕ) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {g | Factors k R s a b c d g} ⊔
    (presentation R P).relations lam (twoBlock s a b) (twoBlock s c d)

/-- Two empty blocks form the empty sequence. -/
lemma twoBlock_zero_zero : twoBlock s 0 0 = ([] : SignedSequence I) := rfl

/-- A further strand at the left lengthens the first block. -/
lemma cons_twoBlock (a b : ℕ) : s :: twoBlock s a b = twoBlock s (a + 1) b := rfl

/-- A further opposite strand at the right lengthens the second block. -/
lemma twoBlock_append_swap (a b : ℕ) : twoBlock s a b ++ [s.swap] = twoBlock s a (b + 1) := by
  simp [twoBlock, List.replicate_succ']

/-- The boundaries of an elementary move. -/
lemma BlockStep.mem_diagrams (h : BlockStep k R s a b c d e) :
    e ∈ (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) := by
  cases h with
  | @dotLeft a b l r h =>
    subst h
    refine slice_mem_diagrams_of_eq _ _ _ ?_ ?_ <;>
      simp [twoBlock, Generator.source, Generator.target, List.replicate_succ',
        ← List.replicate_append_replicate]
  | @dotRight a b l r h =>
    subst h
    refine slice_mem_diagrams_of_eq _ _ _ ?_ ?_ <;>
      simp [twoBlock, Generator.source, Generator.target, List.replicate_succ',
        ← List.replicate_append_replicate]
  | @crossLeft a b l r h =>
    subst h
    simpa [twoBlock, List.replicate_succ', ← List.replicate_append_replicate] using
      whisker_mem_diagrams (List.replicate l s) (List.replicate r s ++ List.replicate b s.swap)
        (crossing_mem (k := k) (R := R) s s)
  | @crossRight a b l r h =>
    subst h
    simpa [twoBlock, List.replicate_succ', ← List.replicate_append_replicate] using
      whisker_mem_diagrams (List.replicate a s ++ List.replicate l s.swap) (List.replicate r s.swap)
        (crossing_mem (k := k) (R := R) s.swap s.swap)
  | circle a b t m =>
    simpa using whisker_mem_diagrams (twoBlock s a b) [] (circle_mem_diagrams (k := k) (R := R) t m)
  | cap a b =>
    refine slice_mem_diagrams_of_eq _ _ _ ?_ ?_ <;>
      simp [twoBlock, Generator.source, Generator.target, List.replicate_succ' (n := c),
        List.replicate_succ (n := d)]
  | cup a b =>
    refine slice_mem_diagrams_of_eq _ _ _ ?_ ?_ <;>
      simp [twoBlock, Generator.source, Generator.target, List.replicate_succ' (n := a),
        List.replicate_succ (n := b)]

/-- The boundaries of a composite of moves. -/
lemma Factors.mem_diagrams (h : Factors k R s a b c d g) :
    g ∈ (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) := by
  induction h with
  | one => exact one_mem_diagrams _
  | cons _ he ih => exact mul_mem_diagrams ih he.mem_diagrams

/-- Composites of moves compose. -/
lemma Factors.trans (h : Factors k R s a b c d g) (h' : Factors k R s c d a' b' e) :
    Factors k R s a b a' b' (g * e) := by
  induction h' with
  | one => simpa using h
  | cons _ he ih => simpa [mul_assoc] using Factors.cons ih he

/-- Relations are factored. -/
lemma relations_le_factored :
    (presentation R P).relations lam (twoBlock s a b) (twoBlock s c d) ≤
      factored R P lam s a b c d :=
  le_sup_right

/-- A composite of moves is factored. -/
lemma Factors.mem_factored (h : Factors k R s a b c d g) : g ∈ factored R P lam s a b c d :=
  Submodule.mem_sup_left (Submodule.subset_span h)

/-- The identity of two blocks is factored. -/
lemma one_mem_factored : (1 : (quiver R).DiagramAlgebra k) ∈ factored R P lam s a b a b :=
  (Factors.one a b).mem_factored

/-- An elementary move is factored. -/
lemma BlockStep.mem_factored (h : BlockStep k R s a b c d e) :
    e ∈ factored R P lam s a b c d := by
  simpa using ((Factors.one a b).cons h).mem_factored (P := P) (lam := lam)

/-- Factored elements are combinations of diagrams with the given boundaries. -/
lemma factored_le_diagrams :
    factored R P lam s a b c d ≤ (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) :=
  sup_le (Submodule.span_le.2 fun _ h => Factors.mem_diagrams h) (relations_le_diagrams _ _ _)

/-- A submodule contains the factored diagrams if it contains the composites and the relations. -/
lemma factored_le {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hg : ∀ g, Factors k R s a b c d g → g ∈ M)
    (hr : (presentation R P).relations lam (twoBlock s a b) (twoBlock s c d) ≤ M) :
    factored R P lam s a b c d ≤ M :=
  sup_le (Submodule.span_le.2 hg) hr

/-- What is congruent to a factored element is factored. -/
lemma mem_factored_of_congr (ha : g ∈ factored R P lam s a b c d)
    (h : (presentation R P).Congr lam (twoBlock s a b) (twoBlock s c d) e g) :
    e ∈ factored R P lam s a b c d := by
  simpa using add_mem (relations_le_factored h) ha

/-- Composites of factored diagrams are factored. -/
lemma mul_mem_factored (hg : g ∈ factored R P lam s a b c d)
    (he : e ∈ factored R P lam s c d a' b') : g * e ∈ factored R P lam s a b a' b' := by
  have he' := factored_le_diagrams he
  refine factored_le (M := (factored R P lam s a b a' b').comap (LinearMap.mulRight k e))
    (fun g hg => ?_) (fun r hr => relations_le_factored (mul_mem_relations_right hr he')) hg
  exact factored_le (M := (factored R P lam s a b a' b').comap (LinearMap.mulLeft k g))
    (fun e he => (hg.trans he).mem_factored)
    (fun r hr => relations_le_factored (mul_mem_relations_left hg.mem_diagrams hr)) he

/-- Powers of factored endomorphisms are factored. -/
lemma pow_mem_factored (h : e ∈ factored R P lam s a b a b) (j : ℕ) :
    e ^ j ∈ factored R P lam s a b a b := by
  induction j with
  | zero => simpa using one_mem_factored
  | succ j ih => rw [pow_succ]; exact mul_mem_factored ih h

/-- A dot anywhere on two blocks. -/
lemma dotAt_mem_factored {u v : SignedSequence I} {q : SignedIndex I}
    (h : u ++ [q] ++ v = twoBlock s a b) : dotAt k R u q v ∈ factored R P lam s a b a b := by
  have h' : u ++ ([q] ++ v) = List.replicate a s ++ List.replicate b s.swap := by
    simpa [twoBlock] using h
  rcases List.append_eq_append_iff.1 h' with ⟨w, hw, hv⟩ | ⟨w, rfl, hv⟩
  · obtain ⟨hl, hu, hw'⟩ := List.append_eq_replicate_iff.1 hw.symm
    cases w with
    | nil =>
      cases b with
      | zero => simp at hv
      | succ b =>
        simp [List.replicate_succ] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have := (BlockStep.dotRight (k := k) (R := R) (s := s) (a := a) (l := 0) (r := b)
          (show 0 + 1 + b = b + 1 by omega)).mem_factored (P := P) (lam := lam)
        rw [hu]
        simpa [show a = u.length by simpa using hl.symm] using this
    | cons q' w =>
      simp [List.replicate_succ] at hv hw'
      obtain ⟨rfl, rfl⟩ := hv
      obtain ⟨rfl, hw''⟩ := hw'
      have := (BlockStep.dotLeft (k := k) (R := R) (s := q) (b := b) (l := u.length)
        (r := w.length) (show u.length + 1 + w.length = a by simp at hl; omega)).mem_factored
          (P := P) (lam := lam)
      rw [hu, hw'']
      simpa using this
  · obtain ⟨hl, hw', hv'⟩ := List.append_eq_replicate_iff.1 hv.symm
    simp [List.replicate_succ] at hv'
    obtain ⟨rfl, hv''⟩ := hv'
    have := (BlockStep.dotRight (k := k) (R := R) (s := s) (a := a) (l := w.length)
      (r := v.length) (show w.length + 1 + v.length = b by simp at hl; omega)).mem_factored
        (P := P) (lam := lam)
    rw [hw', hv'']
    simpa using this

variable [P.IsCyclic]

/-- Circles anywhere on two blocks. -/
lemma circles_mem_factored : ∀ (v u : SignedSequence I) {g : (quiver R).DiagramAlgebra k},
    u ++ v = twoBlock s a b → g ∈ circles k R →
      (quiver R).whisker k u v g ∈ factored R P lam s a b a b := by
  intro v
  induction v with
  | nil =>
    intro u g h hg
    rw [List.append_nil] at h
    subst h
    induction hg using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨⟨t, m⟩, rfl⟩ := he
      exact (BlockStep.circle a b t m).mem_factored
    | algebraMap c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c one_mem_factored
    | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
    | mul e e' _ _ he he' => rw [map_mul]; exact mul_mem_factored he he'
  | cons q v ih =>
    intro u g h hg
    induction hg using Algebra.adjoin_induction with
    | mem e he =>
      obtain ⟨⟨t, m⟩, rfl⟩ := he
      have hM : (quiver R).whisker k [] [q] (circle k R t m) ∈
          (factored R P lam s a b a b).comap ((quiver R).whisker k u v).toLinearMap := by
        refine SetLike.le_def.1 (sup_le ?_ ?_) (circle_slide_mem R P (lam + R.seqWeight v) q t m)
        · rw [Submodule.span_le]
          rintro _ ⟨j, b', hb', rfl⟩
          have h₁ := pow_mem_factored (dotAt_mem_factored (k := k) (R := R) (P := P) (lam := lam)
            (u := u) (v := v) (q := q) (by simpa using h)) j
          have h₂ := mul_mem_factored h₁ (ih (u ++ [q]) (by simpa using h) hb')
          simpa [dotAt, whisker_slice, whisker_whisker] using h₂
        · intro r hr
          have := whisker_mem_relations (S := presentation R P) u v rfl hr
          exact relations_le_factored (by simpa [← h] using this)
      simpa [whisker_whisker] using hM
    | algebraMap c =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c one_mem_factored
    | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
    | mul e e' _ _ he he' => rw [map_mul]; exact mul_mem_factored he he'

omit [P.IsCyclic] in
/-- A further strand at the left turns a move into a move. -/
lemma BlockStep.whiskerLeft (h : BlockStep k R s a b c d e) :
    BlockStep k R s (a + 1) b (c + 1) d ((quiver R).whisker k [s] [] e) := by
  cases h with
  | @dotLeft a b l r h =>
    simpa [dotAt, whisker_slice, List.replicate_succ] using
      BlockStep.dotLeft (k := k) (R := R) (s := s) (b := b) (l := l + 1) (r := r)
        (show l + 1 + 1 + r = a + 1 by omega)
  | @dotRight a b l r h =>
    simpa [dotAt, whisker_slice, List.replicate_succ] using
      BlockStep.dotRight (k := k) (R := R) (s := s) (a := a + 1) h
  | @crossLeft a b l r h =>
    simpa [whisker_whisker, List.replicate_succ] using
      BlockStep.crossLeft (k := k) (R := R) (s := s) (b := b) (l := l + 1) (r := r)
        (show l + 1 + 2 + r = a + 1 by omega)
  | @crossRight a b l r h =>
    simpa [whisker_whisker, List.replicate_succ] using
      BlockStep.crossRight (k := k) (R := R) (s := s) (a := a + 1) h
  | circle a b t m =>
    simpa [whisker_whisker, cons_twoBlock] using
      BlockStep.circle (k := k) (R := R) (s := s) (a + 1) b t m
  | cap a b =>
    simpa [whisker_slice, List.replicate_succ] using
      BlockStep.cap (k := k) (R := R) (s := s) (c + 1) d
  | cup a b =>
    simpa [whisker_slice, List.replicate_succ] using
      BlockStep.cup (k := k) (R := R) (s := s) (a + 1) b

omit [P.IsCyclic] in
/-- A further strand at the left of the first block keeps diagrams factored. -/
lemma whiskerLeft_mem_factored (h : g ∈ factored R P lam s a b c d) :
    (quiver R).whisker k [s] [] g ∈ factored R P lam s (a + 1) b (c + 1) d := by
  refine factored_le (M := (factored R P lam s (a + 1) b (c + 1) d).comap
    ((quiver R).whisker k [s] []).toLinearMap) (fun g hg => ?_) (fun r hr => ?_) h
  · show (quiver R).whisker k [s] [] g ∈ factored R P lam s (a + 1) b (c + 1) d
    clear h
    induction hg with
    | one => simpa using one_mem_factored
    | cons _ he ih => rw [map_mul]; exact mul_mem_factored ih he.whiskerLeft.mem_factored
  · refine relations_le_factored (P := P) ?_
    simpa [cons_twoBlock] using
      whisker_mem_relations (S := presentation R P) (lam := lam) [s] [] (by simp) hr

/-- A further strand at the right keeps a move factored. -/
lemma BlockStep.whiskerRight_mem (h : BlockStep k R s a b c d e) :
    (quiver R).whisker k [] [s.swap] e ∈ factored R P lam s a (b + 1) c (d + 1) := by
  cases h with
  | @dotLeft a b l r h =>
    simpa [dotAt, whisker_slice, List.replicate_succ'] using
      (BlockStep.dotLeft (k := k) (R := R) (s := s) (b := b + 1) h).mem_factored
        (P := P) (lam := lam)
  | @dotRight a b l r h =>
    simpa [dotAt, whisker_slice, List.replicate_succ'] using
      (BlockStep.dotRight (k := k) (R := R) (s := s) (a := a) (l := l) (r := r + 1)
        (show l + 1 + (r + 1) = b + 1 by omega)).mem_factored (P := P) (lam := lam)
  | @crossLeft a b l r h =>
    simpa [whisker_whisker, List.replicate_succ'] using
      (BlockStep.crossLeft (k := k) (R := R) (s := s) (b := b + 1) h).mem_factored
        (P := P) (lam := lam)
  | @crossRight a b l r h =>
    simpa [whisker_whisker, List.replicate_succ'] using
      (BlockStep.crossRight (k := k) (R := R) (s := s) (a := a) (l := l) (r := r + 1)
        (show l + 2 + (r + 1) = b + 1 by omega)).mem_factored (P := P) (lam := lam)
  | circle a b t m =>
    simpa [whisker_whisker] using circles_mem_factored (k := k) (R := R) (P := P) (lam := lam)
      [s.swap] (twoBlock s a b) (twoBlock_append_swap a b) (circle_mem_circles t m)
  | cap a b =>
    simpa [whisker_slice, List.replicate_succ'] using
      (BlockStep.cap (k := k) (R := R) (s := s) c (d + 1)).mem_factored (P := P) (lam := lam)
  | cup a b =>
    simpa [whisker_slice, List.replicate_succ'] using
      (BlockStep.cup (k := k) (R := R) (s := s) a (b + 1)).mem_factored (P := P) (lam := lam)

/-- A further strand at the right of the second block keeps diagrams factored. -/
lemma whiskerRight_mem_factored
    (h : g ∈ factored R P (lam + R.seqWeight [s.swap]) s a b c d) :
    (quiver R).whisker k [] [s.swap] g ∈ factored R P lam s a (b + 1) c (d + 1) := by
  refine factored_le (M := (factored R P lam s a (b + 1) c (d + 1)).comap
    ((quiver R).whisker k [] [s.swap]).toLinearMap) (fun g hg => ?_) (fun r hr => ?_) h
  · show (quiver R).whisker k [] [s.swap] g ∈ factored R P lam s a (b + 1) c (d + 1)
    clear h
    induction hg with
    | one => simpa using one_mem_factored
    | cons _ he ih => rw [map_mul]; exact mul_mem_factored ih he.whiskerRight_mem
  · refine relations_le_factored (P := P) ?_
    simpa [twoBlock_append_swap] using
      whisker_mem_relations (S := presentation R P) (lam := lam) [] [s.swap] rfl hr

omit [P.IsCyclic] in
/-- A strand of the first block carried to the right inside it. -/
lemma chain_left_mem_factored : ∀ {n l r a : ℕ}, l + 1 + n + r = a →
    (quiver R).whisker k (List.replicate l s) (List.replicate r s ++ List.replicate b s.swap)
      (chain k R s (List.replicate n s)) ∈ factored R P lam s a b a b
  | 0, _, _, _, _ => by simpa [chain] using one_mem_factored
  | n + 1, l, r, a, h => by
    have h₁ := (BlockStep.crossLeft (k := k) (R := R) (s := s) (b := b) (l := l) (r := n + r)
      (show l + 2 + (n + r) = a by omega)).mem_factored (P := P) (lam := lam)
    have h₂ := chain_left_mem_factored (n := n) (l := l + 1) (r := r) (a := a)
      (show l + 1 + 1 + n + r = a by omega)
    rw [List.replicate_succ' (n := l)] at h₂
    simpa [List.replicate_succ, chain, whisker_whisker, ← List.replicate_append_replicate]
      using mul_mem_factored h₁ h₂

omit [P.IsCyclic] in
/-- A strand of the second block carried to the right inside it. -/
lemma chain_right_mem_factored : ∀ {n l r b : ℕ}, l + 1 + n + r = b →
    (quiver R).whisker k (List.replicate a s ++ List.replicate l s.swap)
      (List.replicate r s.swap) (chain k R s.swap (List.replicate n s.swap)) ∈
        factored R P lam s a b a b
  | 0, _, _, _, _ => by simpa [chain] using one_mem_factored
  | n + 1, l, r, b, h => by
    have h₁ := (BlockStep.crossRight (k := k) (R := R) (s := s) (a := a) (l := l) (r := n + r)
      (show l + 2 + (n + r) = b by omega)).mem_factored (P := P) (lam := lam)
    have h₂ := chain_right_mem_factored (n := n) (l := l + 1) (r := r) (b := b)
      (show l + 1 + 1 + n + r = b by omega)
    rw [List.replicate_succ' (n := l)] at h₂
    simpa [List.replicate_succ, chain, whisker_whisker, ← List.replicate_append_replicate]
      using mul_mem_factored h₁ h₂

omit [P.IsCyclic] in
/-- A strand of the second block carried to the left inside it. -/
lemma chainLeft_right_mem_factored : ∀ {n l r b : ℕ}, l + 1 + n + r = b →
    (quiver R).whisker k (List.replicate a s ++ List.replicate l s.swap)
      (List.replicate r s.swap) (chainLeft k R s.swap (List.replicate n s.swap)) ∈
        factored R P lam s a b a b
  | 0, _, _, _, _ => by simpa [chainLeft] using one_mem_factored
  | n + 1, l, r, b, h => by
    have h₁ := (BlockStep.crossRight (k := k) (R := R) (s := s) (a := a) (l := l) (r := n + r)
      (show l + 2 + (n + r) = b by omega)).mem_factored (P := P) (lam := lam)
    have h₂ := chainLeft_right_mem_factored (n := n) (l := l + 1) (r := r) (b := b)
      (show l + 1 + 1 + n + r = b by omega)
    rw [List.replicate_succ' (n := l)] at h₂
    simpa [List.replicate_succ, chainLeft, whisker_whisker, ← List.replicate_append_replicate]
      using mul_mem_factored h₂ h₁

end CategorifiedQuantumGroup

end Canon

end
