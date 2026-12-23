import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Straighten
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.BubbleSlide

/-!
# Elementary pieces on top of generated diagrams

An elementary piece is a dot, a crossing of any orientation, a cup or a cap. `PieceClosed` says
that putting one on top of generated diagrams with a given boundary gives generated diagrams.
From it follow the same statement for powers of dots, chains of crossings and, using the bubble
slides, circles.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable (k R) in
/-- The elementary pieces of a diagram: `Piece x y c e` says that `e` is one of them, from `x` to
`y` with `c` crossings. -/
inductive Piece :
    SignedSequence I → SignedSequence I → ℕ → (quiver R).DiagramAlgebra k → Prop
  /-- A dot. -/
  | dot (s : SignedIndex I) : Piece [s] [s] 0 (dotAt k R [] s [])
  /-- A crossing of any orientation. -/
  | crossing (s t : SignedIndex I) : Piece [s, t] [t, s] 1 (crossing k R s t)
  /-- A cup. -/
  | cup (s : SignedIndex I) :
      Piece [] [s, s.swap] 0 ((quiver R).slice k [] (Generator.cup s) [])
  /-- A cap. -/
  | cap (s : SignedIndex I) :
      Piece [s, s.swap] [] 0 ((quiver R).slice k [] (Generator.cap s) [])

lemma piece_generator (g : Generator I) :
    Piece k R g.source g.target g.crossings ((quiver R).slice k [] g []) := by
  cases g with
  | dot s => exact .dot s
  | crossUp i j => exact .crossing (.pos i) (.pos j)
  | crossDown i j => exact .crossing (.neg i) (.neg j)
  | cup s => exact .cup s
  | cap s => exact .cap s

variable [P.IsCyclic] {lam : X} {x y z : SignedSequence I} {m n : ℕ}
  {g e b : (quiver R).DiagramAlgebra k} {c : ℕ}

lemma Piece.mem_diagrams (h : Piece k R x y c e) : e ∈ (quiver R).diagrams k x y := by
  cases h with
  | dot s => exact generator_mem_diagrams [] (Generator.dot s) []
  | crossing s t => exact crossing_mem s t
  | cup s => exact generator_mem_diagrams [] (Generator.cup s) []
  | cap s => exact generator_mem_diagrams [] (Generator.cap s) []

omit [P.IsCyclic] in
lemma generated_le_diagrams : generated R P lam n z ≤ (quiver R).diagrams k [] z :=
  generated_le_crossingLE.trans crossingLE_le_diagrams

variable (R P lam) in
/-- Elementary pieces put on top of generated diagrams with boundary `z` give generated diagrams,
as long as there are at most `m` crossings. -/
def PieceClosed (m : ℕ) (z : SignedSequence I) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃g : (quiver R).DiagramAlgebra k⦄, g ∈ generated R P lam n z →
    ∀ ⦃l x r y : SignedSequence I⦄ ⦃c : ℕ⦄ ⦃e : (quiver R).DiagramAlgebra k⦄,
      Piece k R x y c e → l ++ x ++ r = z → n + c ≤ m →
        g * (quiver R).whisker k l r e ∈ generated R P lam (n + c) (l ++ y ++ r)

omit [P.IsCyclic] in
/-- Powers of a dot on top of generated diagrams. -/
lemma PieceClosed.mul_dot_pow (h : PieceClosed R P lam m z) (l : SignedSequence I)
    (s : SignedIndex I) (r : SignedSequence I) (hz : l ++ [s] ++ r = z)
    (hg : g ∈ generated R P lam n z) (hn : n ≤ m) (j : ℕ) :
    g * dotAt k R l s r ^ j ∈ generated R P lam n z := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    simpa [← hz, dotAt, whisker_slice] using h ih (.dot s) hz hn

omit [P.IsCyclic] in
/-- A strand carried to the right across others, on top of generated diagrams. -/
lemma mul_chain_mem_generated {L : ℕ} (h : ∀ z, z.length = L → PieceClosed R P lam m z)
    (r : SignedIndex I) (c v : SignedSequence I) :
    ∀ (u : SignedSequence I) {n : ℕ} {g : (quiver R).DiagramAlgebra k},
      (u ++ [r] ++ c ++ v).length = L → g ∈ generated R P lam n (u ++ [r] ++ c ++ v) →
      n + c.length ≤ m →
      g * (quiver R).whisker k u v (chain k R r c) ∈
        generated R P lam (n + c.length) (u ++ c ++ [r] ++ v) := by
  induction c with
  | nil => intro u n g _ hg _; simpa [chain] using hg
  | cons q c ih =>
    intro u n g hL hg hn
    simp only [List.length_cons] at hn
    have h₁ := h _ hL hg (l := u) (r := c ++ v) (.crossing r q) (by simp) (by omega)
    have h₂ := ih (u ++ [q]) (n := n + 1) (by simpa using hL) (by simpa using h₁) (by omega)
    refine generated_mono (m := n + 1 + c.length) (by simp; omega) ?_
    simpa [chain, whisker_whisker, mul_assoc] using h₂

omit [P.IsCyclic] in
/-- A strand carried to the left across others, on top of generated diagrams. -/
lemma mul_chainLeft_mem_generated {L : ℕ} (h : ∀ z, z.length = L → PieceClosed R P lam m z)
    (r : SignedIndex I) (c v : SignedSequence I) :
    ∀ (u : SignedSequence I) {n : ℕ} {g : (quiver R).DiagramAlgebra k},
      (u ++ c ++ [r] ++ v).length = L → g ∈ generated R P lam n (u ++ c ++ [r] ++ v) →
      n + c.length ≤ m →
      g * (quiver R).whisker k u v (chainLeft k R r c) ∈
        generated R P lam (n + c.length) (u ++ [r] ++ c ++ v) := by
  induction c with
  | nil => intro u n g _ hg _; simpa [chainLeft] using hg
  | cons q c ih =>
    intro u n g hL hg hn
    simp only [List.length_cons] at hn
    have h₁ :=
      ih (u ++ [q]) (n := n) (g := g) (by simpa using hL) (by simpa using hg) (by omega)
    have h₂ := h _ (by simp at hL ⊢; omega) h₁ (l := u) (r := c ++ v) (.crossing q r) (by simp)
      (by omega)
    refine generated_mono (m := n + c.length + 1) (by simp [Nat.add_assoc]) ?_
    simpa [chainLeft, whisker_whisker, mul_assoc] using h₂

omit [P.IsCyclic] in
/-- Circles at the right of generated diagrams are absorbed at the bottom. -/
lemma mul_circles_right_mem_generated (hg : g ∈ generated R P lam n z) (hb : b ∈ circles k R) :
    g * (quiver R).whisker k z [] b ∈ generated R P lam n z := by
  have hbm : b ∈ (quiver R).diagrams k [] [] :=
    crossingLE_le_diagrams (R := R) (P := P) (lam := lam) (circles_mem_crossingLE hb)
  have key : ∀ {z n g}, ArcDiagram k R z n g →
      g * (quiver R).whisker k z [] b ∈ generated R P lam n z := by
    intro z n g h
    induction h with
    | nil hb' => exact (ArcDiagram.nil (mul_mem hb' (by simpa using hb))).mem_generated le_rfl
    | @insert u c e n g s j h ih =>
      refine mem_generated_of_congr (mul_arc_mem_generated s j ih le_rfl) ?_
      have hc := slide (S := presentation R P) (lam := lam) (u := []) (m := []) (v := [])
        (arc_mem (k := k) (R := R) u s c e j) hbm
      have hgm : g ∈ (quiver R).diagrams k [] (u ++ c ++ e) :=
        crossingLE_le_diagrams (h.mem_crossingLE (R := R) (P := P) (lam := lam))
      simpa [mul_assoc] using Congr.mul_left hgm (by simpa using hc)
  refine generated_le (M := (generated R P lam n z).comap
    (LinearMap.mulRight k ((quiver R).whisker k z [] b))) (fun i a hi ha => ?_)
    (fun a ha => relations_le_generated (mul_mem_relations_right ha ?_)) hg
  · exact generated_mono hi (key ha)
  · simpa using whisker_mem_diagrams z [] hbm

/-- Circles anywhere on top of generated diagrams. -/
lemma mul_circles_mem_generated {L : ℕ} (h : ∀ z, z.length = L → PieceClosed R P lam m z)
    (hn : n ≤ m) :
    ∀ (v u : SignedSequence I) {g b : (quiver R).DiagramAlgebra k}, (u ++ v).length = L →
      g ∈ generated R P lam n (u ++ v) → b ∈ circles k R →
      g * (quiver R).whisker k u v b ∈ generated R P lam n (u ++ v) := by
  intro v
  induction v with
  | nil =>
    intro u g b _ hg hb
    rw [List.append_nil] at hg ⊢
    exact mul_circles_right_mem_generated hg hb
  | cons q v ih =>
    intro u g b hL hg hb
    induction hb using Algebra.adjoin_induction generalizing g with
    | mem b hb =>
      obtain ⟨⟨t, i⟩, rfl⟩ := hb
      let f := LinearMap.mulLeft k g ∘ₗ ((quiver R).whisker k u v).toLinearMap
      have hM : (quiver R).whisker k [] [q] (circle k R t i) ∈
          (generated R P lam n (u ++ q :: v)).comap f := by
        refine SetLike.le_def.1 (sup_le ?_ ?_) (circle_slide_mem R P (lam + R.seqWeight v) q t i)
        · rw [Submodule.span_le]
          rintro _ ⟨j, b', hb', rfl⟩
          have h₁ := (h _ hL).mul_dot_pow u q v (by simp) hg hn j
          have h₂ := ih (u ++ [q]) (by simpa using hL) (by simpa using h₁) hb'
          simpa [f, dotAt, whisker_slice, whisker_whisker, mul_assoc] using h₂
        · intro a ha
          refine relations_le_generated (mul_mem_relations_left (generated_le_diagrams hg) ?_)
          simpa using whisker_mem_relations (S := presentation R P) u v rfl ha
      simpa [f, whisker_whisker] using hM
    | algebraMap a =>
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      exact Submodule.smul_mem _ a hg
    | add b b' _ _ hb hb' => rw [map_add, mul_add]; exact add_mem (hb hg) (hb' hg)
    | mul b b' _ _ hb hb' => rw [map_mul, ← mul_assoc]; exact hb' (hb hg)

end CategorifiedQuantumGroup

end Canon
