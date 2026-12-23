/-
Tests of band graphs and good matchings.
-/
import Canon.MarkedSurface.BandGraph.GoodMatching
import Canon.Lemmas.FurtherTheory.MarkedSurface.BandMatchings
import Canon.Lemmas.FurtherTheory.MarkedSurface.ClosedPathLoops
import Canon.Lemmas.FurtherTheory.MarkedSurface.PunctureSum
import Canon.Lemmas.FurtherTheory.MarkedSurface.TorusLoopReversed
import Canon.Lemmas.FurtherTheory.MarkedSurface.TorusPuncture
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Band graphs on the torus and on the annulus

On the punctured torus the loop across two arcs has three good matchings, whose weights give the
Laurent polynomial `(a² + b² + c²)/(a b)` of a side of a Markov triple. On the annulus with two and
one marked points the snake graph of the core is a straight strip of three tiles: four of its five
perfect matchings contain a copy of the cut edge and descend to good matchings.
-/

noncomputable section

namespace MarkedSurface.BandGraphTest

open BandTestPaths

attribute [local instance] torusEdgeDecEq annulusEdgeDecEq

/-- The loop on the torus. Both triangles have the arcs `0`, `1`, `2` as their sides; the loop
crosses the arc `0` into the other triangle and comes back across the arc `1`. -/
theorem torusLoop_data :
    torusLoop.IsClosed ∧ (∀ f i, torusSides f i = Sum.inl i) ∧ torusLoop.face = ![0, 1, 0] ∧
      torusLoop.exit = ![0, 1] ∧ torusLoop.entry = ![0, 1] ∧
      ∀ j i h, (torusEdge j i h).1 = (j, i) := by
  refine ⟨?_, fun _ _ => rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  unfold CrossingPath.IsClosed
  decide

/-- The loop on the annulus: the three triangles with their sides, arcs on the left and boundary
segments on the right, and the crossings. -/
theorem annulusLoop_data :
    annulusLoop.IsClosed ∧ annulusSides = ![![Sum.inr 0, Sum.inl 1, Sum.inl 0],
        ![Sum.inr 1, Sum.inl 2, Sum.inl 1], ![Sum.inl 0, Sum.inr 2, Sum.inl 2]] ∧
      annulusLoop.face = ![0, 1, 2, 0] ∧ annulusLoop.exit = ![1, 1, 0] ∧
      annulusLoop.entry = ![2, 2, 2] ∧ ∀ j i h, (annulusEdge j i h).1 = (j, i) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  unfold CrossingPath.IsClosed
  decide

/-- The path on the torus that returns by the side of its first exit. -/
theorem torusBacktrack_data :
    ¬ torusBacktrack.IsClosed ∧ torusBacktrack.face = ![0, 1, 0, 1, 0] ∧
      torusBacktrack.exit = ![0, 1, 2, 0] ∧ torusBacktrack.entry = ![0, 1, 2, 0] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold CrossingPath.IsClosed
  decide

/-- The two loops close up; a single crossing, the empty path, and a path that returns by the side
of its first exit do not. -/
theorem isClosed_values :
    torusLoop.IsClosed ∧ annulusLoop.IsClosed ∧ ¬ torusStep.IsClosed ∧ ¬ torusPoint.IsClosed ∧
      ¬ torusBacktrack.IsClosed := by
  unfold CrossingPath.IsClosed
  decide

/-- Three crossings on the torus, across each arc once, end in the other triangle. This path does
not close up, though the side of its last entry is not that of its first exit. -/
theorem exists_not_isClosed :
    ∃ c : CrossingPath torusSides 3, c.face = ![0, 1, 0, 1] ∧ c.exit = ![0, 1, 2] ∧
      c.entry = ![0, 1, 2] ∧ ¬ c.IsClosed :=
  ⟨{ exists_triangulation := torusLoop.exists_triangulation
     face := ![0, 1, 0, 1], exit := ![0, 1, 2], entry := ![0, 1, 2], label := ![0, 1, 2],
     side_exit := fun j => by fin_cases j <;> rfl, side_entry := fun j => by fin_cases j <;> rfl,
     exit_ne_entry := fun j => by fin_cases j <;> decide,
     entry_ne_exit := fun j j' h => by
       fin_cases j <;> fin_cases j' <;> first | decide | simp at h },
    rfl, rfl, rfl, fun h => absurd h.2.1 (by decide)⟩

section Loops

open scoped Manifold

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

/-- On a surface without punctures the closed paths of triangles are those of the loops that do not
contract in the surface: a loop runs along each closed path, and a loop is homotopic to such a one
if and only if it does not contract. -/
theorem isClosed_loops (R : Realisation o T) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) :
    (∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsClosed ↔ ∃ ζ, c.FollowsLoop ζ) ∧
      ∀ ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}),
        (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d) (η : _), ζ.Homotopic η ∧ c.FollowsLoop η) ↔
          ¬ (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ ζ).Nullhomotopic :=
  ⟨fun _ _ => ⟨_root_.FurtherTheory.exists_followsLoop, fun ⟨_, h⟩ => h.1⟩, fun ζ =>
    (_root_.FurtherTheory.not_nullhomotopic_iff_exists_followsLoop R hbd ζ).symm⟩

/-- So there no closed path turns the same way in all its triangles. -/
theorem isClosed_turns {R : Realisation o T} (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.IsClosed) (e : Fin 3) :
    ∃ j j' : Fin d, ((j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0)) ∧
      c.exit j' ≠ c.entry j + e := by
  by_contra! h
  obtain ⟨m, hm⟩ := _root_.FurtherTheory.exists_isPuncture_of_turns hc h
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint m).1 hm.2 (hbd m hm.1)

end Loops

/-- A path round a puncture does so: the one on the torus, which the source leaves out, closes
up. -/
theorem isClosed_torusPuncture :
    FurtherTheory.torusPuncture.IsClosed ∧
      FurtherTheory.torusPuncture.exit = ![0, 1, 2, 0, 1, 2] ∧
      FurtherTheory.torusPuncture.entry = ![0, 1, 2, 0, 1, 2] ∧
      ∀ j, FurtherTheory.torusPuncture.exit (j + 1) = FurtherTheory.torusPuncture.entry j + 1 := by
  unfold CrossingPath.IsClosed
  decide

/-- The loop round the puncture of a self-folded triangle closes up. It crosses the radius once, so
that the side by which the triangle is left and the one by which it is entered lie on one arc. -/
theorem exists_isClosed_folded : ∀ side : Fin 1 → Fin 3 → Fin 1 ⊕ Fin 1,
    side = ![![.inr 0, .inl 0, .inl 0]] →
      ∃ c : CrossingPath side 1, c.exit = ![1] ∧ c.entry = ![2] ∧ c.IsClosed := by
  rintro _ rfl
  exact ⟨{ exists_triangulation := Surface.exists_idealTriangulation_side (by decide +kernel)
             (by decide +kernel),
           face := fun _ => 0, exit := ![1], entry := ![2], label := fun _ => 0,
           side_exit := fun j => by fin_cases j; rfl, side_entry := fun j => by fin_cases j; rfl,
           exit_ne_entry := fun j => by fin_cases j; decide,
           entry_ne_exit := fun j j' h => by fin_cases j; fin_cases j'; simp at h },
    rfl, rfl, one_pos, rfl, by decide⟩

/-- Each loop has two copies of the cut edge, one in its first and one in its last tile. -/
theorem isCutEdge_torus (e : torusLoop.SnakeEdge) :
    torusLoop.IsCutEdge e ↔ e.1 = (0, 1) ∨ e.1 = (1, 2) := by
  revert e
  unfold CrossingPath.IsCutEdge
  decide

/-- The same on the annulus, where the copies are a rail and the last rung of the strip. -/
theorem isCutEdge_annulus (e : annulusLoop.SnakeEdge) :
    annulusLoop.IsCutEdge e ↔ e.1 = (0, 1) ∨ e.1 = (2, 2) := by
  revert e
  unfold CrossingPath.IsCutEdge
  decide

/-- The loop on the torus run backwards: across the arc `1` first and back across the arc `0`. -/
theorem torusLoopReversed_data :
    FurtherTheory.torusLoopReversed.IsClosed ∧
      FurtherTheory.torusLoopReversed.face = ![0, 1, 0] ∧
      FurtherTheory.torusLoopReversed.exit = ![1, 0] ∧
      FurtherTheory.torusLoopReversed.entry = ![1, 0] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold CrossingPath.IsClosed
  decide

/-- Run backwards, the torus loop turns the other way at the seam, and the copies of the cut edge
are the other side in the first and in the last tile. -/
theorem isCutEdge_torusReversed :
    FurtherTheory.torusLoopReversed.IsClosed ∧
      ∀ e : FurtherTheory.torusLoopReversed.SnakeEdge,
        FurtherTheory.torusLoopReversed.IsCutEdge e ↔ e.1 = (0, 0) ∨ e.1 = (1, 3) := by
  unfold CrossingPath.IsClosed CrossingPath.IsCutEdge
  decide

/-- The three good matchings on the torus, lifted. -/
theorem goodMatchings_torus (P : Finset torusLoop.SnakeEdge) :
    P ∈ torusLoop.goodMatchings ↔
      P = {torusEdge 0 1, torusEdge 1 1, torusEdge 1 3} ∨
        P = {torusEdge 0 1, torusEdge 0 3, torusEdge 1 2} ∨
        P = {torusEdge 0 0, torusEdge 0 2, torusEdge 1 2} := by
  have key : ∀ P : Finset torusLoop.SnakeEdge,
      ((∀ p, ∃! e, e ∈ P ∧
          (torusRep p = torusRep e.1 ∨ torusRep p = torusRep (e.1.1, e.1.2 + 1))) ∧
        ∃ e ∈ P, e.1 = (0, 1) ∨ e.1 = (1, 2)) ↔
      P = {torusEdge 0 1, torusEdge 1 1, torusEdge 1 3} ∨
        P = {torusEdge 0 1, torusEdge 0 3, torusEdge 1 2} ∨
        P = {torusEdge 0 0, torusEdge 0 2, torusEdge 1 2} := by
    unfold ExistsUnique
    decide +kernel
  rw [← key P, ← torusLoop_isPerfectMatching_iff]
  simp [CrossingPath.mem_goodMatchings, CrossingPath.perfectMatchings, isCutEdge_torus]

/-- The four good matchings on the annulus, lifted. -/
theorem goodMatchings_annulus (P : Finset annulusLoop.SnakeEdge) :
    P ∈ annulusLoop.goodMatchings ↔
      P = {annulusEdge 0 0, annulusEdge 0 2, annulusEdge 1 3, annulusEdge 2 2} ∨
        P = {annulusEdge 0 1, annulusEdge 0 3, annulusEdge 1 3, annulusEdge 2 2} ∨
        P = {annulusEdge 0 0, annulusEdge 1 0, annulusEdge 1 2, annulusEdge 2 2} ∨
        P = {annulusEdge 0 1, annulusEdge 0 3, annulusEdge 2 1, annulusEdge 2 3} := by
  have key : ∀ P : Finset annulusLoop.SnakeEdge,
      ((∀ p, ∃! e, e ∈ P ∧
          (annulusRep p = annulusRep e.1 ∨ annulusRep p = annulusRep (e.1.1, e.1.2 + 1))) ∧
        ∃ e ∈ P, e.1 = (0, 1) ∨ e.1 = (2, 2)) ↔
      P = {annulusEdge 0 0, annulusEdge 0 2, annulusEdge 1 3, annulusEdge 2 2} ∨
        P = {annulusEdge 0 1, annulusEdge 0 3, annulusEdge 1 3, annulusEdge 2 2} ∨
        P = {annulusEdge 0 0, annulusEdge 1 0, annulusEdge 1 2, annulusEdge 2 2} ∨
        P = {annulusEdge 0 1, annulusEdge 0 3, annulusEdge 2 1, annulusEdge 2 3} := by
    unfold ExistsUnique
    decide +kernel
  rw [← key P, ← annulusLoop_isPerfectMatching_iff]
  simp [CrossingPath.mem_goodMatchings, CrossingPath.perfectMatchings, isCutEdge_annulus]

/-- The stated default: the path without crossings, which does not close up, gets no good
matching. -/
theorem goodMatchings_point : torusPoint.goodMatchings = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨e, -, j, -⟩ := (torusPoint.mem_goodMatchings.1 hP).2
  exact Fin.elim0 j

/-- A good matching determines its lift: the four lifts on the annulus differ outside the two
copies of the cut edge. -/
theorem lift_unique_annulus (P Q : Finset annulusLoop.SnakeEdge)
    (hP : P ∈ annulusLoop.goodMatchings) (hQ : Q ∈ annulusLoop.goodMatchings)
    (h : P \ {annulusEdge 0 1, annulusEdge 2 2} = Q \ {annulusEdge 0 1, annulusEdge 2 2}) :
    P = Q := by
  rw [goodMatchings_annulus] at hP hQ
  rcases hP with rfl | rfl | rfl | rfl <;> rcases hQ with rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- The fifth perfect matching of the strip leaves out both copies of the cut edge, so it is not
good. -/
theorem perfectMatching_not_good :
    ({annulusEdge 0 0, annulusEdge 0 2, annulusEdge 2 1, annulusEdge 2 3} :
        Finset annulusLoop.SnakeEdge) ∈ annulusLoop.perfectMatchings ∧
      ({annulusEdge 0 0, annulusEdge 0 2, annulusEdge 2 1, annulusEdge 2 3} :
        Finset annulusLoop.SnakeEdge) ∉ annulusLoop.goodMatchings := by
  refine ⟨?_, by rw [goodMatchings_annulus]; decide⟩
  simp only [CrossingPath.perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and,
    annulusLoop_isPerfectMatching_iff]
  unfold ExistsUnique
  decide +kernel

/-- On every closed path the minimal matching of the snake graph contains a copy of the cut edge,
so it descends to a good matching. -/
theorem minimal_descends {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (hc : c.IsClosed) {Pmin : Finset c.SnakeEdge}
    (hP : c.IsMinimalMatching Pmin) : Pmin ∈ c.goodMatchings :=
  _root_.FurtherTheory.minimal_mem_goodMatchings c hc hP

/-- On the torus the two copies of the cut edge are one edge of the band graph, and no other two
edges of the snake graph are. -/
theorem toBandEdge_torus (e e' : torusLoop.SnakeEdge) :
    torusLoop.toBandEdge e = torusLoop.toBandEdge e' ↔
      e = e' ∨ e.1 = (0, 1) ∧ e'.1 = (1, 2) ∨ e.1 = (1, 2) ∧ e'.1 = (0, 1) := by
  rw [CrossingPath.toBandEdge_eq_iff, isCutEdge_torus, isCutEdge_torus]
  revert e e'
  decide

/-- A band graph has three edges for each crossing, one less than the snake graph. -/
theorem card_bandEdge {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}
    (c : CrossingPath side d) (hc : c.IsClosed) :
    Fintype.card c.BandEdge = 3 * d ∧ Fintype.card c.SnakeEdge = 3 * d + 1 :=
  ⟨_root_.FurtherTheory.BandGraph.card_bandEdge c hc.1,
    _root_.FurtherTheory.BandGraph.card_snakeEdge c hc.1⟩

/-- The three good matchings of the band graph on the torus. The second, whose lift has both copies
of the cut edge, contains this edge. -/
theorem descent_torus (b : torusLoop.BandEdge) :
    (b ∈ torusLoop.descent {torusEdge 0 1, torusEdge 1 1, torusEdge 1 3} ↔
        b = torusLoop.toBandEdge (torusEdge 1 1) ∨ b = torusLoop.toBandEdge (torusEdge 1 3)) ∧
      (b ∈ torusLoop.descent {torusEdge 0 1, torusEdge 0 3, torusEdge 1 2} ↔
        b = torusLoop.toBandEdge (torusEdge 0 1) ∨ b = torusLoop.toBandEdge (torusEdge 0 3)) ∧
      (b ∈ torusLoop.descent {torusEdge 0 0, torusEdge 0 2, torusEdge 1 2} ↔
        b = torusLoop.toBandEdge (torusEdge 0 0) ∨ b = torusLoop.toBandEdge (torusEdge 0 2)) := by
  obtain ⟨e, rfl⟩ : ∃ e, torusLoop.toBandEdge e = b := Quot.mk_surjective b
  simp only [CrossingPath.descent, Finset.mem_filter, Finset.mem_univ, true_and, toBandEdge_torus]
  refine ⟨?_, ?_, ?_⟩ <;> revert e <;> decide

section Literal

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The lifts descend to the good matchings of the band graph, one lift to each. It does not matter
which end of one copy of the cut edge is glued to which end of the other: both ways give the same
good matchings. -/
theorem bijOn_descent_ends (hd : 2 ≤ d) {e e' : c.SnakeEdge} (he : c.IsCutEdge e)
    (he' : c.IsCutEdge e') (hne : e ≠ e') {x y x' y' : c.SnakeVertex}
    (h : c.edgeEnds e = s(x, y)) (h' : c.edgeEnds e' = s(x', y')) :
    Set.BijOn c.descent c.goodMatchings
      {Q | (∀ v : c.BandVertex x y x' y',
          ∃! b, b ∈ Q ∧ ∃ f u, c.toBandEdge f = b ∧ Quot.mk _ u = v ∧ u ∈ c.edgeEnds f) ∧
        ((∃ f, c.IsCutEdge f ∧ c.toBandEdge f ∈ Q) ∨
          (∀ f, c.toBandEdge f ∈ Q → x ∉ c.edgeEnds f ∧ y ∉ c.edgeEnds f) ∨
          ∀ f, c.toBandEdge f ∈ Q → x' ∉ c.edgeEnds f ∧ y' ∉ c.edgeEnds f)} :=
  _root_.FurtherTheory.BandGraph.bijOn_descent c hd he he' hne h h'

/-- So each good matching of the band graph has exactly one lift. -/
theorem bijOn_descent (hd : 2 ≤ d) :
    Set.BijOn c.descent c.goodMatchings {Q | c.IsGoodMatching Q} := by
  classical
  obtain ⟨e, e', hne, hiff⟩ := c.exists_cut_copies (by omega)
  refine ⟨fun P hP => (Finset.mem_filter.1 hP).2, (bijOn_descent_ends c hd
    ((hiff e).2 (Or.inl rfl)) ((hiff e').2 (Or.inr rfl)) hne rfl rfl).injOn, ?_⟩
  rintro Q ⟨f, f', x, y, x', y', hne, hf, hf', h, h', hQ, hgood⟩
  exact (bijOn_descent_ends c hd hf hf' hne h h').surjOn
    ⟨hQ, hgood.imp (fun h => ⟨f, hf, h⟩) Or.inr⟩

/-- A loop round a puncture, which turns the same way in each triangle, has the element
`1 + ∏ y`, the value that the source gives to these loops in its appendix on punctures. -/
theorem sum_goodWeight_puncture {A : Type*} [CommRing A] (w v : ι → A) (hc : c.IsClosed) {e : Fin 3}
    (he : ∀ j j' : Fin d, (j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0) →
      c.exit j' = c.entry j + e) {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.goodMatchings, (∏ j ∈ J Q, v (c.label j)) * c.goodWeight hc w Q =
      (1 + ∏ j, v (c.label j)) * ∏ j, w (c.label j) :=
  _root_.FurtherTheory.sum_goodWeight_of_turns c w v hc he hmin J hJ

end Literal

/-- The cut edge lies on the third arc of the torus, and on a boundary segment of the annulus. -/
theorem cutLabel_values :
    torusLoop.cutLabel (by decide) = Sum.inl 2 ∧ annulusLoop.cutLabel (by decide) = Sum.inr 0 :=
  ⟨rfl, rfl⟩

/-- The tile and side of an edge of the torus example. -/
theorem torusEdge_val (j : Fin 2) (i : Fin 4) (h) : (torusEdge j i h).1 = (j, i) := rfl

/-- The tile and side of an edge of the annulus example. -/
theorem annulusEdge_val (j : Fin 3) (i : Fin 4) (h) : (annulusEdge j i h).1 = (j, i) := rfl

/-- The weights of the good matchings on the torus are the three squares, also where the cut
edge has weight zero. -/
theorem goodWeight_torus (hc : torusLoop.IsClosed) (w : Fin 3 → ℚ) :
    torusLoop.goodWeight hc w {torusEdge 0 1, torusEdge 1 1, torusEdge 1 3} = w 0 ^ 2 ∧
      torusLoop.goodWeight hc w {torusEdge 0 1, torusEdge 0 3, torusEdge 1 2} = w 2 ^ 2 ∧
      torusLoop.goodWeight hc w {torusEdge 0 0, torusEdge 0 2, torusEdge 1 2} = w 1 ^ 2 := by
  have key : ∀ (P : Finset torusLoop.SnakeEdge) (e a b : torusLoop.SnakeEdge), P = {e, a, b} →
      a ≠ b → e ≠ a → e ≠ b → (e.1 = (0, 1) ∨ e.1 = (1, 2)) → torusLoop.goodWeight hc w P =
        Sum.elim w (fun _ => 1) (torusLoop.edgeLabel a) *
          Sum.elim w (fun _ => 1) (torusLoop.edgeLabel b) := by
    rintro _ e a b rfl hab hea heb he
    rw [torusLoop.goodWeight_eq_matchingWeight_erase hc w (Finset.mem_insert_self e _)
      ((isCutEdge_torus e).2 he)]
    refine Eq.trans (Finset.prod_congr (Finset.ext fun x => ?_) fun _ _ => rfl)
      (Finset.prod_pair hab)
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    grind
  refine ⟨?_, ?_, ?_⟩
  · rw [key _ (torusEdge 0 1) (torusEdge 1 1) (torusEdge 1 3) rfl (by decide) (by decide)
      (by decide) (by decide), sq]
    rfl
  · rw [key _ (torusEdge 0 1) (torusEdge 0 3) (torusEdge 1 2) rfl (by decide) (by decide)
      (by decide) (by decide), sq]
    rfl
  · rw [key _ (torusEdge 1 2) (torusEdge 0 0) (torusEdge 0 2) (by decide) (by decide) (by decide)
      (by decide) (by decide), sq]
    rfl

/-- So the loop on the torus has the element `(a² + b² + c²)/(a b)`. -/
theorem sum_goodWeight_torus (hc : torusLoop.IsClosed) (w : Fin 3 → ℚ) :
    (∑ P ∈ torusLoop.goodMatchings, torusLoop.goodWeight hc w P) / (w 0 * w 1) =
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / (w 0 * w 1) := by
  have h : torusLoop.goodMatchings =
      {{torusEdge 0 1, torusEdge 1 1, torusEdge 1 3},
        {torusEdge 0 1, torusEdge 0 3, torusEdge 1 2},
        {torusEdge 0 0, torusEdge 0 2, torusEdge 1 2}} :=
    Finset.ext fun P => by rw [goodMatchings_torus]; simp
  obtain ⟨h0, h2, h1⟩ := goodWeight_torus hc w
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h0, h1, h2]
  ring

/-- With the boundary segments weighing one, a good matching on the annulus. -/
theorem goodWeight_annulus (hc : annulusLoop.IsClosed) (w : Fin 3 → ℚ) :
    annulusLoop.goodWeight hc w
      {annulusEdge 0 0, annulusEdge 1 0, annulusEdge 1 2, annulusEdge 2 2} = w 0 ^ 2 * w 1 := by
  have hcut : ∃ e ∈ ({annulusEdge 0 0, annulusEdge 1 0, annulusEdge 1 2, annulusEdge 2 2} :
      Finset annulusLoop.SnakeEdge), annulusLoop.IsCutEdge e :=
    ⟨annulusEdge 2 2, by decide, (isCutEdge_annulus _).2 (Or.inr rfl)⟩
  have h := annulusLoop.goodWeight_mul_cut hc w hcut
  rw [show annulusLoop.cutLabel hc.1 = Sum.inr 0 from cutLabel_values.2, Sum.elim_inr, mul_one] at h
  rw [h, CrossingPath.matchingWeight, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)]
  show w 0 * (w 1 * (w 0 * 1)) = _
  ring

/-- The band-graph weight of each lift is its snake-graph weight with a copy of the cut edge left
out, the same for both copies when the lift has both; the weight of a boundary cut edge is one, so
on the annulus it is the snake-graph weight of the whole lift. -/
theorem goodWeight_snake (hc : torusLoop.IsClosed) (ha : annulusLoop.IsClosed) (w : Fin 3 → ℚ) :
    (∀ P ∈ torusLoop.goodMatchings, ∀ e ∈ P, e.1 = (0, 1) ∨ e.1 = (1, 2) →
        torusLoop.goodWeight hc w P = torusLoop.matchingWeight w (P.erase e)) ∧
      ∀ P ∈ annulusLoop.goodMatchings,
        annulusLoop.goodWeight ha w P = annulusLoop.matchingWeight w P := by
  refine ⟨fun P _ e he h =>
    (torusLoop.goodWeight_eq_matchingWeight_erase hc w he ((isCutEdge_torus e).2 h)).trans
      (congrArg _ (by ext x; simp)), fun P hP => ?_⟩
  have hcut : ∃ e ∈ P, annulusLoop.IsCutEdge e := (annulusLoop.mem_goodMatchings.1 hP).2
  have h := annulusLoop.goodWeight_mul_cut ha w hcut
  rwa [show annulusLoop.cutLabel ha.1 = Sum.inr 0 from cutLabel_values.2, Sum.elim_inr, mul_one] at h

end MarkedSurface.BandGraphTest

end
