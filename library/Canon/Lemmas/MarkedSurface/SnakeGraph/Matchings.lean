/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.SnakeGraph.TileMatchings
import Canon.MarkedSurface.SnakeGraph.CrossingPath
import Mathlib.Algebra.Group.Fin.Basic
import Canon.MarkedSurface.SnakeGraph.Graph

/-!
# The perfect matchings of the snake graph of a path of triangles

The snake graph of a path of triangles is the graph of a snake of tiles, so its perfect matchings
are the edge sets of the allowed height vectors.  There is one minimal matching and every perfect
matching has one height set, the tiles of height one.

## Main definitions

* `MarkedSurface.CrossingPath.turn`: the turns of the snake of a path.
* `MarkedSurface.CrossingPath.heightMatching`: the matching of a height vector.

## Main results

* `MarkedSurface.CrossingPath.existsUnique_isMinimalMatching`: there is one minimal matching.
* `MarkedSurface.CrossingPath.isHeightSet_iff`: the height set of a matching.
-/

open Cluster.Snake
open scoped Classical

noncomputable section

namespace MarkedSurface.CrossingPath

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- Whether the triangle after the crossing `j` is left by the side before the side entered by. -/
def turn (j : ℕ) : Bool :=
  if h : j + 1 < d then decide (c.exit ⟨j + 1, h⟩ ≠ c.entry ⟨j, by omega⟩ + 1) else false

/-- The shared edge of two consecutive tiles, in both numberings. -/
theorem shared_eq {p q : Fin d} (h : (p : ℕ) + 1 = q) :
    c.sharedOut p q = outSide c.turn p ∧ c.sharedIn p q = inSide c.turn p := by
  obtain ⟨q, hq⟩ := q
  obtain rfl : (p : ℕ) + 1 = q := h
  by_cases e : c.exit ⟨(p : ℕ) + 1, by omega⟩ = c.entry p + 1 <;>
    simp [sharedOut, sharedIn, outSide, inSide, turn, e, hq]

/-- The condition on an edge of the snake graph. -/
theorem owned_iff (p : Fin d × Fin 4) :
    (∀ j : Fin d, (j : ℕ) + 1 = p.1 → p.2 ≠ c.sharedIn j p.1) ↔ Owned c.turn p.1 p.2 := by
  obtain ⟨⟨j, hj⟩, k⟩ := p
  rcases j with _ | j
  · simp [Owned]
  · refine ⟨fun h => ?_, fun h i hi => ?_⟩
    · simpa [Owned, (c.shared_eq (p := ⟨j, by omega⟩) (q := ⟨j + 1, hj⟩) rfl).2]
        using h ⟨j, by omega⟩ rfl
    · obtain rfl : (i : ℕ) = j := by simpa using hi
      simpa [Owned, (c.shared_eq (p := i) (q := ⟨i + 1, hj⟩) rfl).2] using h

/-- The first corner at a vertex of the snake graph. -/
def firstCorner : c.SnakeVertex → ℕ × Fin 4 :=
  Quot.lift (fun p => canon c.turn p.1 p.2) fun p q h => by
    obtain ⟨e, hk⟩ := h
    simp only [(c.shared_eq e).1, (c.shared_eq e).2] at hk
    rw [← e]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      cases t : c.turn p.1 <;> simp [outSide, inSide, canon, t, canon_three]

/-- A corner is one vertex with the first corner at it. -/
theorem mk_eq_mk_canon : ∀ (j : ℕ) (hj : j < d) (k : Fin 4), ∀ hi,
    (Quot.mk _ (⟨j, hj⟩, k) : c.SnakeVertex) =
      Quot.mk _ (⟨(canon c.turn j k).1, hi⟩, (canon c.turn j k).2) := by
  intro j
  induction j with
  | zero => intro hj k hi; rfl
  | succ j ih =>
    intro hj k hi
    obtain ⟨ho, hin⟩ := c.shared_eq (p := ⟨j, by omega⟩) (q := ⟨j + 1, hj⟩) rfl
    by_cases h1 : k = inSide c.turn j
    · have e : canon c.turn (j + 1) k = canon c.turn j (outSide c.turn j) := by
        subst h1; cases t : c.turn j <;> simp [canon, inSide, outSide, t]
      simp only [e]
      rw [← ih (by omega) _ (e ▸ hi)]
      exact (Quot.sound ⟨rfl, Or.inl ⟨ho.symm, h1.trans hin.symm⟩⟩).symm
    by_cases h2 : k = inSide c.turn j + 1
    · have e : canon c.turn (j + 1) k = canon c.turn j (outSide c.turn j + 1) := by
        subst h2; cases t : c.turn j <;> simp [canon, inSide, outSide, t]
      simp only [e]
      rw [← ih (by omega) _ (e ▸ hi)]
      exact (Quot.sound ⟨rfl, Or.inr ⟨by simp [ho], by simp [hin, h2]⟩⟩).symm
    · have e : canon c.turn (j + 1) k = (j + 1, k) := by
        cases t : c.turn j <;> simp_all [canon, inSide]
      simp only [e]

/-- A vertex is determined by its first corner. -/
theorem firstCorner_injective : Function.Injective c.firstCorner := by
  intro v w
  induction v using Quot.ind with | _ p =>
  induction w using Quot.ind with | _ q =>
  intro h
  have hp := (canon_fst c.turn p.1 p.2).1
  have hq := (canon_fst c.turn q.1 q.2).1
  refine (c.mk_eq_mk_canon p.1 p.1.2 p.2 (by omega)).trans
    (Eq.trans ?_ (c.mk_eq_mk_canon q.1 q.1.2 q.2 (by omega)).symm)
  simp only [firstCorner] at h
  simp only [h]

/-- An end of an edge, in terms of the tiles. -/
theorem mem_edgeEnds_iff (v : c.SnakeVertex) (e : c.SnakeEdge) :
    v ∈ c.edgeEnds e ↔ Inc c.turn (e.1.1, e.1.2) (c.firstCorner v) := by
  refine Sym2.mem_iff.trans (or_congr ?_ ?_) <;>
    exact ⟨by rintro rfl; rfl, fun h => c.firstCorner_injective h.symm⟩

/-- A set of edges as a set of tiles and sides. -/
def tileEdges (P : Finset c.SnakeEdge) (j : ℕ) (k : Fin 4) : Prop :=
  ∃ e ∈ P, (e.1.1 : ℕ) = j ∧ e.1.2 = k

/-- An edge is determined by its tile and side. -/
theorem edge_ext {e e' : c.SnakeEdge} (h1 : (e.1.1 : ℕ) = e'.1.1) (h2 : e.1.2 = e'.1.2) :
    e = e' :=
  Subtype.ext (Prod.ext (Fin.ext h1) h2)

/-- An edge is in a set if its tile and side are. -/
theorem mem_iff_tileEdges {P : Finset c.SnakeEdge} {e : c.SnakeEdge} :
    e ∈ P ↔ c.tileEdges P e.1.1 e.1.2 := by
  refine ⟨fun h => ⟨e, h, rfl, rfl⟩, ?_⟩
  rintro ⟨e', h, h1, h2⟩
  rwa [← c.edge_ext h1 h2]

/-- **The perfect matchings of the snake graph are those of its tiles.** -/
theorem isPerfectMatching_iff (P : Finset c.SnakeEdge) :
    c.IsPerfectMatching P ↔ IsMatching c.turn d (c.tileEdges P) := by
  constructor
  · intro h
    refine ⟨fun j k => ?_, fun j hj k => ?_⟩
    · rintro ⟨e, -, rfl, rfl⟩
      exact ⟨e.1.1.2, (c.owned_iff e.1).1 e.2⟩
    · obtain ⟨e, ⟨he, hv⟩, hu⟩ := h (Quot.mk _ (⟨j, hj⟩, k))
      refine ⟨((e.1.1 : ℕ), e.1.2), ⟨⟨e, he, rfl, rfl⟩, (c.mem_edgeEnds_iff _ e).1 hv⟩, ?_⟩
      rintro ⟨i, l⟩ ⟨⟨e', he', rfl, rfl⟩, hi⟩
      rw [hu e' ⟨he', (c.mem_edgeEnds_iff _ e').2 hi⟩]
  · intro h v
    induction v using Quot.ind with | _ p =>
    obtain ⟨⟨i, l⟩, ⟨⟨e, he, h1, h2⟩, hi⟩, hu⟩ := h.2 p.1 p.1.2 p.2
    subst h1 h2
    refine ⟨e, ⟨he, (c.mem_edgeEnds_iff _ e).2 hi⟩, fun e' ⟨he', hv'⟩ => ?_⟩
    have := hu ((e'.1.1 : ℕ), e'.1.2) ⟨⟨e', he', rfl, rfl⟩, (c.mem_edgeEnds_iff _ e').1 hv'⟩
    exact c.edge_ext (congrArg (fun x => x.1) this) (congrArg (fun x => x.2) this)

/-- The edges of a height vector. -/
def heightMatching (h : ℕ → Bool) : Finset c.SnakeEdge :=
  Finset.univ.filter fun e => ofHeight c.turn d h e.1.1 e.1.2

/-- The edges of a height vector, in terms of the tiles. -/
theorem tileEdges_heightMatching (h : ℕ → Bool) :
    c.tileEdges (c.heightMatching h) = ofHeight c.turn d h := by
  funext j k
  refine propext ⟨?_, fun e => ?_⟩
  · rintro ⟨e, he, rfl, rfl⟩
    exact (Finset.mem_filter.1 he).2
  · exact ⟨⟨(⟨j, e.1⟩, k), (c.owned_iff _).2 e.2.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl, rfl⟩

/-- A perfect matching is that of its height vector. -/
theorem heightMatching_heightOf {P : Finset c.SnakeEdge} (hP : c.IsPerfectMatching P) :
    c.heightMatching (heightOf c.turn (c.tileEdges P)) = P := by
  ext e
  rw [c.mem_iff_tileEdges, c.mem_iff_tileEdges, c.tileEdges_heightMatching,
    ← ((c.isPerfectMatching_iff P).1 hP).eq_ofHeight]

/-- An allowed height vector gives a perfect matching. -/
theorem isPerfectMatching_heightMatching {h : ℕ → Bool} (hA : Allowed c.turn d h) :
    c.IsPerfectMatching (c.heightMatching h) := by
  rw [c.isPerfectMatching_iff, c.tileEdges_heightMatching]
  exact isMatching_ofHeight hA

/-- The matching of the zero vector is minimal. -/
theorem isMinimalMatching_zero (hd : 0 < d) :
    c.IsMinimalMatching (c.heightMatching fun _ => false) := by
  refine ⟨c.isPerfectMatching_heightMatching allowed_false, fun e he j hj hk => ?_, ?_⟩
  · rw [(c.shared_eq hj).1] at hk
    rw [c.mem_iff_tileEdges, c.tileEdges_heightMatching, hk] at he
    exact (min_spec (b := c.turn) hd).2 _ (by omega) he
  · have : c.tileEdges (c.heightMatching fun _ => false) 0 1 := by
      rw [c.tileEdges_heightMatching]; exact (min_spec hd).1
    exact this

/-- A minimal matching is the matching of the zero vector. -/
theorem IsMinimalMatching.eq_zero {Pmin : Finset c.SnakeEdge} (hP : c.IsMinimalMatching Pmin) :
    Pmin = c.heightMatching fun _ => false := by
  obtain ⟨hp, hs, hfirst⟩ := hP
  have key := ((c.isPerfectMatching_iff Pmin).1 hp).eq_min hfirst (fun j hj => by
    rintro ⟨e, he, rfl, hk⟩
    exact hs e he ⟨e.1.1 + 1, hj⟩ rfl (by rw [hk, (c.shared_eq rfl).1]))
  ext e
  rw [c.mem_iff_tileEdges, c.mem_iff_tileEdges, c.tileEdges_heightMatching, key]

/-- **The snake graph has exactly one minimal matching.** -/
theorem existsUnique_isMinimalMatching (hd : 0 < d) : ∃! P, c.IsMinimalMatching P :=
  ⟨_, c.isMinimalMatching_zero hd, fun _ h => h.eq_zero⟩

/-- The parity of the tiles of a set at an edge. -/
theorem odd_card_tiles_iff (J : Finset (Fin d)) (e : c.SnakeEdge) :
    Odd (J.filter fun j => ∃ i, c.IsTileEdge j i e).card ↔
      ¬ (e.1.1 ∈ J ↔
        e.1.2 = outSide c.turn e.1.1 ∧ ∃ h : (e.1.1 : ℕ) + 1 < d, ⟨e.1.1 + 1, h⟩ ∈ J) := by
  obtain ⟨⟨j, k⟩, he⟩ := e
  have key : ∀ t : Fin d, (∃ i, c.IsTileEdge t i ⟨(j, k), he⟩) ↔
      t = j ∨ ((j : ℕ) + 1 = t ∧ k = outSide c.turn j) := by
    intro t
    constructor
    · rintro ⟨i, h | ⟨h, -, hk⟩⟩
      · exact Or.inl (congrArg Prod.fst h).symm
      · exact Or.inr ⟨h, by rw [← (c.shared_eq h).1]; exact hk⟩
    · rintro (rfl | ⟨h, hk⟩)
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨_, Or.inr ⟨h, rfl, by rw [(c.shared_eq h).1]; exact hk⟩⟩
  simp only [key]
  have h2 : ∀ (a a' : Fin d), a ≠ a' → ({a, a'} : Finset (Fin d)).card = 2 :=
    fun a a' h => Finset.card_pair h
  by_cases hJ : k = outSide c.turn j ∧ ∃ h : (j : ℕ) + 1 < d, (⟨j + 1, h⟩ : Fin d) ∈ J
  · obtain ⟨hk, hj, hm⟩ := hJ
    by_cases hjJ : j ∈ J
    · have : J.filter (fun t => t = j ∨ ((j : ℕ) + 1 = t ∧ k = outSide c.turn j)) =
          {j, ⟨j + 1, hj⟩} := by
        ext t; simp [hk, Fin.ext_iff]; grind
      rw [this, h2 _ _ (by simp [Fin.ext_iff])]
      simp [hjJ, hk, hj, hm]
    · have : J.filter (fun t => t = j ∨ ((j : ℕ) + 1 = t ∧ k = outSide c.turn j)) =
          {⟨j + 1, hj⟩} := by
        ext t; simp [hk, Fin.ext_iff]; grind
      rw [this, Finset.card_singleton]
      simp [hjJ, hk, hj, hm]
  · have : J.filter (fun t => t = j ∨ ((j : ℕ) + 1 = t ∧ k = outSide c.turn j)) =
        if j ∈ J then {j} else ∅ := by
      ext t; split <;> simp [Fin.ext_iff] <;> grind
    rw [this]
    by_cases hjJ : j ∈ J <;> simp [hjJ, hJ]

/-- **The height set of a perfect matching is the set of its tiles of height one.** -/
theorem isHeightSet_iff {Pmin P : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (hP : c.IsPerfectMatching P) (J : Finset (Fin d)) :
    c.IsHeightSet Pmin P J ↔
      J = Finset.univ.filter fun j : Fin d => heightOf c.turn (c.tileEdges P) j = true := by
  have hM := (c.isPerfectMatching_iff P).1 hP
  have hA := hM.allowed
  have hmem : ∀ e : c.SnakeEdge, (e ∈ P ↔ e ∈ Pmin) ↔
      (heightOf c.turn (c.tileEdges P) e.1.1 = true ↔ e.1.2 = outSide c.turn e.1.1 ∧
        (e.1.1 : ℕ) + 1 < d ∧ heightOf c.turn (c.tileEdges P) (e.1.1 + 1) = true) := by
    intro e
    rw [← ofHeight_iff_min hA e.1.1.2 ((c.owned_iff e.1).1 e.2), ← hM.eq_ofHeight,
      hmin.eq_zero, c.mem_iff_tileEdges, c.mem_iff_tileEdges, c.tileEdges_heightMatching]
  simp only [IsHeightSet, hmin, hP, true_and, hmem, odd_card_tiles_iff, not_iff_not]
  constructor
  · intro h
    suffices key : ∀ j (hj : j < d), ((⟨j, hj⟩ : Fin d) ∈ J ↔
        heightOf c.turn (c.tileEdges P) j = true) by
      ext j; simp [key j j.2]
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 := h ⟨(⟨0, hj⟩, 1), (c.owned_iff _).2 trivial⟩
      have : (1 : Fin 4) ≠ outSide c.turn 0 := by cases t : c.turn 0 <;> simp [outSide, t]
      simp only [this, false_and, iff_false] at h1
      exact (not_iff_not.1 h1).symm
    | succ j ih =>
      intro hj
      have ho : Owned c.turn j (outSide c.turn j) := by
        rcases j with _ | j
        · trivial
        · cases t : c.turn (j + 1) <;> cases t' : c.turn j <;> simp [Owned, outSide, inSide, t, t']
      have h1 := h ⟨(⟨j, by omega⟩, outSide c.turn j), (c.owned_iff _).2 ho⟩
      simp only [hj, true_and, exists_true_left] at h1
      have h2 := ih (by omega)
      tauto
  · rintro rfl e
    simp

/-- **Every perfect matching has exactly one height set.** -/
theorem existsUnique_isHeightSet {Pmin P : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) (hP : c.IsPerfectMatching P) :
    ∃! J, c.IsHeightSet Pmin P J :=
  ⟨_, (c.isHeightSet_iff hmin hP _).2 rfl, fun _ h => (c.isHeightSet_iff hmin hP _).1 h⟩

end MarkedSurface.CrossingPath
