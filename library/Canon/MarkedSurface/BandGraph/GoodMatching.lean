/-
Good matchings of band graphs.
-/
import Canon.MarkedSurface.SnakeGraph.Graph
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Band graphs

The band graph of a loop is the snake graph of a closed path of triangles with the two copies of
the cut edge, the third side of the first triangle, identified. Its good matchings are those to
which a perfect matching of the snake graph descends: one that contains a copy of the cut edge,
which is then left out.

## Main definitions

* `MarkedSurface.CrossingPath.IsClosed`: a path of triangles closes up.
* `MarkedSurface.CrossingPath.IsCutEdge`: the two copies of the cut edge.
* `MarkedSurface.CrossingPath.goodMatchings`: the good matchings, lifted to the snake graph.
* `MarkedSurface.CrossingPath.BandEdge`: the edges of the band graph.
* `MarkedSurface.CrossingPath.descent`: the good matching to which its lift descends.
* `MarkedSurface.CrossingPath.goodWeight`: the weight of a good matching.
-/

open scoped Classical

noncomputable section

namespace MarkedSurface

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ}

namespace CrossingPath

variable (c : CrossingPath side d)

/-- The path `c` *closes up*: its last triangle is its first one, entered at the last crossing by
another side than the one by which it is first left. So the third side of this triangle, where a
band graph is cut, is determined, and a loop along `c` never turns back. On a surface without
punctures the closed paths are those of the loops that do not contract.

See more: msw-bases-cluster-algebras p.16
Convention: a path without crossings does not close up; the surface may have punctures, which the source excludes: then a path round one closes up, as a loop that contracts only across a puncture counts as one that does not contract. -/
def IsClosed : Prop :=
  0 < d ∧ c.face 0 = c.face (Fin.last d) ∧
    ∀ j j' : Fin d, (j : ℕ) + 1 = d → (j' : ℕ) = 0 → c.entry j ≠ c.exit j'

/-- The edge `e` of the snake graph is one of the two copies of the *cut edge* of a closed path:
with `a` the side of the first triangle that is neither the side `exit 0` nor the side of the last
entry, it is `a` in the first tile or `a` in the last tile.

See more: msw-bases-cluster-algebras p.17
Convention: for a path that does not close up the notion is not used. -/
def IsCutEdge (e : c.SnakeEdge) : Prop :=
  ∃ j j' : Fin d, (j : ℕ) = 0 ∧ (j' : ℕ) + 1 = d ∧
    ((e.1.1 = j ∧ e.1.2 = if c.entry j' = c.exit j + 1 then 1 else 0) ∨
      (e.1.1 = j' ∧ e.1.2 = if c.exit j = c.entry j' + 1 then 3 else 2))

/-- The arc or boundary segment on the cut edge of a path with crossings: the side of the first
triangle that is neither the side of the first exit nor the side of the last entry, the three
sides `0, 1, 2` having sum zero modulo three. -/
def cutLabel (hd : 0 < d) : ι ⊕ E :=
  side (c.face 0) (-(c.exit ⟨0, hd⟩ + c.entry ⟨d - 1, Nat.sub_lt hd one_pos⟩))

/-- Both copies of the cut edge are labelled by it. -/
theorem edgeLabel_of_isCutEdge (hc : c.IsClosed) {e : c.SnakeEdge} (he : c.IsCutEdge e) :
    c.edgeLabel e = c.cutLabel hc.1 := by
  obtain ⟨⟨j, i⟩, he'⟩ := e
  obtain ⟨a, b, ha, hb, h⟩ := he
  have ha' : (⟨0, hc.1⟩ : Fin d) = a := Fin.ext ha.symm
  have hb' : (⟨d - 1, Nat.sub_lt hc.1 one_pos⟩ : Fin d) = b := Fin.ext (by simp; omega)
  have h0 : a.castSucc = 0 := Fin.ext (by simpa using ha)
  have hl : b.succ = Fin.last d := Fin.ext (by simpa using hb)
  have key : ∀ x y : Fin 3, y ≠ x →
      ((if y = x + 1 then x + 2 else x + 1) = -(x + y) ∧
        (if x = y + 1 then y + 2 else y + 1) = -(x + y)) := by decide
  obtain ⟨k1, k2⟩ := key _ _ (hc.2.2 b a hb ha)
  rcases h with ⟨hj, hi⟩ | ⟨hj, hi⟩
  all_goals
    simp only at hj hi
    subst hj hi
    simp only [edgeLabel, cutLabel, ha', hb']
  · rw [← k1, h0]; split_ifs <;> rfl
  · rw [← k2, hl, ← hc.2.1]; split_ifs <;> rfl

/-- The cut edge of a path with crossings has exactly two copies in the snake graph. -/
theorem exists_cut_copies (hd : 0 < d) :
    ∃ e₁ e₂ : c.SnakeEdge, e₁ ≠ e₂ ∧ ∀ e, c.IsCutEdge e ↔ e = e₁ ∨ e = e₂ := by
  let a : Fin d := ⟨0, hd⟩
  let b : Fin d := ⟨d - 1, Nat.sub_lt hd one_pos⟩
  have hne : ∀ (p q : Prop) [Decidable p] [Decidable q],
      ((if p then 1 else 0 : Fin 4) ≠ if q then 3 else 2) := by
    intro p q _ _; split_ifs <;> decide
  refine ⟨⟨(a, if c.entry b = c.exit a + 1 then 1 else 0), fun j hj => absurd hj (Nat.succ_ne_zero _)⟩,
    ⟨(b, if c.exit a = c.entry b + 1 then 3 else 2), fun j _ => by
      simp only [sharedIn]; split_ifs <;> simp [Fin.ext_iff]⟩,
    fun h => hne _ _ (congrArg (fun e : c.SnakeEdge => e.1.2) h), fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨j, j', hj, hj', h⟩
    obtain rfl : j = a := Fin.ext hj
    obtain rfl : j' = b := Fin.ext (show (j' : ℕ) = d - 1 by omega)
    exact h.imp (fun h => Subtype.ext (Prod.ext h.1 h.2)) fun h => Subtype.ext (Prod.ext h.1 h.2)
  · rintro (rfl | rfl)
    · exact ⟨a, b, rfl, Nat.sub_add_cancel hd, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, b, rfl, Nat.sub_add_cancel hd, Or.inr ⟨rfl, rfl⟩⟩

/-- The *edges of the band graph* of a closed path: the edges of its snake graph, the two copies
of the cut edge being one edge. The ends of the two copies are identified as well, which a type of
edges does not record.

See more: msw-bases-cluster-algebras p.17
Convention: only closed paths have band graphs; for others the type has no meaning and is not used. -/
def BandEdge : Type :=
  Quot fun e e' : c.SnakeEdge => c.IsCutEdge e ∧ c.IsCutEdge e'

/-- The edge of the band graph that an edge of the snake graph becomes. -/
def toBandEdge (e : c.SnakeEdge) : c.BandEdge :=
  Quot.mk _ e

instance : Fintype c.BandEdge :=
  Fintype.ofSurjective c.toBandEdge Quot.mk_surjective

/-- The good matching of the band graph to which a perfect matching `P` of the snake graph
*descends*: the edges of the band graph all of whose copies in the snake graph lie in `P`. So of
the copies of the cut edge in `P` one is left out.

See more: msw-bases-cluster-algebras p.18
Convention: the matchings `P` that descend to good matchings are those in `goodMatchings`; for other sets of edges the value has no meaning. -/
def descent (P : Finset c.SnakeEdge) : Finset c.BandEdge :=
  Finset.univ.filter fun b => ∀ e, c.toBandEdge e = b → e ∈ P

/-- The vertices of the band graph: those of the snake graph, with the ends `x` and `y` of one copy
of the cut edge glued to the ends `x'` and `y'` of the other. -/
def BandVertex (x y x' y' : c.SnakeVertex) : Type :=
  Quot fun u u' : c.SnakeVertex => (u = x ∧ u' = x') ∨ (u = y ∧ u' = y')

/-- The set `Q` of edges of the band graph is a good matching of it. It is a perfect matching: each
vertex of the band graph is an end of exactly one edge of `Q`. And the two vertices at which the cut
edge ends are matched with each other by this edge, or both by edges on one side of it, the side of
its copy `e`, so that in the snake graph no edge of `Q` meets the other copy `e'`. -/
def IsGoodMatching (Q : Finset c.BandEdge) : Prop :=
  ∃ (e e' : c.SnakeEdge) (x y x' y' : c.SnakeVertex), e ≠ e' ∧ c.IsCutEdge e ∧ c.IsCutEdge e' ∧
    c.edgeEnds e = s(x, y) ∧ c.edgeEnds e' = s(x', y') ∧
    (∀ v : c.BandVertex x y x' y',
      ∃! b, b ∈ Q ∧ ∃ f u, c.toBandEdge f = b ∧ Quot.mk _ u = v ∧ u ∈ c.edgeEnds f) ∧
    (c.toBandEdge e ∈ Q ∨ ∀ f, c.toBandEdge f ∈ Q → x' ∉ c.edgeEnds f ∧ y' ∉ c.edgeEnds f)

/-- The *good matchings* of the band graph of a closed path, as the perfect matchings `P` of the
snake graph that descend to them: those for which the set `descent P` of edges of the band graph is
a good matching of it. There is one for each good matching, and they are the perfect matchings that
contain a copy of the cut edge (`mem_goodMatchings`). With two or more crossings, as there always
are on a surface without punctures, it makes no difference which end of one copy is glued to a given
end of the other. A path without crossings has none.

See more: msw-bases-cluster-algebras p.17
See more: msw-bases-cluster-algebras p.18
Convention: a good matching is recorded, as on p.18, by its unique lift: a copy of the cut edge is added at its two free vertices, or the second copy if it has that edge; only closed paths have band graphs: others get a default, empty without crossings, never used. The copies may be glued either way. In full: a good matching is recorded, as in the remark on p.18, by its unique lift, which adds a copy of the cut edge at the end with two free vertices, or the second copy if it has that edge; for others the formula gives a default without meaning, empty if there is no crossing, never used; the ends of the two copies may be glued either way, which gives the same matchings if there are two or more crossings, as there always are without punctures. -/
def goodMatchings : Finset (Finset c.SnakeEdge) :=
  c.perfectMatchings.filter fun P => c.IsGoodMatching (c.descent P)

/-- The arc or boundary segment that labels an edge of the band graph: the label of each of its
copies in the snake graph. -/
def bandLabel (hc : c.IsClosed) : c.BandEdge → ι ⊕ E :=
  Quot.lift c.edgeLabel fun _ _ h =>
    (c.edgeLabel_of_isCutEdge hc h.1).trans (c.edgeLabel_of_isCutEdge hc h.2).symm

/-- The *weight* of a good matching of the band graph of a closed path, given by its lift `P` to
the snake graph: the product of the weights of the labels of its edges. For a matching of a snake
graph, without identified edges, the weight is `matchingWeight`, and `goodWeight` is that weight of
`P` with either copy of the cut edge that it contains left out
(`goodWeight_eq_matchingWeight_erase`).

See more: msw-bases-cluster-algebras p.17
See more: msw-bases-cluster-algebras p.19
Convention: only for closed paths, as band graphs are, the snake-graph case of the definition being `matchingWeight`; the argument is the lift in the snake graph, as in `goodMatchings`, so it contains a copy of the cut edge, and if both then one remains in the good matching `descent P`. -/
def goodWeight (hc : c.IsClosed) {A : Type*} [CommMonoid A] (w : ι → A)
    (P : Finset c.SnakeEdge) : A :=
  ∏ b ∈ c.descent P, Sum.elim w (fun _ => 1) (c.bandLabel hc b)

/-- Two edges of the snake graph become one edge of the band graph if they are both copies of the
cut edge. -/
theorem toBandEdge_eq_iff {e e' : c.SnakeEdge} :
    c.toBandEdge e = c.toBandEdge e' ↔ e = e' ∨ c.IsCutEdge e ∧ c.IsCutEdge e' := by
  refine ⟨fun h => ?_, fun h => h.elim (congrArg _) (Quot.sound ·)⟩
  have h' : (if c.IsCutEdge e then none else some e) = if c.IsCutEdge e' then none else some e' :=
    congrArg (Quot.lift (fun e => if c.IsCutEdge e then none else some e)
      fun _ _ h => by rw [if_pos h.1, if_pos h.2]) h
  split_ifs at h' with h1 h2 h2
  exacts [Or.inr ⟨h1, h2⟩, Or.inl (Option.some_injective _ h')]

/-- Each copy of the cut edge has an end, the corner off the diagonal of its tile, that is neither
its other end nor an end of the other copy. -/
theorem exists_edgeEnds_eq_of_isCutEdge {e e' : c.SnakeEdge} (he : c.IsCutEdge e)
    (he' : c.IsCutEdge e') (hne : e ≠ e') :
    ∃ x y, c.edgeEnds e = s(x, y) ∧ x ≠ y ∧ x ∉ c.edgeEnds e' := by
  have key : ∀ p q : Fin d × Fin 4, ((p.1 : ℕ) = 0 ∧ p.2 = 1 ∨ (p.1 : ℕ) + 1 = d ∧ p.2 = 3) →
      (Quot.mk _ p : c.SnakeVertex) = Quot.mk _ q → q = p := by
    intro p q hp h
    refine (congrArg (Quot.lift (fun r => r = p) fun r r' ⟨h1, h2⟩ => ?_) h).mp rfl
    have h3 : r ≠ p ∧ r' ≠ p := by
      constructor <;> rintro rfl <;> rcases hp with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · unfold sharedOut at h2; grind
      · have := r'.1.2; omega
      · omega
      · unfold sharedIn at h2; grind
    exact propext ⟨fun h => absurd h h3.1, fun h => absurd h h3.2⟩
  obtain ⟨p, hp, h1, h2, h3⟩ : ∃ p : Fin d × Fin 4,
      ((p.1 : ℕ) = 0 ∧ p.2 = 1 ∨ (p.1 : ℕ) + 1 = d ∧ p.2 = 3) ∧
      (e.1 = p ∨ (e.1.1, e.1.2 + 1) = p) ∧ e'.1 ≠ p ∧ (e'.1.1, e'.1.2 + 1) ≠ p := by
    obtain ⟨j, j', hj, hj', h⟩ := he
    obtain ⟨i, i', hi, hi', h'⟩ := he'
    obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
    obtain rfl : i' = j' := Fin.ext (by omega)
    have : ¬ (e.1.1 = e'.1.1 ∧ e.1.2 = e'.1.2) := fun h => hne (Subtype.ext (Prod.ext h.1 h.2))
    rcases h with h | h
    · exact ⟨(i, 1), Or.inl ⟨hi, rfl⟩, by grind⟩
    · exact ⟨(i', 3), Or.inr ⟨hi', rfl⟩, by grind⟩
  have hp' := fun q => key p q hp
  have hne' : ∀ k : Fin 4, k + 1 ≠ k := by decide
  rcases h1 with rfl | rfl
  · exact ⟨_, _, rfl, fun h => hne' _ (congrArg Prod.snd (hp' _ h)), fun h =>
      (Sym2.mem_iff.1 h).elim (fun h => h2 (hp' _ h)) fun h => h3 (hp' _ h)⟩
  · exact ⟨_, _, Sym2.eq_swap, fun h => hne' _ (congrArg Prod.snd (hp' _ h)).symm, fun h =>
      (Sym2.mem_iff.1 h).elim (fun h => h2 (hp' _ h)) fun h => h3 (hp' _ h)⟩

/-- The good matchings are given by the perfect matchings of the snake graph that contain a copy of
the cut edge. -/
theorem mem_goodMatchings {P : Finset c.SnakeEdge} :
    P ∈ c.goodMatchings ↔ P ∈ c.perfectMatchings ∧ ∃ e ∈ P, c.IsCutEdge e := by
  refine Finset.mem_filter.trans (and_congr_right fun hP => ?_)
  replace hP : c.IsPerfectMatching P := (Finset.mem_filter.1 hP).2
  have huniq : ∀ {f f' u}, f ∈ P → u ∈ c.edgeEnds f → f' ∈ P → u ∈ c.edgeEnds f' → f = f' :=
    fun hf hu hf' hu' => (hP _).unique ⟨hf, hu⟩ ⟨hf', hu'⟩
  have hmem : ∀ f, c.toBandEdge f ∈ c.descent P ↔
      f ∈ P ∧ (c.IsCutEdge f → ∀ f', c.IsCutEdge f' → f' ∈ P) := by
    intro f
    simp only [descent, Finset.mem_filter, Finset.mem_univ, true_and, toBandEdge_eq_iff]
    grind
  constructor
  · rintro ⟨e, e', x, y, x', y', -, he, -, -, -, -, h⟩
    by_contra! hcut
    rcases h with h | h
    · exact hcut e ((hmem e).1 h).1 he
    · obtain ⟨f, ⟨hf, hx⟩, -⟩ := hP x'
      exact (h f ((hmem f).2 ⟨hf, fun hc => absurd hc (hcut f hf)⟩)).1 hx
  · rintro ⟨e', he'P, he'⟩
    obtain ⟨e, hne, hiff⟩ : ∃ e, e ≠ e' ∧ ∀ f, c.IsCutEdge f ↔ f = e ∨ f = e' := by
      obtain ⟨e₁, e₂, hne, hiff⟩ := c.exists_cut_copies (Fin.pos e'.1.1)
      rcases (hiff e').1 he' with rfl | rfl
      · exact ⟨e₂, hne.symm, fun x => (hiff x).trans or_comm⟩
      · exact ⟨e₁, hne, hiff⟩
    have he : c.IsCutEdge e := (hiff e).2 (Or.inl rfl)
    obtain ⟨x, y, h, hxy, hx⟩ := c.exists_edgeEnds_eq_of_isCutEdge he he' hne
    obtain ⟨x', y', h', hxy', hx'⟩ := c.exists_edgeEnds_eq_of_isCutEdge he' he hne.symm
    have hin : ∀ u, u ∈ c.edgeEnds e ↔ u = x ∨ u = y := fun u => by rw [h, Sym2.mem_iff]
    have hin' : ∀ u, u ∈ c.edgeEnds e' ↔ u = x' ∨ u = y' := fun u => by rw [h', Sym2.mem_iff]
    rw [hin'] at hx
    rw [hin] at hx'
    refine ⟨e, e', x, y, y', x', hne, he, he', h, h'.trans Sym2.eq_swap, fun v => ?_, ?_⟩
    · obtain ⟨w, rfl⟩ := Quot.mk_surjective v
      -- the representative of a vertex that is no end of `e'`
      let φ : c.SnakeVertex → c.SnakeVertex := fun u =>
        if u = y' then x else if u = x' then if y = y' then x else y else u
      have hφ : ∀ u u', (u = x ∧ u' = y') ∨ (u = y ∧ u' = x') → φ u = φ u' := by grind
      have hmk : ∀ u, (Quot.mk _ (φ u) : c.BandVertex x y y' x') = Quot.mk _ u := by
        have h1 : (Quot.mk _ x : c.BandVertex x y y' x') = Quot.mk _ y' :=
          Quot.sound (Or.inl ⟨rfl, rfl⟩)
        have h2 : (Quot.mk _ y : c.BandVertex x y y' x') = Quot.mk _ x' :=
          Quot.sound (Or.inr ⟨rfl, rfl⟩)
        grind
      have hout : ∀ u, φ u ∉ c.edgeEnds e' := by grind
      obtain ⟨f, ⟨hf, hfw⟩, -⟩ := hP (φ w)
      have hfe' : f ≠ e' := fun h => hout w (h ▸ hfw)
      refine ⟨c.toBandEdge f, ⟨(hmem f).2 ⟨hf, fun hc g hg => ?_⟩, f, φ w, rfl, hmk w, hfw⟩, ?_⟩
      · obtain rfl := ((hiff f).1 hc).resolve_right hfe'
        exact ((hiff g).1 hg).elim (· ▸ hf) (· ▸ he'P)
      · rintro _ ⟨hb, g, u, rfl, hu, hgu⟩
        obtain ⟨hg, hgc⟩ := (hmem g).1 hb
        replace hu : φ u = φ w := congrArg (Quot.lift φ hφ) hu
        by_cases hue : u ∈ c.edgeEnds e'
        · obtain rfl := huniq hg hgu he'P hue
          have : φ w ∈ c.edgeEnds e := by grind
          rw [huniq hf hfw (hgc he' e he) this]
          exact c.toBandEdge_eq_iff.2 (Or.inr ⟨he', he⟩)
        · have : φ u = u := by grind
          rw [huniq hg hgu hf (by rwa [← this, hu])]
    · by_cases heP : e ∈ P
      · exact Or.inl ((hmem e).2 ⟨heP, fun _ f hf => ((hiff f).1 hf).elim (· ▸ heP) (· ▸ he'P)⟩)
      · refine Or.inr fun f hf => ?_
        obtain ⟨hfP, hfc⟩ := (hmem f).1 hf
        have : ∀ u, u = x' ∨ u = y' → u ∉ c.edgeEnds f := fun u hu hf =>
          heP (hfc (huniq hfP hf he'P ((hin' u).2 hu) ▸ he') e he)
        exact ⟨this _ (Or.inr rfl), this _ (Or.inl rfl)⟩

/-- The good matchings as a part of the perfect matchings of the snake graph. -/
theorem goodMatchings_eq_filter :
    c.goodMatchings = c.perfectMatchings.filter fun P => ∃ e ∈ P, c.IsCutEdge e :=
  Finset.ext fun _ => by rw [mem_goodMatchings, Finset.mem_filter]

/-- Of the copies of the cut edge in a lift one is left out, whichever is taken, and then no two
edges become one. -/
theorem descent_eq_image_erase (hd : 0 < d) {P : Finset c.SnakeEdge} {e : c.SnakeEdge}
    (he : e ∈ P) (hcut : c.IsCutEdge e) :
    c.descent P = (P.erase e).image c.toBandEdge ∧ Set.InjOn c.toBandEdge (P.erase e) := by
  obtain ⟨e', hne, hiff⟩ : ∃ e', e' ≠ e ∧ ∀ x, c.IsCutEdge x ↔ x = e ∨ x = e' := by
    obtain ⟨e₁, e₂, hne, hiff⟩ := c.exists_cut_copies hd
    rcases (hiff e).1 hcut with rfl | rfl
    · exact ⟨e₂, hne.symm, hiff⟩
    · exact ⟨e₁, hne, fun x => (hiff x).trans or_comm⟩
  constructor
  · ext b
    obtain ⟨x, rfl⟩ : ∃ x, c.toBandEdge x = b := Quot.mk_surjective b
    simp only [descent, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      toBandEdge_eq_iff, Finset.mem_erase]
    constructor
    · intro h
      rcases eq_or_ne x e with rfl | hx
      · exact ⟨e', ⟨hne, h e' (Or.inr ⟨(hiff e').2 (Or.inr rfl), hcut⟩)⟩,
          Or.inr ⟨(hiff e').2 (Or.inr rfl), hcut⟩⟩
      · exact ⟨x, ⟨hx, h x (Or.inl rfl)⟩, Or.inl rfl⟩
    · grind
  · intro x hx y hy h
    rw [toBandEdge_eq_iff] at h
    grind

/-- The weight of a good matching is the snake-graph weight of its lift with a copy of the cut edge
left out, whichever copy in the lift is taken. -/
theorem goodWeight_eq_matchingWeight_erase (hc : c.IsClosed) {A : Type*} [CommMonoid A]
    (w : ι → A) {P : Finset c.SnakeEdge} {e : c.SnakeEdge} (he : e ∈ P) (hcut : c.IsCutEdge e) :
    c.goodWeight hc w P = c.matchingWeight w (P.erase e) := by
  obtain ⟨h, hinj⟩ := c.descent_eq_image_erase hc.1 he hcut
  rw [goodWeight, h, Finset.prod_image hinj]
  rfl

/-- For a lift of a good matching the weight times that of the cut edge is the weight of the
lift. -/
theorem goodWeight_mul_cut (hc : c.IsClosed) {A : Type*} [CommMonoid A] (w : ι → A)
    {P : Finset c.SnakeEdge} (hP : ∃ e ∈ P, c.IsCutEdge e) :
    c.goodWeight hc w P * Sum.elim w (fun _ => 1) (c.cutLabel hc.1) = c.matchingWeight w P := by
  obtain ⟨e, he, hcut⟩ := hP
  rw [c.goodWeight_eq_matchingWeight_erase hc w he hcut, ← c.edgeLabel_of_isCutEdge hc hcut]
  exact Finset.prod_erase_mul P _ he

/-- The weight of a good matching is the weight of its lift divided by that of the cut edge, when
the latter is not zero. -/
theorem goodWeight_eq_div (hc : c.IsClosed) {A : Type*} [CommGroupWithZero A] (w : ι → A)
    {P : Finset c.SnakeEdge} (hP : P ∈ c.goodMatchings)
    (hw : Sum.elim w (fun _ => 1) (c.cutLabel hc.1) ≠ 0) :
    c.goodWeight hc w P = c.matchingWeight w P / Sum.elim w (fun _ => 1) (c.cutLabel hc.1) := by
  rw [eq_div_iff hw]
  exact c.goodWeight_mul_cut hc w (c.mem_goodMatchings.1 hP).2

end CrossingPath

end MarkedSurface
