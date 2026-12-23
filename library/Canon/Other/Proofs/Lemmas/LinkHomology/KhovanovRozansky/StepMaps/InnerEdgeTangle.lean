import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Renaming.Points
import Canon.Other.Proofs.LinkHomology.KhovanovRozansky.StepMap

/-!
# The inside of a step as a code with one mark on each inner edge

When the inside of a replacement has no arc and one mark on each of its sides, it is a tangle code
whose edges between crossings are the sides, marked once each, and whose ends are the slots off
the sides, each with a matched mark of its own.

## Main results

* `exists_tangleEmbedding_onInnerEdges`: the inside of the first diagram as such a code;
* `exists_innerTangle_of_sides`: the inside of both.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial Sum

variable {b : ℕ} {D D' : LinkDiagram}

/-- The mark at a slot lies on the edge at it. -/
lemma LinkMarking.markLiesOn_slotVariable {μ : LinkMarking D} {y : Fin D.numCrossings × Fin 4}
    {m : μ.InternalMark} (h : μ.slotVariable y = X m) : μ.MarkLiesOn m (inl y) := by
  by_cases hs : isSource (VirtualTangleDiagram.ofLinkDiagram D) (inl y) = true
  · obtain rfl := X_injective ((μ.slotVariable_of_isSource hs).symm.trans h)
    exact Or.inl rfl
  · obtain ⟨h', k, hk⟩ := μ.exists_slotVariable_of_not_isSource hs
    obtain rfl := X_injective (hk.symm.trans h)
    exact Or.inr rfl

/-- A mark on an edge lies on it at both ends. -/
lemma LinkMarking.MarkLiesOn.edge {μ : LinkMarking D} {m : μ.InternalMark}
    {y : Fin D.numCrossings × Fin 4} (h : μ.MarkLiesOn m (inl y)) :
    μ.MarkLiesOn m (inl (D.edge y)) := by
  rcases m with m | m
  · exact h.elim (fun h => Or.inr (by rw [D.edge_edge]; exact h)) Or.inl
  · exact h.elim

/-- A mark lies on one edge only. -/
lemma LinkMarking.MarkLiesOn.eq_or {μ : LinkMarking D} {m : μ.InternalMark}
    {y z : Fin D.numCrossings × Fin 4} (h : μ.MarkLiesOn m (inl y))
    (h' : μ.MarkLiesOn m (inl z)) : z = y ∨ z = D.edge y := by
  rcases m with m | m
  · rcases h with h | h <;> rcases h' with h' | h' <;>
      have e := Sum.inl_injective (h.symm.trans h')
    exacts [.inl e.symm, .inr (by rw [e, D.edge_edge]), .inr e.symm,
      .inl (D.edge.injective e).symm]
  · exact h.elim

/-- Equal variables at two slots with a mark each name the same mark. -/
lemma LinkMarking.exists_mark_slotVariable (μ : LinkMarking D) :
    ∃ v : Fin D.numCrossings × Fin 4 → μ.InternalMark, ∀ y, μ.slotVariable y = X (v y) := by
  have h := fun y => μ.exists_slotVariable_eq y
  choose x k hk using h
  exact ⟨fun y => inl ⟨x y, k y⟩, hk⟩

variable {T : VirtualTangleDiagram b}

/-- If nothing is inside but crossings forming the code `T` and the marks on the given sides, which
are the edges between the crossings of `T`, then `T` with one mark on each inner edge is that
inside, and its ends have matched marks. -/
theorem exists_tangleEmbedding_onInnerEdges (L : DiagramMatching D D')
    (hfree : T.numFreeCircles = 0) (hends : ∀ j, (T.edge (inr j)).isLeft)
    (ψ : Fin T.numCrossings ↪ Fin D.numCrossings)
    (hS : ∀ c, L.crossings c = none ↔ c ∈ Set.range ψ)
    (hpos : ∀ x, D.isPositive (ψ x) = T.isPositive x)
    (hedge : ∀ x y, T.edge (inl x) = inl y → D.edge (ψ x.1, x.2) = (ψ y.1, y.2))
    (sides : List (Fin D.numCrossings × Fin 4))
    (hmem : ∀ z ∈ sides, ∃ x, (T.edge (inl x)).isLeft ∧ (ψ x.1, x.2) = z)
    (hside : ∀ x, (T.edge (inl x)).isLeft →
      (ψ x.1, x.2) ∈ sides ∨ D.edge (ψ x.1, x.2) ∈ sides)
    (hmarks : ∀ m, L.marks m = none ↔ ∃ z ∈ sides.map inl, L.marking.MarkLiesOn m z)
    (hone : ∀ z ∈ sides.map inl, ∀ m l, L.marking.MarkLiesOn m z →
      L.marking.MarkLiesOn l z → m = l)
    (hbound : L.HasDistinctBoundary) (harcs : ∀ j, L.arcs j ≠ none) :
    ∃ ι : TangleEmbedding L.marking (Marking.onInnerEdges T), ι.crossing = ψ ∧
      (∀ r, L.arcs r = none ↔ r ∈ Set.range ι.arc) ∧
      (∀ m, L.marks m = none ↔ m ∈ Set.range (ι.mark ∘ inl)) ∧
      ∀ j x, T.edge (inr j) = inl x →
        L.marking.slotVariable (ψ x.1, x.2) = X (ι.mark (inr j)) ∧
          ∃ m', m' ∈ L.marks (ι.mark (inr j)) := by
  obtain ⟨v₀, hv₀⟩ := L.marking.exists_mark_slotVariable
  set Ψ : Fin T.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4 := fun x => (ψ x.1, x.2)
    with hΨ
  have hΨi : Function.Injective Ψ := fun x y h =>
    Prod.ext (ψ.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
  set v := fun x => v₀ (Ψ x) with hv
  have hlies : ∀ x, L.marking.MarkLiesOn (v x) (inl (Ψ x)) := fun x =>
    LinkMarking.markLiesOn_slotVariable (hv₀ _)
  -- a mark on a side is at a slot of an inner edge
  have honSide : ∀ x, (T.edge (inl x)).isLeft → ∃ z ∈ sides.map inl,
      L.marking.MarkLiesOn (v x) z := fun x hx => by
    rcases hside x hx with h | h
    exacts [⟨_, List.mem_map_of_mem h, hlies x⟩, ⟨_, List.mem_map_of_mem h, (hlies x).edge⟩]
  have hinner : ∀ x z, z ∈ sides → L.marking.MarkLiesOn (v x) (inl z) →
      (T.edge (inl x)).isLeft := by
    intro x z hz h
    obtain ⟨w, hw, rfl⟩ := hmem z hz
    obtain ⟨w', hw'⟩ := Sum.isLeft_iff.1 hw
    rcases h.eq_or (hlies x) with e | e
    · rwa [hΨi e]
    · rw [hedge w w' hw'] at e
      rw [hΨi e, ← hw', T.edge_edge]
      rfl
  have hsame : ∀ x y, T.edge (inl x) = inl y → v x = v y := by
    intro x y h
    have hy : L.marking.MarkLiesOn (v y) (inl (Ψ x)) := by
      have := (hlies y).edge
      rwa [show D.edge (Ψ y) = Ψ x from
        (congrArg D.edge (hedge x y h)).symm.trans (D.edge_edge _)] at this
    rcases hside x (by rw [h]; rfl) with hs | hs
    exacts [hone _ (List.mem_map_of_mem hs) _ _ (hlies x) hy,
      hone _ (List.mem_map_of_mem hs) _ _ (hlies x).edge hy.edge]
  have hinj : ∀ x y, v x = v y → x = y ∨ T.edge (inl x) = inl y := by
    intro x y h
    by_cases hx : (T.edge (inl x)).isLeft
    · obtain ⟨x', hx'⟩ := Sum.isLeft_iff.1 hx
      rcases (hlies x).eq_or (h ▸ hlies y) with e | e
      · exact .inl (hΨi e).symm
      · rw [hedge x x' hx'] at e
        exact .inr (hΨi e ▸ hx')
    · have hm : L.marks (v x) ≠ none := fun hn => by
        obtain ⟨z, hz, hzx⟩ := (hmarks _).1 hn
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact hx (hinner x w hw hzx)
      obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.1 hm
      have e := hbound (.inl ⟨Ψ x, (hS _).2 ⟨_, rfl⟩⟩) (.inl ⟨Ψ y, (hS _).2 ⟨_, rfl⟩⟩)
        (v x) m' hm' (hv₀ _) ((hv₀ _).trans (congrArg X h.symm))
      exact .inl (hΨi (congrArg Subtype.val (Sum.inl_injective e)))
  -- the slot at which a mark of the code is read
  have hleft : ∀ x : DiagramEdge T, ∀ _ : Fin ((Marking.onInnerEdges T).edgeMarks x),
      x.1.isLeft ∧ (T.edge x.1).isLeft := fun x k => by
    by_contra h
    have hk := k.2
    simp only [Marking.onInnerEdges, Bool.and_eq_true, if_neg h] at hk
    exact Nat.not_lt_zero _ hk
  let rep : (Marking.onInnerEdges T).InternalMark ⊕ Fin b → Fin T.numCrossings × Fin 4 :=
    Sum.elim (Sum.elim (fun m => m.1.1.getLeft (hleft m.1 m.2).1) fun m => (hfree ▸ m.1).elim0)
      fun j => (T.edge (inr j)).getLeft (hends j)
  have hrep : ∀ m, (inl (rep (inl (inl m))) : _ ⊕ Fin b) = m.1.1 := fun m => Sum.inl_getLeft _ _
  have hrepEnd : ∀ j, (inl (rep (inr j)) : _ ⊕ Fin b) = T.edge (inr j) := fun j =>
    Sum.inl_getLeft _ _
  have hmark : Function.Injective fun a => v (rep a) := by
    have hno : ∀ f : Fin T.numFreeCircles, False := fun f => (hfree ▸ f).elim0
    rintro ((⟨x, k⟩ | ⟨f, -⟩) | j) ((⟨x', k'⟩ | ⟨f', -⟩) | j') h <;>
      [skip; exact (hno f').elim; skip; exact (hno f).elim; exact (hno f).elim; exact (hno f).elim;
        skip; exact (hno f').elim; skip]
    · have hx := hrep ⟨x, k⟩
      have hx' := hrep ⟨x', k'⟩
      simp only at hx hx'
      rcases hinj _ _ h with e | e
      · obtain rfl : x = x' := Subtype.ext (by rw [← hx, ← hx', e])
        have : (Marking.onInnerEdges T).edgeMarks x ≤ 1 := by
          simp only [Marking.onInnerEdges]; split <;> simp
        obtain rfl : k = k' := Fin.ext (by omega)
        rfl
      · rw [hx] at e
        have h1 := x.2
        have h2 := x'.2
        rw [← hx', ← e, isSource_edge, h1] at h2
        simp at h2
    · have hx := hrep ⟨x, k⟩
      have hj := hrepEnd j'
      simp only at hx hj
      have hl := (hleft x k).2
      rcases hinj _ _ h with e | e
      · rw [← hx, e, hj, T.edge_edge] at hl
        simp at hl
      · have := congrArg T.edge e
        rw [T.edge_edge, hj, T.edge_edge] at this
        exact absurd this Sum.inl_ne_inr
    · have hx := hrep ⟨x', k'⟩
      have hj := hrepEnd j
      simp only at hx hj
      have hl := (hleft x' k').2
      rcases hinj _ _ h with e | e
      · rw [← hx, ← e, hj, T.edge_edge] at hl
        simp at hl
      · rw [hj, T.edge_edge] at e
        exact absurd e Sum.inr_ne_inl
    · have hj := hrepEnd j
      have hj' := hrepEnd j'
      rcases hinj _ _ h with e | e
      · rw [e] at hj
        rw [Sum.inr_injective (T.edge.injective (hj.symm.trans hj'))]
      · rw [hj, T.edge_edge] at e
        exact absurd e Sum.inr_ne_inl
  have harcsT : (Marking.onInnerEdges T).arcs.length = 0 := by
    rw [Marking.arcs_onInnerEdges hends hfree, List.length_nil]
  have hvar : ∀ y, Marking.evalMarks (fun a => v (rep a))
      ((Marking.onInnerEdges T).slotVariable y) = X (v y) := by
    intro y
    have hpt : ∀ x : DiagramEdge T, x.1.isLeft → (T.edge x.1).isLeft →
        ∃ m, (Marking.onInnerEdges T).edgePoints x = [X m] ∧ inl (rep (.inl m)) = x.1 := by
      intro x h h'
      obtain ⟨m, hm⟩ := Marking.edgePoints_onInnerEdges_of_inner h h'
      have hm' : (X m : (Marking.onInnerEdges T).Ring) ∈
          (Marking.onInnerEdges T).edgePoints x := by rw [hm]; exact List.mem_singleton_self _
      obtain ⟨y', hy'⟩ := Sum.isLeft_iff.1 h
      obtain ⟨z', hz'⟩ := Sum.isLeft_iff.1 h'
      simp only [Marking.edgePoints, Marking.endPoint, hy', hy' ▸ hz', Sum.elim_inl,
        List.nil_append, List.append_nil, List.mem_ofFn] at hm'
      obtain ⟨k, hk⟩ := hm'
      obtain rfl := X_injective hk
      exact ⟨_, hm, hrep ⟨x, k⟩⟩
    have hend : ∀ (j : Fin b) z, T.edge (inr j) = inl z →
        Marking.evalMarks (fun a => v (rep a))
          (C (X j) : (Marking.onInnerEdges T).Ring) = X (v z) := by
      intro j z hz
      simp only [Marking.evalMarks, eval₂Hom_C, eval₂Hom_X']
      rw [Sum.inl_injective ((hrepEnd j).trans hz)]
    unfold Marking.slotVariable
    split
    · next h =>
      rcases hz : T.edge (inl y) with z | i
      · obtain ⟨m, hm, hm'⟩ := hpt ⟨inl y, h⟩ rfl (congrArg Sum.isLeft hz)
        simp only [hm, List.head_cons, Marking.evalMarks, eval₂Hom_X']
        rw [Sum.inl_injective hm']
      · have hp := Marking.edgePoints_onInnerEdges_of_outer (x := ⟨inl y, h⟩) (by simp [hz])
        simp only [hp, Marking.endPoint, hz, Sum.elim_inl, Sum.elim_inr, List.nil_append,
          List.head_cons]
        exact hend i y (by rw [← hz]; exact T.edge_edge _)
    · next h =>
      have key : ∀ x : DiagramEdge T, T.edge x.1 = inl y →
          Marking.evalMarks (fun a => v (rep a))
            (((Marking.onInnerEdges T).edgePoints x).getLast
              ((Marking.onInnerEdges T).edgePoints_ne_nil x)) = X (v y) := by
        intro x he
        rcases hx : x.1 with z | i
        · obtain ⟨m, hm, hm'⟩ := hpt x (by rw [hx]; rfl) (by rw [he]; rfl)
          simp only [hm, List.getLast_singleton, Marking.evalMarks, eval₂Hom_X']
          rw [Sum.inl_injective (hm'.trans hx), hsame z y (hx ▸ he)]
        · have hp := Marking.edgePoints_onInnerEdges_of_outer (x := x) (by simp [hx])
          simp only [hp, Marking.endPoint, hx, hx ▸ he, Sum.elim_inl, Sum.elim_inr,
            List.append_nil, List.getLast_singleton]
          exact hend i y (hx ▸ he)
      exact key _ (T.edge_edge _)
  refine ⟨⟨ψ, ⟨fun r => (Fin.cast harcsT r).elim0, fun r => (Fin.cast harcsT r).elim0⟩,
    ⟨fun a => v (rep a), hmark⟩, hpos, fun x k => (hv₀ _).trans (hvar (x, k)).symm,
    fun r => (Fin.cast harcsT r).elim0⟩, rfl, fun r => ?_, fun m => ?_, fun j x hx => ?_⟩
  · exact ⟨fun h => absurd h (harcs r), fun ⟨i, _⟩ => (Fin.cast harcsT i).elim0⟩
  · constructor
    · intro hm
      obtain ⟨z, hz, hmz⟩ := (hmarks m).1 hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      obtain ⟨x, hx, rfl⟩ := hmem w hw
      obtain ⟨x', hx'⟩ := Sum.isLeft_iff.1 hx
      obtain rfl := hone _ hz _ _ (hlies x) hmz
      by_cases hs : isSource T (inl x) = true
      · refine ⟨.inl ⟨⟨inl x, hs⟩, ⟨0, ?_⟩⟩, ?_⟩
        · simp [Marking.onInnerEdges, hx]
        · exact congrArg v (Sum.inl_injective (hrep ⟨⟨inl x, hs⟩, _⟩))
      · have hs' : isSource T (inl x') = true := by
          rw [← hx', isSource_edge]; simpa using hs
        have hback : T.edge (inl x') = inl x := by rw [← hx', T.edge_edge]
        refine ⟨.inl ⟨⟨inl x', hs'⟩, ⟨0, ?_⟩⟩, ?_⟩
        · simp [Marking.onInnerEdges, hback]
        · exact (congrArg v (Sum.inl_injective (hrep ⟨⟨inl x', hs'⟩, _⟩))).trans
            (hsame x x' hx').symm
    · rintro ⟨a, rfl⟩
      rcases a with ⟨x, k⟩ | ⟨f, -⟩
      · refine (hmarks _).2 (honSide _ ?_)
        rw [hrep ⟨x, k⟩]
        exact (hleft x k).2
      · exact (hfree ▸ f).elim0
  · have hr : rep (.inr j) = x := Sum.inl_injective ((hrepEnd j).trans hx)
    refine ⟨(hv₀ _).trans (congrArg (fun y => X (v y)) hr.symm), ?_⟩
    refine Option.ne_none_iff_exists'.1 fun hn => ?_
    change L.marks (v (rep (.inr j))) = none at hn
    obtain ⟨z, hz, hzx⟩ := (hmarks _).1 hn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have := hinner _ w hw hzx
    rw [hrepEnd j, T.edge_edge] at this
    simp at this

/-- If a replacement leaves inside only the crossings of two codes and the marks on their inner
edges, and corresponding ends have corresponding marks, then the two codes are its inside. -/
theorem exists_innerTangle_of_sides (L : DiagramMatching D D') {T' : VirtualTangleDiagram b}
    (hfree : T.numFreeCircles = 0) (hends : ∀ j, (T.edge (inr j)).isLeft)
    (hfree' : T'.numFreeCircles = 0) (hends' : ∀ j, (T'.edge (inr j)).isLeft)
    (ψ : Fin T.numCrossings ↪ Fin D.numCrossings)
    (ψ' : Fin T'.numCrossings ↪ Fin D'.numCrossings)
    (hpos : ∀ x, D.isPositive (ψ x) = T.isPositive x)
    (hpos' : ∀ x, D'.isPositive (ψ' x) = T'.isPositive x)
    (hedge : ∀ x y, T.edge (inl x) = inl y → D.edge (ψ x.1, x.2) = (ψ y.1, y.2))
    (hedge' : ∀ x y, T'.edge (inl x) = inl y → D'.edge (ψ' x.1, x.2) = (ψ' y.1, y.2))
    {S : Finset (Fin D.numCrossings)} {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides : List (Fin D.numCrossings × Fin 4)} {sides' : List (Fin D'.numCrossings × Fin 4)}
    (hL : L.IsPrescribed S old point (sides.map inl) (sides'.map inl) 0 0)
    (hS : ∀ c, c ∈ S ↔ c ∈ Set.range ψ)
    (hS' : ∀ c', (∃ c, c ∉ S ∧ old c = c') ↔ c' ∉ Set.range ψ')
    (hmem : ∀ z ∈ sides, ∃ x, (T.edge (inl x)).isLeft ∧ (ψ x.1, x.2) = z)
    (hside : ∀ x, (T.edge (inl x)).isLeft →
      (ψ x.1, x.2) ∈ sides ∨ D.edge (ψ x.1, x.2) ∈ sides)
    (hmem' : ∀ z ∈ sides', ∃ x, (T'.edge (inl x)).isLeft ∧ (ψ' x.1, x.2) = z)
    (hside' : ∀ x, (T'.edge (inl x)).isLeft →
      (ψ' x.1, x.2) ∈ sides' ∨ D'.edge (ψ' x.1, x.2) ∈ sides')
    (hfollow : ∀ j x x', T.edge (inr j) = inl x → T'.edge (inr j) = inl x' → ∀ m m' l,
      m' ∈ L.marks m → L.marking.slotVariable (ψ x.1, x.2) = X m →
        L.marking'.slotVariable (ψ' x'.1, x'.2) = X l → m' = l) :
    Nonempty (InnerTangle L (Marking.onInnerEdges T) (Marking.onInnerEdges T')) := by
  obtain ⟨hc, -, hb, hb', hm, hm', hone, hone', hk, hk'⟩ := hL
  have hnone : ∀ {α β : Type} [Finite α] (f : α → Option β), Nat.card {j // f j = none} = 0 →
      ∀ j, f j ≠ none := fun f h j hj => by
    rcases Nat.card_eq_zero.1 h with h | h
    exacts [h.false ⟨j, hj⟩, h.not_finite inferInstance]
  have hcs : ∀ c, L.crossings c = none ↔ c ∈ Set.range ψ := fun c => by
    rw [← hS, Option.eq_none_iff_forall_not_mem]
    exact ⟨fun h => by_contra fun hn => h (old c) ((hc c _).2 ⟨hn, rfl⟩),
      fun h c' hc' => ((hc c c').1 hc').1 h⟩
  have hcs' : ∀ c', L.crossings.symm c' = none ↔ c' ∈ Set.range ψ' := fun c' => by
    rw [← not_not (a := c' ∈ Set.range ψ'), ← hS', Option.eq_none_iff_forall_not_mem]
    exact ⟨fun h ⟨c, hn⟩ => h c ((PEquiv.mem_iff_mem _).2 ((hc c c').2 hn)),
      fun h c hc' => h ⟨c, (hc c c').1 ((PEquiv.mem_iff_mem _).1 hc')⟩⟩
  obtain ⟨ι, hι, hia, him, hib⟩ := exists_tangleEmbedding_onInnerEdges L hfree hends ψ hcs hpos
    hedge sides hmem hside hm hone hb (hnone _ hk)
  obtain ⟨ι', hι', hia', him', hib'⟩ := exists_tangleEmbedding_onInnerEdges L.symm hfree' hends'
    ψ' hcs' hpos' hedge' sides' hmem' hside' hm' hone' hb' (hnone _ hk')
  refine ⟨⟨ι, ι', fun c => hι ▸ hcs c, fun c => hι' ▸ hcs' c, hia, hia', him, him',
    fun j => ?_⟩⟩
  obtain ⟨x, hx⟩ := Sum.isLeft_iff.1 (hends j)
  obtain ⟨x', hx'⟩ := Sum.isLeft_iff.1 (hends' j)
  obtain ⟨hv, m', hmm⟩ := hib j x hx
  exact hfollow j x x' hx hx' _ m' _ hmm hv (hib' j x' hx').1 ▸ hmm

end Canon.LinkHomology.KhovanovRozansky

end
