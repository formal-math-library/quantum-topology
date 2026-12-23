/-
The dual graph of a quasi-regular triangulation by glued tetrahedra.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Corners
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Mathlib.Algebra.Field.ZMod

/-!
# The dual graph of a quasi-regular triangulation

The tetrahedra of a triangulation of a connected space are connected through their faces. In a
quasi-regular triangulation they stay so when one face or one tetrahedron is left out: the sides
that lead out of a set of tetrahedra carry every edge an even number of times, and the six edges
of a tetrahedron are different.

## Main results

* `SpineCalculus.edge_injective`: the six edges of a tetrahedron are different.
* `SpineCalculus.exists_ne_edge_eq`: an edge is in two different tetrahedra at least.
* `SpineCalculus.even_card_cut`: a set of tetrahedra is left an even number of times at each edge.
* `SpineCalculus.exists_cut`, `exists_cut_side_ne`, `exists_cut_target_ne`: a proper non-empty
  set is left, by another side than a given one, and towards another tetrahedron than a given one.
-/

open TuraevViro TuraevViro.GluedTetrahedra Finset

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- In a quasi-regular triangulation the six edges of a tetrahedron are different. -/
theorem edge_injective (hT : T.IsQuasiRegular) (t : T.Tet) : Function.Injective (T.edge t) := by
  intro s s' h
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 s.2
  obtain ⟨c, d, hcd, hs'⟩ := Finset.card_eq_two.1 s'.2
  have e : edgeEnds hT (edgeOf T t a b) = edgeEnds hT (edgeOf T t c d) := by
    rw [edgeOf_eq hab, edgeOf_eq hcd]
    have h1 : (⟨{a, b}, Finset.card_pair hab⟩ : TetEdge) = s := Subtype.ext hs.symm
    have h2 : (⟨{c, d}, Finset.card_pair hcd⟩ : TetEdge) = s' := Subtype.ext hs'.symm
    rw [h1, h2, h]
  rw [edgeEnds_edgeOf hT hab, edgeEnds_edgeOf hT hcd, Sym2.eq_iff] at e
  refine Subtype.ext (hs.trans (Eq.trans ?_ hs'.symm))
  rcases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [cornerPoint_injective hT t h1, cornerPoint_injective hT t h2]
  exact Finset.pair_comm _ _

/-- In a quasi-regular triangulation neighbouring tetrahedra are different. -/
theorem neighbourSide_fst_ne (hT : T.IsQuasiRegular) (t : T.Tet) (a : Fin 4) :
    (T.neighbourSide t a).1 ≠ t :=
  otherSide_fst_ne hT (t, a)

/-- Glued sides carry the same edge. -/
theorem edge_neighbourSide (t : T.Tet) {a : Fin 4} {s : TetEdge} (h : a ∉ s.1) :
    T.edge (T.neighbourSide t a).1 (TetEdge.map (T.gluingPerm t a) s) = T.edge t s := by
  obtain ⟨c, d, hcd, rfl⟩ := TetEdge.exists_join s
  have hmem : c ∈ (TetEdge.join c d).1 ∧ d ∈ (TetEdge.join c d).1 := by
    simp [TetEdge.join, TetEdge.mk', hcd]
  rw [TetEdge.map_join _ _ _ hcd]
  exact T.joinEdge_neighbourSide hcd (fun e => h (e ▸ hmem.1)) fun e => h (e ▸ hmem.2)

/-- In a quasi-regular triangulation every edge is in two different tetrahedra at least. -/
theorem exists_ne_edge_eq (hT : T.IsQuasiRegular) (t : T.Tet) (s : TetEdge) :
    ∃ u s', u ≠ t ∧ T.edge u s' = T.edge t s := by
  obtain ⟨a, ha⟩ : ∃ a, a ∉ s.1 := by
    revert s
    decide
  exact ⟨_, _, neighbourSide_fst_ne hT t a, edge_neighbourSide t ha⟩

/-- The sum of the two vertices off an edge of a tetrahedron pairs them. -/
private theorem complement_sub : ∀ (s : TetEdge) (a : Fin 4), a ∉ s.1 →
    (∑ b ∈ univ.filter (· ∉ s.1), b) - a ∉ s.1 ∧
      (∑ b ∈ univ.filter (· ∉ s.1), b) - a ≠ a ∧
        (∑ b ∈ univ.filter (· ∉ s.1), b) - ((∑ b ∈ univ.filter (· ∉ s.1), b) - a) = a := by
  decide

/-- The sides that lead out of a set of tetrahedra carry each edge an even number of times. -/
theorem even_card_cut [DecidableEq T.Tet] [DecidableEq T.Edge] (S : Finset T.Tet) (e : T.Edge) :
    Even (univ.filter fun x : (T.Tet × Fin 4) × TetEdge => x.1.1 ∈ S ∧ x.1.2 ∉ x.2.1 ∧
      T.edge x.1.1 x.2 = e ∧ (T.neighbourSide x.1.1 x.1.2).1 ∉ S).card := by
  set A := univ.filter fun x : (T.Tet × Fin 4) × TetEdge =>
    x.1.1 ∈ S ∧ x.1.2 ∉ x.2.1 ∧ T.edge x.1.1 x.2 = e
  -- all sides at the edge in the set, two for each of its occurrences
  have hA : ∑ _x ∈ A, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution
      (fun x _ => ((x.1.1, (∑ b ∈ univ.filter (· ∉ x.2.1), b) - x.1.2), x.2))
      (fun x _ => by decide) ?_ ?_ ?_
    · intro x hx _ h
      simp only [A, mem_filter, mem_univ, true_and] at hx
      exact (complement_sub x.2 x.1.2 hx.2.1).2.1 (congrArg (fun y => y.1.2) h)
    · intro x hx
      simp only [A, mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx.1, (complement_sub x.2 x.1.2 hx.2.1).1, hx.2.2⟩
    · intro x hx
      simp only [A, mem_filter, mem_univ, true_and] at hx
      simp [(complement_sub x.2 x.1.2 hx.2.1).2.2]
  -- those that lead back into it come in glued pairs
  have hB : ∑ _x ∈ A.filter (fun x => (T.neighbourSide x.1.1 x.1.2).1 ∈ S), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution
      (fun x _ => (T.neighbourSide x.1.1 x.1.2, TetEdge.map (T.gluingPerm x.1.1 x.1.2) x.2))
      (fun x _ => by decide) ?_ ?_ ?_
    · intro x _ _ h
      exact T.neighbourSide_ne _ _ (congrArg Prod.fst h)
    · intro x hx
      simp only [A, mem_filter, mem_univ, true_and] at hx ⊢
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hx
      refine ⟨⟨h4, ?_, by rw [edge_neighbourSide _ h2, h3]⟩, ?_⟩
      · rw [← T.gluingPerm_apply_self]
        simpa [TetEdge.map] using h2
      · rw [T.neighbourSide_neighbourSide]
        exact h1
    · intro x _
      refine Prod.ext (T.neighbourSide_neighbourSide _ _) (Subtype.ext ?_)
      simp [TetEdge.map, T.gluingPerm_neighbourSide, Finset.image_image]
  rw [← Finset.sum_filter_add_sum_filter_not A fun x => (T.neighbourSide x.1.1 x.1.2).1 ∈ S,
    hB, zero_add, Finset.filter_filter] at hA
  rw [← ZMod.natCast_eq_zero_iff_even]
  simpa [A, Finset.filter_filter, and_assoc] using hA

/-- A non-empty set of tetrahedra of a triangulation of a connected space which no side leaves
holds all of them. -/
theorem mem_of_neighbourSide_mem [PreconnectedSpace M] {S : Set T.Tet}
    (h : ∀ t ∈ S, ∀ a, (T.neighbourSide t a).1 ∈ S) (hne : S.Nonempty) (u : T.Tet) : u ∈ S := by
  classical
  have hiff : ∀ f : T.Face, (T.side (f, false)).1 ∈ S ↔ (T.side (f, true)).1 ∈ S := fun f =>
    ⟨fun hs => T.neighbourSide_side_false f ▸ h _ hs _,
      fun hs => T.neighbourSide_side_true f ▸ h _ hs _⟩
  let g : GluedSpace T.side T.perm T.ideal → Bool :=
    Quot.lift (fun p => decide (p.1 ∈ S)) fun p q ⟨f, hp, _, hq, _⟩ =>
      decide_eq_decide.2 (by rw [hp, hq]; exact hiff f)
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_sigma fun t => continuous_const (y := decide (t ∈ S)))
  obtain ⟨t, ht⟩ := hne
  let centre (r : T.Tet) : TuraevViro.truncatedTetrahedron (T.ideal r) :=
    ⟨fun _ => 1 / 4, ⟨fun _ => by norm_num, by norm_num⟩, fun _ _ => by norm_num⟩
  have key : ∀ x y : GluedSpace T.side T.perm T.ideal, g x = g y := fun x y => by
    simpa using PreconnectedSpace.constant (inferInstance : PreconnectedSpace M)
      (hg.comp T.homeo.symm.continuous) (x := T.homeo x) (y := T.homeo y)
  exact (decide_eq_decide.1 (key (Quot.mk _ ⟨t, centre t⟩) (Quot.mk _ ⟨u, centre u⟩))).1 ht

/-- A non-empty proper set of tetrahedra of a triangulation of a connected space is left by some
side. -/
theorem exists_cut [PreconnectedSpace M] {S : Finset T.Tet} (hne : S.Nonempty) {w : T.Tet}
    (hw : w ∉ S) : ∃ t ∈ S, ∃ a, (T.neighbourSide t a).1 ∉ S := by
  by_contra h
  push Not at h
  exact hw (mem_of_neighbourSide_mem (S := (S : Set T.Tet)) h hne w)

/-- In a quasi-regular triangulation, if all sides that lead out of a set of tetrahedra are sides
of one tetrahedron and one of its sides does, then all four do. -/
theorem neighbourSide_notMem_of_cut (hT : T.IsQuasiRegular) {S : Finset T.Tet} {u : T.Tet}
    (hu : u ∈ S) (hcut : ∀ t ∈ S, ∀ a, (T.neighbourSide t a).1 ∉ S → t = u) {a : Fin 4}
    (ha : (T.neighbourSide u a).1 ∉ S) (c : Fin 4) : (T.neighbourSide u c).1 ∉ S := by
  classical
  intro hc
  have hac : a ≠ c := fun e => ha (e ▸ hc)
  obtain ⟨s, hs⟩ : ∃ s : TetEdge, ∀ b, b ∉ s.1 ↔ b = a ∨ b = c :=
    ⟨⟨({a, c} : Finset (Fin 4))ᶜ, by rw [card_compl, card_pair hac]; rfl⟩, fun b => by
      simp [← or_iff_not_imp_left]⟩
  have := even_card_cut S (T.edge u s)
  rw [(by
    ext ⟨⟨t, b⟩, s'⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, hb, he, hout⟩
      obtain rfl := hcut t ht b hout
      obtain rfl := edge_injective hT t he
      rcases (hs b).1 hb with rfl | rfl
      · exact ⟨⟨rfl, rfl⟩, rfl⟩
      · exact absurd hc hout
    · rintro ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨hu, (hs b).2 (Or.inl rfl), rfl, ha⟩ :
    (univ.filter fun x : (T.Tet × Fin 4) × TetEdge => x.1.1 ∈ S ∧ x.1.2 ∉ x.2.1 ∧
      T.edge x.1.1 x.2 = T.edge u s ∧ (T.neighbourSide x.1.1 x.1.2).1 ∉ S) = {((u, a), s)}),
    card_singleton] at this
  exact Nat.not_even_one this

/-- In a quasi-regular triangulation of a connected space a non-empty proper set of tetrahedra is
left by another side than a given one. -/
theorem exists_cut_side_ne [PreconnectedSpace M] (hT : T.IsQuasiRegular) {S : Finset T.Tet}
    (hne : S.Nonempty) {w : T.Tet} (hw : w ∉ S) (x : T.Tet × Fin 4) :
    ∃ t ∈ S, ∃ a, (T.neighbourSide t a).1 ∉ S ∧ (t, a) ≠ x := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, a, ha⟩ := exists_cut hne hw
  obtain ⟨b, hb⟩ := exists_ne a
  have := neighbourSide_notMem_of_cut hT ht
    (fun u hu c hc => congrArg Prod.fst ((h u hu c hc).trans (h t ht a ha).symm)) ha b
  exact hb (congrArg Prod.snd ((h t ht b this).trans (h t ht a ha).symm))

/-- In a quasi-regular triangulation of a connected space a non-empty set of tetrahedra that
misses `u` and a second tetrahedron is left towards another tetrahedron than `u`. -/
theorem exists_cut_target_ne [PreconnectedSpace M] (hT : T.IsQuasiRegular) {S : Finset T.Tet}
    (hne : S.Nonempty) {u w : T.Tet} (hu : u ∉ S) (hw : w ∉ S) (hwu : w ≠ u) :
    ∃ t ∈ S, ∃ a, (T.neighbourSide t a).1 ∉ S ∧ (T.neighbourSide t a).1 ≠ u := by
  classical
  by_contra h
  push Not at h
  obtain ⟨t, ht, a, ha⟩ := exists_cut hne hw
  -- the complement of `S` is left only from `u`
  have hcut : ∀ x ∈ Sᶜ, ∀ b, (T.neighbourSide x b).1 ∉ Sᶜ → x = u := fun x hx b hb => by
    simp only [mem_compl, not_not] at hx hb
    have := h _ hb (T.neighbourSide x b).2 (by rw [T.neighbourSide_neighbourSide]; exact hx)
    rwa [T.neighbourSide_neighbourSide] at this
  have hall := neighbourSide_notMem_of_cut hT (mem_compl.2 hu) hcut
    (a := (T.neighbourSide t a).2) (by
      have := T.neighbourSide_neighbourSide t a
      rw [h t ht a ha] at this
      simp [this, ht])
  -- so the tetrahedra outside `S` other than `u` are left by no side
  obtain ⟨v, hv, b, hb⟩ :=
    exists_cut (S := (insert u S)ᶜ) ⟨w, by simp [hw, hwu]⟩ (w := u) (by simp)
  simp only [mem_compl, mem_insert, not_or] at hv
  simp only [mem_compl, mem_insert, not_not] at hb
  rcases hb with hb | hb
  · have := hall (T.neighbourSide v b).2
    rw [← hb, T.neighbourSide_neighbourSide] at this
    simp [hv.2] at this
  · exact hv.1 (hcut v (mem_compl.2 hv.2) b (by simp [hb]))

end SpineCalculus
