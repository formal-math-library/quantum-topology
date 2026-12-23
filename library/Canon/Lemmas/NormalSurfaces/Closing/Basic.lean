/-
Growing a set of edges by trees and by triangles with two edges in it.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Closing a forest under triangles

A set of edge classes of a gluing grows by two moves: an edge between two vertices that the set
does not yet connect is added (so a forest is built), and the third edge of a triangle with two
edges in the set is added.  When a gluing reaches all its edges in this way, it closes.

The growth keeps count of itself: every move of the first kind merges two classes of vertices, and
every move of the second kind spends one face, whose new edge lies in no face spent before.  Hence
no nonempty set of spent faces, one slot a face, has even incidence at every edge.

## Main definitions and results

* `NormalSurfaces.EdgesConnect`: vertices connected through a set of edges.
* `NormalSurfaces.GrownEdges`, `NormalSurfaces.Closes`: the growth and its full success.
* `NormalSurfaces.exists_maximal_grownEdges`: a set from which neither move is possible.
* `NormalSurfaces.GrownEdges.exists_count`: the count.

This file contains lemmas and auxiliary definitions only.
-/

open TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- An edge class is added in both orientations. -/
def addEdge (K : Set g.EndPair) (C : g.EndPair) : Set g.EndPair :=
  insert C (insert (g.reverse C) K)

/-- Two vertices are connected through the edges in `K`. -/
def EdgesConnect (K : Set g.EndPair) : g.EndPair → g.EndPair → Prop :=
  Relation.EqvGen fun u v => ∃ C ∈ K, g.tail C = u ∧ g.tail (g.reverse C) = v

/-- The sets of edge classes reached from the empty set by the two moves. -/
inductive GrownEdges : Set g.EndPair → Prop
  /-- Nothing has been added. -/
  | empty : GrownEdges ∅
  /-- An edge between vertices not yet connected is added. -/
  | tree {K : Set g.EndPair} (t : Fin n) (i j : Fin 4) : GrownEdges K → i ≠ j →
      ¬EdgesConnect g K (g.endPair (t, i, i)) (g.endPair (t, j, j)) →
      GrownEdges (addEdge g K (g.endPair (t, i, j)))
  /-- The third edge of a triangle with two edges in the set is added. -/
  | face {K : Set g.EndPair} (t : Fin n) (i j k : Fin 4) : GrownEdges K →
      i ≠ j → j ≠ k → i ≠ k → g.endPair (t, i, j) ∈ K → g.endPair (t, j, k) ∈ K →
      g.endPair (t, i, k) ∉ K → GrownEdges (addEdge g K (g.endPair (t, i, k)))

/-- The moves reach all edges. -/
def Closes : Prop :=
  ∃ K, GrownEdges g K ∧ ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K

variable {g}

/-- Reversing twice changes nothing. -/
theorem reverse_reverse (C : g.EndPair) : g.reverse (g.reverse C) = C := by
  obtain ⟨x, rfl⟩ := g.exists_endPair C
  rfl

/-- What a set with an edge added contains. -/
theorem mem_addEdge {K : Set g.EndPair} {C D : g.EndPair} :
    D ∈ addEdge g K C ↔ D = C ∨ D = g.reverse C ∨ D ∈ K := by
  simp [addEdge]

/-- A grown set contains with a class its reverse. -/
theorem GrownEdges.reverse_mem {K : Set g.EndPair} (h : GrownEdges g K) {C : g.EndPair}
    (hC : C ∈ K) : g.reverse C ∈ K := by
  have key : ∀ {L : Set g.EndPair} {D : g.EndPair}, (∀ C ∈ L, g.reverse C ∈ L) →
      ∀ C ∈ addEdge g L D, g.reverse C ∈ addEdge g L D := by
    intro L D hL C hC
    rw [mem_addEdge] at hC ⊢
    rcases hC with rfl | rfl | hC
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (reverse_reverse D)
    · exact Or.inr (Or.inr (hL C hC))
  induction h generalizing C with
  | empty => exact hC.elim
  | tree t i j _ _ _ ih => exact key (fun _ => ih) C hC
  | face t i j k _ _ _ _ _ _ _ ih => exact key (fun _ => ih) C hC

/-- A grown set contains edges only. -/
theorem GrownEdges.tail_ne {K : Set g.EndPair} (h : GrownEdges g K) {C : g.EndPair}
    (hC : C ∈ K) : g.tail C ≠ C := by
  have key : ∀ {L : Set g.EndPair} {t : Fin n} {i j : Fin 4}, i ≠ j →
      (∀ C ∈ L, g.tail C ≠ C) → ∀ C ∈ addEdge g L (g.endPair (t, i, j)), g.tail C ≠ C := by
    intro L t i j hij hL C hC
    rcases mem_addEdge.1 hC with rfl | rfl | hC
    · exact fun e => hij ((g.isVertexPair_iff_of_eq e).1 rfl)
    · exact fun e => hij ((g.isVertexPair_iff_of_eq (y := (t, j, i)) e).1 rfl).symm
    · exact hL C hC
  induction h generalizing C with
  | empty => exact hC.elim
  | tree t i j _ hij _ ih => exact key hij (fun _ => ih) C hC
  | face t i j k _ _ _ hik _ _ _ ih => exact key hik (fun _ => ih) C hC

/-- Above a grown set there is one from which neither move is possible. -/
theorem exists_maximal_grownEdges {P : Set g.EndPair} (hP : GrownEdges g P) :
    ∃ K, GrownEdges g K ∧ P ⊆ K ∧
      (∀ t i j, i ≠ j → EdgesConnect g K (g.endPair (t, i, i)) (g.endPair (t, j, j))) ∧
      ∀ t i j k, i ≠ j → j ≠ k → i ≠ k → g.endPair (t, i, j) ∈ K → g.endPair (t, j, k) ∈ K →
        g.endPair (t, i, k) ∈ K := by
  obtain ⟨K, ⟨hK, hPK⟩, hmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite {K | GrownEdges g K ∧ P ⊆ K}) ⟨P, hP, subset_rfl⟩
  refine ⟨K, hK, hPK, fun t i j hij => ?_, fun t i j k hij hjk hik h1 h2 => ?_⟩
  · by_contra hcon
    have hmem : g.endPair (t, i, j) ∈ K :=
      hmax ⟨GrownEdges.tree t i j hK hij hcon,
          hPK.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))⟩
        ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) (mem_addEdge.2 (Or.inl rfl))
    exact hcon (Relation.EqvGen.rel _ _ ⟨_, hmem, rfl, rfl⟩)
  · by_contra hcon
    exact hcon (hmax ⟨GrownEdges.face t i j k hK hij hjk hik h1 h2 hcon,
        hPK.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))⟩
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) (mem_addEdge.2 (Or.inl rfl)))

variable (g)

open scoped Classical in
/-- How often the face `f` has an edge of the class `C`. -/
noncomputable def faceIncidence (f : Fin n × Fin 4) (C : g.EndPair) : ℕ :=
  (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
    p.1 ≠ f.2 ∧ p.2 ≠ f.2 ∧ g.endPair (f.1, p.1, p.2) = C).card

/-- A face has the same incidence seen from both of its tetrahedra. -/
theorem faceIncidence_partner (f : Fin n × Fin 4) (C : g.EndPair) :
    faceIncidence g (g.partner f) C = faceIncidence g f C := by
  classical
  symm
  refine Finset.card_equiv ((g.vertexMap f).prodCongr (g.vertexMap f)) fun p => ?_
  obtain ⟨t, a⟩ := f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply, Prod.map_fst,
    Prod.map_snd, ← g.vertexMap_self (t, a), (g.vertexMap (t, a)).injective.ne_iff]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [g.endPair_map h1.symm h2.symm]

variable {g}

/-- The two corners of an edge of a triangle `i j k` inside it, and the corner opposite it. -/
theorem exists_opposite_corner : ∀ i j k : Fin 4, ∃ a : Fin 4, a ≠ i ∧ a ≠ j ∧ a ≠ k := by decide

/-- A pair of corners in the face opposite `a` is a side of the triangle `i j k` of that face. -/
theorem triangle_side_cases : ∀ a i j k b c : Fin 4, i ≠ j → j ≠ k → i ≠ k → a ≠ i → a ≠ j →
    a ≠ k → b ≠ a → c ≠ a → b ≠ c →
    b = i ∧ c = j ∨ b = j ∧ c = i ∨ b = j ∧ c = k ∨ b = k ∧ c = j ∨ b = i ∧ c = k ∨
      b = k ∧ c = i := by
  decide

/-- Connection through a set with one more edge. -/
theorem edgesConnect_addEdge_iff {K : Set g.EndPair} {C : g.EndPair} {u v : g.EndPair} :
    EdgesConnect g (addEdge g K C) u v ↔ EdgesConnect g K u v ∨
      EdgesConnect g K u (g.tail C) ∧ EdgesConnect g K (g.tail (g.reverse C)) v ∨
      EdgesConnect g K u (g.tail (g.reverse C)) ∧ EdgesConnect g K (g.tail C) v := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      obtain ⟨D, hD, rfl, rfl⟩ := huv
      rcases mem_addEdge.1 hD with rfl | rfl | hD
      · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
      · rw [reverse_reverse]
        exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
      · exact Or.inl (.rel _ _ ⟨D, hD, rfl, rfl⟩)
    | refl u => exact Or.inl (.refl u)
    | symm u v _ ih =>
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (.symm _ _ h)
      · exact Or.inr (Or.inr ⟨.symm _ _ h2, .symm _ _ h1⟩)
      · exact Or.inr (Or.inl ⟨.symm _ _ h2, .symm _ _ h1⟩)
    | trans u w v _ _ ih1 ih2 =>
      rcases ih1 with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih2 with h' | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inl (.trans _ _ _ h h')
      · exact Or.inr (Or.inl ⟨.trans _ _ _ h h1', h2'⟩)
      · exact Or.inr (Or.inr ⟨.trans _ _ _ h h1', h2'⟩)
      · exact Or.inr (Or.inl ⟨h1, .trans _ _ _ h2 h'⟩)
      · exact Or.inr (Or.inl ⟨h1, h2'⟩)
      · exact Or.inl (.trans _ _ _ h1 h2')
      · exact Or.inr (Or.inr ⟨h1, .trans _ _ _ h2 h'⟩)
      · exact Or.inl (.trans _ _ _ h1 h2')
      · exact Or.inr (Or.inr ⟨h1, h2'⟩)
  · have mono : ∀ {a b}, EdgesConnect g K a b → EdgesConnect g (addEdge g K C) a b :=
      fun h => Relation.EqvGen.mono
        (fun _ _ ⟨D, hD, hh⟩ => ⟨D, mem_addEdge.2 (Or.inr (Or.inr hD)), hh⟩) _ _ h
    have new : EdgesConnect g (addEdge g K C) (g.tail C) (g.tail (g.reverse C)) :=
      .rel _ _ ⟨C, mem_addEdge.2 (Or.inl rfl), rfl, rfl⟩
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact mono h
    · exact .trans _ _ _ (mono h1) (.trans _ _ _ new (mono h2))
    · exact .trans _ _ _ (mono h1) (.trans _ _ _ (.symm _ _ new) (mono h2))

/-- A choice with a slot of a newly spent face has odd incidence at the new edge. -/
private theorem exists_odd_faceIncidence_of_new (hrev : g.HasNoReversedEdge) {K : Set g.EndPair}
    (hK : GrownEdges g K) {t : Fin n} {i j k a : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hai : a ≠ i) (haj : a ≠ j) (hak : a ≠ k) (h1 : g.endPair (t, i, j) ∈ K)
    (h2 : g.endPair (t, j, k) ∈ K) (h3 : g.endPair (t, i, k) ∉ K) {F Φ : Finset (Fin n × Fin 4)}
    (hFK : ∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K)
    (hΦ : Φ ⊆ F ∪ {(t, a), g.partner (t, a)}) (hone : ∀ f ∈ Φ, g.partner f ∉ Φ)
    {f : Fin n × Fin 4} (hfΦ : f ∈ Φ) (hfF : f ∉ F) :
    ∃ C, g.tail C ≠ C ∧ Odd (∑ f ∈ Φ, faceIncidence g f C) := by
  classical
  set C := g.endPair (t, i, k) with hC
  have hold : ∀ e ∈ Φ, e ≠ f → faceIncidence g e C = 0 := fun e he hef => by
    have heF : e ∈ F := by
      by_contra heF
      have h1' := hΦ hfΦ
      have h2' := hΦ he
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hfF, heF,
        false_or] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with rfl | rfl
      · exact hef rfl
      · exact hone _ hfΦ he
      · exact hone _ he hfΦ
      · exact hef rfl
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ hp => ?_)
    obtain ⟨hp1, hp2, hp3⟩ := hp
    by_cases hp : p.1 = p.2
    · exact hik ((g.isVertexPair_iff_of_eq (y := (t, i, k)) hp3).1 hp)
    · exact h3 (hp3 ▸ hFK e heF p.1 p.2 hp1 hp2 hp)
  have hone' : faceIncidence g (t, a) C = 1 := by
    refine Finset.card_eq_one.2 ⟨(i, k), ?_⟩
    ext ⟨b, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq]
    refine ⟨fun ⟨hb, hc, he⟩ => ?_, fun ⟨hb, hc⟩ =>
      ⟨hb ▸ hai.symm, hc ▸ hak.symm, by rw [hb, hc]⟩⟩
    have hbc : b ≠ c := fun e => hik ((g.isVertexPair_iff_of_eq (y := (t, i, k)) he).1 e)
    have hmem := triangle_side_cases a i j k b c hij hjk hik hai haj hak hb hc hbc
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | ⟨rfl, rfl⟩
    · exact absurd (he ▸ h1) h3
    · exact absurd (he ▸ hK.reverse_mem h1) h3
    · exact absurd (he ▸ h2) h3
    · exact absurd (he ▸ hK.reverse_mem h2) h3
    · exact h
    · exact absurd he.symm (hrev t _ _ hik)
  refine ⟨C, fun e => hik ((g.isVertexPair_iff_of_eq e).1 rfl), ?_⟩
  rw [Finset.sum_eq_single_of_mem f hfΦ hold]
  have h1' := hΦ hfΦ
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hfF, false_or] at h1'
  rcases h1' with rfl | rfl
  · simp [hone']
  · simp [faceIncidence_partner, hone']

/-- The sides of a triangle are in a grown set of edges with two of them and the third. -/
theorem endPair_mem_addEdge_of_triangle {K : Set g.EndPair} (hK : GrownEdges g K) {t : Fin n}
    {i j k a b c : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hai : a ≠ i) (haj : a ≠ j)
    (hak : a ≠ k) (h1 : g.endPair (t, i, j) ∈ K) (h2 : g.endPair (t, j, k) ∈ K) (hb : b ≠ a)
    (hc : c ≠ a) (hbc : b ≠ c) : g.endPair (t, b, c) ∈ addEdge g K (g.endPair (t, i, k)) := by
  have hmem := triangle_side_cases a i j k b c hij hjk hik hai haj hak hb hc hbc
  refine mem_addEdge.2 ?_
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inr (hK.reverse_mem h1))
  · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inr (hK.reverse_mem h2))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- Adding an edge and its reverse adds two. -/
private theorem ncard_addEdge {K : Set g.EndPair} (hK : GrownEdges g K) {C : g.EndPair}
    (hCR : C ≠ g.reverse C) (hC : C ∉ K) : (addEdge g K C).ncard = K.ncard + 2 := by
  rw [addEdge, Set.ncard_insert_of_notMem (by
      rintro (e | hm)
      · exact hCR e
      · exact hC hm) (Set.toFinite _),
    Set.ncard_insert_of_notMem (fun hm => hC (by
      simpa [reverse_reverse] using hK.reverse_mem hm)) (Set.toFinite _)]

/-- Merging the class of `y` into that of `x` loses the representative of `y`. -/
private theorem setOf_fixed_merge {α : Type*} [DecidableEq α] {P : α → Prop} {root : α → α}
    {x y : α} (hroot : ∀ v, P v → P (root v) ∧ root (root v) = root v) (hx : P x) (hy : P y)
    (hne : root x ≠ root y) :
    {v | P v ∧ (if root v = root y then root x else root v) = v} =
      {v | P v ∧ root v = v} \ {root y} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hvv⟩
    by_cases h0 : root v = root y
    · rw [if_pos h0] at hvv
      exact absurd (by rw [← h0, ← hvv, (hroot _ hx).2]) hne
    · rw [if_neg h0] at hvv
      exact ⟨⟨hv, hvv⟩, fun e => h0 (by rw [e, (hroot _ hy).2])⟩
  · rintro ⟨⟨hv, hvv⟩, hne'⟩
    exact ⟨hv, by rw [if_neg fun h0 => hne' (hvv.symm.trans h0)]; exact hvv⟩

/-- The growth keeps count: with `m` merges of vertex classes, represented by `root`, the spent
faces `F`, one pair of slots each, make up the set, and no nonempty choice of one slot from some
of them has even incidence everywhere. -/
theorem GrownEdges.exists_count (hrev : g.HasNoReversedEdge) {K : Set g.EndPair}
    (h : GrownEdges g K) :
    ∃ (m : ℕ) (F : Finset (Fin n × Fin 4)) (root : g.EndPair → g.EndPair),
      (∀ f ∈ F, g.partner f ∈ F) ∧
      (∀ f ∈ F, ∀ i j, i ≠ f.2 → j ≠ f.2 → i ≠ j → g.endPair (f.1, i, j) ∈ K) ∧
      K.ncard = 2 * m + F.card ∧
      (∀ v, g.tail v = v → g.tail (root v) = root v ∧ root (root v) = root v) ∧
      (∀ u v, g.tail u = u → g.tail v = v → (EdgesConnect g K u v ↔ root u = root v)) ∧
      {v : g.EndPair | g.tail v = v ∧ root v = v}.ncard + m =
        {v : g.EndPair | g.tail v = v}.ncard ∧
      ∀ Φ ⊆ F, (∀ f ∈ Φ, g.partner f ∉ Φ) → Φ.Nonempty →
        ∃ C, g.tail C ≠ C ∧ Odd (∑ f ∈ Φ, faceIncidence g f C) := by
  classical
  induction h with
  | empty =>
    refine ⟨0, ∅, id, by simp, by simp, by simp, fun v hv => ⟨hv, rfl⟩,
      fun u v _ _ => ⟨fun h => ?_, fun h => (show u = v from h) ▸ .refl u⟩, by simp,
      fun Φ hΦ _ hne => ?_⟩
    · clear * - h
      induction h with
      | rel _ _ h => exact (Set.notMem_empty _ h.choose_spec.1).elim
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · obtain ⟨f, hf⟩ := hne
      exact absurd (hΦ hf) (Finset.notMem_empty f)
  | @tree K t i j hK hij hcon ih =>
    obtain ⟨m, F, root, hF, hFK, hcard, hroot, hconn, hcount, hodd⟩ := ih
    set C := g.endPair (t, i, j) with hC
    have hi : g.tail (g.endPair (t, i, i)) = g.endPair (t, i, i) := rfl
    have hj : g.tail (g.endPair (t, j, j)) = g.endPair (t, j, j) := rfl
    have hCK : C ∉ K := fun hm => hcon (.rel _ _ ⟨C, hm, rfl, rfl⟩)
    have hne : root (g.endPair (t, i, i)) ≠ root (g.endPair (t, j, j)) :=
      fun e => hcon ((hconn _ _ hi hj).2 e)
    let root' : g.EndPair → g.EndPair := fun v =>
      if root v = root (g.endPair (t, j, j)) then root (g.endPair (t, i, i)) else root v
    refine ⟨m + 1, F, root', hF,
      fun f hf a b ha hb hab => mem_addEdge.2 (Or.inr (Or.inr (hFK f hf a b ha hb hab))),
      ?_, fun v hv => ?_, fun u v hu hv => ?_, ?_, hodd⟩
    · rw [ncard_addEdge hK (hrev t i j hij) hCK, hcard]
      ring
    · dsimp only [root']
      by_cases h0 : root v = root (g.endPair (t, j, j))
      · rw [if_pos h0]
        exact ⟨(hroot _ hi).1, by rw [(hroot _ hi).2, if_neg hne]⟩
      · rw [if_neg h0]
        exact ⟨(hroot _ hv).1, by rw [(hroot _ hv).2, if_neg h0]⟩
    · rw [edgesConnect_addEdge_iff, show g.tail C = g.endPair (t, i, i) from rfl,
        show g.tail (g.reverse C) = g.endPair (t, j, j) from rfl, hconn u v hu hv,
        hconn u _ hu hi, hconn u _ hu hj, hconn _ v hj hv, hconn _ v hi hv]
      dsimp only [root']
      by_cases h1 : root u = root (g.endPair (t, j, j)) <;>
        by_cases h2 : root v = root (g.endPair (t, j, j)) <;>
        simp [h1, h2, hne, hne.symm, eq_comm]
    · have hset : {v : g.EndPair | g.tail v = v ∧ root' v = v} =
          {v : g.EndPair | g.tail v = v ∧ root v = v} \ {root (g.endPair (t, j, j))} :=
        setOf_fixed_merge hroot hi hj hne
      have hmem : root (g.endPair (t, j, j)) ∈ {v : g.EndPair | g.tail v = v ∧ root v = v} :=
        hroot _ hj
      have := Set.ncard_sdiff_singleton_add_one hmem (Set.toFinite _)
      rw [hset]
      omega
  | @face K t i j k hK hij hjk hik h1 h2 h3 ih =>
    obtain ⟨m, F, root, hF, hFK, hcard, hroot, hconn, hcount, hodd⟩ := ih
    set C := g.endPair (t, i, k) with hC
    obtain ⟨a, hai, haj, hak⟩ := exists_opposite_corner i j k
    have hf : (t, a) ∉ F := fun hm => h3 (hFK _ hm i k hai.symm hak.symm hik)
    have hf' : g.partner (t, a) ∉ F := fun hm => hf (g.partner_partner (t, a) ▸ hF _ hm)
    have hj' : EdgesConnect g K (g.tail C) (g.tail (g.reverse C)) :=
      .trans _ (g.endPair (t, j, j)) _ (.rel _ _ ⟨_, h1, rfl, rfl⟩) (.rel _ _ ⟨_, h2, rfl, rfl⟩)
    refine ⟨m, F ∪ {(t, a), g.partner (t, a)}, root, fun f hm => ?_, fun f hm b c hb hc hbc => ?_,
      ?_, hroot, fun u v hu hv => ?_, hcount, fun Φ hΦ hone hne => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with hm | rfl | rfl
      · exact Or.inl (hF f hm)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (g.partner_partner _))
    · have key := fun b c => endPair_mem_addEdge_of_triangle (b := b) (c := c) hK hij hjk hik hai
        haj hak h1 h2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | rfl | rfl
      · exact mem_addEdge.2 (Or.inr (Or.inr (hFK f hm b c hb hc hbc)))
      · exact key b c hb hc hbc
      · obtain ⟨b, rfl⟩ := (g.vertexMap (t, a)).surjective b
        obtain ⟨c, rfl⟩ := (g.vertexMap (t, a)).surjective c
        rw [← g.vertexMap_self (t, a), (g.vertexMap (t, a)).injective.ne_iff] at hb hc
        rw [g.endPair_map hb.symm hc.symm]
        exact key b c hb hc fun e => hbc (congrArg _ e)
    · rw [ncard_addEdge hK (hrev t i k hik) h3, hcard,
        Finset.card_union_of_disjoint (by simp [hf, hf']),
        Finset.card_pair (g.partner_ne (t, a)).symm]
      ring
    · rw [edgesConnect_addEdge_iff]
      refine ⟨?_, fun e => Or.inl ((hconn u v hu hv).2 e)⟩
      rintro (h | ⟨p, q⟩ | ⟨p, q⟩)
      · exact (hconn u v hu hv).1 h
      · exact (hconn u v hu hv).1 (.trans _ _ _ p (.trans _ _ _ hj' q))
      · exact (hconn u v hu hv).1 (.trans _ _ _ p (.trans _ _ _ (.symm _ _ hj') q))
    · by_cases hnew : ∃ f ∈ Φ, f ∉ F
      · obtain ⟨f, hfΦ, hfF⟩ := hnew
        exact exists_odd_faceIncidence_of_new hrev hK hij hjk hik hai haj hak h1 h2 h3 hFK hΦ hone
          hfΦ hfF
      · push Not at hnew
        exact hodd Φ hnew hone hne

end NormalSurfaces
