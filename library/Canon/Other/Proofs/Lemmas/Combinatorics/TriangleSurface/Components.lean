import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The components of a surface

The triangles joined to a given one form a surface which shares no vertex with the others and has
the same boundary there. The rim of a disc has as many vertices as edges.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {S D : Finset (Finset α)} {s : Finset α}

/-- A set of triangles of a surface is saturated when it contains every triangle that meets one of
its vertices. -/
def IsSaturated (S D : Finset (Finset α)) : Prop :=
  D ⊆ S ∧ ∀ t ∈ S, ∀ v ∈ t, v ∈ vertices D → t ∈ D

open scoped Classical in
/-- The triangles joined to a given one through edges. -/
noncomputable def component (S : Finset (Finset α)) (s : Finset α) : Finset (Finset α) :=
  S.filter fun t => Relation.ReflTransGen (Adj S fun _ => True) s t

/-- Membership in a component. -/
theorem mem_component {t : Finset α} :
    t ∈ component S s ↔ t ∈ S ∧ Relation.ReflTransGen (Adj S fun _ => True) s t := by
  classical
  simp [component]

/-- Being joined through edges at a vertex gives being joined. -/
theorem reflTransGen_adj_true {P : Finset α → Prop} {t : Finset α}
    (h : Relation.ReflTransGen (Adj S P) s t) :
    Relation.ReflTransGen (Adj S fun _ => True) s t :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ha, hb, e, he, _, hea, heb⟩ =>
    ⟨ha, hb, e, he, trivial, hea, heb⟩) _ _ h

/-- A component of a surface is saturated. -/
theorem IsSurface.isSaturated_component (hS : IsSurface S) (s : Finset α) :
    IsSaturated S (component S s) := by
  refine ⟨fun t ht => (mem_component.1 ht).1, fun t ht v hvt hv => ?_⟩
  obtain ⟨u, hu, hvu⟩ := mem_vertices.1 hv
  obtain ⟨huS, hsu⟩ := mem_component.1 hu
  exact mem_component.2
    ⟨ht, hsu.trans (reflTransGen_adj_true (hS.star_connected v u huS hvu t ht hvt))⟩

/-- A component is connected. -/
theorem isConnected_component (hs : s ∈ S) : IsConnected (component S s) := by
  have key : ∀ t, Relation.ReflTransGen (Adj S fun _ => True) s t →
      Relation.ReflTransGen (Adj (component S s) fun _ => True) s t := by
    intro t ht
    induction ht with
    | refl => exact .refl
    | @tail a b hsa hab ih =>
      obtain ⟨ha, hb, e, he, -, hea, heb⟩ := hab
      refine ih.tail ⟨mem_component.2 ⟨ha, hsa⟩,
        mem_component.2 ⟨hb, hsa.tail ⟨ha, hb, e, he, trivial, hea, heb⟩⟩, e, ?_, trivial, hea, heb⟩
      exact mem_edges.2 ⟨(mem_edges.1 he).1, a, mem_component.2 ⟨ha, hsa⟩, hea⟩
  exact ⟨⟨s, mem_component.2 ⟨hs, .refl⟩⟩, fun a ha b hb =>
    (reflTransGen_adj_symm (key a (mem_component.1 ha).2)).trans (key b (mem_component.1 hb).2)⟩

/-- A saturated set contains all triangles at each of its edges. -/
theorem IsSaturated.mem_of_subset (h : IsSaturated S D) {e t : Finset α} (he : e ∈ edges D)
    (ht : t ∈ S) (het : e ⊆ t) : t ∈ D := by
  obtain ⟨hc, u, hu, heu⟩ := mem_edges.1 he
  obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < e.card)
  exact h.2 t ht v (het hv) (mem_vertices.2 ⟨u, hu, heu hv⟩)

/-- A saturated set has the degrees of the whole at its edges. -/
theorem IsSaturated.degree_eq (h : IsSaturated S D) {e : Finset α} (he : e ∈ edges D) :
    degree D e = degree S e := by
  refine congrArg card ?_
  ext t
  simp only [mem_filter]
  exact ⟨fun ht => ⟨h.1 ht.1, ht.2⟩, fun ht => ⟨h.mem_of_subset he ht.1 ht.2, ht.2⟩⟩

/-- The boundary of a saturated set. -/
theorem IsSaturated.mem_boundary_iff (h : IsSaturated S D) {e : Finset α} :
    e ∈ boundary D ↔ e ∈ boundary S ∧ e ∈ edges D := by
  rw [mem_boundary, mem_boundary]
  exact ⟨fun he => ⟨⟨edges_mono h.1 he.1, h.degree_eq he.1 ▸ he.2⟩, he.1⟩,
    fun he => ⟨he.2, (h.degree_eq he.2).trans he.1.2⟩⟩

/-- A saturated set of triangles of a surface is a surface. -/
theorem IsSaturated.isSurface (h : IsSaturated S D) (hS : IsSurface S) : IsSurface D := by
  refine ⟨fun t ht => hS.card_eq t (h.1 ht),
    fun e he => (h.degree_eq he).trans_le (hS.degree_le e (edges_mono h.1 he)), ?_⟩
  intro v a ha hva b hb hvb
  have key : ∀ t, Relation.ReflTransGen (Adj S (v ∈ ·)) a t →
      t ∈ D ∧ Relation.ReflTransGen (Adj D (v ∈ ·)) a t := by
    intro t ht
    induction ht with
    | refl => exact ⟨ha, .refl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨-, hy, e, he, hve, hex, hey⟩ := hxy
      have heD : e ∈ edges D := mem_edges.2 ⟨(mem_edges.1 he).1, x, ih.1, hex⟩
      exact ⟨h.mem_of_subset heD hy hey,
        ih.2.tail ⟨ih.1, h.mem_of_subset heD hy hey, e, heD, hve, hex, hey⟩⟩
  exact (key b (hS.star_connected v a (h.1 ha) hva b (h.1 hb) hvb)).2

/-- The Euler characteristic of a surface made of two components is the sum of theirs. -/
theorem IsSaturated.eulerChar_add (h : IsSaturated S D) :
    eulerChar S = eulerChar D + eulerChar (S \ D) := by
  have hv : vertices D ∩ vertices (S \ D) = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv => ?_
    obtain ⟨t, ht, hvt⟩ := mem_vertices.1 (mem_inter.1 hv).2
    exact (mem_sdiff.1 ht).2 (h.2 t (mem_sdiff.1 ht).1 v hvt (mem_inter.1 hv).1)
  have he : edges D ∩ edges (S \ D) = ∅ := by
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (mem_inter.1 he).2
    exact (mem_sdiff.1 ht).2 (h.mem_of_subset (mem_inter.1 he).1 (mem_sdiff.1 ht).1 het)
  rw [← union_sdiff_of_subset h.1, eulerChar_union disjoint_sdiff, union_sdiff_of_subset h.1,
    hv, he]
  simp

/-- In a disc the boundary has as many vertices as edges. -/
theorem IsDisc.card_vertices_boundary_eq {T : Finset (Finset α)} (hT : IsDisc T) :
    (vertices (boundary T)).card = (boundary T).card := by
  have h2 := (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
    (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)).2
  have h := card_mul_eq_card_mul (fun (v : α) (e : Finset α) => v ∈ e)
    (s := vertices (boundary T)) (t := boundary T) (m := 2) (n := 2) ?_ ?_
  · omega
  · exact fun v hv => h2 v hv
  · intro e he
    refine Eq.trans (congrArg card ?_) (mem_edges.1 (boundary_subset_edges he)).1
    ext w
    simp only [bipartiteBelow, mem_filter, and_iff_right_iff_imp]
    exact fun hw => mem_vertices.2 ⟨e, he, hw⟩

end Canon.TriangleSurface
