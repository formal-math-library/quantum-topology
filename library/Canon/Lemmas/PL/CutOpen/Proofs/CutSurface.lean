/-
The pieces of a sphere or disc cut open along a connected graph.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereDisc
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Spheres and discs cut open along a connected graph

Let a surface `S` of triangles be acyclic mod 2, so a sphere or a disc, and `Γ` a connected graph of
its edges.  A surface `T` with a map to `S` that is injective on triangles, and whose boundary is
what lies over `Γ`, is one of the pieces into which `Γ` cuts `S`.  It is acyclic too, so a disc: a
cycle of `T` bounds in `S`, and along `Γ` the bounding sum of triangles differs from what it should
be by a constant.

## Main definitions

* `Canon.TriangleSurface.IsCut S Γ T f`: the map `f` opens `S` along `Γ` to `T`.

## Main results

* `Canon.TriangleSurface.IsCut.exists_mem_boundary`: the pieces have their boundary over the graph.
* `Canon.TriangleSurface.IsCut.isDisc`: the pieces are discs.
-/

namespace Canon.TriangleSurface

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {S Γ : Finset (Finset β)}
  {T : Finset (Finset α)} {f : α → β}

/-- At most two boundary edges of a surface meet at a vertex: the triangles at the vertex are
joined, so all but one of them account for an edge in two of them. -/
theorem IsSurface.card_filter_boundary_le (hT : IsSurface T) (v : α) :
    ((boundary T).filter (v ∈ ·)).card ≤ 2 := by
  classical
  let J := (edges T).filter fun e => v ∈ e ∧ degree T e = 2
  let V := T.filter (v ∈ ·)
  rcases V.eq_empty_or_nonempty with hV | ⟨t₀, ht₀⟩
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hve => ?_)).le.trans zero_le_two
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    exact filter_eq_empty_iff.1 hV ht (het hve)
  -- the triangles at the vertex, joined across edges there
  let G : SimpleGraph V :=
    { Adj s t := s ≠ t ∧ ∃ e ∈ edges T, v ∈ e ∧ e ⊆ s.1 ∧ e ⊆ t.1
      symm := ⟨fun s t ⟨h, e, he, hv, hs, ht⟩ => ⟨h.symm, e, he, hv, ht, hs⟩⟩
      loopless := ⟨fun s h => h.1 rfl⟩ }
  have hG : G.Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨⟨t₀, ht₀⟩, fun ⟨t, ht⟩ => ?_⟩
    induction hT.star_connected v t₀ (mem_filter.1 ht₀).1 (mem_filter.1 ht₀).2 t (mem_filter.1 ht).1
      (mem_filter.1 ht).2 with
    | refl => exact .rfl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, -, e, he, hve, hex, hey⟩ := hxy
      have h := ih (mem_filter.2 ⟨hx, hex hve⟩)
      rcases eq_or_ne x y with rfl | hne
      · exact h
      · exact h.trans (SimpleGraph.Adj.reachable ⟨fun e => hne (congrArg Subtype.val e), e, he, hve,
          hex, hey⟩)
  -- an edge of this graph is an edge in two triangles
  have hedge (p : G.edgeSet) : ∃ e : J, ∀ t : V, t ∈ p.1 ↔ e.1 ⊆ t.1 := by
    obtain ⟨p, hp⟩ := p
    induction p with
    | _ s t =>
    obtain ⟨hne, e, he, hve, hes, het⟩ := (SimpleGraph.mem_edgeSet G).1 hp
    have hfil : T.filter (e ⊆ ·) = {s.1, t.1} := (eq_of_subset_of_card_le
      (by simp [insert_subset_iff, (mem_filter.1 s.2).1, (mem_filter.1 t.2).1, hes, het])
      ((hT.degree_le e he).trans (card_pair fun h => hne (Subtype.ext h)).ge)).symm
    refine ⟨⟨e, mem_filter.2 ⟨he, hve, ?_⟩⟩, fun u => ?_⟩
    · rw [degree, hfil, card_pair fun h => hne (Subtype.ext h)]
    · have h : u.1 ∈ T.filter (e ⊆ ·) ↔ u.1 ∈ ({s.1, t.1} : Finset (Finset α)) := by rw [hfil]
      rw [mem_filter, and_iff_right (mem_filter.1 u.2).1, mem_insert, mem_singleton] at h
      rw [h, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff]
  choose F hF using hedge
  have hJ : V.card ≤ J.card + 1 := by
    have h1 := Nat.card_le_card_of_injective F fun p q h =>
      Subtype.ext (Sym2.ext fun t => by rw [hF, hF, h])
    have h2 := hG.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card (α := V), Fintype.card_coe] at h2
    rw [Nat.card_eq_fintype_card (α := J), Fintype.card_coe] at h1
    omega
  -- count the edges at the vertex in the triangles there
  have hsum : ((boundary T).filter (v ∈ ·)).card + 2 * J.card = 2 * V.card := by
    let E := (edges T).filter (v ∈ ·)
    have h1 : ∑ e ∈ E, degree T e = ∑ t ∈ V, (E.filter (· ⊆ t)).card := by
      simp only [degree, card_eq_sum_ones]
      refine sum_comm' fun e t => ?_
      simp only [mem_filter, E, V]
      exact ⟨fun ⟨⟨he, hv⟩, ht, het⟩ => ⟨⟨⟨he, hv⟩, het⟩, ht, het hv⟩,
        fun ⟨⟨⟨he, hv⟩, het⟩, ht, _⟩ => ⟨⟨he, hv⟩, ht, het⟩⟩
    have h2 : ∀ t ∈ V, (E.filter (· ⊆ t)).card = 2 := fun t ht => by
      obtain ⟨ht, hvt⟩ := mem_filter.1 ht
      have h : E.filter (· ⊆ t) = (t.erase v).image fun w => {v, w} := by
        ext e
        simp only [mem_filter, E, mem_image, mem_erase]
        constructor
        · rintro ⟨⟨he, hve⟩, het⟩
          obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
          rcases mem_insert.1 hve with rfl | h
          · exact ⟨b, ⟨hab.symm, het (by simp)⟩, rfl⟩
          · obtain rfl := mem_singleton.1 h
            exact ⟨a, ⟨hab, het (by simp)⟩, pair_comm _ _⟩
        · rintro ⟨w, ⟨hwv, hwt⟩, rfl⟩
          have h : {v, w} ⊆ t := by simp [insert_subset_iff, hvt, hwt]
          exact ⟨⟨mem_edges.2 ⟨card_pair hwv.symm, t, ht, h⟩, mem_insert_self v _⟩, h⟩
      rw [h, card_image_of_injOn, card_erase_of_mem hvt, hT.card_eq t ht]
      intro a ha b _ hab
      have h : a ∈ ({v, b} : Finset α) := (show ({v, a} : Finset α) = {v, b} from hab) ▸ by simp
      exact mem_singleton.1 ((mem_insert.1 h).resolve_left (mem_erase.1 ha).1)
    have h3 : ∑ e ∈ E, degree T e = ((boundary T).filter (v ∈ ·)).card + 2 * J.card := by
      have h4 : E.filter (degree T · = 1) = (boundary T).filter (v ∈ ·) := by
        ext e
        simp only [E, mem_filter, mem_boundary]
        tauto
      have h5 : E.filter (¬ degree T · = 1) = J := by
        ext e
        simp only [E, J, mem_filter, and_assoc]
        refine and_congr_right fun he => and_congr_right fun _ => ⟨fun h => ?_, fun h => by omega⟩
        obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
        have h6 : 0 < degree T e := card_pos.2 ⟨t, mem_filter.2 ⟨ht, het⟩⟩
        have h7 := hT.degree_le e he
        omega
      have h6 : ∑ e ∈ J, degree T e = J.card * 2 :=
        sum_const_nat fun e he => (mem_filter.1 he).2.2
      rw [← sum_filter_add_sum_filter_not E (degree T · = 1), h4, h5, h6,
        sum_const_nat fun e he => (mem_boundary.1 (mem_filter.1 he).1).2, mul_one, mul_comm 2]
    rw [← h3, h1, sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  omega

/-- In a connected surface the triangles that contain a vertex, or nothing, are joined. -/
theorem reflTransGen_adj (hS : IsSurface S) (hS' : IsConnected S) {c s t : Finset β}
    (hc : c.card ≤ 2) (hs : s ∈ S) (ht : t ∈ S) (hcs : c ⊆ s) (hct : c ⊆ t) :
    Relation.ReflTransGen (Adj S (c ⊆ ·)) s t := by
  rcases hc.eq_or_lt with hc | hc
  · exact .single ⟨hs, ht, c, mem_edges.2 ⟨hc, s, hs, hcs⟩, subset_rfl, hcs, hct⟩
  rcases (Nat.le_of_lt_succ hc).eq_or_lt with hc | hc
  · obtain ⟨v, rfl⟩ := card_eq_one.1 hc
    simpa only [singleton_subset_iff] using
      hS.star_connected v s hs (singleton_subset_iff.1 hcs) t ht (singleton_subset_iff.1 hct)
  · obtain rfl := card_eq_zero.1 (Nat.lt_one_iff.1 hc)
    simpa only [empty_subset] using hS'.2 s hs t ht

/-- The map of the surface `T` to `S` that opens `S` along the graph `Γ`. -/
structure IsCut (S Γ : Finset (Finset β)) (T : Finset (Finset α)) (f : α → β) : Prop where
  image_mem : ∀ t ∈ T, t.image f ∈ S
  injOn : Set.InjOn (Finset.image f) (T : Set (Finset α))
  mem_boundary_iff : ∀ e ∈ edges T, e ∈ boundary T ↔ e.image f ∈ Γ

namespace IsCut

variable (h : IsCut S Γ T f) (hS : IsSurface S) (hT : IsSurface T)
include h hS hT

/-- The map is injective on triangles. -/
theorem injOn_triangle {t : Finset α} (ht : t ∈ T) : Set.InjOn f t :=
  card_image_iff.1 ((hS.card_eq _ (h.image_mem t ht)).trans (hT.card_eq t ht).symm)

/-- An edge of a triangle is known from its image. -/
theorem eq_of_image_eq {t e e' : Finset α} (ht : t ∈ T) (het : e ⊆ t) (het' : e' ⊆ t)
    (he : e.image f = e'.image f) : e = e' := by
  have hi := h.injOn_triangle hS hT ht
  ext x
  constructor <;> intro hx
  · obtain ⟨y, hy, hxy⟩ := mem_image.1 (he ▸ mem_image_of_mem f hx)
    exact hi (het' hy) (het hx) hxy ▸ hy
  · obtain ⟨y, hy, hxy⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem f hx)
    exact hi (het hy) (het' hx) hxy ▸ hy

/-- Edges go to edges. -/
theorem image_edge_mem {e : Finset α} (he : e ∈ edges T) : e.image f ∈ edges S := by
  obtain ⟨hc, t, ht, het⟩ := mem_edges.1 he
  exact mem_edges.2 ⟨(card_image_of_injOn ((h.injOn_triangle hS hT ht).mono het)).trans hc, _,
    h.image_mem t ht, image_subset_image het⟩

/-- Over an edge of the image of a triangle there is an edge of this triangle. -/
theorem exists_edge {t : Finset α} (ht : t ∈ T) {d : Finset β} (hd : d ∈ edges S)
    (hdt : d ⊆ t.image f) : ∃ e ∈ edges T, e ⊆ t ∧ e.image f = d := by
  obtain ⟨e, het, rfl⟩ := subset_image_iff.1 hdt
  refine ⟨e, mem_edges.2 ⟨?_, t, ht, het⟩, het, rfl⟩
  rw [← (mem_edges.1 hd).1, card_image_of_injOn ((h.injOn_triangle hS hT ht).mono het)]

/-- The sum of the values over the edges above an edge. -/
theorem edgeSum_push {c : Finset α → ZMod 2} (hc : ∀ v, edgeSum (edges T) c v = 0) (w : β) :
    edgeSum (edges S) (fun d => ∑ e ∈ (edges T).filter (·.image f = d), c e) w = 0 := by
  have h1 : edgeSum (edges S) (fun d => ∑ e ∈ (edges T).filter (·.image f = d), c e) w =
      ∑ e ∈ (edges T).filter (w ∈ ·.image f), c e := by
    rw [edgeSum, ← sum_fiberwise_of_maps_to (s := (edges T).filter (w ∈ ·.image f))
      (t := (edges S).filter (w ∈ ·)) (g := (·.image f))]
    · refine sum_congr rfl fun d hd => sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ (mem_filter.1 hd).2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    · exact fun e he => mem_filter.2 ⟨h.image_edge_mem hS hT (mem_filter.1 he).1,
        (mem_filter.1 he).2⟩
  rw [h1]
  have h2 : ∑ v ∈ (vertices T).filter (f · = w), edgeSum (edges T) c v =
      ∑ e ∈ (edges T).filter (w ∈ ·.image f), c e := by
    simp only [edgeSum]
    rw [sum_comm' (t' := (edges T).filter (w ∈ ·.image f))
      (s' := fun e => e.filter (f · = w))]
    · refine sum_congr rfl fun e he => ?_
      obtain ⟨he, hw⟩ := mem_filter.1 he
      obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      rw [sum_const, show e.filter (f · = f v) = {v} from ?_, card_singleton, one_nsmul]
      ext u
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨hu, huv⟩ => h.injOn_triangle hS hT ht (het hu) (het hv) huv, ?_⟩
      rintro rfl
      exact ⟨hv, rfl⟩
    · intro v e
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨-, hv⟩, he, hve⟩
        exact ⟨⟨hve, hv⟩, he, v, hve, hv⟩
      · rintro ⟨⟨hve, hv⟩, he, -⟩
        obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
        exact ⟨⟨mem_vertices.2 ⟨t, ht, het hve⟩, hv⟩, he, hve⟩
  rw [← h2]
  exact sum_eq_zero fun v _ => hc v

/-- The triangles of `S` at the image of an edge that lies in two triangles are their images. -/
theorem eq_or_eq {s s' : Finset β} (hs : s ∈ S) (hs' : s' ∈ S) (hne : s ≠ s') {e t : Finset α}
    (he : e ∈ edges T) (hes : e.image f ⊆ s) (hes' : e.image f ⊆ s') (ht : t ∈ T) (het : e ⊆ t) :
    t.image f = s ∨ t.image f = s' :=
  TriangleSurface.eq_or_eq_of_subset hS.degree_le hs hs' (h.image_mem t ht) hes hes'
    (image_subset_image het) hne (mem_edges.1 (h.image_edge_mem hS hT he)).1

/-- **A cycle on a piece bounds.** -/
theorem isAcyclic (hac : IsAcyclic S) (hΓS : Γ ⊆ edges S)
    (hΓ : ∀ v ∈ vertices Γ, ∀ w ∈ vertices Γ,
      Relation.ReflTransGen (fun x y => ({x, y} : Finset β) ∈ Γ) v w)
    (hb : (boundary T).Nonempty) : IsAcyclic T := by
  classical
  intro c hc
  obtain ⟨R, hR⟩ := hac _ (h.edgeSum_push hS hT hc)
  set R' : Finset α → ZMod 2 := fun t => R (t.image f) with hR'
  set z : Finset α → ZMod 2 := fun e => c e + coboundary T R' e with hz
  have hz0 (v : α) : edgeSum (edges T) z v = 0 := by
    have h1 := edgeSum_coboundary hT.card_eq R' v
    rw [edgeSum] at h1 ⊢
    rw [hz, sum_add_distrib, h1, add_zero]
    exact hc v
  -- an edge in two triangles, and the edges over its image
  have hover {s s' : Finset β} (hs : s ∈ S) (hs' : s' ∈ S) (hne : s ≠ s') {d : Finset β}
      (hd : d ∈ edges S) (hds : d ⊆ s) (hds' : d ⊆ s') :
      R s + R s' = ∑ e ∈ (edges T).filter (·.image f = d), c e := by
    rw [← hR d hd, coboundary, show S.filter (d ⊆ ·) = {s, s'} from
      (eq_of_subset_of_card_le (by simp [insert_subset_iff, hs, hs', hds, hds'])
        ((hS.degree_le d hd).trans (card_pair hne).ge)).symm, sum_pair hne]
  have hsecond {e t : Finset α} (he : e ∈ edges T) (ht : t ∈ T) (het : e ⊆ t)
      (heb : e ∉ boundary T) : ∃ t' ∈ T, e ⊆ t' ∧ t ≠ t' := by
    obtain ⟨t', ht', hne⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
      (by rw [← degree, degree_eq_two hT.degree_le (mem_sdiff.2 ⟨he, heb⟩)]; norm_num) t
    exact ⟨t', (mem_filter.1 ht').1, (mem_filter.1 ht').2, hne.symm⟩
  have hint {e : Finset α} (he : e ∈ edges T) (heb : e ∉ boundary T) : z e = 0 := by
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨t', ht', het', hne⟩ := hsecond he ht het heb
    have hne' : t.image f ≠ t'.image f := fun e => hne (h.injOn ht ht' e)
    have h1 := hover (h.image_mem t ht) (h.image_mem t' ht') hne' (h.image_edge_mem hS hT he)
      (image_subset_image het) (image_subset_image het')
    rw [show (edges T).filter (·.image f = e.image f) = {e} from ?_, sum_singleton] at h1
    · rw [hz]
      simp only
      rw [coboundary, show T.filter (e ⊆ ·) = {t, t'} from
        (eq_of_subset_of_card_le (by simp [insert_subset_iff, ht, ht', het, het'])
          ((hT.degree_le e he).trans (card_pair hne).ge)).symm, sum_pair hne, hR', h1,
        CharTwo.add_self_eq_zero]
    · ext e'
      simp only [mem_filter, mem_singleton]
      refine ⟨fun ⟨he', hee'⟩ => ?_, by rintro rfl; exact ⟨he, rfl⟩⟩
      obtain ⟨-, u, hu, heu⟩ := mem_edges.1 he'
      rcases h.eq_or_eq hS hT (h.image_mem t ht) (h.image_mem t' ht') hne' he'
        (hee' ▸ image_subset_image het) (hee' ▸ image_subset_image het') hu heu with e | e
      · exact h.eq_of_image_eq hS hT ht (h.injOn hu ht e ▸ heu) het hee'
      · exact h.eq_of_image_eq hS hT ht' (h.injOn hu ht' e ▸ heu) het' hee'
  have hbd {e t : Finset α} (he : e ∈ boundary T) (ht : t ∈ T) (het : e ⊆ t) :
      z e = c e + R (t.image f) := by
    rw [hz]
    simp only
    rw [coboundary, show T.filter (e ⊆ ·) = {t} from (eq_of_subset_of_card_le
      (singleton_subset_iff.2 (mem_filter.2 ⟨ht, het⟩)) (mem_boundary.1 he).2.le).symm,
      sum_singleton]
  -- the difference is constant along the boundary
  have hzc {v : α} {e e' : Finset α} (he : e ∈ boundary T) (he' : e' ∈ boundary T) (hv : v ∈ e)
      (hv' : v ∈ e') : z e = z e' := by
    rcases eq_or_ne e e' with rfl | hne
    · rfl
    have h1 := hz0 v
    rw [edgeSum, ← sum_subset (s₁ := (boundary T).filter (v ∈ ·))
      (filter_subset_filter _ boundary_subset_edges) fun d hd hd' =>
        hint (mem_filter.1 hd).1 fun hb => hd' (mem_filter.2 ⟨hb, (mem_filter.1 hd).2⟩),
      show (boundary T).filter (v ∈ ·) = {e, e'} from (eq_of_subset_of_card_le
        (by simp [insert_subset_iff, he, he', hv, hv'])
        ((hT.card_filter_boundary_le v).trans (card_pair hne).ge)).symm,
      sum_pair hne] at h1
    exact CharTwo.add_eq_zero.1 h1
  have h3 : ∀ a b c : ZMod 2, a + b = c → c + a = b := by decide
  have h4 : ∀ a b c d : ZMod 2, a + b = c + d → d + b = c + a := by decide
  -- the triangle `s` has the difference `ζ` at its vertex `w`
  let Good (ζ : ZMod 2) (w : β) (s : Finset β) : Prop :=
    (∀ t ∈ T, t.image f = s → ∀ v ∈ t, f v = w → ∀ e ∈ boundary T, v ∈ e → z e = ζ) ∧
      ((∀ t ∈ T, t.image f ≠ s) → R s = ζ)
  have hstep {ζ : ZMod 2} {w : β} {s s' d : Finset β} (hs : s ∈ S) (hs' : s' ∈ S)
      (hd : d ∈ edges S) (hw : w ∈ d) (hds : d ⊆ s) (hds' : d ⊆ s') (hg : Good ζ w s) :
      Good ζ w s' := by
    rcases eq_or_ne s s' with rfl | hne
    · exact hg
    have hsum := hover hs hs' hne hd hds hds'
    -- the edges over `d`
    have hmem {e : Finset α} (he : e ∈ edges T) (hed : e.image f = d) :
        ∃ t ∈ T, e ⊆ t ∧ (t.image f = s ∨ t.image f = s') := by
      obtain ⟨-, u, hu, heu⟩ := mem_edges.1 he
      exact ⟨u, hu, heu, h.eq_or_eq hS hT hs hs' hne he (hed ▸ hds) (hed ▸ hds') hu heu⟩
    have hother {e t : Finset α} (he : e ∈ edges T) (hed : e.image f = d) (ht : t ∈ T)
        (het : e ⊆ t) (heb : e ∉ boundary T) :
        ∃ t' ∈ T, e ⊆ t' ∧ (t.image f = s → t'.image f = s') ∧
          (t.image f = s' → t'.image f = s) := by
      obtain ⟨t', ht', het', htt'⟩ := hsecond he ht het heb
      have h1 := h.eq_or_eq hS hT hs hs' hne he (hed ▸ hds) (hed ▸ hds') ht' het'
      exact ⟨t', ht', het',
        fun e => h1.resolve_left fun e' => htt' (h.injOn ht ht' (e.trans e'.symm)),
        fun e => h1.resolve_right fun e' => htt' (h.injOn ht ht' (e.trans e'.symm))⟩
    have hvertex {e t : Finset α} {v : α} (hed : e.image f = d) (ht : t ∈ T) (het : e ⊆ t)
        (hv : v ∈ t) (hvw : f v = w) : v ∈ e := by
      obtain ⟨u, hu, huw⟩ := mem_image.1 (hed ▸ hw : w ∈ e.image f)
      exact h.injOn_triangle hS hT ht (het hu) hv (huw.trans hvw.symm) ▸ hu
    by_cases hex : ∃ t ∈ T, t.image f = s
    · obtain ⟨t, ht, rfl⟩ := hex
      obtain ⟨e, he, het, hed⟩ := h.exists_edge hS hT ht hd hds
      obtain ⟨v, hve, hvw⟩ := mem_image.1 (hed ▸ hw : w ∈ e.image f)
      by_cases heb : e ∈ boundary T
      · have hze := hg.1 t ht rfl v (het hve) hvw e heb hve
        rw [hbd heb ht het] at hze
        refine ⟨fun t' ht' hts' v' hv' hvw' b hb hvb => ?_, fun hno => ?_⟩
        · obtain ⟨e', he', het', hed'⟩ := h.exists_edge hS hT ht' hd (hts' ▸ hds')
          have heb' : e' ∈ boundary T := (h.mem_boundary_iff e' he').2
            (hed'.trans hed.symm ▸ (h.mem_boundary_iff e he).1 heb)
          have hee : e ≠ e' := by
            rintro rfl
            refine hne (hts' ▸ congrArg _ (card_le_one.1 (mem_boundary.1 heb).2.le t
              (mem_filter.2 ⟨ht, het⟩) t' (mem_filter.2 ⟨ht', het'⟩)))
          rw [show (edges T).filter (·.image f = d) = {e, e'} from ?_, sum_pair hee] at hsum
          · rw [hzc hb heb' hvb (hvertex hed' ht' het' hv' hvw'), hbd heb' ht' het', hts', ← hze]
            exact h4 _ _ _ _ hsum
          · ext b
            simp only [mem_filter, mem_insert, mem_singleton]
            refine ⟨fun ⟨hb, hbd⟩ => ?_, ?_⟩
            · obtain ⟨u, hu, hbu, e1 | e1⟩ := hmem hb hbd
              · exact .inl (h.eq_of_image_eq hS hT ht (h.injOn hu ht e1 ▸ hbu) het
                  (hbd.trans hed.symm))
              · exact .inr (h.eq_of_image_eq hS hT ht' (h.injOn hu ht' (e1.trans hts'.symm) ▸ hbu)
                  het' (hbd.trans hed'.symm))
            · rintro (rfl | rfl)
              exacts [⟨he, hed⟩, ⟨he', hed'⟩]
        · rw [show (edges T).filter (·.image f = d) = {e} from ?_, sum_singleton] at hsum
          · exact h3 _ _ _ hsum ▸ hze
          · ext b
            simp only [mem_filter, mem_singleton]
            refine ⟨fun ⟨hb, hbd⟩ => ?_, by rintro rfl; exact ⟨he, hed⟩⟩
            obtain ⟨u, hu, hbu, e1 | e1⟩ := hmem hb hbd
            · exact h.eq_of_image_eq hS hT ht (h.injOn hu ht e1 ▸ hbu) het (hbd.trans hed.symm)
            · exact absurd e1 (hno u hu)
      · obtain ⟨t₁, ht₁, het₁, h1, -⟩ := hother he hed ht het heb
        refine ⟨fun t' ht' hts' v' hv' hvw' b hb hvb => ?_, fun hno => absurd (h1 rfl) (hno t₁ ht₁)⟩
        obtain rfl := h.injOn ht' ht₁ (hts'.trans (h1 rfl).symm)
        exact hg.1 t ht rfl v' (het (hvertex hed ht' het₁ hv' hvw')) hvw' b hb hvb
    · have hex' : ∀ t ∈ T, t.image f ≠ s := fun t ht e => hex ⟨t, ht, e⟩
      have hRs := hg.2 hex'
      refine ⟨fun t' ht' hts' v' hv' hvw' b hb hvb => ?_, fun hno => ?_⟩
      · obtain ⟨e', he', het', hed'⟩ := h.exists_edge hS hT ht' hd (hts' ▸ hds')
        have heb' : e' ∈ boundary T := by
          by_contra heb'
          obtain ⟨u, hu, -, -, h1⟩ := hother he' hed' ht' het' heb'
          exact hex' u hu (h1 hts')
        rw [show (edges T).filter (·.image f = d) = {e'} from ?_, sum_singleton] at hsum
        · rw [hzc hb heb' hvb (hvertex hed' ht' het' hv' hvw'), hbd heb' ht' het', hts', ← hRs,
            ← hsum, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · ext b
          simp only [mem_filter, mem_singleton]
          refine ⟨fun ⟨hb, hbd⟩ => ?_, by rintro rfl; exact ⟨he', hed'⟩⟩
          obtain ⟨u, hu, hbu, e1 | e1⟩ := hmem hb hbd
          · exact absurd e1 (hex' u hu)
          · exact h.eq_of_image_eq hS hT ht' (h.injOn hu ht' (e1.trans hts'.symm) ▸ hbu) het'
              (hbd.trans hed'.symm)
      · rw [show (edges T).filter (·.image f = d) = ∅ from ?_, sum_empty] at hsum
        · exact (CharTwo.add_eq_zero.1 hsum) ▸ hRs
        · refine filter_eq_empty_iff.2 fun b hb hbd => ?_
          obtain ⟨u, hu, -, e1 | e1⟩ := hmem hb hbd
          exacts [hex' u hu e1, hno u hu e1]
  -- it has this difference at all vertices of the graph
  have hstar {ζ : ZMod 2} {w : β} {s s' : Finset β} (hs : s ∈ S) (hws : w ∈ s) (hs' : s' ∈ S)
      (hws' : w ∈ s') (hg : Good ζ w s) : Good ζ w s' := by
    induction hS.star_connected w s hs hws s' hs' hws' with
    | refl => exact hg
    | tail _ hxy ih =>
      obtain ⟨hx, hy, d, hd, hwd, hdx, hdy⟩ := hxy
      exact hstep hx hy hd hwd hdx hdy (ih hx (hdx hwd))
  obtain ⟨e₀, he₀⟩ := hb
  obtain ⟨hc₀, t₀, ht₀, het₀⟩ := mem_edges.1 (boundary_subset_edges he₀)
  obtain ⟨v₀, hv₀⟩ := card_pos.1 (hc₀ ▸ two_pos)
  have hΓ₀ : e₀.image f ∈ Γ := (h.mem_boundary_iff e₀ (boundary_subset_edges he₀)).1 he₀
  have hgood (w : β) (hw : w ∈ vertices Γ) : ∀ s ∈ S, w ∈ s → Good (z e₀) w s := by
    induction hΓ (f v₀) (mem_vertices.2 ⟨_, hΓ₀, mem_image_of_mem f hv₀⟩) w hw with
    | refl =>
      intro s hs hws
      refine hstar (h.image_mem t₀ ht₀) (mem_image_of_mem f (het₀ hv₀)) hs hws
        ⟨fun t ht htt v hv hvv e he hve => ?_, fun hno => absurd rfl (hno t₀ ht₀)⟩
      obtain rfl := h.injOn ht ht₀ htt
      obtain rfl := h.injOn_triangle hS hT ht hv (het₀ hv₀) hvv
      exact hzc he he₀ hve hv₀
    | @tail x y _ hxy ih =>
      intro s hs hys
      obtain ⟨-, s₁, hs₁, hd⟩ := mem_edges.1 (hΓS hxy)
      have hx := hd (mem_insert_self x {y})
      have hy := hd (mem_insert_of_mem (mem_singleton_self y))
      have h1 := ih (mem_vertices.2 ⟨_, hxy, mem_insert_self x {y}⟩) s₁ hs₁ hx
      refine hstar hs₁ hy hs hys ⟨fun t ht hts v hv hvy b hb hvb => ?_, h1.2⟩
      obtain ⟨e, he, het, hed⟩ := h.exists_edge hS hT ht (hΓS hxy) (hts ▸ hd)
      have heb := (h.mem_boundary_iff e he).2 (hed ▸ hxy)
      obtain ⟨u, hu, hux⟩ := mem_image.1 (hed ▸ mem_insert_self x {y} : x ∈ e.image f)
      obtain ⟨u', hu', huy⟩ := mem_image.1
        (hed ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ e.image f)
      obtain rfl := h.injOn_triangle hS hT ht hv (het hu') (hvy.trans huy.symm)
      rw [hzc hb heb hvb hu']
      exact h1.1 t ht hts u (het hu) hux e heb hu
  have hz₀ {e : Finset α} (he : e ∈ boundary T) : z e = z e₀ := by
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    obtain ⟨v, hv⟩ := card_pos.1 (hc ▸ two_pos)
    exact (hgood (f v) (mem_vertices.2 ⟨_, (h.mem_boundary_iff e (boundary_subset_edges he)).1 he,
      mem_image_of_mem f hv⟩) _ (h.image_mem t ht) (mem_image_of_mem f (het hv))).1 t ht rfl v
      (het hv) rfl e he hv
  refine ⟨fun t => R' t + z e₀, fun e he => ?_⟩
  by_cases heb : e ∈ boundary T
  · obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
    rw [coboundary, show T.filter (e ⊆ ·) = {t} from (eq_of_subset_of_card_le
      (singleton_subset_iff.2 (mem_filter.2 ⟨ht, het⟩)) (mem_boundary.1 heb).2.le).symm,
      sum_singleton, ← hz₀ heb, hbd heb ht het, add_comm (c e), ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  · have h1 : coboundary T (fun t => R' t + z e₀) e = coboundary T R' e := by
      rw [coboundary, coboundary, sum_add_distrib, sum_const, ← degree,
        degree_eq_two hT.degree_le (mem_sdiff.2 ⟨he, heb⟩), two_nsmul, CharTwo.add_self_eq_zero,
        add_zero]
    rw [h1]
    exact (CharTwo.add_eq_zero.1 (hint he heb)).symm

/-- A face of a piece that lies over the graph is in the boundary. -/
theorem exists_mem_boundary (hSc : IsConnected S) (hΓS : Γ ⊆ edges S) {c t₀ : Finset α}
    {d : Finset β} (hd : d ∈ Γ) (hcd : c.image f ⊆ d) (ht₀ : t₀ ∈ T) (hct₀ : c ⊆ t₀) :
    ∃ e ∈ boundary T, c ⊆ e := by
  by_contra! hb
  obtain ⟨hd2, s, hs, hds⟩ := mem_edges.1 (hΓS hd)
  have hce {t e : Finset α} (ht : t ∈ T) (hct : c ⊆ t) (het : e ⊆ t) (hce : c.image f ⊆ e.image f) :
      c ⊆ e := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_image.1 (hce (mem_image_of_mem f hx))
    exact h.injOn_triangle hS hT ht (het hy) (hct hx) hxy ▸ hy
  have hlift {s : Finset β}
      (hs : Relation.ReflTransGen (Adj S (c.image f ⊆ ·)) (t₀.image f) s) :
      ∃ t ∈ T, c ⊆ t ∧ t.image f = s := by
    induction hs with
    | refl => exact ⟨t₀, ht₀, hct₀, rfl⟩
    | tail _ hxy ih =>
      obtain ⟨hx, hy, d, hd, hcd, hdx, hdy⟩ := hxy
      obtain ⟨t, ht, hct, rfl⟩ := ih
      obtain ⟨e, he, het, rfl⟩ := h.exists_edge hS hT ht hd hdx
      have hce := hce ht hct het hcd
      obtain ⟨t', ht', hne⟩ := exists_mem_ne (s := T.filter (e ⊆ ·)) (by
        rw [← degree, degree_eq_two hT.degree_le (mem_sdiff.2 ⟨he, fun h => hb e h hce⟩)]
        norm_num) t
      obtain ⟨ht', het'⟩ := mem_filter.1 ht'
      by_contra hex
      exact hne (h.injOn ht' ht ((h.eq_or_eq hS hT hx hy (fun e => hex ⟨t, ht, hct, e⟩) he hdx hdy
        ht' het').resolve_right fun e => hex ⟨t', ht', hce.trans het', e⟩))
  obtain ⟨t, ht, hct, rfl⟩ := hlift (reflTransGen_adj hS hSc
    ((card_le_card hcd).trans hd2.le) (h.image_mem t₀ ht₀) hs (image_subset_image hct₀)
    (hcd.trans hds))
  obtain ⟨e, he, het, rfl⟩ := h.exists_edge hS hT ht (hΓS hd) hds
  exact hb e ((h.mem_boundary_iff e he).2 hd) (hce ht hct het hcd)

/-- **The pieces of an acyclic surface cut open along a connected graph are discs.** -/
theorem isDisc (hac : IsAcyclic S) (hΓS : Γ ⊆ edges S)
    (hΓ : ∀ v ∈ vertices Γ, ∀ w ∈ vertices Γ,
      Relation.ReflTransGen (fun x y => ({x, y} : Finset β) ∈ Γ) v w)
    (hTc : IsConnected T) (hb : (boundary T).Nonempty) : IsDisc T :=
  isDisc_of_eulerChar_eq_one hT.card_eq hT.degree_le hTc hb
    ((isAcyclic_iff_eulerChar_eq_one hT.card_eq hT.degree_le hTc hb).1
      (h.isAcyclic hS hT hac hΓS hΓ hb))

end IsCut

end Canon.TriangleSurface
