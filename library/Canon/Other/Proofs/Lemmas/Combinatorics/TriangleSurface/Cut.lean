import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions

/-!
# Cutting a disc along a curve

A properly embedded arc cuts a disc into two discs, and a circle in the interior cuts it into a
disc and an annulus.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- A connected curve of interior edges: one edge of it ends at each of its boundary vertices
and two meet at each of its other vertices. -/
structure IsCurve (T Z : Finset (Finset α)) : Prop where
  subset : Z ⊆ interior T
  nonempty : Z.Nonempty
  connected : ∀ e ∈ Z, ∀ f ∈ Z,
    Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ (a ∩ b).Nonempty) e f
  card_at : ∀ v ∈ vertices Z,
    (Z.filter (v ∈ ·)).card = if v ∈ vertices (boundary T) then 1 else 2

/-- The two sides of a curve in a surface. -/
structure IsSplit (T Z A B : Finset (Finset α)) : Prop where
  union_eq : A ∪ B = T
  disjoint : Disjoint A B
  surface_left : IsSurface A
  surface_right : IsSurface B
  connected_left : IsConnected A
  connected_right : IsConnected B
  edges_inter : edges A ∩ edges B = Z
  vertices_inter : vertices A ∩ vertices B = vertices Z
  boundary_left : boundary A = (edges A ∩ boundary T) ∪ Z
  boundary_right : boundary B = (edges B ∩ boundary T) ∪ Z
  eulerChar_add : eulerChar A + eulerChar B = eulerChar T + ((vertices Z).card - Z.card)

/-- The two sides may be exchanged. -/
theorem IsSplit.symm {Z A B : Finset (Finset α)} (h : IsSplit T Z A B) : IsSplit T Z B A where
  union_eq := by rw [union_comm]; exact h.union_eq
  disjoint := h.disjoint.symm
  surface_left := h.surface_right
  surface_right := h.surface_left
  connected_left := h.connected_right
  connected_right := h.connected_left
  edges_inter := by rw [inter_comm]; exact h.edges_inter
  vertices_inter := by rw [inter_comm]; exact h.vertices_inter
  boundary_left := h.boundary_right
  boundary_right := h.boundary_left
  eulerChar_add := by rw [add_comm]; exact h.eulerChar_add

/-- In a disc each vertex lies on at most two boundary edges. -/
theorem IsDisc.card_boundary_at (hT : IsDisc T) (v : α) :
    ((boundary T).filter (v ∈ ·)).card = if v ∈ vertices (boundary T) then 2 else 0 := by
  split_ifs with hv
  · exact (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
      (by rw [if_pos hT.boundary_nonempty]; exact hT.eulerChar_eq)).2 v hv
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hve =>
      hv (mem_vertices.2 ⟨e, he, hve⟩))

/-- A curve splits a disc into two connected sides. -/
theorem IsDisc.exists_split (hT : IsDisc T) {Z : Finset (Finset α)} (hZ : IsCurve T Z) :
    ∃ A B, IsSplit T Z A B := by
  classical
  have hbdry := hT.boundary_nonempty
  obtain ⟨R, hR⟩ := (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
    (by rw [if_pos hbdry]; exact hT.eulerChar_eq)).1 (fun e => if e ∈ Z then 1 else 0) <| by
      intro v hv
      by_cases hvZ : v ∈ vertices Z
      · rw [edgeSum, sum_boole, show (((interior T).filter (v ∈ ·)).filter (· ∈ Z)) =
          Z.filter (v ∈ ·) by
            ext e
            simp only [mem_filter]
            exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZ.subset h.1, h.2⟩, h.1⟩⟩,
          hZ.card_at v hvZ, if_neg (mem_sdiff.1 hv).2]
        rfl
      · exact sum_eq_zero fun e he => if_neg fun h =>
          hvZ (mem_vertices.2 ⟨e, h, (mem_filter.1 he).2⟩)
  have hpair : ∀ e ∈ interior T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
      (R s ≠ R t ↔ e ∈ Z) := by
    intro e he s hs t ht hes het hne
    have heq : T.filter (e ⊆ ·) = {s, t} := by
      refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, hs, ht, hes, het]) ?_).symm
      rw [card_pair hne]
      exact hT.degree_le e (mem_sdiff.1 he).1
    have h := hR e he
    rw [coboundary, heq, sum_pair hne] at h
    have hcancel : R s + R t = 0 ↔ R s = R t := CharTwo.add_eq_zero
    by_cases heZ : e ∈ Z
    · rw [if_pos heZ] at h
      refine iff_of_true (fun hc => ?_) heZ
      rw [hcancel.2 hc] at h
      exact zero_ne_one h
    · rw [if_neg heZ] at h
      exact iff_of_false (not_not_intro (hcancel.1 h)) heZ
  have hcut : cutEdges T R = Z := by
    ext e
    simp only [cutEdges, mem_filter]
    constructor
    · rintro ⟨he, s, hs, t, ht, hes, het, hne⟩
      exact (hpair e he s hs t ht hes het (ne_of_apply_ne R hne)).1 hne
    · intro he
      have hi := hZ.subset he
      obtain ⟨s, t, hne, heq⟩ := card_eq_two.1
        (show (T.filter (e ⊆ ·)).card = 2 from degree_eq_two hT.degree_le hi)
      have hs : s ∈ T ∧ e ⊆ s := mem_filter.1 (heq.symm ▸ mem_insert_self _ _)
      have ht : t ∈ T ∧ e ⊆ t :=
        mem_filter.1 (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      exact ⟨hi, s, hs.1, t, ht.1, hs.2, ht.2,
        (hpair e hi s hs.1 t ht.1 hs.2 ht.2 hne).2 he⟩
  let side : ZMod 2 → Finset (Finset α) := fun a => T.filter fun t => R t = a
  have hstar : ∀ v s t, s ∈ T → v ∈ s → t ∈ T → v ∈ t → R s = R t →
      Relation.ReflTransGen (Adj (side (R s)) (v ∈ ·)) s t := by
    intro v s t hs hvs ht hvt hst
    refine star_region hT.toIsSurface R ?_ hs hvs ht hvt hst
    rw [hcut, hT.card_boundary_at v]
    by_cases hvZ : v ∈ vertices Z
    · rw [hZ.card_at v hvZ]; split_ifs <;> omega
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hve =>
        hvZ (mem_vertices.2 ⟨e, he, hve⟩))]
      split_ifs <;> omega
  have hsurf : ∀ a, IsSurface (side a) := by
    refine fun a => ⟨fun t ht => hT.card_eq t (mem_filter.1 ht).1, fun e he => ?_, ?_⟩
    · exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (hT.degree_le e (edges_mono (filter_subset _ _) he))
    · intro v s hs hvs t ht hvt
      have hsT := (mem_filter.1 hs).1
      obtain rfl := (mem_filter.1 hs).2
      exact hstar v s t hsT hvs (mem_filter.1 ht).1 hvt (mem_filter.1 ht).2.symm
  have hboth : ∀ a, ∀ e ∈ Z, ∃ t ∈ side a, e ⊆ t := by
    intro a e he
    rw [← hcut] at he
    obtain ⟨hi, s, hs, t, ht, hes, het, hne⟩ := mem_filter.1 he
    have h2 : ∀ x y a : ZMod 2, x ≠ y → x = a ∨ y = a := by decide
    rcases h2 _ _ a hne with h | h
    · exact ⟨s, mem_filter.2 ⟨hs, h⟩, hes⟩
    · exact ⟨t, mem_filter.2 ⟨ht, h⟩, het⟩
  have hconn : ∀ a, IsConnected (side a) := by
    intro a
    let Reach := Relation.ReflTransGen (Adj (side a) fun _ => True)
    have hZconn : ∀ e ∈ Z, ∀ f ∈ Z, ∀ s ∈ side a, e ⊆ s → ∀ t ∈ side a, f ⊆ t → Reach s t := by
      intro e he f hf
      have near : ∀ e f, (e ∩ f).Nonempty → ∀ s ∈ side a, e ⊆ s → ∀ t ∈ side a, f ⊆ t →
          Reach s t := by
        intro e f ⟨v, hv⟩ s hs hes t ht hft
        have hsT := (mem_filter.1 hs).1
        obtain rfl := (mem_filter.1 hs).2
        exact Relation.ReflTransGen.mono (fun _ _ ⟨h1, h2, e, he, _, h⟩ =>
          ⟨h1, h2, e, he, trivial, h⟩) _ _ (hstar v s t hsT (hes (mem_inter.1 hv).1)
          (mem_filter.1 ht).1 (hft (mem_inter.1 hv).2) (mem_filter.1 ht).2.symm)
      induction hZ.connected e he f hf with
      | refl =>
        intro s hs hes t ht het
        obtain ⟨v, hv⟩ := card_pos.1
          (show 0 < e.card by rw [(mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1]; norm_num)
        exact near e e ⟨v, mem_inter.2 ⟨hv, hv⟩⟩ s hs hes t ht het
      | @tail g g' _ hgg ih =>
        intro s hs hes t ht hg't
        obtain ⟨u, hu, hgu⟩ := hboth a g hgg.1
        exact (ih hgg.1 s hs hes u hu hgu).trans (near g g' hgg.2.2 u hu hgu t ht hg't)
    have htouch : ∀ s ∈ side a, ∃ e ∈ Z, ∃ t ∈ side a, e ⊆ t ∧ Reach s t := by
      intro s hs
      by_contra h
      push Not at h
      have hclosed : ∀ u, Relation.ReflTransGen (Adj T fun _ => True) s u →
          u ∈ side a ∧ Reach s u := fun u hu => by
        induction hu with
        | refl => exact ⟨hs, .refl⟩
        | @tail x y _ hxy ih =>
          obtain ⟨hx, hy, e, he, -, hex, hey⟩ := hxy
          rcases eq_or_ne x y with rfl | hne
          · exact ih
          have hi := mem_interior_of_ne hx hy hex hey hne (mem_edges.1 he).1
          have heq : R x = R y := by
            by_contra hc
            exact h e ((hpair e hi x hx y hy hex hey hne).1 hc) x ih.1 hex ih.2
          have hy' : y ∈ side a := mem_filter.2 ⟨hy, heq ▸ (mem_filter.1 ih.1).2⟩
          exact ⟨hy', ih.2.tail ⟨ih.1, hy', e,
            mem_edges.2 ⟨(mem_edges.1 he).1, x, ih.1, hex⟩, trivial, hex, hey⟩⟩
      obtain ⟨e, he⟩ := hZ.nonempty
      obtain ⟨t, ht, het⟩ := hboth (a + 1) e he
      have := (mem_filter.1 (hclosed t (hT.connected.2 s (mem_filter.1 hs).1 t
        (mem_filter.1 ht).1)).1).2
      rw [(mem_filter.1 ht).2] at this
      exact one_ne_zero (add_eq_left.1 this)
    obtain ⟨e, he⟩ := hZ.nonempty
    refine ⟨(hboth a e he).imp fun _ h => h.1, fun s hs t ht => ?_⟩
    obtain ⟨f, hf, s', hs', hfs, hss⟩ := htouch s hs
    obtain ⟨g, hg, t', ht', hgt, htt⟩ := htouch t ht
    exact (hss.trans (hZconn f hf g hg s' hs' hfs t' ht' hgt)).trans (reflTransGen_adj_symm htt)
  have hU : side 0 ∪ side 1 = T := by
    ext t
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    simp only [side, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (h2 (R t)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
  have hD : Disjoint (side 0) (side 1) :=
    disjoint_filter.2 fun t _ h0 h1 => zero_ne_one (h0.symm.trans h1)
  have hE : edges (side 0) ∩ edges (side 1) = Z := by
    ext e
    simp only [mem_inter, mem_edges]
    constructor
    · rintro ⟨⟨hc, s, hs, hes⟩, -, t, ht, het⟩
      have hne : s ≠ t := fun h => disjoint_left.1 hD hs (h ▸ ht)
      refine (hpair e (mem_interior_of_ne (mem_filter.1 hs).1 (mem_filter.1 ht).1 hes het hne hc)
        s (mem_filter.1 hs).1 t (mem_filter.1 ht).1 hes het hne).1 ?_
      rw [(mem_filter.1 hs).2, (mem_filter.1 ht).2]
      exact zero_ne_one
    · intro he
      have hc := (mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1
      exact ⟨⟨hc, hboth 0 e he⟩, hc, hboth 1 e he⟩
  have hV : vertices (side 0) ∩ vertices (side 1) = vertices Z := by
    ext v
    simp only [mem_inter, mem_vertices]
    constructor
    · rintro ⟨⟨s, hs, hvs⟩, t, ht, hvt⟩
      by_contra h
      push Not at h
      have hcl : ∀ u, Relation.ReflTransGen (Adj T (v ∈ ·)) s u → u ∈ side 0 := fun u hu => by
        induction hu with
        | refl => exact hs
        | @tail x y _ hxy ih =>
          obtain ⟨hx, hy, e, he, hve, hex, hey⟩ := hxy
          rcases eq_or_ne x y with rfl | hne
          · exact ih
          have hi := mem_interior_of_ne hx hy hex hey hne (mem_edges.1 he).1
          have heq : R x = R y := by
            by_contra hc
            exact h e ((hpair e hi x hx y hy hex hey hne).1 hc) hve
          exact mem_filter.2 ⟨hy, heq ▸ (mem_filter.1 ih).2⟩
      exact disjoint_left.1 hD
        (hcl t (hT.star_connected v s (mem_filter.1 hs).1 hvs t (mem_filter.1 ht).1 hvt)) ht
    · rintro ⟨e, he, hve⟩
      exact ⟨(hboth 0 e he).imp fun _ h => ⟨h.1, h.2 hve⟩,
        (hboth 1 e he).imp fun _ h => ⟨h.1, h.2 hve⟩⟩
  have hbd : ∀ a, boundary (side a) = (edges (side a) ∩ boundary T) ∪ Z := by
    intro a
    ext e
    simp only [mem_boundary, mem_union, mem_inter]
    constructor
    · rintro ⟨he, h1⟩
      by_cases hb : e ∈ edges T ∧ degree T e = 1
      · exact .inl ⟨he, hb⟩
      refine .inr ?_
      have hi : e ∈ interior T :=
        mem_sdiff.2 ⟨edges_mono (filter_subset _ _) he, fun h => hb (mem_boundary.1 h)⟩
      obtain ⟨s, t, hne, heq⟩ := card_eq_two.1
        (show (T.filter (e ⊆ ·)).card = 2 from degree_eq_two hT.degree_le hi)
      have hs : s ∈ T ∧ e ⊆ s := mem_filter.1 (heq.symm ▸ mem_insert_self _ _)
      have ht : t ∈ T ∧ e ⊆ t :=
        mem_filter.1 (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))
      by_contra heZ
      have hRst : R s = R t :=
        not_not.1 fun hc => heZ ((hpair e hi s hs.1 t ht.1 hs.2 ht.2 hne).1 hc)
      obtain ⟨w, hw, hew⟩ := (mem_edges.1 he).2
      have hwT := (mem_filter.1 hw).1
      have hws : R s = a := by
        rcases eq_or_eq_of_subset hT.degree_le hs.1 ht.1 hwT hs.2 ht.2 hew hne (mem_edges.1 he).1
          with rfl | rfl
        · exact (mem_filter.1 hw).2
        · exact hRst.trans (mem_filter.1 hw).2
      have hsub : ({s, t} : Finset (Finset α)) ⊆ (side a).filter (e ⊆ ·) := by
        simp only [insert_subset_iff, singleton_subset_iff, side, mem_filter]
        exact ⟨⟨⟨hs.1, hws⟩, hs.2⟩, ⟨ht.1, hRst ▸ hws⟩, ht.2⟩
      have := card_le_card hsub
      rw [card_pair hne] at this
      rw [degree] at h1
      omega
    · rintro (⟨he, hb⟩ | heZ)
      · refine ⟨he, le_antisymm ?_ (one_le_degree he)⟩
        exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hb.2.le
      · obtain ⟨w, hw, hew⟩ := hboth a e heZ
        have hi := hZ.subset heZ
        have he : e ∈ edges (side a) :=
          mem_edges.2 ⟨(mem_edges.1 (mem_sdiff.1 hi).1).1, w, hw, hew⟩
        refine ⟨he, le_antisymm (card_le_one.2 fun x hx y hy => ?_) (one_le_degree he)⟩
        simp only [side, mem_filter] at hx hy
        by_contra hne
        exact (hpair e hi x hx.1.1 y hy.1.1 hx.2 hy.2 hne).2 heZ (hx.1.2.trans hy.1.2.symm)
  refine ⟨side 0, side 1, hU, hD, hsurf 0, hsurf 1, hconn 0, hconn 1, hE, hV, hbd 0, hbd 1, ?_⟩
  have h := eulerChar_union hD
  rw [hU, hV, hE] at h
  omega

/-- The boundary of a disc lies on one side of a curve that does not reach it. -/
theorem IsDisc.boundary_subset_or (hT : IsDisc T) {Z A B : Finset (Finset α)}
    (hs : IsSplit T Z A B) (hZ : Disjoint (vertices Z) (vertices (boundary T))) :
    boundary T ⊆ edges A ∧ Disjoint (boundary T) (edges B) ∨
      boundary T ⊆ edges B ∧ Disjoint (boundary T) (edges A) := by
  have hsome : ∀ e ∈ boundary T, e ∈ edges A ∨ e ∈ edges B := fun e he => by
    have := boundary_subset_edges he
    rw [← hs.union_eq, edges_union, mem_union] at this
    exact this
  have hone : ∀ v ∈ vertices (boundary T), v ∈ vertices A → v ∉ vertices B := fun v hv hA hB =>
    disjoint_left.1 hZ (hs.vertices_inter ▸ mem_inter.2 ⟨hA, hB⟩) hv
  have hvA : ∀ {S : Finset (Finset α)} {e : Finset α}, e ∈ edges S → ∀ a ∈ e, a ∈ vertices S :=
    fun he a ha => edge_subset_vertices he ha
  by_cases h : ∀ e ∈ boundary T, e ∈ edges B
  · refine .inr ⟨h, disjoint_left.2 fun e he heA => ?_⟩
    obtain ⟨a, ha⟩ := card_pos.1
      (show 0 < e.card by rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
    exact hone a (mem_vertices.2 ⟨e, he, ha⟩) (hvA heA a ha) (hvA (h e he) a ha)
  · push Not at h
    obtain ⟨e₀, he₀, hB⟩ := h
    have heA := (hsome e₀ he₀).resolve_right hB
    have hall := hT.eq_vertices_boundary
      (A := (vertices (boundary T)).filter (· ∈ vertices A)) (filter_subset _ _) (by
        intro e he a ha b hb hae
        refine mem_filter.2 ⟨mem_vertices.2 ⟨e, he, hb⟩, ?_⟩
        rcases hsome e he with h' | h'
        · exact hvA h' b hb
        · exact absurd (hvA h' a ha)
            (hone a (mem_vertices.2 ⟨e, he, ha⟩) (mem_filter.1 hae).2)) (by
        obtain ⟨a, ha⟩ := card_pos.1
          (show 0 < e₀.card by rw [(mem_edges.1 (boundary_subset_edges he₀)).1]; norm_num)
        exact ⟨a, mem_filter.2 ⟨mem_vertices.2 ⟨e₀, he₀, ha⟩, hvA heA a ha⟩⟩)
    have hnB : ∀ e ∈ boundary T, e ∉ edges B := by
      intro e he heB
      obtain ⟨a, ha⟩ := card_pos.1
        (show 0 < e.card by rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
      have hav : a ∈ vertices (boundary T) := mem_vertices.2 ⟨e, he, ha⟩
      rw [← hall, mem_filter] at hav
      exact hone a hav.1 hav.2 (hvA heB a ha)
    exact .inl ⟨fun e he => (hsome e he).resolve_right (hnB e he),
      disjoint_left.2 fun e he => hnB e he⟩

/-- An arc from boundary to boundary cuts a disc into two discs. -/
theorem IsDisc.exists_split_arc (hT : IsDisc T) {Z : Finset (Finset α)} (hZ : IsCurve T Z)
    (hmeet : ¬ Disjoint (vertices Z) (vertices (boundary T))) :
    ∃ A B, IsSplit T Z A B ∧ IsDisc A ∧ IsDisc B ∧ ((vertices Z).card : ℤ) = Z.card + 1 := by
  obtain ⟨A, B, hs⟩ := hT.exists_split hZ
  have hA : (boundary A).Nonempty := hs.boundary_left ▸ hZ.nonempty.mono subset_union_right
  have hB : (boundary B).Nonempty := hs.boundary_right ▸ hZ.nonempty.mono subset_union_right
  have hA1 := eulerChar_le hs.surface_left.card_eq hs.surface_left.degree_le hs.connected_left
  have hB1 := eulerChar_le hs.surface_right.card_eq hs.surface_right.degree_le hs.connected_right
  rw [if_pos hA] at hA1
  rw [if_pos hB] at hB1
  have hadd := hs.eulerChar_add
  rw [hT.eulerChar_eq] at hadd
  have hsum : ∑ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2 * Z.card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [sum_boole, ← (mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1]
    have : (vertices Z).filter (· ∈ e) = e := by
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
    simp [this]
  rw [sum_congr rfl hZ.card_at] at hsum
  obtain ⟨w, hwZ, hwb⟩ := not_disjoint_iff.1 hmeet
  have hlt : ∑ v ∈ vertices Z, (if v ∈ vertices (boundary T) then 1 else 2) <
      ∑ v ∈ vertices Z, 2 :=
    sum_lt_sum (fun v _ => by split_ifs <;> omega) ⟨w, hwZ, by simp [hwb]⟩
  rw [sum_const, smul_eq_mul, hsum] at hlt
  exact ⟨A, B, hs, ⟨hs.surface_left, hs.connected_left, hA, by omega⟩,
    ⟨hs.surface_right, hs.connected_right, hB, by omega⟩, by omega⟩

/-- A circle in the interior cuts a disc into an inner disc and an outer annulus. -/
theorem IsDisc.exists_split_circle (hT : IsDisc T) {Z : Finset (Finset α)} (hZ : IsCurve T Z)
    (hdis : Disjoint (vertices Z) (vertices (boundary T))) :
    ∃ A B, IsSplit T Z A B ∧ IsDisc A ∧ boundary A = Z ∧ boundary B = boundary T ∪ Z ∧
      eulerChar B = 0 ∧ (vertices Z).card = Z.card := by
  obtain ⟨A, B, hs, hoB, hoA⟩ : ∃ A B, IsSplit T Z A B ∧ boundary T ⊆ edges B ∧
      Disjoint (boundary T) (edges A) := by
    obtain ⟨A, B, hs⟩ := hT.exists_split hZ
    rcases hT.boundary_subset_or hs hdis with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨B, A, hs.symm, h1, h2⟩
    · exact ⟨A, B, hs, h1, h2⟩
  have hbA : boundary A = Z := by
    rw [hs.boundary_left, inter_comm, disjoint_iff_inter_eq_empty.1 hoA, empty_union]
  have hbB : boundary B = boundary T ∪ Z := by
    rw [hs.boundary_right, inter_eq_right.2 hoB]
  have hAne : (boundary A).Nonempty := hbA ▸ hZ.nonempty
  have hBne : (boundary B).Nonempty := hbB ▸ hT.boundary_nonempty.mono subset_union_left
  have hcard : (vertices Z).card = Z.card := by
    have hsum : ∑ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2 * Z.card := by
      simp only [card_filter]
      rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole, ← (mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1]
      have : (vertices Z).filter (· ∈ e) = e := by
        ext w
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
      simp [this]
    rw [sum_congr rfl fun v hv => (hZ.card_at v hv).trans
      (if_neg (disjoint_left.1 hdis hv)), sum_const, smul_eq_mul] at hsum
    omega
  have hA1 := eulerChar_le hs.surface_left.card_eq hs.surface_left.degree_le hs.connected_left
  have hB1 := eulerChar_le hs.surface_right.card_eq hs.surface_right.degree_le hs.connected_right
  rw [if_pos hAne] at hA1
  rw [if_pos hBne] at hB1
  have hadd := hs.eulerChar_add
  rw [hT.eulerChar_eq, hcard] at hadd
  have hB0 : eulerChar B ≠ 1 := by
    intro hB
    have hBd : IsDisc B := ⟨hs.surface_right, hs.connected_right, hBne, hB⟩
    have hboth := hBd.eq_vertices_boundary (A := vertices Z)
      (by rw [hbB]; exact vertices_mono subset_union_right) (by
        intro e he a ha b hb haZ
        rw [hbB, mem_union] at he
        rcases he with he | he
        · exact absurd (mem_vertices.2 ⟨e, he, ha⟩) (disjoint_left.1 hdis haZ)
        · exact mem_vertices.2 ⟨e, he, hb⟩) (by
        obtain ⟨e, he⟩ := hZ.nonempty
        obtain ⟨a, ha⟩ := card_pos.1
          (show 0 < e.card by rw [(mem_edges.1 (mem_sdiff.1 (hZ.subset he)).1).1]; norm_num)
        exact ⟨a, mem_vertices.2 ⟨e, he, ha⟩⟩)
    obtain ⟨e, he⟩ := hT.boundary_nonempty
    obtain ⟨a, ha⟩ := card_pos.1
      (show 0 < e.card by rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
    have hav : a ∈ vertices (boundary B) :=
      mem_vertices.2 ⟨e, hbB ▸ mem_union_left _ he, ha⟩
    rw [← hboth] at hav
    exact disjoint_left.1 hdis hav (mem_vertices.2 ⟨e, he, ha⟩)
  exact ⟨A, B, hs, ⟨hs.surface_left, hs.connected_left, hAne, by omega⟩, hbA, hbB, by omega,
    hcard⟩

end Canon.TriangleSurface
