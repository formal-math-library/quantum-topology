/-
Numbered pictures draw the signed trivalent tangles in the cube.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.ClosedComponents
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.DiagramOf
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.Recoloured
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn

/-!
# Numbered pictures of trivalent tangles

The vertices and the closed components of a tangle in the cube are numbered exactly when those of
its pictures are.

## Main results

* `RefinedNotions.TrivalentIsotopy.exists_isDrawnBy_of_vertices`: a picture of a tangle.
* `RefinedNotions.TrivalentIsotopy.IsDrawnBy.isNumbered_iff`: the numbers of a picture and of a tangle.
* `RefinedNotions.TrivalentIsotopy.IsNumbered.of_isotopic`: isotopic pictures are numbered together.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram RibbonDiagramB Set
open Published3 Diagram.Layered

namespace RefinedNotions.TrivalentIsotopy

/-! ### Numbers for the vertices -/

theorem exists_numbers {ρ : Renaming} (hρ : ρ.loop = .loop) {s t : List (TangleEnd Label)}
    {w : List (SimpleTangle Label Vertex)} (n : ℕ)
    (hw : (couponsOf w).map Vertex.number = (List.range' n (couponsOf w).length).map ρ.number)
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t) :
    ∃ u : List (SimpleTangle Label Vertex), IsPath TangleEnd.flip Vertex.bot Vertex.top s u t ∧
      u.map ρ.layer = w ∧ (couponsOf u).map Vertex.number = List.range' n (couponsOf u).length := by
  induction w generalizing s n with
  | nil => exact ⟨[], h, rfl, rfl⟩
  | cons l w ih =>
    obtain ⟨p, v | g, q⟩ := l
    · obtain ⟨h₁, h₂⟩ := List.cons.inj hw
      obtain ⟨u, hu, e, hn⟩ := ih (n + 1) h₂ h.2
      refine ⟨(p, .inl { v with number := n }, q) :: u, ⟨h.1, hu⟩, ?_, congrArg (n :: ·) hn⟩
      rw [List.map_cons, e]
      refine congrArg (· :: w) ?_
      simp only [Renaming.layer, Renaming.strand_eq_id hρ, List.map_id]
      exact congrArg
        (fun k => (p, (.inl { v with number := k } : ElementaryTangle Label Vertex), q)) h₁.symm
    · obtain ⟨u, hu, e, hn⟩ := ih n hw h.2
      refine ⟨(p, .inr g, q) :: u, ⟨h.1, hu⟩, ?_, hn⟩
      rw [List.map_cons, e]
      refine congrArg (· :: w) ?_
      simp only [Renaming.layer, Renaming.piece, Renaming.strand_eq_id hρ, List.map_id]
      obtain _ | _ | _ := g <;> rfl

/-- **The vertices of a picture get numbers of their own**: every picture comes from a picture whose
vertices are numbered in the order in which they are met. -/
theorem exists_renaming_vertices {s t : List (TangleEnd Label)}
    {w : List (SimpleTangle Label Vertex)}
    (h : IsPath TangleEnd.flip Vertex.bot Vertex.top s w t) :
    ∃ (ρ : Renaming) (u : List (SimpleTangle Label Vertex)),
      IsPath TangleEnd.flip Vertex.bot Vertex.top s u t ∧ u.map ρ.layer = w ∧
        (couponsOf u).map Vertex.number = List.range (couponsOf u).length := by
  let ρ : Renaming := ⟨.loop, fun n => ((couponsOf w)[n]?.map Vertex.number).getD 0⟩
  have hw : (couponsOf w).map Vertex.number =
      (List.range' 0 (couponsOf w).length).map ρ.number := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < (couponsOf w).length := by simpa using h₁
    simp [ρ, hi]
  obtain ⟨u, hu, e, hn⟩ := exists_numbers (ρ := ρ) rfl 0 hw h
  exact ⟨ρ, u, hu, e, hn.trans List.range_eq_range'.symm⟩

/-! ### The parts of a tangle -/

/-- A list with at most `m` members, among them the first `m` values of an injective sequence. -/
theorem perm_map_range {α : Type*} {g : ℕ → α} (hg : Function.Injective g) {L : List α}
    {m : ℕ} (hm : L.length ≤ m) (h : ∀ k < m, g k ∈ L) :
    L.Perm ((List.range L.length).map g) := by
  have hs : (List.range m).map g ⊆ L := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact h k (List.mem_range.1 hk)
  have hp := ((List.nodup_range (n := m)).map hg).subperm hs
  have e : m = L.length := le_antisymm (by simpa using hp.length_le) hm
  subst e
  exact (hp.perm_of_length_le (by simp)).symm

/-- The number of a vertex can be seen from its coupon. -/
theorem Vertex.number_eq {v v' : Vertex} (h : v.couponRow = v'.couponRow) : v.number = v'.number :=
  congrArg Prod.fst (Multiset.singleton_inj.1
    (congrArg (fun x => (x.2.2.hom : Multiset (ℕ × Bool))) h))

/-- The edges of a signed trivalent tangle that have ends have the colour `edge`. -/
theorem ribbon_eq_edge {s t : List (TangleEnd Label)} (hs : ∀ a ∈ s, a.1 = .edge)
    (ht : ∀ a ∈ t, a.1 = .edge) {D : Diagram (boundary (row s)) (boundary (row t))}
    (hD : ∀ c, ∃ v : Vertex, D.couponRow c = v.couponRow) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) : D.colouring.ribbon r = .edge := by
  by_cases h : D.graph.IsFree (r, false)
  · obtain ⟨top, a, ha, e, -⟩ := D.free_end _ h
    refine e.trans ?_
    cases top
    exacts [eq_edge_of_mem_pts hs ha, eq_edge_of_mem_pts ht ha]
  · simp only [IsFree, hr, true_and, not_forall, not_not] at h
    obtain ⟨c, top, hc⟩ := h
    obtain ⟨v, hv⟩ := hD c
    have h : (D.colouring.ribbon r, D.graph.upward (r, false) !top) ∈ D.legRow c top :=
      List.mem_map_of_mem hc
    cases top
    · rw [show D.legRow c false = v.bot from congrArg Prod.fst hv, Vertex.bot,
        List.mem_singleton] at h
      exact congrArg Prod.fst h
    · rw [show D.legRow c true = v.top from congrArg (fun x => x.2.1) hv, Vertex.top,
        List.mem_pair] at h
      exact h.elim (congrArg Prod.fst) (congrArg Prod.fst)

/-- The colour of a closed component is that of a maximum. -/
theorem exists_cap_of_mem_read {w : List (SimpleTangle Label Vertex)} {c : Label}
    (h : c ∈ (read [] w).2.map Prod.fst) :
    ∃ l ∈ w, ∃ a : TangleEnd Label, l.2.1 = .inr (.inl a) ∧ a.1 = c := by
  induction w using List.reverseRecOn with
  | nil => exact absurd h (by simp [read, readRow])
  | append_singleton w l ih =>
    rw [read_concat] at h
    have key (h : c ∈ (read [] w).2.map Prod.fst) :
        ∃ l' ∈ w ++ [l], ∃ a : TangleEnd Label, l'.2.1 = .inr (.inl a) ∧ a.1 = c := by
      obtain ⟨l', hl', h⟩ := ih h
      exact ⟨l', List.mem_append_left _ hl', h⟩
    obtain ⟨p, v | a | a | ⟨a, b, o⟩, q⟩ := l
    · exact key h
    · simp only [readLayer, List.map_append, List.mem_append, List.map_map] at h
      obtain h | h := h
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), a, rfl, rfl⟩
      · exact key h
    · exact key h
    · exact key h

/-! ### The pictures of a tangle -/

/-- A tangle all of whose coupons are vertices is drawn by a picture. -/
theorem exists_isDrawnBy_of_vertices {s t : List (TangleEnd Label)}
    {D : Diagram (boundary (row s)) (boundary (row t))}
    (hD : ∀ c, ∃ v : Vertex, D.couponRow c = v.couponRow) : ∃ w : Picture s t, IsDrawnBy D w := by
  obtain ⟨T, F, hF, hDF⟩ := exists_isDeformableTo_drawn D
  obtain ⟨w, hw⟩ := exists_reads (T := T) fun x hx => by
    obtain ⟨c, rfl⟩ := exists_couponRow_eq_of_mem_couponRows T hF hx
    obtain ⟨c', hc'⟩ := hDF.range_couponRow.superset ⟨c, rfl⟩
    exact (hD c').imp fun v hv => hc'.symm.trans hv
  exact ⟨w, T, F, isSliced_of_reads hw, hF, hDF⟩

variable {t : List (TangleEnd Label)} {D : Diagram (boundary (row [])) (boundary (row t))}
  {w : Picture [] t}

theorem IsDrawnBy.exists_vertex (ht : ∀ a ∈ t, a.1 = .edge) (h : IsDrawnBy D w)
    (c : Fin D.graph.coupons) : ∃ v ∈ couponsOf w.1, D.couponRow c = v.couponRow :=
  (h.parts (by simp) ht).1.subset ⟨c, rfl⟩

/-- A tangle has at least as many vertices as its pictures. -/
theorem IsDrawnBy.length_vertices_le (ht : ∀ a ∈ t, a.1 = .edge) (h : IsDrawnBy D w) :
    (couponsOf w.1).length ≤ D.graph.coupons := by
  obtain ⟨ρ, u, hu, hρ, hn⟩ := exists_renaming_vertices w.2
  obtain ⟨E, hE, hrow, -⟩ := Renaming.exists_isDrawnBy (s := []) (by simp) ht ⟨u, hu⟩
  have hD := (h.isDeformableTo_iff (hE ρ)).2 (by
    rw [show ρ.picture _ ht ⟨u, hu⟩ = w from Subtype.ext hρ]
    exact .refl _)
  obtain ⟨-, f, -, -⟩ := exists_equiv_of_isDeformableTo hD
  choose v hv hE' using fun c => hrow.subset ⟨c, rfl⟩
  rw [← hρ, ρ.couponsOf_map_layer, List.length_map, ← List.length_map Vertex.number, hn,
    List.length_range, ← Finset.card_range (couponsOf u).length, Fin.equiv_iff_eq.1 ⟨f⟩]
  refine (Finset.card_le_card (t := Finset.univ.image fun c => (v c).number) ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin _))
  intro k hk
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hn ▸ List.mem_range.2 (Finset.mem_range.1 hk))
  obtain ⟨c, hc⟩ := hrow.superset ⟨x, hx, rfl⟩
  exact Finset.mem_image.2 ⟨c, Finset.mem_univ c, Vertex.number_eq ((hE' c).symm.trans hc)⟩

theorem ncard_loops (m : ℕ) : (Label.loop '' Iio m).ncard = m := by
  rw [ncard_image_of_injective _ fun _ _ h => Label.loop.inj h, ncard_eq_toFinset_card',
    toFinset_Iio, Nat.card_Iio]

/-- A tangle has the colours of the closed components of its pictures, and at least as many closed
components as they. -/
theorem IsDrawnBy.length_read_le (ht : ∀ a ∈ t, a.1 = .edge) (h : IsDrawnBy D w) :
    (∀ r, D.colouring.ribbon r = .edge ∨
      D.colouring.ribbon r ∈ (read [] w.1).2.map Prod.fst) ∧
        (read [] w.1).2.length ≤ {r | D.graph.annular r = true}.ncard := by
  obtain ⟨ρ, u, hu, hρ, hL, hn, hedge⟩ := exists_renaming_loops ht w.2
  obtain ⟨E, hE, hrow, hloop⟩ := Renaming.exists_isDrawnBy (s := []) (by simp) ht ⟨u, hu⟩
  have hD := (h.isDeformableTo_iff (hE ρ)).2 (by
    rw [show ρ.picture _ ht ⟨u, hu⟩ = w from Subtype.ext hρ]
    exact .refl _)
  obtain ⟨e, he⟩ : ∃ e : Fin D.graph.ribbons ≃ Fin E.graph.ribbons, ∀ r,
      ρ.label (E.colouring.ribbon (e r)) = D.colouring.ribbon r ∧
        E.graph.annular (e r) = D.graph.annular r := by
    obtain ⟨e, -, he, -⟩ := exists_equiv_of_isDeformableTo hD
    exact ⟨e, he⟩
  have hmem {k : ℕ} : Label.loop k ∈ (read [] u).2.map Prod.fst ↔ k < (read [] u).2.length := by
    rw [hn.mem_iff]
    simp
  refine ⟨fun r => ?_, ?_⟩
  · rw [← (he r).1, hL]
    obtain h | ⟨k, h⟩ : E.colouring.ribbon (e r) = .edge ∨
        ∃ k, E.colouring.ribbon (e r) = .loop k := by
      cases E.colouring.ribbon (e r)
      exacts [.inl rfl, .inr ⟨_, rfl⟩]
    · exact .inl (congrArg ρ.label h)
    · by_cases hk : k < (read [] u).2.length
      · exact .inr (List.mem_map_of_mem (h ▸ hmem.2 hk))
      · exact .inl ((congrArg ρ.label h).trans (hedge k (not_lt.1 hk)))
  · have hlen : (read [] w.1).2.length = (read [] u).2.length := by
      simpa using congrArg List.length hL
    rw [hlen, ← ncard_loops (read [] u).2.length]
    refine (ncard_le_ncard (t := (fun r => E.colouring.ribbon (e r)) '' _) ?_).trans
      (ncard_image_le (s := {r | D.graph.annular r = true}))
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨l, hl, a, hla, ha⟩ := exists_cap_of_mem_read (hmem.2 hk)
    obtain ⟨r, hr⟩ := hloop l hl a hla
    rw [ha] at hr
    refine ⟨e.symm r, ?_, by simpa using hr⟩
    by_contra h
    have := ribbon_eq_edge (by simp) ht (fun c => (hrow.subset ⟨c, rfl⟩).imp fun _ h => h.2)
      (r := r) (Bool.eq_false_of_not_eq_true fun hr => h (by simpa [← (he _).2] using hr))
    rw [hr] at this
    cases this

/-- The tangle `D` with numbers of their own for its vertices and its closed components. -/
def distinguished (ht : ∀ a ∈ t, a.1 = .edge) (D : Diagram (boundary (row [])) (boundary (row t)))
    (v : Fin D.graph.coupons → Vertex) : Diagram (boundary (row [])) (boundary (row t)) where
  __ := D
  colouring :=
    { ribbon := fun r => if D.graph.annular r then .loop r else .edge
      coupon := fun c => ({(c.val, (v c).sign)} : Multiset (ℕ × Bool)) }
  free_end b hb := by
    obtain ⟨top, a, ha, -, h⟩ := D.free_end b hb
    refine ⟨top, a, ha, (if_neg (by simp [hb.1])).trans ?_, h⟩
    cases top
    exacts [ha.elim, (eq_edge_of_mem_pts ht ha).symm]

theorem couponRow_distinguished (ht : ∀ a ∈ t, a.1 = .edge) {v : Fin D.graph.coupons → Vertex}
    (hv : ∀ c, D.couponRow c = (v c).couponRow) (c : Fin D.graph.coupons) :
    (distinguished ht D v).couponRow c = Vertex.couponRow { v c with number := c } := by
  have h (top : Bool) : ∀ b ∈ D.graph.legs c top,
      (distinguished ht D v).colouring.ribbon b.1 = D.colouring.ribbon b.1 := by
    intro b hb
    have hb : D.graph.annular b.1 = false := Bool.eq_false_of_not_eq_true fun h =>
      D.graph.annular_not_leg _ _ _ _ h hb
    rw [ribbon_eq_edge (by simp) ht (fun c => ⟨v c, hv c⟩) hb]
    exact if_neg (by simp [hb])
  have hrow (top : Bool) : (distinguished ht D v).legRow c top = D.legRow c top :=
    List.map_congr_left fun b hb => Prod.ext (h top b hb) rfl
  have hbase (top : Bool) : D.graph.baseColour (distinguished ht D v).colouring.ribbon c top =
      D.graph.baseColour D.colouring.ribbon c top :=
    congrArg tensorList (List.map_congr_left fun b hb =>
      congrArg (fun V : Label => if D.graph.upward b !top then V else (Vᘁ : Label)) (h top b hb))
  refine Prod.ext ((hrow false).trans (congrArg Prod.fst (hv c))) (Prod.ext
    ((hrow true).trans (congrArg (fun x => x.2.1) (hv c))) (Label.arrow_ext ?_ ?_ rfl))
  · exact (hbase false).trans (congrArg (fun x => x.2.2.left) (hv c))
  · exact (hbase true).trans (congrArg (fun x => x.2.2.right) (hv c))

/-- The tangle `D` is a tangle with numbers of their own under other names. -/
theorem exists_figure_diagram_distinguished (ht : ∀ a ∈ t, a.1 = .edge)
    {v : Fin D.graph.coupons → Vertex} (hv : ∀ c, D.couponRow c = (v c).couponRow) :
    ∃ ρ : Renaming,
      (ρ.diagram (s := []) (by simp) ht (distinguished ht D v)).figure = D.figure := by
  let ρ : Renaming :=
    ⟨fun k => if h : k < D.graph.ribbons then D.colouring.ribbon ⟨k, h⟩ else .edge,
      fun n => if h : n < D.graph.coupons then (v ⟨n, h⟩).number else 0⟩
  have h (r : Fin D.graph.ribbons) :
      ρ.label ((distinguished ht D v).colouring.ribbon r) = D.colouring.ribbon r := by
    cases hr : D.graph.annular r
    · rw [ribbon_eq_edge (by simp) ht (fun c => ⟨v c, hv c⟩) hr]
      exact congrArg ρ.label (if_neg (by simp [hr]))
    · exact (congrArg ρ.label (if_pos hr)).trans (dif_pos r.2)
  refine ⟨ρ, Prod.ext (Set.ext fun z => ?_) (congrArg range (funext fun c => Prod.ext rfl ?_))⟩
  · refine exists_congr fun r => exists_congr fun s => and_congr Iff.rfl (exists_congr fun a =>
      and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl (exists_congr fun c => ?_)))
    exact (congrArg (fun x => z = (_, _, _, x)) (h r)).to_iff
  · refine (LatticeConjectures.Skein.mapColouring_arrow ρ.isStrictOnObjects _ c).trans ((congrArg
      (fun x => ρ.functor.mapArrow.obj x.2.2) (couponRow_distinguished ht hv c)).trans
        (Eq.trans ?_ (congrArg (fun x => x.2.2) (hv c)).symm))
    refine Label.arrow_ext rfl rfl ((Multiset.map_singleton _ _).trans ?_)
    exact congrArg (fun n => ({(n, (v c).sign)} : Multiset (ℕ × Bool))) (dif_pos c.2)

/-- **A tangle has as many vertices and closed components as its pictures.** -/
theorem IsDrawnBy.length_eq (ht : ∀ a ∈ t, a.1 = .edge) (h : IsDrawnBy D w) :
    (couponsOf w.1).length = D.graph.coupons ∧
      (read [] w.1).2.length = {r | D.graph.annular r = true}.ncard := by
  choose v hv hvD using h.exists_vertex ht
  obtain ⟨ρ, hρ⟩ := exists_figure_diagram_distinguished ht hvD
  have hrow := couponRow_distinguished ht hvD
  obtain ⟨w', hw'⟩ := exists_isDrawnBy_of_vertices (D := distinguished ht D v) fun c => ⟨_, hrow c⟩
  have hi : SlicedTangle.Isotopic w (ρ.picture _ ht w') :=
    (h.isDeformableTo_iff ((hw'.parts (by simp) ht).2.2 ρ)).1 (isDeformableTo_of_figure_eq hρ.symm)
  have h₁ : (couponsOf w.1).length = (couponsOf w'.1).length := by
    have h := (hi.mapCoupons (g := _root_.id) (bot' := Vertex.bot) (top' := Vertex.top)).1.length_eq
    refine h.trans ?_
    exact (congrArg List.length (ρ.couponsOf_map_layer w'.1)).trans (List.length_map _)
  have h₂ : (read [] w.1).2.length = (read [] w'.1).2.length :=
    (length_read_eq hi).trans (Transfer.length_read_eq (ρ.picture _ ht w').2 w'.2
      (Transfer.word_map_layer ρ w'.1))
  refine ⟨(h.length_vertices_le ht).antisymm ?_, (h.length_read_le ht).2.antisymm ?_⟩
  · have hs : List.range D.graph.coupons ⊆ (couponsOf w'.1).map Vertex.number := by
      intro n hn
      obtain ⟨v', hv', e⟩ := hw'.exists_vertex ht ⟨n, List.mem_range.1 hn⟩
      exact List.mem_map.2 ⟨v', hv', Vertex.number_eq (e.symm.trans (hrow _))⟩
    simpa [h₁] using (List.nodup_range.subperm hs).length_le
  · rw [h₂, ← List.length_map Prod.fst]
    refine le_trans ?_ (List.toFinset_card_le ((read [] w'.1).2.map Prod.fst))
    rw [← ncard_coe_finset, ← ncard_image_of_injective (f := fun r : Fin D.graph.ribbons =>
      Label.loop r) _ fun _ _ h => Fin.ext (Label.loop.inj h)]
    refine ncard_le_ncard ?_ (Finset.finite_toSet _)
    rintro _ ⟨r, hr, rfl⟩
    have e : (distinguished ht D v).colouring.ribbon r = .loop r := if_pos hr
    have := (hw'.length_read_le ht).1 r
    rw [e] at this
    simpa using this

/-- **The vertices and the closed components of a tangle are numbered exactly when those of its
pictures are.** -/
theorem IsDrawnBy.isNumbered_iff (ht : ∀ a ∈ t, a.1 = .edge) (h : IsDrawnBy D w) :
    IsNumbered w ↔ IsNumberedTangle D.colouring := by
  obtain ⟨hv, hl⟩ := h.length_eq ht
  obtain ⟨hrow, hcap, -⟩ := h.parts (by simp) ht
  constructor
  · intro hw
    choose v hvw hvD using h.exists_vertex ht
    refine ⟨⟨v, hvD, Set.ext fun n => ⟨?_, fun hn => ?_⟩⟩, (read [] w.1).2.length, ?_⟩
    · rintro ⟨c, rfl⟩
      exact (List.mem_range.1 (hw.vertices.subset (List.mem_map_of_mem (hvw c)))).trans_eq hv
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hw.vertices.mem_iff.2
        (List.mem_range.2 (lt_of_lt_of_eq hn hv.symm)))
      obtain ⟨c, hc⟩ := hrow.superset ⟨x, hx, rfl⟩
      exact ⟨c, Vertex.number_eq ((hvD c).symm.trans hc)⟩
    · have hs : SurjOn D.colouring.ribbon {r | D.graph.annular r = true}
          (Label.loop '' Iio (read [] w.1).2.length) := by
        rintro _ ⟨k, hk, rfl⟩
        obtain ⟨l, hl, a, hla, ha⟩ := exists_cap_of_mem_read
          (hw.components.mem_iff.2 (List.mem_map_of_mem (List.mem_range.2 hk)))
        obtain ⟨r, hr⟩ := hcap l hl a hla
        refine ⟨r, by_contra fun h => ?_, hr.trans ha⟩
        cases (ribbon_eq_edge (by simp) ht (fun c => ⟨v c, hvD c⟩)
          (Bool.eq_false_of_not_eq_true h)).symm.trans (hr.trans ha)
      have e := Set.eq_of_subset_of_ncard_le hs
        ((ncard_image_le).trans_eq (hl.symm.trans (ncard_loops _).symm))
      rw [e]
      refine InjOn.bijOn_image (injOn_of_ncard_image_eq ?_)
      rw [← e, ncard_loops, hl]
  · rintro ⟨⟨v, hvD, hn⟩, m, hm⟩
    have hm' : m = (read [] w.1).2.length := by
      rw [hl, ← hm.injOn.ncard_image, hm.image_eq, ncard_loops]
    constructor
    · have key := perm_map_range (g := _root_.id) (L := (couponsOf w.1).map Vertex.number)
        (m := D.graph.coupons) Function.injective_id (by simp [hv]) fun k hk => ?_
      · simpa using key
      · obtain ⟨c, rfl⟩ := hn.superset hk
        obtain ⟨x, hx, e⟩ := h.exists_vertex ht c
        exact List.mem_map.2 ⟨x, hx, Vertex.number_eq (e.symm.trans (hvD c))⟩
    · have key := perm_map_range (g := Label.loop) (fun _ _ h => Label.loop.inj h)
        (L := (read [] w.1).2.map Prod.fst) (m := m) (by simp [hm']) fun k hk => ?_
      · simpa using key
      · obtain ⟨r, -, e⟩ := hm.surjOn ⟨k, hk, rfl⟩
        have := (h.length_read_le ht).1 r
        rw [e] at this
        simpa using this

/-- **Every signed trivalent tangle in the cube is drawn by a numbered picture.** -/
theorem IsNumberedTangle.exists_isDrawnBy (hD : IsNumberedTangle D.colouring)
    (ht : ∀ a ∈ t, a.1 = .edge) : ∃ w : Picture [] t, IsNumbered w ∧ IsDrawnBy D w := by
  obtain ⟨v, hv, -⟩ := hD.vertex
  obtain ⟨w, hw⟩ := exists_isDrawnBy_of_vertices fun c => ⟨v c, hv c⟩
  exact ⟨w, (hw.isNumbered_iff ht).2 hD, hw⟩

/-- **Isotopic pictures are numbered together.** -/
theorem IsNumbered.of_isotopic (ht : ∀ a ∈ t, a.1 = .edge) {w' : Picture [] t} (hw : IsNumbered w)
    (h : w.Isotopic w') : IsNumbered w' := by
  obtain ⟨D, hD⟩ := exists_isDrawnBy w
  obtain ⟨D', hD'⟩ := exists_isDrawnBy w'
  have h := hD'.of_isDeformableTo ((hD.isDeformableTo_iff hD').2 h)
  exact (h.isNumbered_iff ht).2 ((hD.isNumbered_iff ht).1 hw)

end RefinedNotions.TrivalentIsotopy
