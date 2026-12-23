import Canon.Lemmas.RibbonDiagram.Sweep.Sound

/-!
# The number of regions

The number of regions of a picture drawn by events that fit, and the last event of a finished
picture: a cap that joins the unbounded region to itself.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- A list with entries at the positions `p` and `p + 1` splits there. -/
theorem exists_drop_cons_cons {α : Type*} {l : List α} {p : ℕ} (h : p + 1 < l.length) :
    ∃ y z post, l.drop p = y :: z :: post :=
  ⟨l[p], l[p + 1], l.drop (p + 2), by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons h]⟩

/-- A list with entries at the positions `p`, `p + 1` and `p + 2` splits there. -/
theorem exists_drop_cons_cons_cons {α : Type*} {l : List α} {p : ℕ}
    (h : p + 2 < l.length) : ∃ y m z post, l.drop p = y :: m :: z :: post :=
  ⟨l[p], l[p + 1], l[p + 2], l.drop (p + 3), by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons h]⟩

/-- A new region has a new name. -/
theorem RegionState.WF.card_image_name_succ {r : RegionState} (hwf : r.WF) :
    ((Finset.range (r.fresh + 1)).image r.name).card =
      ((Finset.range r.fresh).image r.name).card + 1 := by
  rw [Finset.range_add_one, Finset.image_insert, Finset.card_insert_of_notMem]
  intro hmem
  obtain ⟨a, ha, hEq⟩ := Finset.mem_image.1 hmem
  have := hwf.name_lt a (Finset.mem_range.1 ha)
  rw [hwf.name_ge _ le_rfl] at hEq
  omega

/-- A cap that joins two different regions removes one name. -/
theorem RegionState.card_image_name_merge {r : RegionState} {y z : ℕ} (hy : y < r.fresh)
    (hz : z < r.fresh) (hne : r.name y ≠ r.name z) :
    ((Finset.range r.fresh).image
      fun a => if r.name a = r.name z then r.name y else r.name a).card + 1 =
      ((Finset.range r.fresh).image r.name).card := by
  have hmem : r.name z ∈ (Finset.range r.fresh).image r.name :=
    Finset.mem_image.2 ⟨z, Finset.mem_range.2 hz, rfl⟩
  have himage : ((Finset.range r.fresh).image
      fun a => if r.name a = r.name z then r.name y else r.name a) =
      ((Finset.range r.fresh).image r.name).erase (r.name z) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      split_ifs with h
      · exact ⟨hne, y, hy, rfl⟩
      · exact ⟨h, a, ha, rfl⟩
    · rintro ⟨hv, a, ha, rfl⟩
      exact ⟨a, ha, if_neg hv⟩
  rw [himage, Finset.card_erase_of_mem hmem]
  have := Finset.card_pos.2 ⟨_, hmem⟩
  omega

/-- The number of regions: one, plus one for each crossing and each cup, minus one for each cap
that joined two regions. -/
theorem Reach.card_names {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) :
    2 * ((Finset.range r.fresh).image r.name).card =
      2 + 2 * x.2.crossings.length + x.1.length + 2 * r.selfMerges := by
  induction h with
  | init => rfl
  | @step x r e h hfit ih =>
    have hlen := h.length_row
    have hwf := h.wf
    simp only [LinkState.crossings] at ih ⊢
    cases e with
    | cross p o =>
      have hp : p + 1 < x.1.length := hfit
      obtain ⟨a, b, rest, hx⟩ := exists_drop_cons_cons hp
      obtain ⟨y, m, z, post, hr⟩ := exists_drop_cons_cons_cons (l := r.row) (p := p) (by omega)
      have hl := congrArg List.length hx
      simp only [List.length_drop, List.length_cons] at hl
      simp only [SweepEvent.draw, regionStep, hx, hr, hwf.card_image_name_succ, LinkState.cross,
        LinkState.crossings, List.length_append, List.length_cons, List.length_take,
        List.length_nil]
      omega
    | curl p o =>
      have hp : p < x.1.length := hfit
      obtain ⟨a, rest, hx⟩ : ∃ a rest, x.1.drop p = a :: rest :=
        ⟨_, _, List.drop_eq_getElem_cons hp⟩
      obtain ⟨y, z, post, hr⟩ := exists_drop_cons_cons (l := r.row) (p := p) (by omega)
      have hl := congrArg List.length hx
      simp only [List.length_drop, List.length_cons] at hl
      simp only [SweepEvent.draw, regionStep, hx, hr, hwf.card_image_name_succ, LinkState.curl,
        LinkState.crossings, List.length_append, List.length_cons, List.length_take,
        List.length_nil]
      omega
    | cup p V =>
      have hp : p ≤ x.1.length := hfit
      obtain ⟨y, post, hr⟩ : ∃ y post, r.row.drop p = y :: post :=
        ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
      simp only [SweepEvent.draw, regionStep, hr, hwf.card_image_name_succ, LinkState.crossings,
        List.length_append, List.length_cons, List.length_take, List.length_drop]
      omega
    | cap p =>
      obtain ⟨a₀, b₀, -, hb₀, -, -⟩ := hfit
      have hp : p + 1 < x.1.length := (List.getElem?_eq_some_iff.1 hb₀).1
      obtain ⟨a, b, rest, hx⟩ := exists_drop_cons_cons hp
      obtain ⟨y, m, z, post, hr⟩ := exists_drop_cons_cons_cons (l := r.row) (p := p) (by omega)
      have hl := congrArg List.length hx
      simp only [List.length_drop, List.length_cons] at hl
      have hy : y < r.fresh :=
        hwf.row_lt y (List.mem_of_mem_drop (l := r.row) (i := p) (by rw [hr]; simp))
      have hz : z < r.fresh :=
        hwf.row_lt z (List.mem_of_mem_drop (l := r.row) (i := p) (by rw [hr]; simp))
      by_cases hyz : r.name y = r.name z
      · simp only [SweepEvent.draw, regionStep, hx, hr, if_pos hyz]
        split_ifs <;> simp only [LinkState.crossings, List.length_append, List.length_take] <;>
          omega
      · have := RegionState.card_image_name_merge hy hz hyz
        simp only [SweepEvent.draw, regionStep, hx, hr, if_neg hyz]
        split_ifs <;> simp only [LinkState.crossings, List.length_append, List.length_take] <;>
          omega

/-- A finished picture that is not empty ends with a cap, which joins the unbounded region to
itself. -/
theorem exists_eq_append_cap {es : List (SweepEvent C)} {s : LinkState C}
    (hfit : AllFit es ([], (0, [], fun a => a, [], true)))
    (hdraw : drawAll es ([], (0, [], fun a => a, [], true)) = ([], s)) (hes : es ≠ []) :
    ∃ es', es = es' ++ [SweepEvent.cap 0] ∧
      (drawAll es' ([], (0, [], fun a => a, [], true))).1.length = 2 ∧
      (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).selfMerges =
        (regionRun es' ([], (0, [], fun a => a, [], true)) RegionState.init).selfMerges + 1 ∧
      (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).name =
        (regionRun es' ([], (0, [], fun a => a, [], true)) RegionState.init).name ∧
      (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).fresh =
        (regionRun es' ([], (0, [], fun a => a, [], true)) RegionState.init).fresh ∧
      (regionRun es ([], (0, [], fun a => a, [], true)) RegionState.init).corners =
        (regionRun es' ([], (0, [], fun a => a, [], true)) RegionState.init).corners := by
  obtain ⟨es', e, rfl⟩ : ∃ es' e, es = es' ++ [e] := by
    rcases List.eq_nil_or_concat' es with h | ⟨L, b, h⟩
    · exact absurd h hes
    · exact ⟨L, b, h⟩
  rw [allFit_append] at hfit
  obtain ⟨hfit', hfe, -⟩ := hfit
  have hreach := reach_drawAll Reach.init es' hfit'
  rw [drawAll_append, drawAll_cons, drawAll_nil] at hdraw
  obtain ⟨x', hx'⟩ : ∃ x', drawAll es' ([], (0, [], fun a => a, [], true)) = x' := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ :
      ∃ r', regionRun es' ([], (0, [], fun a => a, [], true)) RegionState.init = r' := ⟨_, rfl⟩
  rw [hx'] at hfe hdraw hreach
  rw [hr'] at hreach
  have hlen := hreach.length_row
  have hwf := hreach.wf
  have hnil := congrArg Prod.fst hdraw
  cases e with
  | cross p o =>
    have hp : p + 1 < x'.1.length := hfe
    obtain ⟨a, b, rest, hx⟩ := exists_drop_cons_cons hp
    simp [SweepEvent.draw, hx] at hnil
  | curl p o =>
    have hp : p < x'.1.length := hfe
    obtain ⟨a, rest, hx⟩ : ∃ a rest, x'.1.drop p = a :: rest :=
      ⟨_, _, List.drop_eq_getElem_cons hp⟩
    simp [SweepEvent.draw, hx] at hnil
  | cup p V => simp [SweepEvent.draw] at hnil
  | cap p =>
    obtain ⟨a₀, b₀, -, hb₀, -, -⟩ := hfe
    have hp : p + 1 < x'.1.length := (List.getElem?_eq_some_iff.1 hb₀).1
    obtain ⟨a, b, rest, hx⟩ := exists_drop_cons_cons hp
    have hnil' : x'.1.take p ++ rest = [] := by
      simp only [SweepEvent.draw, hx] at hnil
      split_ifs at hnil <;> exact hnil
    obtain ⟨htake, hrest⟩ := List.append_eq_nil_iff.1 hnil'
    have hp0 : p = 0 := by
      rcases List.take_eq_nil_iff.1 htake with h | h
      · exact h
      · rw [h] at hp
        simp at hp
    subst hp0 hrest
    have hx2 : x'.1.length = 2 := by
      have := congrArg List.length hx
      simpa using this
    obtain ⟨y, m, z, post, hr⟩ :=
      exists_drop_cons_cons_cons (l := r'.row) (p := 0) (by omega)
    have hpost : post = [] := by
      have := congrArg List.length hr
      simp only [List.drop_zero, List.length_cons] at this
      exact List.length_eq_zero_iff.1 (by omega)
    subst hpost
    rw [List.drop_zero] at hr
    obtain ⟨a₁, b₁, hhead, hlast, hname⟩ := hwf.outer
    rw [hr] at hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have hlast' : z = b₁ := by simpa using hlast
    subst hhead hlast'
    refine ⟨es', rfl, by rw [hx']; exact hx2, ?_⟩
    rw [regionRun_append, hx', hr']
    simp [regionRun, regionStep, hr, hname]

end RibbonDiagramB
