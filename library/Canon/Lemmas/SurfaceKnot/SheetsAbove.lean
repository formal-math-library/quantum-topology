/-
The sheets of the projection above a point of four-space.
-/
import Canon.Lemmas.SurfaceKnot.SheetSide
import Canon.Lemmas.SurfaceKnot.Fibres
import Mathlib.Data.List.Sort

/-!
# The sheets above a point of four-space

At a regular time finitely many points of the surface lie vertically above a point of four-space.
They are listed from the bottom.  Above the points near a given one lie exactly the points of the
sheets there that pass over the point of three-space and are higher.

## Main definitions

* `SurfaceKnot.Family.sheetsAbove`: the list.

## Main results

* `SurfaceKnot.Family.sheetsAbove_eq`: it is determined by its members and their order;
* `SurfaceKnot.Family.eventually_sheetsAbove_eq`: the list at nearby points.
-/

noncomputable section

open Set Filter Topology

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}

open Classical in
variable (e t) in
/-- The points of the surface vertically above a point of four-space, from the bottom. -/
def sheetsAbove (z : E4) : List M :=
  if hf : {d | e.shadow t d = proj z ∧ lastCoord z < e.level t d}.Finite then
    hf.toFinset.toList.mergeSort fun a b => decide (e.level t a ≤ e.level t b)
  else []

theorem IsRegularAt.mem_sheetsAbove (h : e.IsRegularAt t) {z : E4} {d : M} :
    d ∈ e.sheetsAbove t z ↔ e.shadow t d = proj z ∧ lastCoord z < e.level t d := by
  have hf : {d | e.shadow t d = proj z ∧ lastCoord z < e.level t d}.Finite :=
    (h.fibre_finite (proj z)).subset fun _ hd => hd.1
  rw [sheetsAbove, dif_pos hf, List.mem_mergeSort, Finset.mem_toList, Set.Finite.mem_toFinset]
  rfl

/-- The list runs upwards. -/
theorem IsRegularAt.pairwise_sheetsAbove (h : e.IsRegularAt t) (z : E4) :
    (e.sheetsAbove t z).Pairwise fun a b => e.level t a < e.level t b := by
  have hmem := fun d (hd : d ∈ e.sheetsAbove t z) => (h.mem_sheetsAbove.1 hd).1
  have hsort : (e.sheetsAbove t z).Pairwise fun a b => e.level t a ≤ e.level t b ∧ a ≠ b := by
    unfold sheetsAbove
    split_ifs with hf
    · refine List.Pairwise.and ?_ ((List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _))
      exact (List.pairwise_mergeSort (fun a b c h₁ h₂ => by
          simp only [decide_eq_true_eq] at *; exact h₁.trans h₂)
        (fun a b => by simp [le_total]) _).imp fun hab => of_decide_eq_true hab
    · exact List.Pairwise.nil
  exact hsort.imp_of_mem fun ha hb hab =>
    hab.1.lt_of_ne (e.level_ne hab.2 ((hmem _ ha).trans (hmem _ hb).symm))

/-- The list is determined by its members and their order. -/
theorem IsRegularAt.sheetsAbove_eq (h : e.IsRegularAt t) {z : E4} {l : List M}
    (hl : l.Pairwise fun a b => e.level t a < e.level t b)
    (hmem : ∀ d, d ∈ l ↔ e.shadow t d = proj z ∧ lastCoord z < e.level t d) :
    e.sheetsAbove t z = l := by
  have : Std.Antisymm fun a b : M => e.level t a < e.level t b :=
    ⟨fun _ _ h₁ h₂ => absurd h₂ h₁.not_gt⟩
  have : Std.Irrefl fun a b : M => e.level t a < e.level t b := ⟨fun _ => lt_irrefl _⟩
  exact (h.pairwise_sheetsAbove z).eq_of_mem_iff hl fun d =>
    h.mem_sheetsAbove.trans (hmem d).symm

/-- The sheets above a member of the list are those after it. -/
theorem IsRegularAt.sheetsAbove_of_eq_append (h : e.IsRegularAt t) {z : E4} {l₁ l₂ : List M}
    {d : M} (hl : e.sheetsAbove t z = l₁ ++ d :: l₂) :
    e.sheetsAbove t (e.toFun t d) = l₂ := by
  obtain ⟨-, h₂, h₁₂⟩ := List.pairwise_append.1 (hl ▸ h.pairwise_sheetsAbove z)
  obtain ⟨hd₂, hl₂⟩ := List.pairwise_cons.1 h₂
  have hd := h.mem_sheetsAbove.1 (hl ▸ List.mem_append_right l₁ List.mem_cons_self)
  refine h.sheetsAbove_eq hl₂ fun x => ⟨fun hx => ?_, fun ⟨hx, hlt⟩ => ?_⟩
  · exact ⟨(h.mem_sheetsAbove.1 (hl ▸ List.mem_append_right l₁
      (List.mem_cons_of_mem d hx))).1.trans hd.1.symm, hd₂ x hx⟩
  · have hxz : x ∈ e.sheetsAbove t z :=
      h.mem_sheetsAbove.2 ⟨hx.trans hd.1, hd.2.trans hlt⟩
    rw [hl, List.mem_append, List.mem_cons] at hxz
    rcases hxz with hxz | rfl | hxz
    · exact absurd (h₁₂ x hxz d List.mem_cons_self) hlt.not_gt
    · exact absurd hlt (lt_irrefl _)
    · exact hxz

open Classical in
variable (e t) in
/-- The height of the sheet through a point over a point of three-space. -/
def levelAt (d : M) (x : E3) : ℝ :=
  if h : e.IsImmersedAt t d then (e.sheetData t h).sheetLevel (t, x) else e.level t d

open Classical in
variable (e t) in
/-- The point of the sheet through a point over a point of three-space. -/
def pointAt (d : M) (x : E3) : M :=
  if h : e.IsImmersedAt t d then (e.sheetData t h).point (t, x) else d

theorem levelAt_eq {d : M} (hd : e.IsImmersedAt t d) (x : E3) :
    e.levelAt t d x = (e.sheetData t hd).sheetLevel (t, x) := by rw [levelAt, dif_pos hd]

theorem pointAt_eq {d : M} (hd : e.IsImmersedAt t d) (x : E3) :
    e.pointAt t d x = (e.sheetData t hd).point (t, x) := by rw [pointAt, dif_pos hd]

theorem levelAt_self (d : M) : e.levelAt t d (e.shadow t d) = e.level t d := by
  by_cases hd : e.IsImmersedAt t d
  · rw [levelAt_eq hd]; exact (e.sheetData t hd).sheetLevel_self
  · rw [levelAt, dif_neg hd]

theorem pointAt_self (d : M) : e.pointAt t d (e.shadow t d) = d := by
  by_cases hd : e.IsImmersedAt t d
  · rw [pointAt_eq hd]; exact (e.sheetData t hd).point_self
  · rw [pointAt, dif_neg hd]

theorem sideAt_self {d : M} (hd : e.IsImmersedAt t d) : e.sideAt t d (e.shadow t d) = 0 := by
  rw [sideAt_eq hd]; exact (e.sheetData t hd).side_self

theorem continuousAt_sideAt {d : M} (hd : e.IsImmersedAt t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d), ContinuousAt (e.sideAt t d) x := by
  have hin : Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t d)) (𝓝 (t, e.shadow t d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hin.eventually (e.sheetData t hd).side_continuous] with x hx
  rw [funext (sideAt_eq hd)]
  exact hx.comp (f := fun x : E3 => (t, x)) (continuousAt_const.prodMk continuousAt_id)

theorem continuousAt_levelAt {d : M} (hd : e.IsImmersedAt t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d), ContinuousAt (e.levelAt t d) x := by
  have hin : Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t d)) (𝓝 (t, e.shadow t d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hin.eventually (e.sheetData t hd).sheetLevel_continuous] with x hx
  rw [funext (levelAt_eq hd)]
  exact hx.comp (f := fun x : E3 => (t, x)) (continuousAt_const.prodMk continuousAt_id)

theorem tendsto_pointAt {d : M} (hd : e.IsImmersedAt t d) :
    Tendsto (e.pointAt t d) (𝓝 (e.shadow t d)) (𝓝 d) := by
  have h := (e.sheetData t hd).point_continuous.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds tendsto_id :
      Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t d)) (𝓝 (t, e.shadow t d)))
  rw [(e.sheetData t hd).point_self] at h
  rw [funext (pointAt_eq hd)]
  exact h

/-- Over the zeros of the side lie points of the sheet. -/
theorem eventually_pointAt {d : M} (hd : e.IsImmersedAt t d) :
    ∀ᶠ x in 𝓝 (e.shadow t d), e.sideAt t d x = 0 →
      e.shadow t (e.pointAt t d x) = x ∧ e.level t (e.pointAt t d x) = e.levelAt t d x := by
  have hin : Tendsto (fun x : E3 => (t, x)) (𝓝 (e.shadow t d)) (𝓝 (t, e.shadow t d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hin.eventually (e.sheetData t hd).eventually_shadow] with x hx h0
  rw [sideAt_eq hd] at h0
  rw [pointAt_eq hd, levelAt_eq hd]
  exact hx h0

/-- A point near an immersed point is found by the data of the sheet. -/
theorem eventually_on_sheet {d : M} (hd : e.IsImmersedAt t d) :
    ∀ᶠ b in 𝓝 d, e.pointAt t d (e.shadow t b) = b ∧ e.sideAt t d (e.shadow t b) = 0 ∧
      e.levelAt t d (e.shadow t b) = e.level t b := by
  have hin : Tendsto (fun b : M => (t, b)) (𝓝 d) (𝓝 (t, d)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hin.eventually (e.sheetData t hd).eventually_point] with b hb
  rw [sideAt_eq hd, pointAt_eq hd, levelAt_eq hd]
  exact hb

open Classical in
variable (e t) in
/-- Whether the sheet through a point passes vertically above a point of four-space. -/
def passesAbove (w : E4) (d : M) : Bool :=
  decide (e.sideAt t d (proj w) = 0 ∧ lastCoord w < e.levelAt t d (proj w))

variable [CompactSpace M]

/-- The sheets above the points near `z` are among those that pass over `z` not below it. -/
theorem eventually_sheetsAbove_eq (h : e.IsRegularAt t) {z : E4} {l : List M}
    (hl : l.Pairwise fun a b => e.level t a < e.level t b)
    (hmem : ∀ d, d ∈ l ↔ e.shadow t d = proj z ∧ lastCoord z ≤ e.level t d)
    (himm : ∀ d ∈ l, e.IsImmersedAt t d) :
    ∀ᶠ w in 𝓝 z, e.sheetsAbove t w = (l.filter (e.passesAbove t w)).map
      fun d => e.pointAt t d (proj w) := by
  have hproj : Tendsto proj (𝓝 z) (𝓝 (proj z)) := proj.continuous.tendsto z
  have hsh : Continuous (e.shadow t) := proj.continuous.comp (e.continuous_toFun t)
  have hlev : Continuous (e.level t) := lastCoord.continuous.comp (e.continuous_toFun t)
  have hd : ∀ d ∈ l, Tendsto proj (𝓝 z) (𝓝 (e.shadow t d)) := fun d hd => by
    rw [((hmem d).1 hd).1]; exact hproj
  -- a point above a nearby point lies on one of the sheets
  have hcov : ∀ᶠ w in 𝓝 z, ∀ d' ∈ (univ : Set M), e.shadow t d' = proj w →
      lastCoord w < e.level t d' → ∃ d ∈ l, e.pointAt t d (e.shadow t d') = d' ∧
        e.sideAt t d (e.shadow t d') = 0 ∧ e.levelAt t d (e.shadow t d') = e.level t d' := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun d _ => ?_
    have hfst : Tendsto (fun q : E4 × M => q.1) (𝓝 (z, d)) (𝓝 z) := continuous_fst.tendsto _
    have hsnd : Tendsto (fun q : E4 × M => q.2) (𝓝 (z, d)) (𝓝 d) := continuous_snd.tendsto _
    by_cases hx : e.shadow t d = proj z
    · rcases lt_or_ge (e.level t d) (lastCoord z) with hlt | hge
      · filter_upwards [((hlev.comp continuous_snd).continuousAt (x := (z, d))).eventually_lt
          ((lastCoord.continuous.comp continuous_fst).continuousAt) hlt] with q hq _ hq'
        exact absurd hq' hq.not_gt
      · have hdl := (hmem d).2 ⟨hx, hge⟩
        filter_upwards [hsnd.eventually (eventually_on_sheet (himm d hdl))] with q hq _ _
        exact ⟨d, hdl, hq⟩
    · filter_upwards [(((hsh.comp continuous_snd).sub
        (proj.continuous.comp continuous_fst)).continuousAt (x := (z, d))).eventually_ne
          (sub_ne_zero.2 hx)] with q hq hq'
      exact absurd (sub_eq_zero.2 hq') hq
  -- the points over zeros of the sides
  have hpt : ∀ᶠ w in 𝓝 z, ∀ d ∈ {d | d ∈ l}, e.sideAt t d (proj w) = 0 →
      e.shadow t (e.pointAt t d (proj w)) = proj w ∧
        e.level t (e.pointAt t d (proj w)) = e.levelAt t d (proj w) :=
    l.finite_toSet.eventually_all.2 fun d hdl => (hd d hdl).eventually (eventually_pointAt (himm d hdl))
  -- the order of the sheets
  have hord : ∀ᶠ w in 𝓝 z, ∀ d ∈ {d | d ∈ l}, ∀ d₂ ∈ {d | d ∈ l},
      e.level t d < e.level t d₂ → e.levelAt t d (proj w) < e.levelAt t d₂ (proj w) := by
    refine l.finite_toSet.eventually_all.2 fun d hdl => l.finite_toSet.eventually_all.2
      fun d₂ hdl₂ => ?_
    by_cases hlt : e.level t d < e.level t d₂
    · have h1 := (continuousAt_levelAt (himm d hdl)).self_of_nhds.tendsto.comp (hd d hdl)
      have h2 := (continuousAt_levelAt (himm d₂ hdl₂)).self_of_nhds.tendsto.comp (hd d₂ hdl₂)
      rw [levelAt_self] at h1 h2
      filter_upwards [h1.eventually_lt h2 hlt] with w hw _
      exact hw
    · exact Eventually.of_forall fun w hlt' => absurd hlt' hlt
  filter_upwards [hcov, hpt, hord] with w hw1 hw2 hw3
  have hpass : ∀ d, e.passesAbove t w d = true ↔
      e.sideAt t d (proj w) = 0 ∧ lastCoord w < e.levelAt t d (proj w) := fun d => by
    simp only [passesAbove, decide_eq_true_eq]
  refine h.sheetsAbove_eq ?_ fun d' => ⟨fun hd' => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [List.pairwise_map]
    refine (hl.filter _).imp_of_mem fun {a b} ha hb hab => ?_
    rw [List.mem_filter, hpass] at ha hb
    rw [(hw2 a ha.1 ha.2.1).2, (hw2 b hb.1 hb.2.1).2]
    exact hw3 a ha.1 b hb.1 hab
  · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hd'
    rw [List.mem_filter, hpass] at hdm
    exact ⟨(hw2 d hdm.1 hdm.2.1).1, (hw2 d hdm.1 hdm.2.1).2 ▸ hdm.2.2⟩
  · obtain ⟨d, hdl, hp, hs, hlv⟩ := hw1 d' (mem_univ _) h1 h2
    rw [h1] at hp hs hlv
    refine List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hdl, (hpass d).2 ⟨hs, ?_⟩⟩, hp⟩
    rw [hlv]
    exact h2

end Family

end SurfaceKnot
