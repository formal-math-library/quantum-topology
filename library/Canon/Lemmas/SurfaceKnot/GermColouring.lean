/-
Colourings of a projection given near each point of the surface.
-/
import Canon.Lemmas.SurfaceKnot.SheetsAbove
import Canon.Lemmas.Quandle.FlipProduct

/-!
# Colourings of a projection by germs

A colouring of a broken surface diagram gives every point of the surface the colour that its sheet
has on the negative side of the sheets above it.  Near each point it then changes by the flips
through those sheets, and this is all that is asked of it.  The flips seen from a point of
four-space do not depend on a nearby intermediate point.

## Main definitions

* `SurfaceKnot.Family.sheetFlip`: the flips of the sheets above a point of four-space;
* `SurfaceKnot.Family.IsGermColouring`: the condition on the colours.

## Main results

* `SurfaceKnot.Family.IsGermColouring.eventually_sheetFlip_eq_mul`: passing through a nearby
  point;
* `SurfaceKnot.Family.IsGermColouring.eventually_sheetFlip_seed`: the colour seen from the points
  near a point of the surface.
-/

noncomputable section

open Set Filter Topology Quandles

namespace SurfaceKnot

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A} {t : ℝ}
  {X : Type*} [Quandle X]

variable (e t) in
/-- The flips of the sheets above `z` on whose positive side `x` lies. -/
def sheetFlip (c : M → X) (z : E4) (x : E3) : Equiv.Perm X :=
  Quandle.flipProduct (e.sheetsAbove t z) (fun d => e.positiveSide t d x) c

variable (e t) in
/-- The colours change near each point by the flips of the sheets above it. -/
def IsGermColouring (c : M → X) : Prop :=
  ∀ a, ∀ᶠ a' in 𝓝 a, c a' = e.sheetFlip t c (e.toFun t a) (e.shadow t a') (c a)

/-- Straight above a point nothing is flipped. -/
theorem IsRegularAt.sheetFlip_self (h : e.IsRegularAt t) (c : M → X) (z : E4) :
    e.sheetFlip t c z (proj z) = 1 :=
  Quandle.flipProduct_eq_one fun d hd => by
    rw [← (h.mem_sheetsAbove.1 hd).1]
    exact positiveSide_self d

/-- The sheets above a point of the surface are transverse. -/
theorem IsRegularAt.isImmersedAt_of_mem (h : e.IsRegularAt t) {a d : M}
    (hd : d ∈ e.sheetsAbove t (e.toFun t a)) : e.IsImmersedAt t d := by
  obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
  by_contra hb
  exact absurd h2 (by rw [h.branch_alone d a hb h1.symm]; exact lt_irrefl _)

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- Above a point near `z`, but not near a point of the surface at `z`, are only points of the
sheets above `z`. -/
theorem eventually_sheetsAbove_eq_filter (h : e.IsRegularAt t) {z : E4}
    (himm : ∀ d ∈ e.sheetsAbove t z, e.IsImmersedAt t d)
    (hz : ∀ d, e.toFun t d = z → e.IsImmersedAt t d) :
    ∀ᶠ w in 𝓝 z, (∀ d, e.toFun t d = z → e.passesAbove t w d = false) →
      e.sheetsAbove t w = ((e.sheetsAbove t z).filter fun d =>
        decide (e.sideAt t d (proj w) = 0)).map fun d => e.pointAt t d (proj w) := by
  classical
  set L := e.sheetsAbove t z
  have hhigh : ∀ᶠ w in 𝓝 z, ∀ d ∈ {d | d ∈ L}, lastCoord w < e.levelAt t d (proj w) := by
    refine L.finite_toSet.eventually_all.2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    have h3 := (continuousAt_levelAt (himm d hd)).self_of_nhds.tendsto.comp
      (h1.symm ▸ (proj.continuous.tendsto z) : Tendsto proj (𝓝 z) (𝓝 (e.shadow t d)))
    rw [levelAt_self] at h3
    exact (lastCoord.continuous.tendsto z).eventually_lt h3 h2
  by_cases hex : ∃ a, e.toFun t a = z
  · obtain ⟨a, rfl⟩ := hex
    have ha := hz a rfl
    filter_upwards [hhigh, eventually_sheetsAbove_eq h (l := a :: L)
      (List.pairwise_cons.2 ⟨fun d hd => (h.mem_sheetsAbove.1 hd).2,
        h.pairwise_sheetsAbove _⟩)
      (fun d => by
        rw [List.mem_cons, h.mem_sheetsAbove]
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · rcases hd with rfl | hd
          exacts [⟨rfl, le_rfl⟩, ⟨hd.1, hd.2.le⟩]
        · rcases hd.2.eq_or_lt with heq | hlt
          exacts [Or.inl (e.eq_of_shadow_level hd.1 heq.symm), Or.inr ⟨hd.1, hlt⟩])
      (List.forall_mem_cons.2 ⟨ha, himm⟩)] with w hw hw' hoff
    rw [hw', List.filter_cons_of_neg (by simp [hoff a rfl])]
    refine congrArg _ (List.filter_congr fun d hd => ?_)
    simp only [passesAbove, hw d hd, and_true]
  · filter_upwards [hhigh, eventually_sheetsAbove_eq h (l := L) (h.pairwise_sheetsAbove _)
      (fun d => by
        rw [h.mem_sheetsAbove]
        refine ⟨fun hd => ⟨hd.1, hd.2.le⟩, fun hd => ⟨hd.1, hd.2.lt_of_ne fun heq => ?_⟩⟩
        exact hex ⟨d, eq_of_proj_lastCoord hd.1 heq.symm⟩)
      himm] with w hw hw' _
    rw [hw']
    refine congrArg _ (List.filter_congr fun d hd => ?_)
    simp only [passesAbove, hw d hd, and_true]

namespace IsGermColouring

variable {c : M → X} (hc : e.IsGermColouring t c) (h : e.IsRegularAt t)
include hc h

/-- The flips through the sheets above `z` are those up to a nearby point followed by those of
the sheets above `z` that pass over it. -/
theorem eventually_sheetFlip_eq {z : E4} (himm : ∀ d ∈ e.sheetsAbove t z, e.IsImmersedAt t d) :
    ∀ᶠ w in 𝓝 z, ∀ᶠ x in 𝓝 (proj w), e.sheetFlip t c z x =
      Quandle.flipProduct (((e.sheetsAbove t z).filter fun d =>
          decide (e.sideAt t d (proj w) = 0)).map fun d => e.pointAt t d (proj w))
        (fun d => e.positiveSide t d x) c * e.sheetFlip t c z (proj w) := by
  set L := e.sheetsAbove t z with hL
  have hproj : ∀ d ∈ L, Tendsto proj (𝓝 z) (𝓝 (e.shadow t d)) := fun d hd => by
    rw [(h.mem_sheetsAbove.1 hd).1]; exact proj.continuous.tendsto z
  have hcol : ∀ᶠ w in 𝓝 z, ∀ d ∈ {d | d ∈ L}, e.sideAt t d (proj w) = 0 →
      c (e.pointAt t d (proj w)) = e.sheetFlip t c (e.toFun t d) (proj w) (c d) ∧
      ∀ᶠ x in 𝓝 (proj w), e.positiveSide t (e.pointAt t d (proj w)) x = e.positiveSide t d x := by
    refine L.finite_toSet.eventually_all.2 fun d hd => ?_
    have hp := ((tendsto_pointAt (himm d hd)).comp (hproj d hd)).eventually
      ((hc d).and (SheetData.eventually_positiveSide_iff (himm d hd) (e.sheetData t (himm d hd))))
    filter_upwards [hp, (hproj d hd).eventually (eventually_pointAt (himm d hd))] with w hw hw' h0
    obtain ⟨h1, h2⟩ := hw
    simp only [Function.comp_apply] at h1 h2
    rw [(hw' h0).1] at h1 h2
    refine ⟨h1, h2.mono fun x hx => ?_⟩
    rw [Bool.eq_iff_iff, hx, ← positiveSide_eq_true_iff (himm d hd)]
  have hcont : ∀ᶠ w in 𝓝 z, ∀ d ∈ {d | d ∈ L}, ContinuousAt (e.sideAt t d) (proj w) :=
    L.finite_toSet.eventually_all.2 fun d hd =>
      (hproj d hd).eventually (continuousAt_sideAt (himm d hd))
  filter_upwards [hcol, hcont] with w hw hw'
  have hstay : ∀ᶠ x in 𝓝 (proj w), ∀ d ∈ {d | d ∈ L}, e.sideAt t d (proj w) ≠ 0 →
      e.positiveSide t d x = e.positiveSide t d (proj w) := by
    refine L.finite_toSet.eventually_all.2 fun d hd => ?_
    rcases lt_trichotomy (e.sideAt t d (proj w)) 0 with hn | h0 | hp
    · filter_upwards [(hw' d hd).eventually_lt continuousAt_const hn] with x hx _
      simp [positiveSide, hn.not_gt, hx.not_gt]
    · exact Eventually.of_forall fun x hne => absurd h0 hne
    · filter_upwards [continuousAt_const.eventually_lt (hw' d hd) hp] with x hx _
      simp [positiveSide, hp, hx]
  have hsame : ∀ᶠ x in 𝓝 (proj w), ∀ d ∈ {d | d ∈ L}, e.sideAt t d (proj w) = 0 →
      e.positiveSide t (e.pointAt t d (proj w)) x = e.positiveSide t d x :=
    L.finite_toSet.eventually_all.2 fun d hd => by
      by_cases h0 : e.sideAt t d (proj w) = 0
      · exact (hw d hd h0).2.mono fun x hx _ => hx
      · exact Eventually.of_forall fun x hx => absurd hx h0
  filter_upwards [hstay, hsame] with x hx hx'
  rw [Quandle.flipProduct_map, sheetFlip, sheetFlip, ← hL]
  rw [Quandle.flipProduct_eq_mul (z := fun d => decide (e.sideAt t d (proj w) = 0))
    (s := fun d => e.positiveSide t d (proj w)) (c' := c ∘ fun d => e.pointAt t d (proj w))]
  · refine congrArg₂ _ (Quandle.flipProduct_congr fun d hd => ?_) rfl
    obtain ⟨hd, h0⟩ := List.mem_filter.1 hd
    exact ⟨(hx' d hd (of_decide_eq_true h0)).symm, fun _ => rfl⟩
  · intro d _ h0
    simp [positiveSide, of_decide_eq_true h0]
  · exact fun d hd h0 => hx d hd (of_decide_eq_false h0)
  · intro l₁ d l₂ heq h0
    have hd : d ∈ L := heq ▸ List.mem_append_right l₁ List.mem_cons_self
    show c (e.pointAt t d (proj w)) = _
    rw [(hw d hd (of_decide_eq_true h0)).1, sheetFlip, h.sheetsAbove_of_eq_append heq]

/-- **Passing through a nearby point.**  The nearby point must not lie below a sheet through `z`
itself. -/
theorem eventually_sheetFlip_eq_mul {z : E4} (himm : ∀ d ∈ e.sheetsAbove t z, e.IsImmersedAt t d)
    (hz : ∀ d, e.toFun t d = z → e.IsImmersedAt t d) :
    ∀ᶠ w in 𝓝 z, (∀ d, e.toFun t d = z → e.passesAbove t w d = false) →
      ∀ᶠ x in 𝓝 (proj w),
        e.sheetFlip t c z x = e.sheetFlip t c w x * e.sheetFlip t c z (proj w) := by
  filter_upwards [hc.eventually_sheetFlip_eq h himm,
    eventually_sheetsAbove_eq_filter h himm hz] with w hw hw' hoff
  refine hw.mono fun x hx => ?_
  rw [hx, ← hw' hoff]
  rfl

/-- The colour of an immersed point moved to a nearby point is fixed by the sheet of the point
itself. -/
theorem eventually_sheetFlip_seed {a : M} (ha : e.IsImmersedAt t a) :
    ∀ᶠ w in 𝓝 (e.toFun t a), ∀ᶠ x in 𝓝 (proj w),
      e.sheetFlip t c w x (e.sheetFlip t c (e.toFun t a) (proj w) (c a)) =
        e.sheetFlip t c (e.toFun t a) x (c a) := by
  classical
  have himm : ∀ d ∈ e.sheetsAbove t (e.toFun t a), e.IsImmersedAt t d :=
    fun d hd => h.isImmersedAt_of_mem hd
  set L := e.sheetsAbove t (e.toFun t a) with hL
  have hl := eventually_sheetsAbove_eq h (z := e.toFun t a) (l := a :: L)
    (List.pairwise_cons.2 ⟨fun d hd => (h.mem_sheetsAbove.1 hd).2, h.pairwise_sheetsAbove _⟩)
    (fun d => by
      rw [List.mem_cons, h.mem_sheetsAbove]
      refine ⟨fun hd => ?_, fun hd => ?_⟩
      · rcases hd with rfl | hd
        exacts [⟨rfl, le_rfl⟩, ⟨hd.1, hd.2.le⟩]
      · rcases hd.2.eq_or_lt with heq | hlt
        exacts [Or.inl (e.eq_of_shadow_level hd.1 heq.symm), Or.inr ⟨hd.1, hlt⟩])
    (List.forall_mem_cons.2 ⟨ha, himm⟩)
  have hproj : Tendsto proj (𝓝 (e.toFun t a)) (𝓝 (e.shadow t a)) := proj.continuous.tendsto _
  have hcol := ((tendsto_pointAt ha).comp hproj).eventually (hc a)
  have hhigh : ∀ᶠ w in 𝓝 (e.toFun t a), ∀ d ∈ {d | d ∈ L},
      lastCoord w < e.levelAt t d (proj w) := by
    refine L.finite_toSet.eventually_all.2 fun d hd => ?_
    obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
    have h3 := (continuousAt_levelAt (himm d hd)).self_of_nhds.tendsto.comp
      (h1.symm ▸ hproj : Tendsto proj (𝓝 (e.toFun t a)) (𝓝 (e.shadow t d)))
    rw [levelAt_self] at h3
    exact (lastCoord.continuous.tendsto _).eventually_lt h3 h2
  filter_upwards [hc.eventually_sheetFlip_eq h himm, hl, hhigh, hcol,
    hproj.eventually (eventually_pointAt ha)] with w hw hwl hwh hwc hwp
  refine hw.mono fun x hx => ?_
  rw [hx, Equiv.Perm.mul_apply]
  show Quandle.flipProduct (e.sheetsAbove t w) _ c _ = _
  rw [hwl, List.filter_cons]
  have hfilter : L.filter (e.passesAbove t w) =
      L.filter fun d => decide (e.sideAt t d (proj w) = 0) :=
    List.filter_congr fun d hd => by simp only [passesAbove, hwh d hd, and_true]
  split_ifs with hpass
  · simp only [passesAbove, decide_eq_true_eq] at hpass
    simp only [Function.comp_apply] at hwc
    rw [(hwp hpass.1).1] at hwc
    rw [List.map_cons, hfilter, ← hwc, Quandle.flipProduct_cons_apply_self]
  · rw [hfilter]

omit h [CompactSpace M] [T2Space M] in
/-- The colours are locally constant where nothing lies above. -/
theorem eventually_eq_of_sheetsAbove_eq_nil {a : M} (ha : e.sheetsAbove t (e.toFun t a) = []) :
    ∀ᶠ a' in 𝓝 a, c a' = c a :=
  (hc a).mono fun a' h' => by rw [h', sheetFlip, ha]; rfl

omit [T2Space M] in
/-- All sheets near a branch point have its colour. -/
theorem eventually_sheetFlip_branch {b : M} (hb : ¬ e.IsImmersedAt t b) :
    ∀ᶠ w in 𝓝 (e.toFun t b), ∀ x, e.sheetFlip t c w x (c b) = c b := by
  have hnil : e.sheetsAbove t (e.toFun t b) = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun d hd => by
      obtain ⟨h1, h2⟩ := h.mem_sheetsAbove.1 hd
      rw [h.branch_alone b d hb h1] at h2
      exact lt_irrefl _ h2
  have hnear := eventually_fibre_subset (e := e) (t := t) (x := e.shadow t b)
    (N := {a' | c a' = c b}) fun d hd => by
      rw [h.branch_alone b d hb hd]
      exact hc.eventually_eq_of_sheetsAbove_eq_nil hnil
  filter_upwards [(proj.continuous.tendsto (e.toFun t b)).eventually hnear] with w hw x
  have hall : ∀ d ∈ e.sheetsAbove t w, c d = c b := fun d hd =>
    hw d (h.mem_sheetsAbove.1 hd).1
  unfold sheetFlip
  generalize e.sheetsAbove t w = l at hall
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 hall
    rw [← hi, Quandle.flipProduct_cons_apply_self, hi]
    exact ih hl

end IsGermColouring

end Family

end SurfaceKnot
