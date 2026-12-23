/-
The colours of legs that reach a column by any path and run up it.
-/
import Canon.Lemmas.SurfaceKnot.ColumnColour
import Canon.Lemmas.SurfaceKnot.Fibres

/-!
# Legs with stems

A stem is a path from the surface to the vertical of a column.  The colours of the legs that climb
the column from there on given sides of its sheets differ by the flips of these sheets.  A vertical
near the column that misses the surface can be slid onto the climb of its sides.

## Main definitions

* `SurfaceKnot.upPath`: the vertical segment from a point to a given height.
* `SurfaceKnot.Family.Column.IsSmall.climb`: the shifted verticals of a column from a height.

## Main results

* `SurfaceKnot.Family.Column.IsSmall.colour_climb`: the colours of the climbs behind a stem.
* `SurfaceKnot.Family.Column.IsSmall.eventually_colour_upPath`: those of the nearby verticals.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval Quandles

namespace SurfaceKnot

/-- The vertical segment from a point to the height `R + 1`. -/
def upPath (R : ℝ) (y : E4) : Path y (lift (proj y) (R + 1)) where
  toFun s := lift (proj y) ((1 - (s : ℝ)) * lastCoord y + (s : ℝ) * (R + 1))
  continuous_toFun := by fun_prop
  source' := by
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    exact lift_proj_lastCoord y
  target' := by simp

theorem upPath_apply (R : ℝ) (y : E4) (s : I) :
    upPath R y s = lift (proj y) ((1 - (s : ℝ)) * lastCoord y + (s : ℝ) * (R + 1)) := rfl

namespace Family

variable {M : Type*} [TopologicalSpace M] {A : Atlas M} {e : Family A}

namespace Column

variable {t : ℝ} {ι : Type*} [Fintype ι] {C : e.Column t ι} {δ ρ R β h₀ : ℝ}

/-- The shifted vertical of a column from a height below its sheets, passing all of them on given
sides. -/
def IsSmall.climb (hS : C.IsSmall δ ρ) (htop : C.top = R + 1)
    (hgap : ∀ i, h₀ + δ ≤ C.height₀ i) (β : ℝ) (ς : ι → Bool) :
    Path (lift C.base h₀) (lift C.base (R + 1)) :=
  curvePath (C.shiftPoint δ fun i => sideSign (ς i) * β) h₀ (R + 1)
    (C.shiftPoint_eq_lift hS.separated.1 fun i hi => by linarith [hgap i, (abs_lt.1 hi).1])
    (C.shiftPoint_eq_lift hS.separated.1 fun i hi => by
      linarith [(hS.separated.2.2 i).2, hS.separated.1, (abs_lt.1 hi).2])

variable (hS : C.IsSmall δ ρ) (htop : C.top = R + 1) (hR : ∀ d, e.level t d ≤ R) (hβ : 0 < β)
  (hβρ : ∀ i, β * ‖C.dir i‖ < ρ) (hgap : ∀ i, h₀ + δ ≤ C.height₀ i) (hb : C.bottom ≤ h₀)
  (hh : h₀ ≤ R + 1)

include hS htop hR hβ hβρ hb in
/-- Shifted verticals with no vanishing shift miss the surface above the lower end. -/
theorem IsSmall.notMem_sideShift (ς : ι → Bool) {h : ℝ} (hh : h ∈ Icc h₀ (R + 1)) :
    C.shiftPoint δ (fun i => sideSign (ς i) * β) h ∉ e.surface t :=
  hS.notMem_shift (fun i => by rw [abs_mul, abs_sideSign, one_mul, abs_of_pos hβ]; exact hβρ i)
    (htop ▸ hh.2)
    (fun d hd hl => C.complete d hd ⟨hl ▸ hb.trans hh.1, by linarith [hR d]⟩)
    fun i hi => absurd hi (by cases ς i <;> simp [sideSign, hβ.ne'])

include hS htop hR hβ hβρ hb hh in
/-- A climb misses the surface. -/
theorem IsSmall.climb_notMem (ς : ι → Bool) (s : I) :
    hS.climb htop hgap β ς s ∉ e.surface t :=
  hS.notMem_sideShift htop hR hβ hβρ hb ς
    (convex_Icc h₀ (R + 1) ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ (by linarith [s.2.2]) s.2.1 (by ring))

variable {p : E4} {stem : Path p (lift C.base h₀)} (hp : p ∈ e.surface t)
  (hstem : ∀ s, s ≠ 0 → stem s ∉ e.surface t)

include hS htop hR hβ hβρ hb hh hp hstem in
/-- A stem followed by a climb is a leg. -/
theorem IsSmall.isLeg_climb (ς : ι → Bool) :
    IsLeg (e.surface t) R (stem.trans (hS.climb htop hgap β ς)).toContinuousMap :=
  IsLeg.of_parts hp (by rw [lastCoord_lift]; linarith) hstem
    (hS.climb_notMem htop hR hβ hβρ hgap hb hh ς)

variable {X : Type*} [Quandle X] (K : e.Colouring t R X)

open Classical in
include hS htop hR hβ hβρ hgap hb hh hp hstem in
/-- **Flipping a sheet behind a stem.** -/
theorem IsSmall.colour_climb_flip (ς : ι → Bool) (j : ι) :
    K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem (Function.update ς j true)⟩ =
      K.toFun ⟨_, hS.isLeg_footLeg htop hR hβ hβρ (C.isFoot_point j) ς⟩ ◃
        K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem
          (Function.update ς j false)⟩ := by
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  obtain ⟨hlowj, hupj⟩ := hends j
  rw [htop] at hupj
  have hgapj := hgap j
  set ℓ := C.height₀ j with hℓ
  set μ := C.footShift β ς (C.point j) with hμdef
  let lam : Bool → ι → ℝ := fun b i => sideSign (Function.update ς j b i) * β
  have hlo : ∀ b h, h ≤ ℓ - δ → C.shiftPoint δ (lam b) h = C.shiftPoint δ (lam false) h :=
    fun b h hh => C.shiftPoint_congr hδ fun i hi => by
      rcases eq_or_ne i j with rfl | hij
      · linarith [(abs_lt.1 hi).1]
      · simp [lam, Function.update_of_ne hij]
  have hhi : ∀ b h, ℓ - δ ≤ h → C.shiftPoint δ (lam b) h =
      C.shiftPoint δ (Function.update μ j (sideSign b * β)) h :=
    fun b h hh => C.shiftPoint_congr hδ fun i hi => by
      rcases eq_or_ne i j with rfl | hij
      · simp [lam]
      · have := hS.separated.height₀_le hh hi hij
        simp only [lam, Function.update_of_ne hij, hμdef, footShift]
        rw [if_pos (show e.level t (C.point j) < C.height₀ i by show ℓ < _; linarith)]
  have hXlo : ∀ b, C.shiftPoint δ (lam b) (ℓ - δ) = lift C.base (ℓ - δ) := fun b => by
    refine C.shiftPoint_eq_lift hδ fun i hi => ?_
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ] at hi
      exact absurd hi (lt_irrefl _)
    · linarith [hS.separated.height₀_le le_rfl hi hij, (abs_lt.1 hi).1]
  have hlow : ∀ i, |h₀ - C.height₀ i| < δ → lam false i = 0 := fun i hi => by
    linarith [hgap i, (abs_lt.1 hi).1]
  let below : Path (lift C.base h₀) (lift C.base (ℓ - δ)) :=
    curvePath (C.shiftPoint δ (lam false)) h₀ (ℓ - δ) (C.shiftPoint_eq_lift hδ hlow) (hXlo false)
  let pass : Bool → Path (lift C.base (ℓ - δ)) (lift C.base (R + 1)) := fun b =>
    curvePath (C.shiftPoint δ (lam b)) (ℓ - δ) (R + 1) (hXlo b)
      (C.shiftPoint_eq_lift hδ fun i hi => by linarith [(hends i).2, (abs_lt.1 hi).2])
  have hI : ∀ x y : ℝ, x ∈ Icc h₀ (R + 1) → y ∈ Icc h₀ (R + 1) → ∀ s : I,
      (1 - (s : ℝ)) * x + (s : ℝ) * y ∈ Icc h₀ (R + 1) := fun x y hx hy s =>
    convex_Icc _ _ hx hy (by linarith [s.2.2]) s.2.1 (by ring)
  have hoff : ∀ b h, h ∈ Icc h₀ (R + 1) → C.shiftPoint δ (lam b) h ∉ e.surface t :=
    fun b h hh => hS.notMem_sideShift htop hR hβ hβρ hb _ hh
  have nbelow : ∀ s, below s ∉ e.surface t := fun s =>
    hoff false _ (hI _ _ ⟨le_rfl, hh⟩ ⟨by linarith, by linarith⟩ s)
  have npass : ∀ b s, pass b s ∉ e.surface t := fun b s =>
    hoff b _ (hI _ _ ⟨by linarith, by linarith⟩ ⟨hh, le_rfl⟩ s)
  have hstub : ∀ s, s ≠ 0 → stem.trans below s ∉ e.surface t :=
    fun s hs => trans_notMem_of_ne_zero hstem nbelow hs
  have hq : R < lastCoord (lift C.base (R + 1)) := by rw [lastCoord_lift]; linarith
  have key : ∀ b, K.toFun ⟨_, IsLeg.of_parts hp hq hstub (npass b)⟩ =
      K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem (Function.update ς j b)⟩ := by
    intro b
    refine K.joined _ _ ((Leg.joined_trans_assoc _
      (IsLeg.of_parts hp hq hstem (trans_notMem nbelow (npass b)))).trans
      (Leg.joined_trans_of_homotopic stem hp hq hstem (trans_notMem nbelow (npass b))
        (hS.climb_notMem htop hR hβ hβρ hgap hb hh _) ?_))
    refine homotopic_of_curve (C.shiftPoint δ (lam b)) (convex_Icc h₀ (R + 1)) (hoff b)
      ((Path.segment h₀ (ℓ - δ)).trans (Path.segment (ℓ - δ) (R + 1)))
      (Path.segment h₀ (R + 1)) (fun s => ?_) (fun s => ?_)
      (trans_eq_curve _ (fun s => ?_) fun s => ?_) (fun s => ?_) _ _
    · rw [Path.trans_apply]
      split_ifs <;>
        · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
          exact hI _ _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ _
    · rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
      exact hI _ _ ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ _
    all_goals rw [Path.segment_apply, AffineMap.lineMap_apply_ring]
    · exact (hlo b _ (by nlinarith [s.2.1, s.2.2])).symm
    · rfl
    · rfl
  have hflip := hS.colour_flip_stub htop hR hβ hβρ K ς (stem.trans below) hp hstub (j := j)
    (P := pass true) (Q := pass false)
    (fun s => (hhi true _ (by nlinarith [s.2.1, s.2.2])).trans (by simp [sideSign]; rfl))
    (fun s => (hhi false _ (by nlinarith [s.2.1, s.2.2])).trans (by simp [sideSign]; rfl))
    (IsLeg.of_parts hp hq hstub (npass true)) (IsLeg.of_parts hp hq hstub (npass false))
  rwa [key, key] at hflip

include hS htop hR hβ hβρ hgap hb hh hp hstem in
/-- **The legs behind a stem**: passing some sheets on their positive sides flips the colour by
the colours of these sheets, the lowest first. -/
theorem IsSmall.colour_climb [Nonempty X] (ς : ι → Bool) (l : List ι)
    (hl : l.Pairwise fun i k => C.height₀ i < C.height₀ k) (hoff : ∀ k ∉ l, ς k = false) :
    K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem ς⟩ =
      Quandle.flipProduct l ς (fun i => K.colour (C.point i))
        (K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem fun _ => false⟩) := by
  classical
  induction l generalizing ς with
  | nil =>
    obtain rfl : ς = fun _ => false := funext fun k => hoff k List.not_mem_nil
    rfl
  | cons i l ih =>
    obtain ⟨hil, hl'⟩ := List.pairwise_cons.1 hl
    have hother : ∀ k, k ≠ i → k ∉ l → ς k = false := fun k h1 h2 => hoff k (by simp [h1, h2])
    cases hi : ς i
    · rw [ih ς hl' fun k hk => ?_, Quandle.flipProduct, hi]
      · simp
      · rcases eq_or_ne k i with rfl | hki
        exacts [hi, hother k hki hk]
    · have hflip := hS.colour_climb_flip htop hR hβ hβρ hgap hb hh hp hstem K ς i
      have e1 : Function.update ς i true = ς := Function.update_eq_self_iff.2 hi.symm
      simp only [e1] at hflip
      rw [hflip, hS.colour_footLeg htop hR hβ hβρ K (C.isFoot_point i) ς l hl'
          (fun k hk => hil k hk) fun k hk hkl => hother k (fun h => by
            subst h; exact lt_irrefl _ (show C.height₀ k < C.height₀ k from hk)) hkl,
        ih (Function.update ς i false) hl' fun k hk => ?_,
        Quandle.flipProduct_congr (l := l) (s := Function.update ς i false) (s' := ς)
          (c := fun j => K.colour (C.point j)) (c' := fun j => K.colour (C.point j))
          fun k hk => ⟨Function.update_of_ne (fun h => by subst h; exact lt_irrefl _ (hil k hk))
            _ _, fun _ => rfl⟩, Quandle.flipProduct, hi, if_pos rfl, Equiv.Perm.mul_apply]
      · set F := Quandle.flipProduct l ς fun j => K.colour (C.point j)
        set x₀ := K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ hgap hb hh hp hstem fun _ => false⟩
        show F (K.colour (C.point i)) ◃ F x₀ = F (K.colour (C.point i) ◃ x₀)
        have h := DFunLike.congr_fun (Quandle.act'_flipProduct l ς
          (fun j => K.colour (C.point j)) (K.colour (C.point i))) (F x₀)
        simpa [F] using h
      · rcases eq_or_ne k i with rfl | hki
        · exact Function.update_self _ _ _
        · rw [Function.update_of_ne hki]
          exact hother k hki hk

variable [CompactSpace M]

include hS htop hR hβ hβρ hp hstem in
/-- **Nearby verticals.**  A vertical near the column that misses the surface, behind the stem,
has the colour of the climb of its sides, whatever the colouring. -/
theorem IsSmall.eventually_colour_upPath (hgap : ∀ i, h₀ + δ < C.height₀ i) (hb : C.bottom < h₀)
    (hh : h₀ < R + 1) (hY : lift C.base h₀ ∉ e.surface t) :
    ∀ᶠ y in 𝓝 (lift C.base h₀), (∀ s, upPath R y s ∉ e.surface t) →
      ∃ h : IsLeg (e.surface t) R
        ((stem.trans (Path.segment (lift C.base h₀) y)).trans (upPath R y)).toContinuousMap,
        K.toFun ⟨_, h⟩ = K.toFun ⟨_, hS.isLeg_climb htop hR hβ hβρ (fun i => (hgap i).le) hb.le
          hh.le hp (stem := stem.trans (Path.segment (lift C.base h₀) (lift C.base h₀)))
          (fun _ hs => trans_notMem_of_ne_zero hstem (fun _ => by simpa using hY) hs)
          (C.sideOf t (proj y))⟩ := by
  classical
  obtain ⟨hδ, hsep, hends⟩ := id hS.separated
  have hT : Tendsto (fun y : E4 => (t, proj y)) (𝓝 (lift C.base h₀)) (𝓝 (t, C.base)) := by
    have := (tendsto_const_nhds (x := t) (f := 𝓝 (lift C.base h₀))).prodMk_nhds (proj.continuous.tendsto (lift C.base h₀))
    rwa [proj_lift] at this
  have hadm : ∀ᶠ y in 𝓝 (lift C.base h₀), ∀ ς, C.Admissible ς t (proj y) (C.refShift β ς) :=
    hT.eventually (eventually_admissible_refShift hβ)
  have hclose : ∀ᶠ y in 𝓝 (lift C.base h₀), ‖proj y - C.base‖ < ρ := by
    have h : Tendsto (fun y : E4 => ‖proj y - C.base‖) (𝓝 (lift C.base h₀)) (𝓝 0) := by
      simpa using ((proj.continuous.sub continuous_const).norm.tendsto (lift C.base h₀) :
        Tendsto (fun y : E4 => ‖proj y - C.base‖) (𝓝 (lift C.base h₀)) _)
    exact h.eventually_lt_const hS.pos
  have hlev : ∀ᶠ y in 𝓝 (lift C.base h₀), lastCoord y ∈ Ioo C.bottom (R + 1) ∧
      ∀ i, lastCoord y + δ < C.height₀ i := by
    have hY' : Tendsto (fun y : E4 => lastCoord y) (𝓝 (lift C.base h₀)) (𝓝 h₀) :=
      lastCoord_lift C.base h₀ ▸ lastCoord.continuous.tendsto (lift C.base h₀)
    exact (hY'.eventually (isOpen_Ioo.mem_nhds ⟨hb, hh⟩)).and (eventually_all.2 fun i =>
      (hY'.add_const δ).eventually_lt_const (hgap i))
  have hzero : ∀ᶠ y in 𝓝 (lift C.base h₀), ∀ j, (C.sheet j).side (t, proj y) = 0 →
      ∃ d, e.shadow t d = proj y ∧ lastCoord y < e.level t d := by
    refine eventually_all.2 fun j => ?_
    have h1 := (C.sheet j).eventually_shadow
    have h2 := (C.sheet j).sheetLevel_continuous.self_of_nhds
    have h3 := (C.sheet j).sheetLevel_self
    rw [C.shadow_point j] at h1 h2 h3
    have h4 : ∀ᶠ y in 𝓝 (lift C.base h₀), lastCoord y < (C.sheet j).sheetLevel (t, proj y) := by
      refine (lastCoord.continuous.tendsto (lift C.base h₀)).eventually_lt (h2.tendsto.comp hT) ?_
      rw [h3, lastCoord_lift]
      show h₀ < C.height₀ j
      linarith [hgap j, hδ]
    filter_upwards [hT.eventually h1, h4] with y hy hy' hj
    obtain ⟨hy1, hy2⟩ := hy hj
    exact ⟨_, hy1, hy2 ▸ hy'⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hadm.and (hclose.and (hlev.and hzero))).and
      ((e.isClosed_surface (t := t)).isOpen_compl.mem_nhds hY))
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun y hy hup => ?_⟩
  obtain ⟨⟨hadmy, hxρ, ⟨hyI, hygap⟩, hzeroy⟩, hyoff⟩ := hball hy
  set ς := C.sideOf t (proj y) with hςdef
  have hseg : ∀ z, dist z (lift C.base h₀) < r → ∀ s, Path.segment (lift C.base h₀) z s ∉ e.surface t := fun z hz s => by
    refine (hball ?_).2
    have := (convex_ball (lift C.base h₀) r).segment_subset (Metric.mem_ball_self hr) (Metric.mem_ball.2 hz)
    exact this (Path.range_segment (lift C.base h₀) z ▸ ⟨s, rfl⟩)
  have hne : ∀ j, (C.sheet j).side (t, proj y) ≠ 0 := fun j hj => by
    obtain ⟨d, hd1, hd2⟩ := hzeroy j hj
    have hpos : 0 < R + 1 - lastCoord y := by linarith [hR d]
    refine hup ⟨(e.level t d - lastCoord y) / (R + 1 - lastCoord y),
      div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith [hR d])⟩ ⟨d, ?_⟩
    rw [upPath_apply]
    refine (lift_proj_lastCoord _).symm.trans ?_
    show lift (e.shadow t d) (e.level t d) = _
    rw [hd1]
    congr 1
    field_simp
    ring
  have hadm0 : C.Admissible ς t (proj y) 0 := C.admissible_zero fun j => by
    rcases lt_or_gt_of_ne (hne j) with hneg | hpos
    · simp [hςdef, sideOf, sideSign, hneg.not_gt, hneg]
    · simp [hςdef, sideOf, sideSign, hpos]
  have hsmall : ∀ j, ‖C.refShift β ς j‖ < ρ := fun j => by
    rw [refShift, norm_smul, Real.norm_eq_abs, abs_mul, abs_sideSign, one_mul, abs_of_pos hβ]
    exact hβρ j
  -- a continuous family of points, each with its shifts
  have family : ∀ (z : I → E4) (η : I → ι → E3), Continuous z → Continuous η →
      (∀ r', dist (z r') (lift C.base h₀) < r) → (∀ r' j, ‖η r' j‖ < ρ) →
      (∀ r', C.Admissible ς t (proj (z r')) (η r')) →
      ∃ P : ∀ r', Path (z r') (lift (proj (z r')) (R + 1)),
        (∀ r' s, P r' s = lift (proj (z r') + bumpShift δ C.height₀ (η r')
            ((1 - (s : ℝ)) * lastCoord (z r') + (s : ℝ) * (R + 1)))
          ((1 - (s : ℝ)) * lastCoord (z r') + (s : ℝ) * (R + 1))) ∧
        ∃ hl : ∀ r', IsLeg (e.surface t) R
            ((stem.trans (Path.segment (lift C.base h₀) (z r'))).trans (P r')).toContinuousMap,
          Joined (⟨_, hl 0⟩ : Leg (e.surface t) R) ⟨_, hl 1⟩ := by
    intro z η hz hη hzr hηρ hadmz
    let hgt : I → I → ℝ := fun r' s => (1 - (s : ℝ)) * lastCoord (z r') + (s : ℝ) * (R + 1)
    have hzero' : ∀ r' h, (∀ i, δ ≤ |h - C.height₀ i|) →
        lift (proj (z r') + bumpShift δ C.height₀ (η r') h) h = lift (proj (z r')) h :=
      fun r' h hall => by rw [bumpShift_eq_zero hδ hall, add_zero]
    have hstart : ∀ r' i, δ ≤ |lastCoord (z r') - C.height₀ i| := fun r' i => by
      have := (hball (hzr r')).1.2.2.1.2 i
      rw [abs_sub_comm, abs_of_pos] <;> linarith
    have hend : ∀ i, δ ≤ |R + 1 - C.height₀ i| := fun i => by
      have := (hends i).2
      rw [abs_of_pos] <;> linarith
    let P : ∀ r', Path (z r') (lift (proj (z r')) (R + 1)) := fun r' =>
      { toFun := fun s => lift (proj (z r') + bumpShift δ C.height₀ (η r') (hgt r' s)) (hgt r' s)
        continuous_toFun := by fun_prop
        source' := by
          simp only [hgt, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
          rw [hzero' r' _ (hstart r')]
          exact lift_proj_lastCoord _
        target' := by
          simp only [hgt, Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
          exact hzero' r' _ hend }
    have hPc : Continuous ↿P := by
      show Continuous fun q : I × I =>
        lift (proj (z q.1) + bumpShift δ C.height₀ (η q.1) (hgt q.1 q.2)) (hgt q.1 q.2)
      fun_prop
    have hl : ∀ r', IsLeg (e.surface t) R
        ((stem.trans (Path.segment (lift C.base h₀) (z r'))).trans (P r')).toContinuousMap := fun r' => by
      refine IsLeg.of_parts hp (by rw [lastCoord_lift]; linarith)
        (fun s hs => trans_notMem_of_ne_zero hstem (hseg _ (hzr r')) hs) fun s => ?_
      obtain ⟨⟨-, hx', ⟨hI', -⟩, -⟩, -⟩ := hball (hzr r')
      refine hS.notMem t _ (η r') C.height₀ ς δ hδ le_rfl (by simpa using hS.pos) hx' (hηρ r')
        (fun j => by simpa using hS.pos)
        (fun j _ => hS.level_near _ _ j _ _ (by simpa using hS.pos) hx' (hηρ r' j)
          (by simpa using hS.pos)) (hadmz r') _ ?_
      exact convex_Icc C.bottom C.top ⟨hI'.1.le, htop ▸ hI'.2.le⟩
        ⟨by linarith [hI'.1, hI'.2], htop.ge⟩ (by linarith [s.2.2]) s.2.1 (by ring)
    refine ⟨P, fun r' s => rfl, hl, Leg.joined_of_family
      (fun r' => (stem.trans (Path.segment (lift C.base h₀) (z r'))).trans (P r'))
      (Path.trans_continuous_family _ (Path.trans_continuous_family (fun _ => stem)
        (stem.continuous.comp continuous_snd) (fun r' => Path.segment (lift C.base h₀) (z r')) ?_) P hPc)
      hl (fun _ => rfl) fun _ => rfl⟩
    show Continuous fun q : I × I => Path.segment (lift C.base h₀) (z q.1) q.2
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module]
    fun_prop
  -- the shifts grow, then the vertical moves to the column
  obtain ⟨P₁, hP₁, hl₁, hj₁⟩ := family (fun _ => y) (fun r' => (r' : ℝ) • C.refShift β ς)
    continuous_const (by fun_prop) (fun _ => hy)
    (fun r' j => by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg r'.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) r'.2.2) (hsmall j))
    fun r' => by
      simpa using Admissible.combination C hadm0 (hadmy ς) (a := 1 - (r' : ℝ))
        (by linarith [r'.2.2]) r'.2.1 (by ring)
  have hm : ∀ r' : I, dist ((1 - (r' : ℝ)) • y + (r' : ℝ) • (lift C.base h₀)) (lift C.base h₀) < r := fun r' =>
    convex_ball (lift C.base h₀) r (Metric.mem_ball.2 hy) (Metric.mem_ball_self hr) (by linarith [r'.2.2]) r'.2.1
      (by ring)
  obtain ⟨P₂, hP₂, hl₂, hj₂⟩ := family (fun r' => (1 - (r' : ℝ)) • y + (r' : ℝ) • (lift C.base h₀))
    (fun _ => C.refShift β ς) (by fun_prop) continuous_const hm (fun _ => hsmall)
    fun r' => (hball (hm r')).1.1 ς
  have hleg : IsLeg (e.surface t) R
      ((stem.trans (Path.segment (lift C.base h₀) y)).trans (upPath R y)).toContinuousMap :=
    IsLeg.of_parts hp (by rw [lastCoord_lift]; linarith)
      (fun s hs => trans_notMem_of_ne_zero hstem (hseg _ hy) hs) hup
  refine ⟨hleg, (congrArg K.toFun (Subtype.ext ?_)).trans ((K.joined _ _ hj₁).trans
    ((congrArg K.toFun (Subtype.ext ?_)).trans ((K.joined _ _ hj₂).trans
      (congrArg K.toFun (Subtype.ext ?_)))))⟩ <;> refine ContinuousMap.ext fun s => ?_ <;>
    show (_ : Path _ _) s = (_ : Path _ _) s <;>
    simp only [Path.trans_apply, Path.segment_apply, hP₁, hP₂, upPath_apply, climb, curvePath,
      shiftPoint, AffineMap.lineMap_apply_module, ContinuousMap.coe_mk,
      Path.coe_mk_mk] <;>
    split_ifs <;> simp [bumpShift, refShift, lift]

end Column

end Family

end SurfaceKnot
