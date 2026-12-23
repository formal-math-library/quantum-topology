/-
The colour of a point near a column in terms of reference legs at the column.
-/
import Canon.Lemmas.SurfaceKnot.Column
import Canon.Lemmas.SurfaceKnot.Transport

/-!
# Frames at a column

At a column the reference legs pass every sheet on a chosen side.  A detour from a point near the
foot of the column is homotopic, through the nearby times, to the reference leg that passes each
sheet on the side on which the vertical of the point lies, the negative one where it lies on the
sheet.

## Main definitions

* `SurfaceKnot.Family.frameLeg`: the vertical from a point with shifts near given heights.
* `SurfaceKnot.Family.Column.StartsAt`: the vertical from a point meets nothing below the column.
* `SurfaceKnot.Family.Column.refShift`: the reference shifts.
* `SurfaceKnot.Family.Column.sideOf`: the sides on which a vertical lies.

## Main results

* `SurfaceKnot.Family.Column.eventually_hasColour`: the colour of a nearby point is the colour of
  the reference leg of its sides.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology unitInterval

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The path that runs upwards from a point, shifted by `η` within `δ` of the heights `ℓ`. -/
def frameLeg {ι : Type*} [Fintype ι] (τ : ℝ) (a : M) (R δ : ℝ) (ℓ : ι → ℝ) (η : ι → E3) :
    C(I, E4) where
  toFun s := lift (e.shadow τ a + bumpShift δ ℓ η (e.detourHeight τ a R s))
    (e.detourHeight τ a R s)
  continuous_toFun := by
    have hh : Continuous (e.detourHeight τ a R) := by unfold detourHeight; fun_prop
    exact continuous_lift.comp
      ((continuous_const.add (continuous_bumpShift δ continuous_const continuous_const hh)).prodMk
        hh)

/-- A continuous family of shifted verticals is a continuous family of paths. -/
theorem continuous_frameLeg {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] (R : ℝ)
    {τ : T → ℝ} {a : T → M} {δ : T → ℝ} {ℓ : T → ι → ℝ} {η : T → ι → E3} (hτ : Continuous τ)
    (ha : Continuous a) (hδ : Continuous δ) (hδpos : ∀ p, 0 < δ p) (hℓ : Continuous ℓ)
    (hη : Continuous η) :
    Continuous fun p => e.frameLeg (τ p) (a p) R (δ p) (ℓ p) (η p) := by
  have hh : Continuous fun z : T × I => e.detourHeight (τ z.1) (a z.1) R z.2 := by
    unfold detourHeight
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (e.continuous_level.comp ((hτ.comp continuous_fst).prodMk (ha.comp continuous_fst)))).add
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have hb : Continuous fun z : T × I =>
      bumpShift (δ z.1) (ℓ z.1) (η z.1) (e.detourHeight (τ z.1) (a z.1) R z.2) := by
    unfold bumpShift
    refine continuous_finsetSum _ fun j _ => ?_
    have h1 : Continuous fun z : T × I => ℓ z.1 j :=
      ((continuous_apply j).comp hℓ).comp continuous_fst
    have h2 : Continuous fun z : T × I => η z.1 j :=
      ((continuous_apply j).comp hη).comp continuous_fst
    exact (continuous_const.max (continuous_const.sub
      (((hh.sub h1).abs).div₀ (hδ.comp continuous_fst) fun z => (hδpos _).ne'))).smul h2
  exact (⟨fun z : T × I => e.frameLeg (τ z.1) (a z.1) R (δ z.1) (ℓ z.1) (η z.1) z.2,
    continuous_lift.comp (((e.continuous_shadow.comp
      ((hτ.comp continuous_fst).prodMk (ha.comp continuous_fst))).add hb).prodMk hh)⟩ :
        C(T × I, E4)).curry.continuous

/-- Near a point of time and surface there are paths to it. -/
theorem exists_path_near (_e : Family A) {t : ℝ} {a₀ : M} {U : Set (ℝ × M)} (hU : U ∈ 𝓝 (t, a₀)) :
    ∃ N ∈ 𝓝 (t, a₀), N ⊆ U ∧ ∀ p ∈ N, ∀ J : Set ℝ, Convex ℝ J → p.1 ∈ J → t ∈ J →
      ∃ f : I → ℝ × M, Continuous f ∧ f 0 = p ∧ f 1 = (t, a₀) ∧
        ∀ r, f r ∈ U ∧ (f r).1 ∈ J := by
  set χ := A.chart a₀
  have hx : χ a₀ ∈ χ.target := χ.map_source (A.mem_source a₀)
  have hc : ContinuousAt (fun z : ℝ × E2 => (z.1, χ.symm z.2)) (t, χ a₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp' (g := χ.symm) (χ.continuousAt_symm hx) continuousAt_snd)
  have h0 : (fun z : ℝ × E2 => (z.1, χ.symm z.2)) (t, χ a₀) = (t, a₀) := by
    simp [χ.left_inv (A.mem_source a₀)]
  have hW := hc.eventually (p := fun q => q ∈ U) (by rw [h0]; exact hU)
  have hT : ∀ᶠ z : ℝ × E2 in 𝓝 (t, χ a₀), z.2 ∈ χ.target :=
    continuousAt_snd.eventually (χ.open_target.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.and hT)
  have hd : ContinuousAt (fun p : ℝ × M => (p.1, χ p.2)) (t, a₀) :=
    continuousAt_fst.prodMk
      (ContinuousAt.comp' (g := χ) (χ.continuousAt (A.mem_source a₀)) continuousAt_snd)
  refine ⟨{p | (p.1, χ p.2) ∈ Metric.ball (t, χ a₀) r ∧ p.2 ∈ χ.source},
    (hd.eventually (Metric.ball_mem_nhds _ hr)).and
      (continuousAt_snd.eventually (χ.open_source.mem_nhds (A.mem_source a₀))), ?_, ?_⟩
  · rintro ⟨τ, a⟩ ⟨hb, hs⟩
    have := (hball hb).1
    simpa [χ.left_inv hs] using this
  · rintro ⟨τ, a⟩ ⟨hb, hs⟩ J hJ hτ ht
    set g : I → ℝ × E2 := fun s => (1 - (s : ℝ)) • (τ, χ a) + (s : ℝ) • (t, χ a₀)
    have hg : ∀ s, g s ∈ Metric.ball (t, χ a₀) r := fun s =>
      (convex_ball _ _) hb (Metric.mem_ball_self hr) (by linarith [s.2.2]) s.2.1 (by ring)
    refine ⟨fun s => ((g s).1, χ.symm (g s).2), ?_, ?_, ?_, fun s => ⟨(hball (hg s)).1, ?_⟩⟩
    · refine Continuous.prodMk (by fun_prop) (continuous_iff_continuousAt.2 fun s => ?_)
      exact ContinuousAt.comp (f := fun s : I => (g s).2) (χ.continuousAt_symm (hball (hg s)).2)
        (by fun_prop)
    · simp [g, χ.left_inv hs]
    · simp [g, χ.left_inv (A.mem_source a₀)]
    · have := hJ hτ ht (a := 1 - (s : ℝ)) (b := (s : ℝ)) (by linarith [s.2.2]) s.2.1 (by ring)
      simpa [g] using this

namespace Column

variable {e} {t : ℝ} {ι : Type*} [Fintype ι] (C : e.Column t ι)

/-- The reference shifts towards given sides, of size `β`. -/
def refShift (β : ℝ) (ς : ι → Bool) (j : ι) : E3 := (sideSign (ς j) * β) • C.dir j

/-- The vertical from a point meets no surface below the column. -/
def StartsAt (τ : ℝ) (a : M) : Prop :=
  e.level τ a < C.bottom ∧
    ∀ h ∈ Ioc (e.level τ a) C.bottom, lift (e.shadow τ a) h ∉ e.surface τ

open Classical in
/-- The sides of the sheets on which a vertical lies, negative where it lies on the sheet. -/
def sideOf (τ : ℝ) (x : E3) (j : ι) : Bool := decide (0 < (C.sheet j).side (τ, x))

/-- The reference leg of given sides from the foot `a` of the column. -/
def refMap (a : M) (R δ β : ℝ) (ς : ι → Bool) : C(I, E4) :=
  e.frameLeg t a R δ C.height₀ (C.refShift β ς)

/-- All the smallness that frames need. -/
structure IsSmall (δ ρ : ℝ) : Prop where
  /-- The bound is positive. -/
  pos : 0 < ρ
  /-- The heights are separated. -/
  separated : C.IsSeparated δ
  /-- Nearby centres are above the lower end. -/
  le_delta : ρ ≤ δ
  /-- Shifted paths miss the surfaces. -/
  notMem : ∀ (τ : ℝ) (x : E3) (η : ι → E3) (ℓ : ι → ℝ) (ς : ι → Bool) (δ' : ℝ),
    0 < δ' → δ' ≤ δ → |τ - t| < ρ → ‖x - C.base‖ < ρ → (∀ j, ‖η j‖ < ρ) →
    (∀ j, |ℓ j - C.height₀ j| < ρ) →
    (∀ j, η j ≠ 0 → ∀ θ ∈ Icc (0 : ℝ) 1,
      |(C.sheet j).sheetLevel (τ, x + θ • η j) - ℓ j| ≤ δ' / 2) →
    C.Admissible ς τ x η →
    ∀ h ∈ Icc C.bottom C.top, lift (x + bumpShift δ' ℓ η h) h ∉ e.surface τ
  /-- The levels stay near the centres. -/
  level_near : ∀ (τ : ℝ) (x : E3) (j : ι) (η : E3) (ℓ : ℝ), |τ - t| < ρ → ‖x - C.base‖ < ρ →
    ‖η‖ < ρ → |ℓ - C.height₀ j| < ρ → ∀ θ ∈ Icc (0 : ℝ) 1,
      |(C.sheet j).sheetLevel (τ, x + θ • η) - ℓ| ≤ δ / 2

variable [CompactSpace M] [T2Space M]

/-- Frames can be made small. -/
theorem exists_isSmall {δ : ℝ} (hδ : C.IsSeparated δ) : ∃ ρ, C.IsSmall δ ρ := by
  obtain ⟨ρ₁, hρ₁, h1⟩ := C.exists_notMem_surface hδ
  obtain ⟨ρ₂, hρ₂, h2⟩ := C.exists_sheetLevel_near hδ.1
  refine ⟨min (min ρ₁ ρ₂) δ, lt_min (lt_min hρ₁ hρ₂) hδ.1, hδ, min_le_right _ _,
    fun τ x η ℓ ς δ' h0 h1' hτ hx hη hℓ => h1 τ x η ℓ ς δ' h0 h1' ?_ ?_ ?_ ?_,
    fun τ x j η ℓ hτ hx hη hℓ => h2 τ x j η ℓ ?_ ?_ ?_ ?_⟩
  all_goals first
    | exact lt_of_lt_of_le ‹|τ - t| < _› ((min_le_left _ _).trans (min_le_left _ _))
    | exact lt_of_lt_of_le ‹|τ - t| < _› ((min_le_left _ _).trans (min_le_right _ _))
    | exact lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
    | exact lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))
    | exact fun j => lt_of_lt_of_le (hη j) ((min_le_left _ _).trans (min_le_left _ _))
    | exact fun j => lt_of_lt_of_le (hℓ j) ((min_le_left _ _).trans (min_le_left _ _))
    | exact lt_of_lt_of_le hη ((min_le_left _ _).trans (min_le_right _ _))
    | exact lt_of_lt_of_le hℓ ((min_le_left _ _).trans (min_le_right _ _))

variable {C} {R δ ρ : ℝ}

omit [CompactSpace M] [T2Space M] in
/-- An admissibly shifted vertical from a start of the column is a leg. -/
theorem IsSmall.isLeg (hS : C.IsSmall δ ρ) (hbt : C.bottom ≤ C.top) (htop : C.top = R + 1)
    {τ : ℝ} {a : M} {η : ι → E3} {ℓ : ι → ℝ} {ς : ι → Bool} {δ' : ℝ} (hδ' : 0 < δ')
    (hδ'le : δ' ≤ δ) (hτ : |τ - t| < ρ) (hx : ‖e.shadow τ a - C.base‖ < ρ)
    (hη : ∀ j, ‖η j‖ < ρ) (hℓ : ∀ j, |ℓ j - C.height₀ j| < ρ)
    (hlevel : ∀ j, η j ≠ 0 → ∀ θ ∈ Icc (0 : ℝ) 1,
      |(C.sheet j).sheetLevel (τ, e.shadow τ a + θ • η j) - ℓ j| ≤ δ' / 2)
    (hadm : C.Admissible ς τ (e.shadow τ a) η) (hstart : C.StartsAt τ a) :
    IsLeg (e.surface τ) R (e.frameLeg τ a R δ' ℓ η) := by
  have hzero : ∀ h ≤ C.bottom, bumpShift δ' ℓ η h = 0 := fun h hh =>
    bumpShift_eq_zero hδ' fun j => by
      have h1 := (hS.separated.2.2 j).1
      have h2 := abs_lt.1 (hℓ j)
      rw [abs_sub_comm, abs_of_pos (by linarith [hS.separated.1, hS.le_delta])]
      linarith [hS.separated.1, hS.le_delta]
  refine ⟨⟨a, ?_⟩, ?_, fun s hs hm => ?_⟩
  · show e.toFun τ a = lift (e.shadow τ a + bumpShift δ' ℓ η (e.detourHeight τ a R 0))
      (e.detourHeight τ a R 0)
    rw [show e.detourHeight τ a R 0 = e.level τ a by simp [detourHeight],
      hzero _ hstart.1.le, add_zero]
    exact (lift_proj_lastCoord _).symm
  · show R < lastCoord (lift _ (e.detourHeight τ a R 1))
    rw [lastCoord_lift, show e.detourHeight τ a R 1 = R + 1 by simp [detourHeight]]
    linarith
  · have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h0 => hs (Subtype.ext h0.symm)
    have hlt : e.level τ a < C.top := hstart.1.trans_le hbt
    have hgt : e.level τ a < e.detourHeight τ a R s := by
      unfold detourHeight
      nlinarith [htop]
    have hle : e.detourHeight τ a R s ≤ C.top := by
      unfold detourHeight
      nlinarith [s.2.2, htop]
    change lift (e.shadow τ a + bumpShift δ' ℓ η _) _ ∈ e.surface τ at hm
    rcases le_or_gt (e.detourHeight τ a R s) C.bottom with hb | hb
    · rw [hzero _ hb, add_zero] at hm
      exact hstart.2 _ ⟨hgt, hb⟩ hm
    · exact hS.notMem τ _ η ℓ ς δ' hδ' hδ'le hτ hx hη hℓ hlevel hadm _ ⟨hb.le, hle⟩ hm

omit [CompactSpace M] [T2Space M] in
/-- The reference shifts are admissible near the column and small if their size is. -/
theorem eventually_admissible_refShift {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ q : ℝ × E3 in 𝓝 (t, C.base), ∀ ς, C.Admissible ς q.1 q.2 (C.refShift β ς) := by
  have h : ∀ j, ∀ᶠ q : ℝ × E3 in 𝓝 (t, C.base),
      |(C.sheet j).side q| < C.rate j / 4 * (β * ⟪C.dir j, C.dir j⟫) := by
    intro j
    have hc := (C.sheet j).side_continuous.self_of_nhds
    rw [C.shadow_point j] at hc
    refine hc.abs.eventually_lt continuousAt_const ?_
    have h0 := (C.sheet j).side_self
    rw [C.shadow_point j] at h0
    simp only [h0, abs_zero]
    have hn : C.dir j ≠ 0 := (e.isImmersedAt_iff t (C.point j)).1 (C.immersed j)
    have := C.rate_pos j
    have : 0 < ⟪C.dir j, C.dir j⟫ := real_inner_self_pos.2 hn
    positivity
  filter_upwards [eventually_all.2 h] with q hq ς j
  have hs : sideSign (ς j) • C.refShift β ς j = β • C.dir j := by
    rw [refShift, smul_smul, ← mul_assoc]
    cases ς j <;> simp [sideSign]
  rw [hs, real_inner_smul_right]
  refine ⟨?_, lt_of_le_of_lt ?_ (hq j)⟩
  · unfold InCone
    rw [norm_smul, Real.norm_of_nonneg hβ.le, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith [mul_nonneg hβ.le (sq_nonneg ‖C.dir j‖)]
  · have := neg_abs_le (sideSign (ς j) * (C.sheet j).side q)
    rw [abs_mul, abs_sideSign, one_mul] at this
    linarith

/-- Where the vertical passes on the column, near each sheet: the point of the sheet. -/
theorem eventually_above_eq {τa : ℝ × M → Prop} (a₀ : M) (ha₀ : e.shadow t a₀ = C.base)
    (hτa : ∀ᶠ p in 𝓝 (t, a₀), τa p) (hR : ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), ∀ d, e.level p.1 d < C.top)
    (hstart : ∀ᶠ p in 𝓝 (t, a₀), C.StartsAt p.1 p.2) :
    ∀ᶠ p in 𝓝 (t, a₀), τa p ∧
      (∀ d, d ∈ e.above p.1 p.2 ↔ ∃ j, (C.sheet j).side (p.1, e.shadow p.1 p.2) = 0 ∧
        (C.sheet j).point (p.1, e.shadow p.1 p.2) = d) ∧
      (∀ i j, (C.sheet i).side (p.1, e.shadow p.1 p.2) = 0 →
        (C.sheet j).side (p.1, e.shadow p.1 p.2) = 0 →
        (C.sheet i).point (p.1, e.shadow p.1 p.2) = (C.sheet j).point (p.1, e.shadow p.1 p.2) →
          i = j) ∧
      (∀ j, (C.sheet j).side (p.1, e.shadow p.1 p.2) = 0 →
        e.level p.1 ((C.sheet j).point (p.1, e.shadow p.1 p.2)) =
          (C.sheet j).sheetLevel (p.1, e.shadow p.1 p.2)) := by
  classical
  have hx : Tendsto (fun p : ℝ × M => (p.1, e.shadow p.1 p.2)) (𝓝 (t, a₀))
      (𝓝 (t, C.base)) := by
    have := (continuous_fst.prodMk e.continuous_shadow).tendsto (t, a₀)
    simpa [ha₀] using this
  have hsh : ∀ j, ∀ᶠ p in 𝓝 (t, a₀), (C.sheet j).side (p.1, e.shadow p.1 p.2) = 0 →
      e.shadow p.1 ((C.sheet j).point (p.1, e.shadow p.1 p.2)) = e.shadow p.1 p.2 ∧
      e.level p.1 ((C.sheet j).point (p.1, e.shadow p.1 p.2)) =
        (C.sheet j).sheetLevel (p.1, e.shadow p.1 p.2) := fun j => by
    have h := (C.sheet j).eventually_shadow
    rw [C.shadow_point j] at h
    exact hx.eventually h
  have hgap : ∀ j, ∀ᶠ p in 𝓝 (t, a₀),
      C.bottom < (C.sheet j).sheetLevel (p.1, e.shadow p.1 p.2) := fun j => by
    have h := (C.sheet j).sheetLevel_continuous.self_of_nhds
    rw [C.shadow_point j] at h
    refine hx.eventually (continuousAt_const.eventually_lt h ?_)
    have h1 := (C.sheet j).sheetLevel_self
    rw [C.shadow_point j] at h1
    rw [h1]
    exact C.bottom_lt j
  have hpt : ∀ j, ∀ᶠ p in 𝓝 (t, a₀), (C.sheet j).point (p.1, e.shadow p.1 p.2) ∈
      (fun q => q) ⁻¹' {q | ∀ i, i ≠ j → (C.sheet i).point (p.1, e.shadow p.1 p.2) ≠ q} := by
    intro j
    simp only [mem_preimage, Set.mem_ofPred_eq]
    refine eventually_all.2 fun i => ?_
    rcases eq_or_ne i j with rfl | hij
    · exact .of_forall fun _ h => absurd rfl h
    · have ci := (C.sheet i).point_continuous
      have cj := (C.sheet j).point_continuous
      rw [C.shadow_point] at ci cj
      have hne : (C.sheet i).point (t, C.base) ≠ (C.sheet j).point (t, C.base) := by
        have e1 := (C.sheet i).point_self
        have e2 := (C.sheet j).point_self
        rw [C.shadow_point] at e1 e2
        rw [e1, e2]
        exact fun h => hij (C.point_injective h)
      have hev := (ci.prodMk_nhds cj).eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
      exact (hx.eventually hev).mono fun p hp _ => hp
  -- every higher point over the vertical is near one of the points of the column
  have hnear : ∀ᶠ p in 𝓝 (t, a₀), ∀ d, e.shadow p.1 d = e.shadow p.1 p.2 →
      C.bottom ≤ e.level p.1 d → e.level p.1 d < C.top →
      ∃ j, (C.sheet j).point (p.1, e.shadow p.1 d) = d ∧
        (C.sheet j).side (p.1, e.shadow p.1 d) = 0 := by
    have key : ∀ᶠ p in 𝓝 (t, a₀), ∀ d ∈ (univ : Set M), e.shadow p.1 d = e.shadow p.1 p.2 →
        C.bottom ≤ e.level p.1 d → e.level p.1 d ≤ C.top →
        ∃ j, (C.sheet j).point (p.1, e.shadow p.1 d) = d ∧
          (C.sheet j).side (p.1, e.shadow p.1 d) = 0 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun d _ => ?_
      by_cases hd : e.shadow t d = C.base ∧ e.level t d ∈ Icc C.bottom C.top
      · obtain ⟨j, rfl⟩ := C.complete d hd.1 hd.2
        have hc : Tendsto (fun z : (ℝ × M) × M => (z.1.1, z.2)) (𝓝 ((t, a₀), C.point j))
            (𝓝 (t, C.point j)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
        exact (hc.eventually (C.sheet j).eventually_point).mono fun z hz _ _ _ =>
          ⟨j, hz.1, hz.2.1⟩
      · have hc1 : Continuous fun z : (ℝ × M) × M =>
            (e.shadow z.1.1 z.2 - e.shadow z.1.1 z.1.2, e.level z.1.1 z.2) :=
          ((e.continuous_shadow.comp (continuous_fst.fst.prodMk continuous_snd)).sub
            (e.continuous_shadow.comp continuous_fst)).prodMk
            (e.continuous_level.comp (continuous_fst.fst.prodMk continuous_snd))
        have hopen : IsOpen ({(0 : E3)} ×ˢ Icc C.bottom C.top)ᶜ :=
          (isClosed_singleton.prod isClosed_Icc).isOpen_compl
        have := (hc1.continuousAt (x := ((t, a₀), d))).eventually (hopen.mem_nhds (by
          simpa [sub_eq_zero, ha₀] using hd))
        exact this.mono fun z hz h1 h2 h3 => absurd ⟨sub_eq_zero.2 h1, h2, h3⟩ hz
    exact key.mono fun p hp d h1 h2 h3 => hp d (mem_univ d) h1 h2 h3.le
  filter_upwards [hτa, hR, hstart, eventually_all.2 hsh, eventually_all.2 hgap,
    eventually_all.2 hpt, hnear] with p h1 h2 h3 h4 h5 h6 h7
  refine ⟨h1, fun d => ⟨fun hd => ?_, fun ⟨j, hj, hjd⟩ => ?_⟩, fun i j hi hj hij => ?_,
    fun j hj => (h4 j hj).2⟩
  · obtain ⟨hs, hl⟩ := hd
    have hb : C.bottom ≤ e.level p.1 d := by
      by_contra hcon
      refine h3.2 (e.level p.1 d) ⟨hl, le_of_not_ge hcon⟩ ⟨d, ?_⟩
      rw [← hs]
      exact (lift_proj_lastCoord _).symm
    obtain ⟨j, hj1, hj2⟩ := h7 d hs hb (h2 d)
    rw [hs] at hj1 hj2
    exact ⟨j, hj2, hj1⟩
  · subst hjd
    refine ⟨(h4 j hj).1, ?_⟩
    rw [(h4 j hj).2]
    exact h3.1.trans (h5 j)
  · by_contra hne
    exact h6 j i hne hij

/-- The normal of a sheet at the point over a nearby vertical makes a small angle with that of
the column. -/
theorem eventually_inCone_normal {a₀ : M} (ha₀ : e.shadow t a₀ = C.base) (j : ι) :
    ∀ᶠ p in 𝓝 (t, a₀), (C.sheet j).side (p.1, e.shadow p.1 p.2) = 0 →
      InCone (C.dir j) (e.normal p.1 ((C.sheet j).point (p.1, e.shadow p.1 p.2))) ∧
        0 < ⟪C.dir j, e.normal p.1 ((C.sheet j).point (p.1, e.shadow p.1 p.2))⟫ := by
  have hx : Tendsto (fun p : ℝ × M => (p.1, e.shadow p.1 p.2)) (𝓝 (t, a₀))
      (𝓝 (t, C.base)) := by
    have := (continuous_fst.prodMk e.continuous_shadow).tendsto (t, a₀)
    simpa [ha₀] using this
  set χ := A.chart (C.point j)
  have hsrc : ∀ᶠ p in 𝓝 (t, a₀), (C.sheet j).point (p.1, e.shadow p.1 p.2) ∈ χ.source := by
    have hc := (C.sheet j).point_continuous
    have h0 := (C.sheet j).point_self
    rw [C.shadow_point] at hc h0
    exact hx.eventually (hc.eventually (χ.open_source.mem_nhds (by
      rw [h0]; exact A.mem_source _)))
  have hcont : ContinuousAt (fun p : ℝ × M =>
      e.chartNormal (C.point j) (p.1, χ ((C.sheet j).point (p.1, e.shadow p.1 p.2)))) (t, a₀) := by
    have hc := (C.sheet j).point_continuous
    have h0 := (C.sheet j).point_self
    rw [C.shadow_point] at hc h0
    have h1 : ContinuousAt (fun p : ℝ × M => (C.sheet j).point (p.1, e.shadow p.1 p.2)) (t, a₀) :=
      ContinuousAt.comp' (by rw [ha₀]; exact hc)
        (continuous_fst.prodMk e.continuous_shadow).continuousAt
    refine ContinuousAt.comp' (g := e.chartNormal (C.point j)) ?_
      (continuousAt_fst.prodMk (ContinuousAt.comp' ?_ h1))
    · refine (e.continuousOn_chartNormal (C.point j)).continuousAt
        ((isOpen_univ.prod χ.open_target).mem_nhds ⟨mem_univ _, χ.map_source ?_⟩)
      simp [ha₀, h0, A.mem_source]
      exact A.mem_source _
    · exact χ.continuousAt (by simp [ha₀, h0]; exact A.mem_source _)
  obtain ⟨c₀, hc₀, hn₀⟩ := e.exists_normal_eq_smul (A.mem_source (C.point j)) t
  have hn : C.dir j ≠ 0 := (e.isImmersedAt_iff t (C.point j)).1 (C.immersed j)
  have hval : e.chartNormal (C.point j) (t, χ ((C.sheet j).point (t, e.shadow t a₀))) =
      c₀⁻¹ • C.dir j := by
    have h0 := (C.sheet j).point_self
    rw [C.shadow_point] at h0
    rw [ha₀, h0, dir, hn₀, smul_smul, inv_mul_cancel₀ hc₀.ne', one_smul]
  have hopen : IsOpen {v : E3 | ‖C.dir j‖ * ‖v‖ < 2 * ⟪C.dir j, v⟫} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hev := hcont.eventually (hopen.mem_nhds (by
    show e.chartNormal (C.point j) (t, χ ((C.sheet j).point (t, e.shadow t a₀))) ∈ _
    rw [hval]
    simp only [Set.mem_ofPred_eq, norm_smul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_inv, Real.norm_of_nonneg hc₀.le]
    have : 0 < c₀⁻¹ * ‖C.dir j‖ ^ 2 := by
      have := norm_pos_iff.2 hn
      positivity
    nlinarith))
  filter_upwards [hev, hsrc] with p hp hps _
  obtain ⟨c, hc, hnp⟩ := e.exists_normal_eq_smul hps p.1
  rw [hnp]
  unfold InCone
  rw [norm_smul, Real.norm_of_nonneg hc.le, real_inner_smul_right]
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (norm_nonneg (C.dir j))
      (norm_nonneg (e.chartNormal (C.point j)
        (p.1, χ ((C.sheet j).point (p.1, e.shadow p.1 p.2)))))]

/-- The height of a sheet over a nearby vertical is near that of the column. -/
theorem eventually_abs_sheetLevel {a₀ : M} (ha₀ : e.shadow t a₀ = C.base) (hρ : 0 < ρ) (j : ι) :
    ∀ᶠ p in 𝓝 (t, a₀),
      |(C.sheet j).sheetLevel (p.1, e.shadow p.1 p.2) - C.height₀ j| < ρ ∧
        ContinuousAt (C.sheet j).sheetLevel (p.1, e.shadow p.1 p.2) := by
  have hx : Tendsto (fun p : ℝ × M => (p.1, e.shadow p.1 p.2)) (𝓝 (t, a₀))
      (𝓝 (t, C.base)) := by
    have := (continuous_fst.prodMk e.continuous_shadow).tendsto (t, a₀)
    simpa [ha₀] using this
  have h := (C.sheet j).sheetLevel_continuous
  have h1 := (C.sheet j).sheetLevel_self
  rw [C.shadow_point] at h h1
  refine hx.eventually (p := fun q : ℝ × E3 =>
    |(C.sheet j).sheetLevel q - C.height₀ j| < ρ ∧ ContinuousAt (C.sheet j).sheetLevel q) ?_
  refine ((h.self_of_nhds.sub continuousAt_const).abs.eventually_lt continuousAt_const ?_).and h
  simp [h1, height₀]
  exact hρ

omit [Fintype ι] in
/-- Near a time the surfaces stay below the upper end of a column. -/
theorem eventually_level_lt {a₀ : M} (htop : ∀ d, e.level t d < C.top) :
    ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), ∀ d, e.level p.1 d < C.top := by
  have h : ∀ᶠ τ in 𝓝 t, ∀ d ∈ (univ : Set M), e.level τ d < C.top :=
    isCompact_univ.eventually_forall_of_forall_eventually fun d _ =>
      e.continuous_level.continuousAt.eventually_lt continuousAt_const (htop d)
  exact (continuousAt_fst.eventually h).mono fun p hp d => hp d (mem_univ d)

open Classical in
/-- The centres of the detour from a point over a nearby vertical. -/
def detourCentre (C : e.Column t ι) (τ : ℝ) (x : E3) (j : ι) : ℝ :=
  if (C.sheet j).side (τ, x) = 0 then (C.sheet j).sheetLevel (τ, x) else C.height₀ j

open Classical in
/-- The shifts of the detour from a point over a nearby vertical. -/
def detourVectors (C : e.Column t ι) (τ : ℝ) (x : E3) (ε : ℝ) (j : ι) : E3 :=
  if (C.sheet j).side (τ, x) = 0 then -(ε • e.normal τ ((C.sheet j).point (τ, x))) else 0

omit [CompactSpace M] [T2Space M] in
/-- Small detour shifts are small and keep the heights of the sheets near their centres. -/
theorem eventually_detourVectors_small {τ : ℝ} {x : E3} {δ₁ : ℝ} (hρ : 0 < ρ) (hδ₁ : 0 < δ₁)
    (hc : ∀ j, ContinuousAt (C.sheet j).sheetLevel (τ, x)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ j, ‖C.detourVectors τ x ε j‖ < ρ) ∧
      ∀ j, C.detourVectors τ x ε j ≠ 0 → ∀ θ ∈ Icc (0 : ℝ) 1,
        |(C.sheet j).sheetLevel (τ, x + θ • C.detourVectors τ x ε j) - C.detourCentre τ x j| ≤
          δ₁ / 2 := by
  refine (eventually_all.2 fun j => ?_).and (eventually_all.2 fun j => ?_)
  · have hcont : Continuous fun ε => ‖C.detourVectors τ x ε j‖ := by
      simp only [detourVectors]; split_ifs <;> fun_prop
    refine nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const ?_)
    simp only [detourVectors]
    split_ifs <;> simpa using hρ
  · by_cases hj : (C.sheet j).side (τ, x) = 0
    · have hc := hc j
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hc (δ₁ / 2) (half_pos hδ₁)
      have hn : (0 : ℝ) < ‖e.normal τ ((C.sheet j).point (τ, x))‖ + 1 := by positivity
      filter_upwards [Ioc_mem_nhdsGT (div_pos hr hn)] with ε hε hne θ hθ
      have hεn : ε * (‖e.normal τ ((C.sheet j).point (τ, x))‖ + 1) ≤ r := (le_div_iff₀ hn).1 hε.2
      have hlt : θ * (ε * ‖e.normal τ ((C.sheet j).point (τ, x))‖) < r := by
        have : θ * (ε * ‖e.normal τ ((C.sheet j).point (τ, x))‖) ≤ ε * ‖e.normal τ ((C.sheet j).point (τ, x))‖ :=
          mul_le_of_le_one_left (mul_nonneg hε.1.le (norm_nonneg _)) hθ.2
        nlinarith [hε.1]
      have h1 : dist ((τ, x + θ • C.detourVectors τ x ε j) : ℝ × E3) (τ, x) < r := by
        simp only [detourVectors, hj, if_true, Prod.dist_eq, dist_self, dist_self_add_left, norm_smul,
          norm_neg, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg hε.1.le]
        exact max_lt hr hlt
      have h2 := hball h1
      rw [Real.dist_eq] at h2
      simp only [detourCentre, hj, if_true]
      exact h2.le
    · exact .of_forall fun ε h => absurd (by simp [detourVectors, hj]) h

omit [CompactSpace M] [T2Space M] in
/-- Detour shifts are admissible for the sides on which the vertical lies. -/
theorem admissible_detourVectors {τ : ℝ} {x : E3} {ς : ι → Bool} (hς : C.sideOf τ x = ς)
    {ε : ℝ} (hε : 0 < ε)
    (hcone : ∀ j, (C.sheet j).side (τ, x) = 0 →
      InCone (C.dir j) (e.normal τ ((C.sheet j).point (τ, x))) ∧
        0 < ⟪C.dir j, e.normal τ ((C.sheet j).point (τ, x))⟫) :
    C.Admissible ς τ x (C.detourVectors τ x ε) := by
  classical
  have hside : ∀ j, ς j = decide (0 < (C.sheet j).side (τ, x)) := fun j => (congrFun hς j).symm
  intro j
  rcases lt_trichotomy ((C.sheet j).side (τ, x)) 0 with hneg | hzero | hpos
  · have hs : ς j = false := by rw [hside]; exact decide_eq_false hneg.le.not_gt
    simp only [detourVectors, hneg.ne, if_false, smul_zero, inner_zero_right, mul_zero, hs, sideSign]
    exact ⟨InCone.zero _, by simpa using hneg⟩
  · have hs : ς j = false := by rw [hside]; exact decide_eq_false (by simp [hzero])
    simp only [detourVectors, hzero, if_true, hs, sideSign, Bool.false_eq_true, if_false, neg_one_smul,
      neg_neg, mul_zero, neg_zero]
    obtain ⟨h1, h2⟩ := hcone j hzero
    refine ⟨by simpa using h1.combination (InCone.zero _) (a := ε) (b := 0) hε.le le_rfl, ?_⟩
    rw [real_inner_smul_right]
    have := C.rate_pos j
    positivity
  · have hs : ς j = true := by rw [hside]; exact decide_eq_true hpos
    simp only [detourVectors, hpos.ne', if_false, smul_zero, inner_zero_right, mul_zero, hs, sideSign]
    exact ⟨InCone.zero _, by simpa using hpos⟩

variable {X : Type*} [Quandle X] (H : e.Ambient) {J : Set ℝ} (hJ : Convex ℝ J)
  (hR : e.IsBelow J R)

/-- The colour of a point near the foot of a column is the colour of the reference leg of the
sides on which its vertical lies. -/
theorem eventually_hasColour (hS : C.IsSmall δ ρ) (ht : t ∈ J) (hbt : C.bottom ≤ C.top)
    (htop : C.top = R + 1) {a₀ : M} (ha₀ : e.shadow t a₀ = C.base)
    (hstart : ∀ᶠ p in 𝓝 (t, a₀), C.StartsAt p.1 p.2) {β : ℝ} (hβ : 0 < β)
    (hβρ : ∀ j, β * ‖C.dir j‖ < ρ) :
    ∀ ς, ∃ h : IsLeg (e.surface t) R (C.refMap a₀ R δ β ς),
      ∀ᶠ p in 𝓝 (t, a₀), ∀ hp : p.1 ∈ J, C.sideOf p.1 (e.shadow p.1 p.2) = ς →
        ∀ K : e.Colouring t R X,
          (H.moveColouring hJ hR ht hp K).HasColour p.2 (K.toFun ⟨_, h⟩) := by
  classical
  intro ς
  have hrefnorm : ∀ j, ‖C.refShift β ς j‖ < ρ := fun j => by
    rw [refShift, norm_smul, Real.norm_eq_abs, abs_mul, abs_sideSign, one_mul, abs_of_pos hβ]
    exact hβρ j
  have hx : Tendsto (fun p : ℝ × M => (p.1, e.shadow p.1 p.2)) (𝓝 (t, a₀))
      (𝓝 (t, C.base)) := by
    have := (continuous_fst.prodMk e.continuous_shadow).tendsto (t, a₀)
    simpa [ha₀] using this
  have hclose : ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), |p.1 - t| < ρ ∧
      ‖e.shadow p.1 p.2 - C.base‖ < ρ := by
    refine (hx.eventually (p := fun q => |q.1 - t| < ρ ∧ ‖q.2 - C.base‖ < ρ) ?_)
    exact (continuousAt_fst.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa using hS.pos) |>.and
        ((continuousAt_snd.sub continuousAt_const).norm.eventually_lt continuousAt_const
          (by simpa using hS.pos))
  have hgood : ∀ᶠ p : ℝ × M in 𝓝 (t, a₀), (|p.1 - t| < ρ ∧ ‖e.shadow p.1 p.2 - C.base‖ < ρ) ∧
      C.StartsAt p.1 p.2 ∧ C.Admissible ς p.1 (e.shadow p.1 p.2) (C.refShift β ς) :=
    hclose.and (hstart.and ((hx.eventually (eventually_admissible_refShift hβ)).mono
      fun p hp => hp ς))
  obtain ⟨N, hN, hNU, hpath⟩ := exists_path_near e hgood
  have legRef : ∀ p : ℝ × M, ((|p.1 - t| < ρ ∧ ‖e.shadow p.1 p.2 - C.base‖ < ρ) ∧
      C.StartsAt p.1 p.2 ∧ C.Admissible ς p.1 (e.shadow p.1 p.2) (C.refShift β ς)) →
      IsLeg (e.surface p.1) R (e.frameLeg p.1 p.2 R δ C.height₀ (C.refShift β ς)) := fun p hp =>
    hS.isLeg hbt htop hS.separated.1 le_rfl hp.1.1 hp.1.2 hrefnorm
      (fun j => by simpa using hS.pos)
      (fun j _ => hS.level_near _ _ j _ _ hp.1.1 hp.1.2 (hrefnorm j) (by simpa using hS.pos))
      hp.2.2 hp.2.1
  have hN₀ : (t, a₀) ∈ N := mem_of_mem_nhds hN
  refine ⟨legRef (t, a₀) (hNU hN₀), ?_⟩
  have hlev : ∀ d, e.level t d < C.top := fun d => by linarith [hR t ht d]
  filter_upwards [eventually_above_eq (τa := fun p => p ∈ N) a₀ ha₀ hN (eventually_level_lt hlev)
      hstart,
    eventually_all.2 (eventually_inCone_normal ha₀),
    eventually_all.2 (eventually_abs_sheetLevel (ρ := ρ) ha₀ hS.pos)] with p hp hpc hpl hpJ hς K
  obtain ⟨hpN, habove, hinj, hlev'⟩ := hp
  obtain ⟨⟨hτ, hxρ⟩, hst, hadm⟩ := hNU hpN
  set x := e.shadow p.1 p.2 with hxdef
  set pt := fun j => (C.sheet j).point (p.1, x)
  set D := Finset.univ.filter fun j => (C.sheet j).side (p.1, x) = 0
  have hfin : (e.above p.1 p.2).Finite := by
    refine ((Finset.univ.image pt).finite_toSet).subset fun d hd => ?_
    obtain ⟨j, -, hj⟩ := (habove d).1 hd
    simp only [Finset.coe_image, Finset.coe_univ, image_univ]
    exact ⟨j, hj⟩
  set ℓp := C.detourCentre p.1 x with hℓdef
  set ηp := C.detourVectors p.1 x with hηdef
  have hshift : ∀ δ₁ ε h, e.detourShift p.1 p.2 δ₁ ε h = bumpShift δ₁ ℓp (ηp ε) h := by
    intro δ₁ ε h
    have himg : hfin.toFinset = D.image pt := by
      ext d
      simp only [Finite.mem_toFinset, habove, Finset.mem_image, D, Finset.mem_filter,
        Finset.mem_univ, true_and, pt]
    rw [detourShift, dif_pos hfin, himg, Finset.sum_image fun i hi j hj hij =>
      hinj i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 hij]
    rw [bumpShift, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hℓdef, hηdef, detourCentre, detourVectors, pt]
    split_ifs with hj
    · rw [hlev' j hj]
    · simp
  have hℓp : ∀ j, |ℓp j - C.height₀ j| < ρ := fun j => by
    simp only [hℓdef, detourCentre]
    split_ifs
    exacts [(hpl j).1, by simpa using hS.pos]
  refine (Ioc_mem_nhdsGT hS.separated.1 : Ioc 0 δ ∈ 𝓝[>] (0 : ℝ)) |> fun h =>
    Filter.mem_of_superset h fun δ₁ hδ₁ => ?_
  filter_upwards [C.eventually_detourVectors_small (ρ := ρ) hS.pos hδ₁.1 fun j => (hpl j).2,
    eventually_mem_nhdsWithin] with ε hε hε0
  obtain ⟨hεn, hεl⟩ := hε
  have hdet : e.detour p.1 p.2 R δ₁ ε = e.frameLeg p.1 p.2 R δ₁ ℓp (ηp ε) := by
    ext1 s
    show lift (_ + e.detourShift _ _ _ _ _) _ = lift (_ + bumpShift _ _ _ _) _
    rw [hshift]
  let δr : I → ℝ := fun r => (1 - (r : ℝ)) * δ₁ + (r : ℝ) * δ
  have hδr : ∀ r, 0 < δr r ∧ δr r ≤ δ ∧ δ₁ ≤ δr r := fun r => by
    simp only [δr]
    have := r.2.1
    have := r.2.2
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hδ₁.1, hδ₁.2]
  have leg₁ : ∀ r : I, IsLeg (e.surface p.1) R (e.frameLeg p.1 p.2 R (δr r) ℓp (ηp ε)) := fun r =>
    hS.isLeg hbt htop (hδr r).1 (hδr r).2.1 hτ hxρ hεn hℓp
      (fun j hj θ hθ => (hεl j hj θ hθ).trans (by linarith [(hδr r).2.2])) (admissible_detourVectors hς hε0 hpc) hst
  let ηr : I → ι → E3 := fun r => (1 - (r : ℝ)) • ηp ε + (r : ℝ) • C.refShift β ς
  let ℓr : I → ι → ℝ := fun r => (1 - (r : ℝ)) • ℓp + (r : ℝ) • C.height₀
  have hηr : ∀ r j, ‖ηr r j‖ < ρ := fun r j => by
    have := (convex_ball (0 : E3) ρ) (mem_ball_zero_iff.2 (hεn j))
      (mem_ball_zero_iff.2 (hrefnorm j)) (a := 1 - (r : ℝ)) (b := r) (by linarith [r.2.2]) r.2.1
      (by ring)
    simpa [ηr] using mem_ball_zero_iff.1 this
  have hℓr : ∀ r j, |ℓr r j - C.height₀ j| < ρ := fun r j => by
    have h1 : ℓr r j - C.height₀ j = (1 - (r : ℝ)) * (ℓp j - C.height₀ j) := by
      simp [ℓr]; ring
    rw [h1, abs_mul, abs_of_nonneg (by linarith [r.2.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (by linarith [r.2.1])) (hℓp j)
  have leg₂ : ∀ r : I, IsLeg (e.surface p.1) R (e.frameLeg p.1 p.2 R δ (ℓr r) (ηr r)) := fun r =>
    hS.isLeg hbt htop hS.separated.1 le_rfl hτ hxρ (hηr r) (hℓr r)
      (fun j _ => hS.level_near _ _ j _ _ hτ hxρ (hηr r j) (hℓr r j))
      (Admissible.combination C (admissible_detourVectors hς hε0 hpc) hadm (by linarith [r.2.2]) r.2.1
        (by ring)) hst
  have hlegd : IsLeg (e.surface p.1) R (e.detour p.1 p.2 R δ₁ ε) := by
    have := leg₁ 0
    rw [hdet]
    simpa [δr] using this
  refine ⟨hlegd, ?_⟩
  obtain ⟨f, hf, hf0, hf1, hfmem⟩ := hpath p hpN J hJ hpJ ht
  set Lp : Leg (e.surface p.1) R :=
    ⟨e.frameLeg p.1 p.2 R δ C.height₀ (C.refShift β ς), legRef p ⟨⟨hτ, hxρ⟩, hst, hadm⟩⟩
  have j1 : Joined (⟨_, hlegd⟩ : Leg (e.surface p.1) R) Lp := by
    have a1 : Joined (⟨_, leg₁ 0⟩ : Leg (e.surface p.1) R) ⟨_, leg₁ 1⟩ := ⟨{
      toFun := fun r => ⟨_, leg₁ r⟩
      continuous_toFun := (e.continuous_frameLeg R continuous_const continuous_const (by fun_prop)
        (fun r => (hδr r).1) continuous_const continuous_const).subtype_mk _
      source' := rfl
      target' := rfl }⟩
    have a2 : Joined (⟨_, leg₂ 0⟩ : Leg (e.surface p.1) R) ⟨_, leg₂ 1⟩ := ⟨{
      toFun := fun r => ⟨_, leg₂ r⟩
      continuous_toFun := (e.continuous_frameLeg R continuous_const continuous_const
        continuous_const (fun _ => hS.separated.1) (by fun_prop) (by fun_prop)).subtype_mk _
      source' := rfl
      target' := rfl }⟩
    have e0 : (⟨_, hlegd⟩ : Leg (e.surface p.1) R) = ⟨_, leg₁ 0⟩ :=
      Subtype.ext (hdet.trans (by simp [δr]))
    have e1 : (⟨_, leg₁ 1⟩ : Leg (e.surface p.1) R) = ⟨_, leg₂ 0⟩ :=
      Subtype.ext (by simp [δr, ℓr, ηr])
    have e2 : (⟨_, leg₂ 1⟩ : Leg (e.surface p.1) R) = Lp :=
      Subtype.ext (by simp [ℓr, ηr, Lp])
    rw [e0]
    exact a1.trans (e1 ▸ e2 ▸ a2)
  refine K.joined _ _ ((H.joined_transfer hJ hR hpJ ht j1).trans
    (H.joined_transfer_of_family_of_eq hJ hR hpJ ht (fun r => (f r).1) (continuous_fst.comp hf)
      (fun r => (hfmem r).2) (by rw [hf0]) (by rw [hf1])
      (fun r => e.frameLeg (f r).1 (f r).2 R δ C.height₀ (C.refShift β ς))
      (e.continuous_frameLeg R (continuous_fst.comp hf) (continuous_snd.comp hf) continuous_const
        (fun _ => hS.separated.1) continuous_const continuous_const)
      (fun r => legRef (f r) (hfmem r).1) Lp _ (by simp [Lp, hf0]) (by simp [hf1, refMap])))

end Column

end Family

end SurfaceKnot
