/-
A vertical line through finitely many immersed points, and shifted paths along it.
-/
import Canon.Lemmas.SurfaceKnot.Sheet

/-!
# Columns and shifted paths

A column at a time is a vertical segment that meets the surface only in finitely many points at
which the projection is an immersion.  A path that runs along a nearby vertical and is shifted,
near each of these heights, into a cone round the positive or the negative normal of that sheet
misses the surfaces of nearby times, as soon as the shift beats the position of the vertical.
The condition on the shifts is convex.

## Main definitions

* `SurfaceKnot.bumpShift`: the horizontal shift by given vectors near given heights.
* `SurfaceKnot.Family.Column`: a column.
* `SurfaceKnot.Family.Column.Admissible`: the condition on the shifts.

## Main results

* `SurfaceKnot.Family.Column.exists_notMem_surface`: admissibly shifted paths miss the surface.
-/

noncomputable section

open scoped RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- The shift at height `h` by the vectors `η` within `δ` of the heights `ℓ`. -/
def bumpShift {ι : Type*} [Fintype ι] (δ : ℝ) (ℓ : ι → ℝ) (η : ι → E3) (h : ℝ) : E3 :=
  ∑ j, max 0 (1 - |h - ℓ j| / δ) • η j

/-- The shift depends continuously on all its data. -/
@[fun_prop]
theorem continuous_bumpShift {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] (δ : ℝ)
    {ℓ : T → ι → ℝ} {η : T → ι → E3} {h : T → ℝ} (hℓ : Continuous ℓ) (hη : Continuous η)
    (hh : Continuous h) : Continuous fun p => bumpShift δ (ℓ p) (η p) (h p) := by
  unfold bumpShift
  refine continuous_finsetSum _ fun j _ => ?_
  have h1 : Continuous fun p => ℓ p j := (continuous_apply j).comp hℓ
  have h2 : Continuous fun p => η p j := (continuous_apply j).comp hη
  exact (continuous_const.max (continuous_const.sub (((hh.sub h1).abs).div_const δ))).smul h2

/-- Away from the other heights only the shift of one height is felt. -/
theorem bumpShift_of_forall {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {ℓ : ι → ℝ} {η : ι → E3}
    {h : ℝ} {j : ι} (hother : ∀ i, i ≠ j → δ ≤ |h - ℓ i|) :
    bumpShift δ ℓ η h = max 0 (1 - |h - ℓ j| / δ) • η j := by
  refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_
  rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 (hother i hi))), zero_smul]

/-- Away from all the heights nothing is shifted. -/
theorem bumpShift_eq_zero {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {ℓ : ι → ℝ} {η : ι → E3}
    {h : ℝ} (hall : ∀ i, δ ≤ |h - ℓ i|) : bumpShift δ ℓ η h = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 (hall i))), zero_smul]

/-- The shift is no longer than the sum of the shifts. -/
theorem norm_bumpShift_le {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) (ℓ : ι → ℝ) (η : ι → E3)
    (h : ℝ) : ‖bumpShift δ ℓ η h‖ ≤ ∑ j, ‖η j‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hδ.le)))

/-- The cone of vectors making a small angle with `n`. -/
def InCone (n η : E3) : Prop := ‖n‖ * ‖η‖ ≤ 2 * ⟪n, η⟫

theorem InCone.zero (n : E3) : InCone n 0 := by simp [InCone]

/-- The cone is closed under non-negative combinations. -/
theorem InCone.combination {n η η' : E3} (h : InCone n η) (h' : InCone n η') {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : InCone n (a • η + b • η') := by
  unfold InCone at *
  have hn := mul_le_mul_of_nonneg_left (norm_add_le (a • η) (b • η')) (norm_nonneg n)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hn
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

/-- The sign of a side. -/
def sideSign (σ : Bool) : ℝ := if σ then 1 else -1

theorem abs_sideSign (σ : Bool) : |sideSign σ| = 1 := by cases σ <;> simp [sideSign]

theorem sideSign_not (σ : Bool) : sideSign (!σ) = -sideSign σ := by cases σ <;> simp [sideSign]

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- A vertical segment over `base` at the time `t`, from `bottom` to `top`, meeting the surface
exactly in the immersed points `point j`, with equations of their sheets. -/
structure Column (t : ℝ) (ι : Type*) where
  /-- The point of three-space. -/
  base : E3
  /-- The lower end. -/
  bottom : ℝ
  /-- The upper end. -/
  top : ℝ
  /-- The points of the surface on the segment. -/
  point : ι → M
  /-- They are distinct. -/
  point_injective : Function.Injective point
  /-- They lie over the base. -/
  shadow_point : ∀ j, e.shadow t (point j) = base
  /-- They lie above the lower end. -/
  bottom_lt : ∀ j, bottom < e.level t (point j)
  /-- They lie below the upper end. -/
  lt_top : ∀ j, e.level t (point j) < top
  /-- There are no others. -/
  complete : ∀ a, e.shadow t a = base → e.level t a ∈ Icc bottom top → ∃ j, point j = a
  /-- The projection is an immersion there. -/
  immersed : ∀ j, e.IsImmersedAt t (point j)
  /-- The equations of their sheets. -/
  sheet : ∀ j, e.SheetData t (point j)

namespace Column

variable {e} {t : ℝ} {ι : Type*} (C : e.Column t ι)

/-- The normal of a sheet of a column. -/
def dir (j : ι) : E3 := e.normal t (C.point j)

/-- The height of a sheet of a column. -/
def height₀ (j : ι) : ℝ := e.level t (C.point j)

/-- The rate at which the side grows along the normal. -/
def rate (j : ι) : ℝ := (C.sheet j).side_deriv.choose_spec.choose

theorem rate_pos (j : ι) : 0 < C.rate j := (C.sheet j).side_deriv.choose_spec.choose_spec.1

/-- Shifts by `η` towards the sides `σ`, large enough for the
vertical over `x` at time `τ` to be carried strictly to these sides. -/
def Admissible (σ : ι → Bool) (τ : ℝ) (x : E3) (η : ι → E3) : Prop :=
  ∀ j, InCone (C.dir j) (sideSign (σ j) • η j) ∧
    -(sideSign (σ j) * (C.sheet j).side (τ, x)) <
      C.rate j / 4 * ⟪C.dir j, sideSign (σ j) • η j⟫

/-- Admissible shifts of one vertical form a convex set. -/
theorem Admissible.combination {σ : ι → Bool} {τ : ℝ} {x : E3} {η η' : ι → E3}
    (h : C.Admissible σ τ x η) (h' : C.Admissible σ τ x η') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : C.Admissible σ τ x (a • η + b • η') := by
  intro j
  have e1 : sideSign (σ j) • (a • η + b • η') j =
      a • (sideSign (σ j) • η j) + b • (sideSign (σ j) • η' j) := by
    simp [smul_smul, smul_add, mul_comm]
  rw [e1]
  refine ⟨(h j).1.combination (h' j).1 ha hb, ?_⟩
  rw [inner_add_right]
  simp only [real_inner_smul_right]
  obtain rfl : b = 1 - a := by linarith
  have h1 := (h j).2
  have h2 := (h' j).2
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [real_inner_smul_right] using h2
  · simp only [real_inner_smul_right] at h1 h2
    nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]

/-- Where the vertical is strictly on the sides no shift is needed. -/
theorem admissible_zero {σ : ι → Bool} {τ : ℝ} {x : E3}
    (h : ∀ j, 0 < sideSign (σ j) * (C.sheet j).side (τ, x)) : C.Admissible σ τ x 0 := fun j =>
  ⟨by simp [InCone], by simpa using h j⟩

/-- Near the column the side grows along the cone at a known rate. -/
theorem eventually_side_shift (j : ι) :
    ∃ ρ > 0, ∀ (τ : ℝ) (x η : E3), |τ - t| < ρ → ‖x - C.base‖ < ρ → ‖η‖ < ρ →
      ∀ s : ℝ, |s| = 1 → InCone (C.dir j) (s • η) →
        s * (C.sheet j).side (τ, x) + C.rate j / 2 * ⟪C.dir j, s • η⟫ ≤
          s * (C.sheet j).side (τ, x + η) := by
  obtain ⟨hc, hD, hDη⟩ := (C.sheet j).side_deriv.choose_spec.choose_spec
  set D := (C.sheet j).side_deriv.choose
  have h0 : C.dir j ≠ 0 := (e.isImmersedAt_iff t (C.point j)).1 (C.immersed j)
  have hn : 0 < ‖C.dir j‖ := norm_pos_iff.2 h0
  have hk : 0 < C.rate j * ‖C.dir j‖ / 4 := by have := C.rate_pos j; positivity
  have h := (hasStrictFDerivAt_iff_isLittleO.1 hD).def hk
  rw [C.shadow_point j] at h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
  refine ⟨r / 2, by positivity, fun τ x η hτ hx hη s hs hcone => ?_⟩
  have hp : ((τ, x + η), (τ, x)) ∈ Metric.ball ((t, C.base), (t, C.base)) r := by
    rw [Metric.mem_ball]
    simp only [Prod.dist_eq, max_lt_iff]
    simp only [dist_eq_norm, Real.norm_eq_abs]
    refine ⟨⟨by linarith, ?_⟩, by linarith, by linarith⟩
    calc ‖x + η - C.base‖ = ‖(x - C.base) + η‖ := by congr 1; abel
      _ ≤ ‖x - C.base‖ + ‖η‖ := norm_add_le _ _
      _ < r := by linarith
  have h1 := hball hp
  simp only [Set.mem_ofPred_eq, Prod.mk_sub_mk, sub_self, add_sub_cancel_left] at h1
  rw [hDη, Real.norm_eq_abs] at h1
  have hnorm : ‖((0 : ℝ), η)‖ = ‖s • η‖ := by simp [norm_smul, hs, Prod.norm_def]
  rw [hnorm] at h1
  change |(C.sheet j).side (τ, x + η) - (C.sheet j).side (τ, x) - C.rate j * ⟪C.dir j, η⟫| ≤ _ at h1
  rw [real_inner_smul_right]
  unfold InCone at hcone
  rw [real_inner_smul_right] at hcone
  have h3 := mul_le_mul_of_nonneg_left hcone (by have := C.rate_pos j; positivity :
    (0 : ℝ) ≤ C.rate j / 4)
  rcases abs_eq (zero_le_one) |>.1 hs with rfl | rfl <;>
    nlinarith [(abs_le.1 h1).1, (abs_le.1 h1).2]

variable [Fintype ι]

/-- Heights of the column far enough apart for shifts within `δ`. -/
def IsSeparated (δ : ℝ) : Prop :=
  0 < δ ∧ (∀ i j, i ≠ j → 4 * δ ≤ |C.height₀ i - C.height₀ j|) ∧
    ∀ j, C.bottom + 4 * δ ≤ C.height₀ j ∧ C.height₀ j + 4 * δ ≤ C.top

/-- All small widths separate the heights. -/
theorem eventually_isSeparated : ∀ᶠ δ in 𝓝[>] (0 : ℝ), C.IsSeparated δ := by
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 4 * δ ≤ a := fun {a} ha => by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < a / 4 by positivity)] with δ hδ
    linarith [hδ.2]
  refine eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
    (eventually_all.2 fun j => ?_))
  · rcases eq_or_ne i j with rfl | hij
    · exact .of_forall fun _ h => absurd rfl h
    · have hne : C.height₀ i ≠ C.height₀ j := e.level_ne (fun h => hij (C.point_injective h))
        ((C.shadow_point i).trans (C.shadow_point j).symm)
      exact (small (abs_pos.2 (sub_ne_zero.2 hne))).mono fun _ h _ => h
  · filter_upwards [small (sub_pos.2 (C.bottom_lt j)), small (sub_pos.2 (C.lt_top j))] with δ h1 h2
    exact ⟨by unfold height₀; linarith, by unfold height₀; linarith⟩

variable [CompactSpace M] [T2Space M]

/-- Admissibly shifted paths along nearby verticals miss the surfaces of nearby times, for every
width up to the separating one, if the shifts are centred near the heights of the sheets. -/
theorem exists_notMem_surface {δ : ℝ} (hδ : C.IsSeparated δ) :
    ∃ ρ > 0, ∀ (τ : ℝ) (x : E3) (η : ι → E3) (ℓ : ι → ℝ) (σ : ι → Bool) (δ' : ℝ),
      0 < δ' → δ' ≤ δ → |τ - t| < ρ →
      ‖x - C.base‖ < ρ → (∀ j, ‖η j‖ < ρ) → (∀ j, |ℓ j - C.height₀ j| < ρ) →
      (∀ j, η j ≠ 0 → ∀ θ ∈ Icc (0 : ℝ) 1,
        |(C.sheet j).sheetLevel (τ, x + θ • η j) - ℓ j| ≤ δ' / 2) →
      C.Admissible σ τ x η →
      ∀ h ∈ Icc C.bottom C.top, lift (x + bumpShift δ' ℓ η h) h ∉ e.surface τ := by
  classical
  obtain ⟨hδ0, hsep, hends⟩ := hδ
  choose ρ₁ hρ₁ hshift using C.eventually_side_shift
  have hiff : ∀ j, ∃ r > 0, ∀ (τ : ℝ) (y : E4), |τ - t| < r →
      ‖proj y - C.base‖ < r → |lastCoord y - C.height₀ j| < r → y ∈ e.surface τ →
        (C.sheet j).side (τ, proj y) = 0 ∧
          lastCoord y = (C.sheet j).sheetLevel (τ, proj y) := by
    intro j
    have hcont : Continuous fun q : ℝ × E3 × ℝ => (q.1, lift q.2.1 q.2.2) := by fun_prop
    have h0 : lift C.base (C.height₀ j) = e.toFun t (C.point j) := by
      rw [← C.shadow_point j]; exact lift_proj_lastCoord _
    have h := (hcont.continuousAt (x := (t, C.base, C.height₀ j))).eventually
      (p := fun q => q.2 ∈ e.surface q.1 → (C.sheet j).side (q.1, proj q.2) = 0 ∧
        lastCoord q.2 = (C.sheet j).sheetLevel (q.1, proj q.2)) (by
        show ∀ᶠ q in 𝓝 (t, lift C.base (C.height₀ j)), _
        rw [h0]
        exact (C.sheet j).eventually_mem_surface_iff.mono fun q hq hm => hq.1 hm)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h
    refine ⟨r, hr, fun τ y hτ hy hh hm => ?_⟩
    have h1 := @hball (τ, proj y, lastCoord y) (by
      rw [Metric.mem_ball]
      simp only [Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm, Real.norm_eq_abs]
      exact ⟨hτ, hy, hh⟩)
    simp only [Set.mem_ofPred_eq, lift_proj_lastCoord] at h1
    exact h1 hm
  choose ρ₂ hρ₂ hside using hiff
  obtain ⟨κ, hκ, hκδ, hκρ⟩ : ∃ κ > 0, κ ≤ δ / 8 ∧ ∀ j, κ ≤ ρ₂ j := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨δ / 8, by positivity, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρ₂
      exact ⟨min (δ / 8) (ρ₂ j₀), lt_min (by positivity) (hρ₂ j₀), min_le_left _ _,
        fun j => (min_le_right _ _).trans (hj₀ j)⟩
  -- away from the heights the column misses the surface
  set K : Set ℝ := {h | h ∈ Icc C.bottom C.top ∧ ∀ j, κ ≤ |h - C.height₀ j|}
  have hK : IsCompact K := by
    have hc : K = Icc C.bottom C.top ∩ ⋂ j, {h : ℝ | κ ≤ |h - C.height₀ j|} := by
      ext h
      simp [K]
    rw [hc]
    exact isCompact_Icc.inter_right
      (isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop))
  have hout : ∀ᶠ q : ℝ × E3 in 𝓝 (t, C.base), ∀ h ∈ K, lift q.2 h ∉ e.surface q.1 := by
    have hopen : ∀ (y : E4), y ∉ e.surface t →
        ∀ᶠ q : ℝ × E4 in 𝓝 (t, y), q.2 ∉ e.surface q.1 := by
      intro y hy
      have : ∀ᶠ q : ℝ × E4 in 𝓝 (t, y), ∀ a ∈ (univ : Set M), e.toFun q.1 a ≠ q.2 := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
        have hc : Continuous fun z : (ℝ × E4) × M => e.toFun z.1.1 z.2 :=
          e.continuous_uncurry.comp ((continuous_fst.fst).prodMk continuous_snd)
        exact (hc.continuousAt.sub continuous_fst.snd.continuousAt).eventually_ne
          (sub_ne_zero.2 fun h => hy ⟨a, h⟩) |>.mono fun z hz => sub_ne_zero.1 hz
      exact this.mono fun q hq ⟨a, ha⟩ => hq a (mem_univ a) ha
    refine hK.eventually_forall_of_forall_eventually fun h hh => ?_
    have hc : Continuous fun z : (ℝ × E3) × ℝ => (z.1.1, lift z.1.2 z.2) := by fun_prop
    refine (hc.continuousAt (x := ((t, C.base), h))).eventually (hopen _ ?_)
    intro hm
    obtain ⟨a, ha⟩ := hm
    have hs : e.shadow t a = C.base := by simp [Family.shadow, ha]
    have hl : e.level t a = h := by rw [Family.level, ha]; exact lastCoord_lift _ _
    obtain ⟨j, rfl⟩ := C.complete a hs (hl ▸ hh.1)
    have := hh.2 j
    simp [height₀, hl] at this
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hout
  obtain ⟨ρ, hρ, hρr, hρδ, hρj⟩ : ∃ ρ > 0, ρ * ((Fintype.card ι : ℝ) + 1) ≤ r ∧ ρ ≤ δ / 8 ∧
      ∀ j, ρ ≤ ρ₁ j ∧ ρ * 2 ≤ ρ₂ j := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * ((Fintype.card ι : ℝ) + 1) ≤ r ∧ ρ ≤ δ / 8 ∧
        ∀ j, ρ ≤ ρ₁ j ∧ ρ * 2 ≤ ρ₂ j := by
      have key : ∀ {k a : ℝ}, 0 < k → 0 < a → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * k ≤ a := fun hk ha => by
        filter_upwards [Ioc_mem_nhdsGT (div_pos ha hk)] with ρ hρ
        exact (le_div_iff₀ hk).1 hρ.2
      refine (key (by positivity) hr).and ((?_ : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ δ / 8).and
        (eventually_all.2 fun j => ((key one_pos (hρ₁ j)).mono fun ρ h => by simpa using h).and
          (key two_pos (hρ₂ j))))
      exact (key one_pos (by positivity : (0 : ℝ) < δ / 8)).mono fun ρ h => by simpa using h
    obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and h1).exists
    exact ⟨ρ, hρ, h⟩
  refine ⟨ρ, hρ, fun τ x η ℓ σ δ' hδ' hδ'le hτ hx hη hℓ hlevel hadm h hh hm => ?_⟩
  by_cases hnear : ∃ j, |h - C.height₀ j| < κ
  · obtain ⟨j, hj⟩ := hnear
    have hhℓ : |h - ℓ j| ≤ δ / 2 := by
      have := abs_sub_le h (C.height₀ j) (ℓ j)
      rw [abs_sub_comm (C.height₀ j)] at this
      linarith [hℓ j]
    have hother : ∀ i, i ≠ j → δ' ≤ |h - ℓ i| := fun i hi => hδ'le.trans <| by
      have h1 := hsep i j hi
      have h2 := abs_sub_le (C.height₀ i) h (C.height₀ j)
      have h3 := abs_sub_le (C.height₀ i) (ℓ i) h
      rw [abs_sub_comm (C.height₀ i) (ℓ i)] at h3
      rw [abs_sub_comm (ℓ i) h] at h3
      linarith [hℓ i]
    rw [bumpShift_of_forall hδ' hother] at hm
    set θ := max 0 (1 - |h - ℓ j| / δ') with hθdef
    have hθ : 0 ≤ θ ∧ θ ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
    have hθn : ‖θ • η j‖ ≤ ‖η j‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have hnorm : ‖x + θ • η j - C.base‖ < ρ₂ j := by
      calc ‖x + θ • η j - C.base‖ = ‖(x - C.base) + θ • η j‖ := by congr 1; abel
        _ ≤ ‖x - C.base‖ + ‖θ • η j‖ := norm_add_le _ _
        _ < ρ₂ j := by linarith [hη j, (hρj j).2]
    have hzero := hside j τ _ (by linarith [(hρj j).2]) (by simpa using hnorm)
      (by rw [lastCoord_lift]; exact hj.trans_le (hκρ j)) hm
    rw [proj_lift, lastCoord_lift] at hzero
    obtain ⟨hzero, hL⟩ := hzero
    obtain ⟨hcone, hbeat⟩ := hadm j
    have hconeθ : InCone (C.dir j) (sideSign (σ j) • (θ • η j)) := by
      rw [smul_comm]
      simpa using hcone.combination (InCone.zero _) (a := θ) (b := 0) hθ.1 le_rfl
    have := hshift j τ x (θ • η j) (by linarith [(hρj j).1]) (by linarith [(hρj j).1])
      (by linarith [hη j, (hρj j).1]) _ (abs_sideSign _) hconeθ
    rw [hzero, mul_zero, smul_comm, real_inner_smul_right] at this
    unfold InCone at hcone
    have hpos : 0 ≤ C.rate j * ⟪C.dir j, sideSign (σ j) • η j⟫ :=
      mul_nonneg (C.rate_pos j).le
        (by nlinarith [mul_nonneg (norm_nonneg (C.dir j)) (norm_nonneg (sideSign (σ j) • η j))])
    rcases eq_or_ne (η j) 0 with h0 | h0
    · simp [h0] at this hbeat
      linarith
    have hθ2 : 1 / 2 ≤ θ := by
      refine le_max_of_le_right ?_
      have h2 := hlevel j h0 θ hθ
      rw [← hL] at h2
      have : |h - ℓ j| / δ' ≤ 1 / 2 := (div_le_iff₀ hδ').2 (by linarith)
      linarith
    rw [real_inner_smul_right] at hbeat hpos this
    nlinarith [mul_le_mul_of_nonneg_left hθ2 hpos]
  · push Not at hnear
    refine @hball (τ, x + bumpShift δ' ℓ η h) ?_ h ⟨hh, hnear⟩ hm
    rw [Metric.mem_ball]
    simp only [Prod.dist_eq, max_lt_iff]
    simp only [dist_eq_norm, Real.norm_eq_abs]
    have hsum : ∑ i, ‖η i‖ ≤ (Fintype.card ι : ℝ) * ρ :=
      (Finset.sum_le_sum fun i _ => (hη i).le).trans (by simp [Finset.sum_const])
    have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    refine ⟨by nlinarith, ?_⟩
    calc ‖x + bumpShift δ' ℓ η h - C.base‖ = ‖(x - C.base) + bumpShift δ' ℓ η h‖ := by congr 1; abel
      _ ≤ ‖x - C.base‖ + ‖bumpShift δ' ℓ η h‖ := norm_add_le _ _
      _ < r := by linarith [norm_bumpShift_le hδ' ℓ η h]

omit [CompactSpace M] [T2Space M] in
/-- Close to the column the levels of the sheets stay within half of a given width of any nearby
centres. -/
theorem exists_sheetLevel_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ (τ : ℝ) (x : E3) (j : ι) (η : E3) (ℓ : ℝ), |τ - t| < ρ → ‖x - C.base‖ < ρ →
      ‖η‖ < ρ → |ℓ - C.height₀ j| < ρ → ∀ θ ∈ Icc (0 : ℝ) 1,
        |(C.sheet j).sheetLevel (τ, x + θ • η) - ℓ| ≤ δ / 2 := by
  have h : ∀ j, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (τ : ℝ) (x η : E3) (ℓ : ℝ), |τ - t| < ρ →
      ‖x - C.base‖ < ρ → ‖η‖ < ρ → |ℓ - C.height₀ j| < ρ → ∀ θ ∈ Icc (0 : ℝ) 1,
        |(C.sheet j).sheetLevel (τ, x + θ • η) - ℓ| ≤ δ / 2 := by
    intro j
    have hc := (C.sheet j).sheetLevel_continuous.self_of_nhds
    have h1 := hc.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < δ / 4))
    rw [(C.sheet j).sheetLevel_self] at h1
    rw [C.shadow_point j] at h1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h1
    filter_upwards [Ioc_mem_nhdsGT (lt_min (half_pos hr) (by positivity : (0 : ℝ) < δ / 4))]
      with ρ hρ τ x η ℓ hτ hx hη hℓ θ hθ
    have hρr : ρ ≤ r / 2 := hρ.2.trans (min_le_left _ _)
    have hρδ : ρ ≤ δ / 4 := hρ.2.trans (min_le_right _ _)
    have h2 := @hball (τ, x + θ • η) (by
      rw [Metric.mem_ball]
      simp only [Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm, Real.norm_eq_abs]
      refine ⟨by linarith, ?_⟩
      calc ‖x + θ • η - C.base‖ = ‖(x - C.base) + θ • η‖ := by congr 1; abel
        _ ≤ ‖x - C.base‖ + ‖θ • η‖ := norm_add_le _ _
        _ < r := by
          rw [norm_smul, Real.norm_of_nonneg hθ.1]
          nlinarith [mul_le_of_le_one_left (norm_nonneg η) hθ.2])
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at h2
    unfold height₀ at hℓ
    rw [abs_sub_comm ℓ] at hℓ
    exact (abs_sub_le _ (e.level t (C.point j)) _).trans (by linarith)
  obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 h)).exists
  exact ⟨ρ, hρ, fun τ x j η ℓ => h j τ x η ℓ⟩

end Column

end Family

end SurfaceKnot
