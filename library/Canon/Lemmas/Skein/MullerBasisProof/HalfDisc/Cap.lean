/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Mathlib.Analysis.Convex.Mul

/-!
# A cap resting on a strip of the plane

The cap is the region `0 ≤ y ≤ (1 - x²) / 4` of the plane, under an arc of parabola and over the
segment `[-1, 1]` of the real axis.  A closed disc of the plane bounded by an arc and by a segment
of the upper side of a strip, which it meets in this segment alone, is moved onto the cap by a
continuous injection of the plane that is prescribed on the strip.  This is the Schoenflies
theorem used three times: inside the cap, and inside and outside the union of cap and strip, which
is the image of a rectangle under a vertical shear.

## Main results

* `Jordan.image_cell_of_injOn`: a continuous injection of a closed Jordan domain carries it onto
  the closed Jordan domain of the image of its boundary curve.
* `Jordan.exists_injective_capModel`: the injection of the plane.
-/

open Set Metric Topology Complex

namespace Jordan

/-- The image of a Jordan curve under a map that is continuous and injective on it is a Jordan
curve. -/
theorem IsJordanCurve.image_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {J : Set X} (hJ : IsJordanCurve J) {f : X → Y} (hc : ContinuousOn f J) (hi : InjOn f J) :
    IsJordanCurve (f '' J) := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  exact ⟨f ∘ γ, hc.comp_continuous hγ mem_range_self,
    fun a b h => hinj (hi (mem_range_self a) (mem_range_self b) h), range_comp f γ⟩

/-- A map that is continuous and injective on the closed Jordan domain of a curve carries it onto
the closed Jordan domain of the image curve. -/
theorem image_cell_of_injOn {J : Set ℂ} (hJ : IsJordanCurve J) {f : ℂ → ℂ}
    (hc : ContinuousOn f (cell J)) (hi : InjOn f (cell J)) :
    f '' cell J = cell (f '' J) := by
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  have hball : Ψ '' cell J = closedBall (0 : ℂ) 1 := by
    rw [← cell_image, hΨ, cell, inside_sphere one_pos, ball_union_sphere]
  have hm : MapsTo Ψ.symm (closedBall (0 : ℂ) 1) (cell J) := fun z hz => by
    rw [← hball] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [Ψ.symm_apply_apply]
  have himg : ∀ s : Set ℂ, (f ∘ Ψ.symm) '' (Ψ '' s) = f '' s := fun s => by
    rw [← image_comp]
    simp [Function.comp_def]
  have hins := inside_image_sphere (γ := f ∘ Ψ.symm) (hc.comp Ψ.symm.continuous.continuousOn hm)
    (hi.comp Ψ.symm.injective.injOn hm)
  rw [← himg (cell J), hball, ← himg J, hΨ, cell, hins, ← image_union, ball_union_sphere]

/-- The height of the cap over the point `x` of the real axis. -/
noncomputable def capHeight (x : ℝ) : ℝ := max ((1 - x ^ 2) / 4) 0

/-- The height of the cap depends continuously on the point of the axis. -/
theorem continuous_capHeight : Continuous capHeight := by
  unfold capHeight
  fun_prop

/-- The height of the cap is not negative. -/
theorem capHeight_nonneg (x : ℝ) : 0 ≤ capHeight x := le_max_right _ _

/-- The height of the cap is at most one quarter. -/
theorem capHeight_le (x : ℝ) : capHeight x ≤ 1 / 4 :=
  max_le (by nlinarith [sq_nonneg x]) (by norm_num)

/-- The cap has the height zero exactly outside the open interval `(-1, 1)`. -/
theorem capHeight_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : capHeight x = 0 :=
  max_eq_right (by nlinarith [sq_abs x, abs_nonneg x])

/-- Over the closed interval `[-1, 1]` the upper side of the cap is the parabola. -/
theorem capHeight_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : capHeight x = (1 - x ^ 2) / 4 :=
  max_eq_left (by nlinarith [sq_abs x, abs_nonneg x])

/-- The cap: the points of the closed upper half-plane under the parabola. -/
def capRegion : Set ℂ := {z | max (-z.im) (z.im - (1 - z.re ^ 2) / 4) ≤ 0}

/-- The points of the cap are over the interval `[-1, 1]`, between the axis and the height of the
cap. -/
theorem mem_capRegion {z : ℂ} :
    z ∈ capRegion ↔ |z.re| ≤ 1 ∧ 0 ≤ z.im ∧ z.im ≤ capHeight z.re := by
  simp only [capRegion, mem_ofPred_eq, max_le_iff, neg_nonpos, sub_nonpos]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : |z.re| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by linarith)
    exact ⟨hx, h₁, by rwa [capHeight_of_abs_le hx]⟩
  · rintro ⟨hx, h₁, h₂⟩
    exact ⟨h₁, by rwa [capHeight_of_abs_le hx] at h₂⟩

/-- The function cutting out the cap is convex. -/
theorem convexOn_capFunction :
    ConvexOn ℝ univ fun z : ℂ => max (-z.im) (z.im - (1 - z.re ^ 2) / 4) := by
  have h1 : ConvexOn ℝ univ fun z : ℂ => -z.im :=
    (-Complex.imLm).convexOn convex_univ
  have h2 : ConvexOn ℝ univ fun z : ℂ => z.re ^ 2 :=
    (Even.convexOn_pow (𝕜 := ℝ) (⟨1, rfl⟩ : Even 2)).comp_linearMap Complex.reLm
  have h3 : ConvexOn ℝ univ fun z : ℂ => z.im - (1 - z.re ^ 2) / 4 := by
    refine ((Complex.imLm.convexOn convex_univ).add
      ((h2.smul (c := (1 / 4 : ℝ)) (by norm_num)).add_const (-(1 / 4)))).congr fun z _ => ?_
    simp [Complex.imLm_coe]
    ring
  exact h1.sup h3

/-- The cap is compact. -/
theorem isCompact_capRegion : IsCompact capRegion := by
  refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun z hz => ?_
  obtain ⟨h1, h2, h3⟩ := mem_capRegion.1 hz
  exact ⟨abs_le.1 h1, h2, h3.trans ((capHeight_le _).trans (by norm_num))⟩

/-- The boundary of the cap is the segment and the arc of parabola. -/
theorem mem_frontier_capRegion {z : ℂ} :
    z ∈ frontier capRegion ↔ z ∈ capRegion ∧ (z.im = 0 ∨ z.im = capHeight z.re) := by
  rw [capRegion, frontier_sublevel_of_convexOn (g := fun z : ℂ =>
    max (-z.im) (z.im - (1 - z.re ^ 2) / 4)) convexOn_capFunction (by fun_prop)
    (z₀ := ⟨0, 1 / 8⟩) (by norm_num)]
  constructor
  · intro (hz : max _ _ = (0 : ℝ))
    have hm : z ∈ capRegion := hz.le
    refine ⟨hm, ?_⟩
    rw [capHeight_of_abs_le (mem_capRegion.1 hm).1]
    rcases max_choice (-z.im) (z.im - (1 - z.re ^ 2) / 4) with h | h <;> rw [h] at hz
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨hm, h⟩
    refine le_antisymm hm ?_
    rcases h with h | h
    · exact le_max_of_le_left (by linarith)
    · rw [capHeight_of_abs_le (mem_capRegion.1 hm).1] at h
      exact le_max_of_le_right (by linarith)

/-- The boundary of the cap is a Jordan curve and the cap is its cell. -/
theorem isJordanCurve_frontier_capRegion :
    IsJordanCurve (frontier capRegion) ∧ cell (frontier capRegion) = capRegion := by
  have hconv : Convex ℝ capRegion := by
    simpa [capRegion] using convexOn_capFunction.convex_le 0
  have hne : (interior capRegion).Nonempty := by
    refine ⟨⟨0, 1 / 8⟩, interior_maximal (fun z (hz : _ < (0 : ℝ)) => hz.le)
      (isOpen_lt (f := fun z : ℂ => max (-z.im) (z.im - (1 - z.re ^ 2) / 4)) (by fun_prop)
        continuous_const) ?_⟩
    show max _ _ < (0 : ℝ)
    norm_num
  exact ⟨isJordanCurve_frontier_of_convex hconv isCompact_capRegion hne,
    cell_frontier_of_convex hconv isCompact_capRegion hne⟩

/-- The vertical shear of the plane that lifts the real axis onto the upper side of the cap. -/
noncomputable def capShear : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + capHeight z.re⟩
  invFun z := ⟨z.re, z.im - capHeight z.re⟩
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by
    have := continuous_capHeight
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    have := continuous_capHeight
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

/-- The real part of a sheared point. -/
@[simp] theorem capShear_re (z : ℂ) : (capShear z).re = z.re := rfl

/-- The imaginary part of a sheared point. -/
@[simp] theorem capShear_im (z : ℂ) : (capShear z).im = z.im + capHeight z.re := rfl

/-- The strip below the cap, of half-width `w`: the part of the sheared rectangle
`[-w, w] × [-2, 0]` in the closed lower half-plane. -/
def capStrip (w : ℝ) : Set ℂ :=
  {z | |z.re| ≤ w ∧ capHeight z.re - 2 ≤ z.im ∧ z.im ≤ 0}

/-- The strip is closed. -/
theorem isClosed_capStrip (w : ℝ) : IsClosed (capStrip w) := by
  have := continuous_capHeight
  exact (isClosed_le (f := fun z : ℂ => |z.re|) (g := fun _ => w) (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (f := fun z : ℂ => capHeight z.re - 2) (g := fun z => z.im) (by fun_prop)
      (by fun_prop)).inter
      (isClosed_le (f := fun z : ℂ => z.im) (g := fun _ => 0) (by fun_prop) (by fun_prop)))

/-- The cap and the strip together are the sheared rectangle. -/
theorem capShear_image_rectangle {w : ℝ} (hw : 1 ≤ w) :
    capShear '' (Icc (-w) w ×ℂ Icc (-2) 0) = capRegion ∪ capStrip w := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext z
  show (z.re ∈ Icc (-w) w ∧ z.im - capHeight z.re ∈ Icc (-2) 0) ↔ _
  simp only [mem_union, mem_capRegion, capStrip, mem_ofPred_eq, mem_Icc]
  have hc := capHeight_le z.re
  have hn := capHeight_nonneg z.re
  constructor
  · rintro ⟨hx, h1, h2⟩
    rcases le_total z.im 0 with hy | hy
    · exact Or.inr ⟨abs_le.2 hx, by linarith, hy⟩
    · rcases le_or_gt |z.re| 1 with hx1 | hx1
      · exact Or.inl ⟨hx1, hy, by linarith⟩
      · exact Or.inr ⟨abs_le.2 hx, by linarith, by linarith [capHeight_eq_zero hx1.le]⟩
  · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
    · exact ⟨abs_le.1 (hx.trans hw), by linarith, by linarith⟩
    · exact ⟨abs_le.1 hx, by linarith, by linarith⟩

/-- The cap and the strip meet in the segment `[-1, 1]`. -/
theorem mem_capRegion_inter_capStrip {w : ℝ} (hw : 1 ≤ w) {z : ℂ} :
    z ∈ capRegion ∩ capStrip w ↔ |z.re| ≤ 1 ∧ z.im = 0 := by
  simp only [mem_inter_iff, mem_capRegion, capStrip, mem_ofPred_eq]
  have hc := capHeight_le z.re
  have hn := capHeight_nonneg z.re
  constructor
  · rintro ⟨⟨hx, h1, -⟩, -, -, h2⟩
    exact ⟨hx, le_antisymm h2 h1⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, h.ge, h.trans_le hn⟩, hx.trans hw, by linarith, h.le⟩

/-- **A disc resting on a strip is a cap resting on a strip.**  Let `k` be continuous and
injective on the strip, let the arc `a` join the images of `-1` and `1` and meet the image of the
segment between them only there, and let the disc `g` be bounded by the arc and this segment and
meet the image of the strip in the segment alone.  Then a continuous injection of the plane
agrees with `k` on the strip and carries the cap onto the disc, the parabola going along `a`. -/
theorem exists_injective_capModel {w : ℝ} (hw : 1 < w) {k g : ℂ → ℂ} {a : ℝ → ℂ}
    (hk : ContinuousOn k (capStrip w)) (hki : InjOn k (capStrip w))
    (ha : ContinuousOn a (Icc (-1) 1)) (hai : InjOn a (Icc (-1) 1))
    (hak : ∀ x : ℝ, |x| = 1 → a x = k x)
    (hak' : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, a x = k t → |x| = 1)
    (hg : ContinuousOn g (closedBall 0 1)) (hgi : InjOn g (closedBall 0 1))
    (hrim : g '' sphere 0 1 = a '' Icc (-1) 1 ∪ (fun t : ℝ => k t) '' Icc (-1) 1)
    (hmeet : g '' closedBall 0 1 ∩ k '' capStrip w ⊆ (fun t : ℝ => k t) '' Icc (-1) 1) :
    ∃ H : ℂ → ℂ, Continuous H ∧ Function.Injective H ∧ EqOn H k (capStrip w) ∧
      H '' capRegion = g '' closedBall 0 1 ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, H ⟨x, capHeight x⟩ = a x := by
  classical
  obtain ⟨hJ0, hcell0⟩ := isJordanCurve_frontier_capRegion
  have hseg : ∀ {z : ℂ}, z ∈ capRegion → z.im = 0 → z ∈ capStrip w :=
    fun hz hy => ((mem_capRegion_inter_capStrip hw.le).2 ⟨(mem_capRegion.1 hz).1, hy⟩).2
  have hreal : ∀ {z : ℂ}, z.im = 0 → z = (z.re : ℂ) := fun h => Complex.ext rfl (by simp [h])
  -- the map of the boundary of the cap
  set J0 := frontier capRegion with hJ0def
  have hJm : ∀ {z}, z ∈ J0 → z ∈ capRegion := fun h => (mem_frontier_capRegion.1 h).1
  have hJre : ∀ {z}, z ∈ J0 → z.re ∈ Icc (-1 : ℝ) 1 := fun h =>
    abs_le.1 (mem_capRegion.1 (hJm h)).1
  let h₀ : ℂ → ℂ := fun z => if z.im = 0 then k z else a z.re
  have htop : ∀ {z}, z ∈ J0 → z.im = capHeight z.re → h₀ z = a z.re := by
    intro z hz h
    by_cases hy : z.im = 0
    · have hx : |z.re| = 1 := by
        obtain ⟨hx, -⟩ := mem_capRegion.1 (hJm hz)
        refine le_antisymm hx ?_
        have h' : (1 - z.re ^ 2) / 4 = 0 := by rw [← capHeight_of_abs_le hx, ← h, hy]
        rw [← one_le_sq_iff_one_le_abs]
        linarith
      simp only [h₀, if_pos hy]
      rw [hak _ hx, ← hreal hy]
    · simp only [h₀, if_neg hy]
  have hh₀c : ContinuousOn h₀ J0 := by
    have hu : J0 = J0 ∩ {z | z.im = 0} ∪ J0 ∩ {z | z.im = capHeight z.re} := by
      ext z
      exact ⟨fun hz => (mem_frontier_capRegion.1 hz).2.imp (⟨hz, ·⟩) (⟨hz, ·⟩),
        fun h => h.elim And.left And.left⟩
    have hcl : IsClosed J0 := isClosed_frontier
    have := continuous_capHeight
    rw [hu]
    refine ((hk.mono fun z hz => hseg (hJm hz.1) hz.2).congr fun z hz => if_pos hz.2
      ).union_of_isClosed ((ha.comp Complex.continuous_re.continuousOn fun z hz => hJre hz.1
        ).congr fun z hz => htop hz.1 hz.2) ?_ ?_
    · exact hcl.inter (isClosed_eq Complex.continuous_im continuous_const)
    · exact hcl.inter (isClosed_eq Complex.continuous_im (by fun_prop))
  have hh₀i : InjOn h₀ J0 := by
    have hcross : ∀ z ∈ J0, z.im = 0 → ∀ z' ∈ J0, z'.im ≠ 0 → h₀ z ≠ h₀ z' := by
      intro z hz hy z' hz' hy' he
      have h' := (mem_frontier_capRegion.1 hz').2.resolve_left hy'
      simp only [h₀, if_pos hy, if_neg hy'] at he
      rw [hreal hy] at he
      exact hy' (h'.trans (capHeight_eq_zero (hak' _ (hJre hz') _ (hJre hz) he.symm).ge))
    intro z hz z' hz' he
    by_cases hy : z.im = 0 <;> by_cases hy' : z'.im = 0
    · simp only [h₀, if_pos hy, if_pos hy'] at he
      exact hki (hseg (hJm hz) hy) (hseg (hJm hz') hy') he
    · exact absurd he (hcross z hz hy z' hz' hy')
    · exact absurd he.symm (hcross z' hz' hy' z hz hy)
    · simp only [h₀, if_neg hy, if_neg hy'] at he
      have hr : z.re = z'.re := hai (hJre hz) (hJre hz') he
      exact Complex.ext hr (by
        rw [(mem_frontier_capRegion.1 hz).2.resolve_left hy,
          (mem_frontier_capRegion.1 hz').2.resolve_left hy', hr])
  have hh₀im : h₀ '' J0 = g '' sphere 0 1 := by
    rw [hrim]
    ext u
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases (mem_frontier_capRegion.1 hz).2 with hy | hy
      · exact Or.inr ⟨z.re, hJre hz, by simp only [h₀, if_pos hy, ← hreal hy]⟩
      · exact Or.inl ⟨z.re, hJre hz, (htop hz hy).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · have hm : (⟨x, capHeight x⟩ : ℂ) ∈ J0 := mem_frontier_capRegion.2
          ⟨mem_capRegion.2 ⟨abs_le.2 hx, capHeight_nonneg _, le_rfl⟩, Or.inr rfl⟩
        exact ⟨_, hm, htop hm rfl⟩
      · have hm : (x : ℂ) ∈ J0 := mem_frontier_capRegion.2 ⟨mem_capRegion.2
          ⟨by simpa using abs_le.2 hx, by simp, by simpa using capHeight_nonneg x⟩,
          Or.inl (by simp)⟩
        exact ⟨_, hm, if_pos (by simp)⟩
  have hJ1 : IsJordanCurve (g '' sphere 0 1) :=
    (isJordanCurve_sphere one_pos).image_of_injOn (hg.mono sphere_subset_closedBall)
      (hgi.mono sphere_subset_closedBall)
  have hcell1 : cell (g '' sphere 0 1) = g '' closedBall 0 1 := by
    rw [cell, inside_image_sphere hg hgi, ← image_union, ball_union_sphere]
  obtain ⟨f, hfc, hfi, hfim, hfeq⟩ := exists_homeomorph_cell hJ0 hJ1 hh₀c hh₀i hh₀im
  rw [hcell0] at hfc hfi hfim
  rw [hcell1] at hfim
  -- the union of cap and strip
  obtain ⟨h, hhc, hhi, hhf, hhk⟩ := exists_glue_of_isClosed isCompact_capRegion.isClosed
    (isClosed_capStrip w) hfc hk hfi hki
    (fun z hz => by
      obtain ⟨-, hy⟩ := (mem_capRegion_inter_capStrip hw.le).1 hz
      rw [hfeq (mem_frontier_capRegion.2 ⟨hz.1, Or.inl hy⟩)]
      exact if_pos hy)
    (by
      intro u hu
      rw [hfim] at hu
      obtain ⟨t, ht, rfl⟩ := hmeet hu
      have hm : (t : ℂ) ∈ capRegion ∩ capStrip w :=
        (mem_capRegion_inter_capStrip hw.le).2 ⟨by simpa using abs_le.2 ht, by simp⟩
      refine ⟨_, hm, ?_⟩
      rw [hfeq (mem_frontier_capRegion.2 ⟨hm.1, Or.inl (by simp)⟩)]
      exact if_pos (by simp))
  set rect := Icc (-w) w ×ℂ Icc (-2 : ℝ) 0
  have hU : capShear '' rect = capRegion ∪ capStrip w := capShear_image_rectangle hw.le
  have hrc : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
  have hrv : Convex ℝ rect :=
    ((convex_Icc (-w) w).linear_preimage Complex.reLm).inter
      ((convex_Icc (-2 : ℝ) 0).linear_preimage Complex.imLm)
  have hri : (interior rect).Nonempty := by
    refine ⟨⟨0, -1⟩, ?_⟩
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    refine ⟨?_, ?_⟩ <;> simp
    linarith
  set J := frontier (capRegion ∪ capStrip w) with hJdef
  have hJeq : J = capShear '' frontier rect := by rw [hJdef, ← hU, capShear.image_frontier]
  have hJ : IsJordanCurve J := hJeq ▸ (isJordanCurve_frontier_of_convex hrv hrc hri).image capShear
  have hcellJ : cell J = capRegion ∪ capStrip w := by
    rw [hJeq, cell_image, cell_frontier_of_convex hrv hrc hri, hU]
  have hclU : IsClosed (capRegion ∪ capStrip w) :=
    isCompact_capRegion.isClosed.union (isClosed_capStrip w)
  have hJU : J ⊆ capRegion ∪ capStrip w := hcellJ ▸ subset_cell J
  obtain ⟨G, hG⟩ := exists_homeomorph_plane hJ (hJ.image_of_injOn (hhc.mono hJU) (hhi.mono hJU))
    (hhc.mono hJU) (hhi.mono hJU) rfl
  have hGU : h '' (capRegion ∪ capStrip w) = G '' (capRegion ∪ capStrip w) := by
    rw [← hcellJ, image_cell_of_injOn hJ (hcellJ ▸ hhc) (hcellJ ▸ hhi), ← cell_image,
      hG.image_eq]
  obtain ⟨H, hHc, hHi, hHh, -⟩ := exists_glue_of_isClosed hclU
    (isClosed_closure (s := (capRegion ∪ capStrip w)ᶜ)) hhc G.continuous.continuousOn hhi
    G.injective.injOn
    (fun z hz => (hG (by
      rw [hJdef, frontier_eq_closure_inter_closure, hclU.closure_eq]
      exact hz)).symm)
    (by
      rintro u ⟨hu₁, v, hv, rfl⟩
      rw [hGU] at hu₁
      obtain ⟨v', hv', he⟩ := hu₁
      obtain rfl := G.injective he
      refine ⟨v', ⟨hv', hv⟩, (hG ?_).symm⟩
      rw [hJdef, frontier_eq_closure_inter_closure, hclU.closure_eq]
      exact ⟨hv', hv⟩)
  have hall : capRegion ∪ capStrip w ∪ closure (capRegion ∪ capStrip w)ᶜ = univ :=
    eq_univ_of_forall fun z => (em _).imp id fun hz => subset_closure hz
  rw [hall] at hHc hHi
  refine ⟨H, continuousOn_univ.1 hHc, injOn_univ.1 hHi,
    fun z hz => (hHh (Or.inr hz)).trans (hhk hz), ?_, fun x hx => ?_⟩
  · rw [← hfim]
    exact image_congr fun z hz => (hHh (Or.inl hz)).trans (hhf hz)
  · have hm : (⟨x, capHeight x⟩ : ℂ) ∈ capRegion :=
      mem_capRegion.2 ⟨abs_le.2 hx, capHeight_nonneg _, le_rfl⟩
    have hm' : (⟨x, capHeight x⟩ : ℂ) ∈ J0 := mem_frontier_capRegion.2 ⟨hm, Or.inr rfl⟩
    rw [hHh (Or.inl hm), hhf hm, hfeq hm']
    exact htop hm' rfl

end Jordan
