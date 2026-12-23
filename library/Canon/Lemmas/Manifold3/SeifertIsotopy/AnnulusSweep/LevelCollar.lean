/-
The collar of a level in the side below a higher level of its band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.LevelFlow

/-!
# The collar of a level

In a band of regular values the side below a level has a collar of the level that holds a lower
level at height zero. Its pieces near the lower level do not depend on the upper one, so the tube
about a circle of the lower level that a band there gives is one for all upper levels.

## Main definitions

* `Manifold3.SeifertIsotopy.CoreCollar`: a band on a level of a band of regular values.
* `Manifold3.SeifertIsotopy.CoreCollar.collarBand`: the collar below an upper level.
* `Manifold3.SeifertIsotopy.CoreCollar.tube`: the tube about the middle of the band.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The heights in the collar: slope `η` up to one half, then up to `d` at one. -/
def collarHeight (η d r : ℝ) : ℝ := η * r + (d - η) * max (2 * r - 1) 0

/-- The inverse of the heights in the collar. -/
def collarHeightInv (η d v : ℝ) : ℝ := min v (η / 2) / η + max (v - η / 2) 0 / (2 * d - η)

theorem collarHeight_of_le {η d r : ℝ} (hr : r ≤ 1 / 2) : collarHeight η d r = η * r := by
  rw [collarHeight, max_eq_right (by linarith), mul_zero, add_zero]

theorem collarHeight_one (η d : ℝ) : collarHeight η d 1 = d := by
  rw [collarHeight, show (2 : ℝ) * 1 - 1 = 1 by norm_num, max_eq_left zero_le_one]
  ring

theorem continuous_collarHeight (η d : ℝ) : Continuous (collarHeight η d) := by
  unfold collarHeight
  fun_prop

theorem collarHeight_mem {η d : ℝ} (hη : 0 < η) (hd : η ≤ d) {r : ℝ} (hr : r ∈ Ioc (-2 : ℝ) 1) :
    collarHeight η d r ∈ Ioc (-(2 * η)) d := by
  obtain ⟨h1, h2⟩ := hr
  rcases le_or_gt r (1 / 2) with h | h
  · rw [collarHeight_of_le h]
    constructor <;> nlinarith
  · rw [collarHeight, max_eq_left (by linarith)]
    constructor <;> nlinarith

theorem collarHeightInv_mem {η d : ℝ} (hη : 0 < η) (hd : η ≤ d) {v : ℝ}
    (hv : v ∈ Ioc (-(2 * η)) d) : collarHeightInv η d v ∈ Ioc (-2 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := hv
  have hd' : 0 < 2 * d - η := by linarith
  rcases le_or_gt v (η / 2) with h | h
  · rw [collarHeightInv, min_eq_left h, max_eq_right (by linarith), zero_div, add_zero]
    exact ⟨by rw [lt_div_iff₀ hη]; linarith, by rw [div_le_one hη]; linarith⟩
  · rw [collarHeightInv, min_eq_right h.le, max_eq_left (by linarith),
      show η / 2 / η = 1 / 2 by field_simp]
    have h3 : 0 < (v - η / 2) / (2 * d - η) := div_pos (by linarith) hd'
    have h4 : (v - η / 2) / (2 * d - η) ≤ 1 / 2 := by rw [div_le_iff₀ hd']; linarith
    constructor <;> linarith

theorem collarHeightInv_collarHeight {η d : ℝ} (hη : 0 < η) (hd : η ≤ d) (r : ℝ) :
    collarHeightInv η d (collarHeight η d r) = r := by
  have hd' : 0 < 2 * d - η := by linarith
  rcases le_or_gt r (1 / 2) with h | h
  · rw [collarHeight_of_le h, collarHeightInv, min_eq_left (by nlinarith),
      max_eq_right (by nlinarith)]
    field_simp
    ring
  · rw [collarHeight, max_eq_left (by linarith), collarHeightInv, min_eq_right (by nlinarith),
      max_eq_left (by nlinarith)]
    field_simp
    ring

theorem collarHeight_collarHeightInv {η d : ℝ} (hη : 0 < η) (hd : η ≤ d) (v : ℝ) :
    collarHeight η d (collarHeightInv η d v) = v := by
  have hd' : 0 < 2 * d - η := by linarith
  rcases le_or_gt v (η / 2) with h | h
  · rw [collarHeightInv, min_eq_left h, max_eq_right (by linarith), zero_div, add_zero,
      collarHeight_of_le (by rw [div_le_iff₀ hη]; linarith)]
    field_simp
  · rw [collarHeightInv, min_eq_right h.le, max_eq_left (by linarith),
      show η / 2 / η = 1 / 2 by field_simp]
    have h3 : 0 < (v - η / 2) / (2 * d - η) := div_pos (by linarith) hd'
    rw [collarHeight, max_eq_left (by linarith)]
    field_simp
    ring

/-- A band on the level `s` and a flow of unit speed across a band of values about it. -/
structure CoreCollar {M : Type} [TopologicalSpace M] (h : M → ℝ) (Θ : ℝ → M → M) (t δ s : ℝ) where
  continuous : Continuous h
  flow : Thin.IsBandFlow h Θ t δ
  /-- The depth. -/
  η : ℝ
  η_pos : 0 < η
  lower_le : t - δ ≤ s - 2 * η
  le_upper : s + η ≤ t + δ
  /-- The band. -/
  band : Circle × ℝ → {x | h x = s}
  isOpenEmbedding_band : IsOpenEmbedding band

namespace CoreCollar

variable {M : Type} [TopologicalSpace M] {h : M → ℝ} {Θ : ℝ → M → M} {t δ s : ℝ}
  (C : CoreCollar h Θ t δ s)

/-- The middle of the band. -/
def core : Set M := range fun v => (C.band (v, 0) : M)

include C in
theorem mem_Icc : s ∈ Icc (t - δ) (t + δ) :=
  ⟨by linarith [C.η_pos, C.lower_le], by linarith [C.η_pos, C.le_upper]⟩

theorem height_push {x : M} (hx : h x = s) {v : ℝ} (h1 : -(2 * C.η) ≤ v) (h2 : s + v ≤ t + δ) :
    h (Θ v x) = s + v := by
  rw [C.flow.height_of_mem (hx ▸ C.mem_Icc) (hx ▸ ⟨by linarith [C.lower_le], h2⟩), hx]

theorem height_collar {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    (p : {x | h x = s} × ↥(Ioc (-2 : ℝ) 1)) :
    h (Θ (collarHeight C.η (u - s) p.2) p.1) = s + collarHeight C.η (u - s) p.2 ∧
      collarHeight C.η (u - s) p.2 ∈ Ioc (-(2 * C.η)) (u - s) := by
  have hm := collarHeight_mem C.η_pos (by linarith : C.η ≤ u - s) p.2.2
  exact ⟨C.height_push p.1.2 hm.1.le (by linarith [hm.2]), hm⟩

theorem collar_mem {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    (p : {x | h x = s} × ↥(Ioc (-2 : ℝ) 1)) :
    Θ (collarHeight C.η (u - s) p.2) p.1 ∈ {x | h x ≤ u} := by
  obtain ⟨h1, h2⟩ := C.height_collar hu hu' p
  show h _ ≤ u
  linarith [h2.2]

theorem lt_height_collar {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    (p : {x | h x = s} × ↥(Ioc (-2 : ℝ) 1)) :
    s - 2 * C.η < h (Θ (collarHeight C.η (u - s) p.2) p.1) := by
  obtain ⟨h1, h2⟩ := C.height_collar hu hu' p
  linarith [h2.1]

theorem height_back {u : ℝ} (hu' : u ≤ t + δ) {y : M} (h1 : s - 2 * C.η < h y) (h2 : h y ≤ u) :
    h (Θ (s - h y) y) = s := by
  rw [C.flow.height_of_mem ⟨by linarith [C.lower_le], by linarith⟩
    (by rw [add_sub_cancel]; exact C.mem_Icc), add_sub_cancel]

theorem collarHeightInv_height_mem {u : ℝ} (hu : s + C.η ≤ u) {y : M}
    (h1 : s - 2 * C.η < h y) (h2 : h y ≤ u) :
    collarHeightInv C.η (u - s) (h y - s) ∈ Ioc (-2 : ℝ) 1 :=
  collarHeightInv_mem C.η_pos (by linarith) ⟨by linarith, by linarith⟩

theorem continuous_collarHeightInv (η d : ℝ) : Continuous (collarHeightInv η d) := by
  unfold collarHeightInv
  fun_prop

theorem back_collar {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    (p : {x | h x = s} × ↥(Ioc (-2 : ℝ) 1)) :
    Θ (s - h (Θ (collarHeight C.η (u - s) p.2) p.1)) (Θ (collarHeight C.η (u - s) p.2) p.1) = p.1 ∧
      collarHeightInv C.η (u - s) (h (Θ (collarHeight C.η (u - s) p.2) p.1) - s) = (p.2 : ℝ) := by
  rw [(C.height_collar hu hu' p).1]
  exact ⟨by rw [sub_add_eq_sub_sub, sub_self, zero_sub, C.flow.neg_apply],
    by rw [add_sub_cancel_left, collarHeightInv_collarHeight C.η_pos (by linarith)]⟩

theorem collar_back {u : ℝ} (hu : s + C.η ≤ u) (y : M) :
    Θ (collarHeight C.η (u - s) (collarHeightInv C.η (u - s) (h y - s))) (Θ (s - h y) y) = y := by
  rw [collarHeight_collarHeightInv C.η_pos (by linarith), ← C.flow.map_add,
    show h y - s + (s - h y) = 0 by ring, C.flow.map_zero]

/-- The collar as a homeomorphism onto the part above the lower bound. -/
def collarHomeo {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) :
    {x | h x = s} × ↥(Ioc (-2 : ℝ) 1) ≃ₜ {y : {x | h x ≤ u} | s - 2 * C.η < h y} where
  toFun p := ⟨⟨_, C.collar_mem hu hu' p⟩, C.lt_height_collar hu hu' p⟩
  invFun y := (⟨Θ (s - h y.1) y.1, C.height_back hu' y.2 y.1.2⟩,
    ⟨_, C.collarHeightInv_height_mem hu y.2 y.1.2⟩)
  left_inv p := Prod.ext (Subtype.ext (C.back_collar hu hu' p).1)
    (Subtype.ext (C.back_collar hu hu' p).2)
  right_inv y := Subtype.ext (Subtype.ext (C.collar_back hu y.1.1))
  continuous_toFun := ((C.flow.continuous.comp
    (((continuous_collarHeight C.η (u - s)).comp (continuous_subtype_val.comp
      continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _).subtype_mk _
  continuous_invFun :=
    have hh : Continuous fun y : {y : {x | h x ≤ u} | s - 2 * C.η < h y} => h y.1 :=
      C.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    ((C.flow.continuous.comp ((continuous_const.sub hh).prodMk
      (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _).prodMk
        (((continuous_collarHeightInv C.η (u - s)).comp (hh.sub continuous_const)).subtype_mk _)

/-- The collar and the band below an upper level. -/
def collarBand {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) :
    CollarBand {x | h x ≤ u} {x | h x = s} where
  collar p := (C.collarHomeo hu hu' p).1
  isOpenEmbedding_collar := ((isOpen_Ioi (a := s - 2 * C.η)).preimage
    (C.continuous.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal.comp
      (C.collarHomeo hu hu').isOpenEmbedding
  band := C.band
  isOpenEmbedding_band := C.isOpenEmbedding_band

theorem collar_coe {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ)
    (p : {x | h x = s} × ↥(Ioc (-2 : ℝ) 1)) :
    (((C.collarBand hu hu').collar p : {x | h x ≤ u}) : M) =
      Θ (collarHeight C.η (u - s) p.2) p.1 :=
  rfl

/-- The tube about the middle of the band. -/
def tube (a : ℂ × Circle) : M :=
  Θ (C.η * (discMap 0 (1 / 2) a.1).im) (C.band (a.2, (discMap 0 (1 / 2) a.1).re) : M)

theorem discMap_half_mem_boxTorus (a : ℂ × Circle) :
    (discMap 0 (1 / 2) a.1, a.2) ∈ boxTorus := by
  have h := (Complex.abs_im_le_norm (discMap 0 (1 / 2) a.1)).trans_lt
    (mem_ball_zero_iff.1 (discMap_mem_ball 0 (by norm_num : (0 : ℝ) < 1 / 2) a.1))
  rw [abs_lt] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The shrinking of the plane into the box. -/
def shrinkBox : C(ℂ × Circle, boxTorus) :=
  ⟨fun a => ⟨(discMap 0 (1 / 2) a.1, a.2), discMap_half_mem_boxTorus a⟩,
    (((isOpenEmbedding_discMap 0 (by norm_num : (0 : ℝ) < 1 / 2)).continuous.comp
      continuous_fst).prodMk continuous_snd).subtype_mk discMap_half_mem_boxTorus⟩

theorem isOpenEmbedding_shrinkBox : IsOpenEmbedding shrinkBox := by
  have hP : IsOpenEmbedding (Prod.map (discMap 0 (1 / 2)) (id : Circle → Circle)) :=
    (isOpenEmbedding_discMap 0 (by norm_num : (0 : ℝ) < 1 / 2)).prodMap IsOpenEmbedding.id
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap shrinkBox.continuous
    (fun a b e => hP.injective (congrArg Subtype.val e :)) fun O hO => ?_
  rw [show shrinkBox '' O = Subtype.val ⁻¹' ((Prod.map (discMap 0 (1 / 2)) id) '' O) from ?_]
  · exact (hP.isOpenMap _ hO).preimage continuous_subtype_val
  · ext x
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, (congrArg Subtype.val e :)⟩,
      fun ⟨a, ha, e⟩ => ⟨a, ha, Subtype.ext e⟩⟩

/-- The shrinking, off the cores. -/
def shrinkPuncturedBox : C(puncturedTorus, puncturedBox) :=
  ⟨fun a => ⟨(shrinkBox a.1).1, (shrinkBox a.1).2, fun e => a.2
    ((isOpenEmbedding_discMap 0 (by norm_num : (0 : ℝ) < 1 / 2)).injective
      (e.trans (discMap_zero 0 _).symm))⟩,
    (continuous_subtype_val.comp (shrinkBox.continuous.comp continuous_subtype_val)).subtype_mk _⟩

/-- The shrinking is onto on fundamental groups. -/
theorem surjective_map_shrinkPuncturedBox (a : puncturedTorus) :
    Surjective (FundamentalGroup.map shrinkPuncturedBox a) := fun z => by
  have hb := FundamentalGroup.bijective_map_of_homotopic_id
    (shrinkTorus_homotopic (by norm_num : (0 : ℝ) < 1 / 2)) a
  obtain ⟨w, hw⟩ := hb.2 (FundamentalGroup.map boxInclusion (shrinkPuncturedBox a) z)
  refine ⟨w, (bijective_map_boxInclusion (shrinkPuncturedBox a)).1 ?_⟩
  rw [← FundamentalGroup.map_comp_apply]
  exact hw

/-- The tube runs through the box of every upper level. -/
theorem box_shrinkBox {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) (a : ℂ × Circle) :
    (((C.collarBand hu hu').box (shrinkBox a) : {x | h x ≤ u}) : M) = C.tube a := by
  show Θ (collarHeight C.η (u - s) (discMap 0 (1 / 2) a.1).im) _ = _
  rw [collarHeight_of_le (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
    (mem_ball_zero_iff.1 (discMap_mem_ball 0 (by norm_num : (0 : ℝ) < 1 / 2) a.1)).le)]
  rfl

theorem height_tube (a : ℂ × Circle) : h (C.tube a) < s + C.η := by
  have h1 := (Complex.abs_im_le_norm (discMap 0 (1 / 2) a.1)).trans_lt
    (mem_ball_zero_iff.1 (discMap_mem_ball 0 (by norm_num : (0 : ℝ) < 1 / 2) a.1))
  rw [abs_lt] at h1
  have h2 := C.η_pos
  show h (Θ _ _) < _
  rw [C.height_push (C.band _).2 (by nlinarith) (by nlinarith [C.le_upper])]
  nlinarith

/-- **The tube is an open solid torus.** -/
theorem isOpenEmbedding_tube : IsOpenEmbedding C.tube := by
  let D := C.collarBand le_rfl C.le_upper
  have hD : IsOpenEmbedding (D.box ∘ shrinkBox) :=
    D.isOpenEmbedding_box.comp isOpenEmbedding_shrinkBox
  have he : C.tube = Subtype.val ∘ (D.box ∘ shrinkBox) :=
    funext fun a => (C.box_shrinkBox le_rfl C.le_upper a).symm
  refine he ▸ IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.comp hD.continuous) (Subtype.val_injective.comp hD.injective)
    fun O hO => ?_
  obtain ⟨W, hW, hWO⟩ := hD.isOpenMap O hO
  rw [show (Subtype.val ∘ (D.box ∘ shrinkBox)) '' O = W ∩ {x | h x < s + C.η} from ?_]
  · exact hW.inter (isOpen_lt C.continuous continuous_const)
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hWO.symm ▸ mem_image_of_mem _ ha : _ ∈ Subtype.val ⁻¹' W),
      show h ((Subtype.val ∘ (D.box ∘ shrinkBox)) a) < _ by rw [← he]; exact C.height_tube a⟩
  · rintro ⟨hxW, hxh⟩
    obtain ⟨a, ha, e⟩ := hWO.subset
      (show (⟨x, (le_of_lt hxh.out : h x ≤ s + C.η)⟩ : {x | h x ≤ s + C.η}) ∈
      Subtype.val ⁻¹' W from hxW)
    exact ⟨a, ha, congrArg Subtype.val e⟩

/-- The middle of the band is the core of the tube. -/
theorem image_tube_core : C.tube '' {a | a.1 = 0} = C.core := by
  have h0 : ∀ v, C.tube (0, v) = C.band (v, 0) := fun v => by
    simp [tube, discMap_zero, C.flow.map_zero]
  ext x
  constructor
  · rintro ⟨⟨z, v⟩, hz, rfl⟩
    obtain rfl : z = 0 := hz
    exact ⟨v, (h0 v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨(0, v), rfl, h0 v⟩

/-- The circle in the collar is the middle of the band. -/
theorem circle_eq {u : ℝ} (hu : s + C.η ≤ u) (hu' : u ≤ t + δ) :
    (C.collarBand hu hu').circle = Subtype.val ⁻¹' C.core := by
  have h0 : ∀ a : boxTorus, (a : ℂ × Circle).1 = 0 →
      (((C.collarBand hu hu').box a : {x | h x ≤ u}) : M) = C.band (a.1.2, 0) := fun a ha => by
    show Θ (collarHeight C.η (u - s) a.1.1.im) (C.band (a.1.2, a.1.1.re) : M) = _
    rw [ha, Complex.zero_im, Complex.zero_re, collarHeight_of_le (by norm_num), mul_zero,
      C.flow.map_zero]
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1.2, (h0 a ha).symm⟩
  · rintro ⟨v, hv⟩
    let a : boxTorus := ⟨(0, v), show (0 : ℂ).im ∈ Ioc (-2 : ℝ) 1 by norm_num⟩
    exact ⟨a, rfl, Subtype.ext ((h0 a rfl).trans hv)⟩

end CoreCollar

end Manifold3.SeifertIsotopy

end
