import Canon.Skein.Surface.SimpleDiagram

/-!
# Changing the level of a framed link in a thickened surface

A framed link in the thickening `F × (-1, 1)` of a space `F` can be pushed along the interval
without changing its projection to `F`: the product of the identity of `F` with the self-map
`u ↦ (u - a) / (1 - a u)` of the interval `(-1, 1)`, which takes the level `a` to the level `0`,
is a homeomorphism of the thickening, and it is isotopic to the identity through the maps of the
same kind for the levels `t a`, `0 ≤ t ≤ 1`.

## Main definitions and results

* `SurfaceFramedLink.levelMap`: the self-map `u ↦ (u - a) / (1 - a u)` of the line.
* `SurfaceFramedLink.levelHomeomorph`: the homeomorphism of `(-1, 1)` that it induces for
  `-1 < a < 1`.
* `SurfaceFramedLink.shiftLevel`: the image of a framed link of the thickening under the product
  of the identity with this homeomorphism.
* `SurfaceFramedLink.isotopic_shiftLevel`: a framed link is isotopic to its image.
-/

noncomputable section

open Set unitInterval Topology

namespace SurfaceFramedLink

/-- The self-map `u ↦ (u - a) / (1 - a u)` of the line; for `-1 < a < 1` it preserves the
interval `(-1, 1)` and takes `a` to `0`. -/
def levelMap (a u : ℝ) : ℝ := (u - a) / (1 - a * u)

theorem levelMap_zero (u : ℝ) : levelMap 0 u = u := by
  simp [levelMap]

theorem levelMap_self (a : ℝ) : levelMap a a = 0 := by
  simp [levelMap]

theorem levelMap_denom_pos {a u : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    0 < 1 - a * u := by
  have h : |a * u| < 1 := by
    rw [abs_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg a) (abs_lt.2 ha) (abs_lt.2 hu).le
  linarith [(abs_lt.1 h).2]

theorem levelMap_mem {a u : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    levelMap a u ∈ Ioo (-1 : ℝ) 1 := by
  have h := levelMap_denom_pos ha hu
  constructor
  · rw [levelMap, lt_div_iff₀ h]
    nlinarith [ha.1, ha.2, hu.1, hu.2]
  · rw [levelMap, div_lt_iff₀ h]
    nlinarith [ha.1, ha.2, hu.1, hu.2]

theorem levelMap_neg_levelMap {a u : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    levelMap (-a) (levelMap a u) = u := by
  have h := levelMap_denom_pos ha hu
  have h' : 0 < 1 - a * a := by nlinarith [ha.1, ha.2]
  have hne : 1 - a * u ≠ 0 := h.ne'
  unfold levelMap
  have h2 : 1 - -a * ((u - a) / (1 - a * u)) = (1 - a * a) / (1 - a * u) := by
    field_simp
    ring
  have h3 : (u - a) / (1 - a * u) - -a = u * (1 - a * a) / (1 - a * u) := by
    rw [eq_div_iff hne, sub_neg_eq_add, add_mul, div_mul_cancel₀ _ hne]
    ring
  rw [h2, h3, div_div_div_cancel_right₀ h.ne', mul_div_assoc, div_self h'.ne', mul_one]

theorem neg_level_mem {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : -a ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [ha.2], by linarith [ha.1]⟩

theorem continuousOn_levelMap :
    ContinuousOn (fun p : ℝ × ℝ => levelMap p.1 p.2) {p | 1 - p.1 * p.2 ≠ 0} :=
  (continuous_snd.sub continuous_fst).continuousOn.div
    (continuous_const.sub (continuous_fst.mul continuous_snd)).continuousOn fun _ hp => hp

/-- The map `levelMap`, as a continuous function of a level `a` in `(-1, 1)` and a point of
`(-1, 1)`. -/
theorem continuous_levelMap {X : Type*} [TopologicalSpace X] {a u : X → ℝ} (ha : Continuous a)
    (hu : Continuous u) (ha' : ∀ x, a x ∈ Ioo (-1 : ℝ) 1) (hu' : ∀ x, u x ∈ Ioo (-1 : ℝ) 1) :
    Continuous fun x => levelMap (a x) (u x) :=
  continuousOn_levelMap.comp_continuous (ha.prodMk hu) fun x =>
    (levelMap_denom_pos (ha' x) (hu' x)).ne'

/-- The homeomorphism `u ↦ (u - a) / (1 - a u)` of the interval `(-1, 1)`, for `-1 < a < 1`. -/
def levelHomeomorph (a : Ioo (-1 : ℝ) 1) : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun u := ⟨levelMap a u, levelMap_mem a.2 u.2⟩
  invFun u := ⟨levelMap (-a) u, levelMap_mem (neg_level_mem a.2) u.2⟩
  left_inv u := Subtype.ext (levelMap_neg_levelMap a.2 u.2)
  right_inv u := Subtype.ext (by
    have h := levelMap_neg_levelMap (neg_level_mem a.2) u.2
    rwa [neg_neg] at h)
  continuous_toFun := (continuous_levelMap continuous_const continuous_subtype_val (fun _ => a.2)
    fun u => u.2).subtype_mk _
  continuous_invFun := (continuous_levelMap continuous_const continuous_subtype_val
    (fun _ => neg_level_mem a.2) fun u => u.2).subtype_mk _

theorem coe_levelHomeomorph (a u : Ioo (-1 : ℝ) 1) :
    (levelHomeomorph a u : ℝ) = levelMap a u :=
  rfl

variable {F : Type*} [TopologicalSpace F]

/-- The image of a framed link of the thickening `F × (-1, 1)` under the homeomorphism that
keeps the points of `F` and takes the level `a` to the level `0`. -/
def shiftLevel (a : Ioo (-1 : ℝ) 1) (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    FramedLink (F × Ioo (-1 : ℝ) 1) :=
  ⟨L.ι, fun k => (((Homeomorph.refl F).prodCongr (levelHomeomorph a) :
      F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1) : C(F × Ioo (-1 : ℝ) 1, F × Ioo (-1 : ℝ) 1)).comp
        (L.toFun k),
    fun _ _ h => L.injective (((Homeomorph.refl F).prodCongr (levelHomeomorph a)).injective h)⟩

theorem shiftLevel_toFun_fst (a : Ioo (-1 : ℝ) 1) (L : FramedLink (F × Ioo (-1 : ℝ) 1))
    (k : L.ι) (x : Circle × I × I) :
    ((shiftLevel a L).toFun k x).1 = (L.toFun k x).1 :=
  rfl

theorem shiftLevel_toFun_snd (a : Ioo (-1 : ℝ) 1) (L : FramedLink (F × Ioo (-1 : ℝ) 1))
    (k : L.ι) (x : Circle × I × I) :
    (((shiftLevel a L).toFun k x).2 : ℝ) = levelMap a (L.toFun k x).2 :=
  rfl

theorem mul_level_mem (t : I) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) : (t : ℝ) * a ∈ Ioo (-1 : ℝ) 1 := by
  have h : |(t : ℝ) * a| < 1 := by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg a) t.2.2) (abs_lt.2 ha)
  exact abs_lt.1 h

/-- A framed link of the thickening is isotopic to the link obtained by moving the level `a` to
the level `0`: the isotopy moves the level `t a` to `0` at the time `t`. -/
theorem isotopic_shiftLevel (a : Ioo (-1 : ℝ) 1) (L : FramedLink (F × Ioo (-1 : ℝ) 1)) :
    L.Isotopic (shiftLevel a L) := by
  let b : I → Ioo (-1 : ℝ) 1 := fun t => ⟨t * a, mul_level_mem t a.2⟩
  let H : C(I × (F × Ioo (-1 : ℝ) 1), F × Ioo (-1 : ℝ) 1) :=
    ⟨fun p => (p.2.1, levelHomeomorph (b p.1) p.2.2),
      (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk
        (continuous_levelMap ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
          (fun p => mul_level_mem p.1 a.2) fun p => p.2.2.2) _)⟩
  have hb : b 1 = a := Subtype.ext (by simp [b])
  refine ⟨((Homeomorph.refl F).prodCongr (levelHomeomorph a) :
      F × Ioo (-1 : ℝ) 1 ≃ₜ F × Ioo (-1 : ℝ) 1), ⟨⟨⟨H, fun x => ?_, fun x => ?_⟩, fun t => ?_⟩⟩, ?_⟩
  · refine Prod.ext rfl (Subtype.ext ?_)
    change levelMap ((0 : I) * a) x.2 = x.2
    rw [Icc.coe_zero, zero_mul, levelMap_zero]
  · change (x.1, levelHomeomorph (b 1) x.2) = (x.1, levelHomeomorph a x.2)
    rw [hb]
  · exact ⟨(Homeomorph.refl F).prodCongr (levelHomeomorph (b t)), rfl⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩
      exact ⟨k, θ, s, rfl⟩
    · rintro ⟨k, θ, s, rfl⟩
      exact ⟨_, ⟨k, θ, s, rfl⟩, rfl⟩

end SurfaceFramedLink
