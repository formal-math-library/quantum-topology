/-
A fibred solid torus about a regular fibre of the solid torus of type (1, 2).
-/
import Canon.Manifold3.FibredTube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.OpenMapping

/-!
# A regular fibre of the solid torus of type `(1, 2)`

The map `(z, w) ↦ (w (1/2 + z/4), w ^ 2)` embeds the solid torus `D² × S¹` in itself and carries the
circles `{z} × S¹` to the fibres of type `(1, 2)` through the points `(1/2 + z/4, 1)`.

## Main definitions

* `Published3.Seifert.SolidTorusOneTwo.regularMap`: the embedding.
* `Published3.Seifert.SolidTorusOneTwo.regularTube`: the embedding as a fibred solid torus of
  multiplicity one.
* `Published3.Seifert.SolidTorusOneTwo.coreTube`: the whole solid torus as a fibred solid torus of
  multiplicity two.
-/

open Manifold3

namespace Published3.Seifert.SolidTorusOneTwo

/-- A point of the disc of radius `1/4` about `1/2`. -/
noncomputable def shift (z : Metric.closedBall (0 : ℂ) 1) : ℂ := 1 / 2 + z / 4

theorem shift_re (z : Metric.closedBall (0 : ℂ) 1) : 0 < (shift z).re := by
  have h := neg_le_of_abs_le
    ((Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2))
  have h' : (shift z).re = 1 / 2 + (z : ℂ).re / 4 := by simp [shift]
  rw [h']
  linarith

theorem norm_shift_le (z : Metric.closedBall (0 : ℂ) 1) : ‖shift z‖ ≤ 1 := by
  have h := mem_closedBall_zero_iff.1 z.2
  calc ‖shift z‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(z : ℂ) / 4‖ := norm_add_le _ _
    _ = 1 / 2 + ‖(z : ℂ)‖ / 4 := by simp
    _ ≤ 1 := by linarith

/-- The embedding of the solid torus about a regular fibre of the solid torus of type `(1, 2)`. -/
noncomputable def regularMap (x : Metric.closedBall (0 : ℂ) 1 × Circle) :
    Metric.closedBall (0 : ℂ) 1 × Circle :=
  (⟨x.2 * shift x.1, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact norm_shift_le x.1⟩, x.2 ^ 2)

theorem continuous_regularMap : Continuous regularMap := by
  unfold regularMap shift
  fun_prop

/-- Two points are carried into one fibre exactly if they lie on one circle `{z} × S¹`. -/
theorem regularMap_rel {x y : Metric.closedBall (0 : ℂ) 1 × Circle} :
    fibredSolidTorus 1 2 (regularMap x) (regularMap y) ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨θ, h₁, h₂⟩
    have h₁' : (y.2 : ℂ) * shift y.1 = θ * ((x.2 : ℂ) * shift x.1) := by simpa [regularMap] using h₁
    have h₂' : (y.2 : ℂ) ^ 2 = (θ * x.2 : ℂ) ^ 2 := by
      have := congrArg (fun w : Circle => (w : ℂ)) h₂
      simpa [regularMap, mul_pow, zpow_ofNat] using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h₂' with h | h
    · rw [h, mul_assoc] at h₁'
      have := mul_left_cancel₀ x.2.coe_ne_zero (mul_left_cancel₀ θ.coe_ne_zero h₁')
      simp only [shift] at this
      exact Subtype.ext (by linear_combination -4 * this)
    · rw [h, neg_mul, mul_assoc, ← mul_neg, ← mul_neg] at h₁'
      have := congrArg Complex.re
        (mul_left_cancel₀ x.2.coe_ne_zero (mul_left_cancel₀ θ.coe_ne_zero h₁'))
      rw [Complex.neg_re] at this
      linarith [shift_re x.1, shift_re y.1]
  · intro h
    refine ⟨y.2 / x.2, ?_, ?_⟩
    · simp [regularMap, h, ← mul_assoc]
    · simp [regularMap, div_pow, zpow_ofNat]

theorem regularMap_injective : Function.Injective regularMap := by
  intro x y h
  have h₁ : x.1 = y.1 := regularMap_rel.1 (h ▸ (fibredSolidTorus 1 2).refl _)
  refine Prod.ext h₁ (Circle.ext ?_)
  have h₂ : (x.2 : ℂ) * shift x.1 = y.2 * shift y.1 := congrArg (fun v => (v.1 : ℂ)) h
  rw [← h₁] at h₂
  refine mul_right_cancel₀ (fun h0 => ?_) h₂
  simpa [h0] using shift_re x.1

/-- The whole solid torus of type `(1, 2)`, as a fibred solid torus about its core. -/
def coreTube {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 1 2) : S.FibredTube where
  toFun := id
  p := 1
  α := 2
  isClosedEmbedding := .id
  isCoprime := isCoprime_one_left
  α_pos := two_pos
  comap_fibres := hS
  mem_range_of_rel _ y _ _ := ⟨y, rfl⟩
  range_mem_nhdsSet := by simp

/-- The solid torus about a regular fibre of the solid torus of type `(1, 2)`. -/
noncomputable def regularTube {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 1 2) : S.FibredTube where
  toFun := regularMap
  p := 0
  α := 1
  isClosedEmbedding := continuous_regularMap.isClosedEmbedding regularMap_injective
  isCoprime := isCoprime_one_right
  α_pos := one_pos
  comap_fibres := by
    ext x y
    rw [hS]
    refine regularMap_rel.trans ⟨fun h => ⟨y.2 / x.2, by simp [h], by simp⟩, ?_⟩
    rintro ⟨θ, h, -⟩
    exact Subtype.ext (by simpa using h.symm)
  mem_range_of_rel := by
    rw [hS]
    rintro _ y ⟨θ, h₁, h₂⟩ ⟨x, rfl⟩
    refine ⟨(x.1, θ * x.2), Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [h₁]
      simp [regularMap, mul_assoc]
    · rw [h₂]
      simp [regularMap, mul_pow, zpow_ofNat]
  range_mem_nhdsSet := by
    have hsq : IsOpenMap fun w : Circle => w ^ 2 :=
      (powMonoidHom 2 : Circle →* Circle).isOpenMap_of_sigmaCompact
        (fun w => ⟨Circle.exp (Complex.arg w / 2), by
          rw [powMonoidHom_apply, pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩)
        (continuous_pow 2)
    have hO : IsOpen {x : Metric.closedBall (0 : ℂ) 1 × Circle |
        ‖(x.1 : ℂ) / x.2 - 1 / 2‖ < 1 / 4} := by
      refine isOpen_lt (continuous_norm.comp ?_) continuous_const
      have h : Continuous fun x : Metric.closedBall (0 : ℂ) 1 × Circle => ((x.2 : Circle) : ℂ) :=
        continuous_subtype_val.comp continuous_snd
      exact ((continuous_subtype_val.comp continuous_fst).div h fun x => Circle.coe_ne_zero x.2).sub
        continuous_const
    refine Filter.mem_of_superset (((IsOpenMap.id.prodMap hsq) _ hO).mem_nhdsSet.2 ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨((regularMap x).1, x.2), ?_, rfl⟩
      have hx' : (x.1 : ℂ) = 0 := hx
      simp [regularMap, shift, hx']
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : ‖(x.1 : ℂ) / x.2 - 1 / 2‖ < 1 / 4 := hx
      refine ⟨(⟨4 * ((x.1 : ℂ) / x.2 - 1 / 2), ?_⟩, x.2), Prod.ext (Subtype.ext ?_) rfl⟩
      · rw [mem_closedBall_zero_iff, norm_mul]
        norm_num
        linarith
      · have := x.2.coe_ne_zero
        simp only [regularMap, shift, Prod.map, id]
        field_simp
        ring

/-- The two fibred solid tori have different cores. -/
theorem core_regularTube_ne {S : SeifertFibration (Metric.closedBall (0 : ℂ) 1 × Circle)}
    (hS : S.fibres = fibredSolidTorus 1 2) : (regularTube hS).core ≠ (coreTube hS).core := by
  intro h
  have hc : (regularTube hS).centre ∈ (regularTube hS).core := ⟨_, rfl, rfl⟩
  rw [h] at hc
  obtain ⟨y, hy, h'⟩ := hc
  have h₀ : (y.1 : ℂ) = 0 := hy
  have h₁ : (y.1 : ℂ) = 1 * shift ⟨0, Metric.mem_closedBall_self zero_le_one⟩ :=
    congrArg (fun v => (v.1 : ℂ)) h'
  simp [h₀, shift] at h₁

end Published3.Seifert.SolidTorusOneTwo
