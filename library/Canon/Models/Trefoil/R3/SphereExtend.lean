import Canon.Models.Trefoil.R3.Statement
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilR3.SphereExtend

open TrefoilR3

/-- The pole `(0, 0, 0, 1)` of the 3-sphere. -/
def pole : 𝕊³ := ⟨!₂[0, 0, 0, 1], by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖(!₂[0, 0, 0, 1] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [norm_sq_four]
    show (0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 1 ^ 2 = 1
    norm_num
  have h0 := norm_nonneg (!₂[0, 0, 0, 1] : EuclideanSpace ℝ (Fin 4))
  nlinarith⟩

/-- The third coordinate of inverse stereographic projection. -/
theorem sig_apply_two (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 2 = (‖x‖ ^ 2 + 1)⁻¹ * (2 * x 2) := rfl

/-- The height (fourth coordinate) of inverse stereographic projection. -/
theorem sig_apply_three (x : ℝ³) :
    (sig x : EuclideanSpace ℝ (Fin 4)) 3 = (‖x‖ ^ 2 + 1)⁻¹ * (‖x‖ ^ 2 - 1) := rfl

/-- One minus the height of `sig x` is twice `1 / (‖x‖² + 1)`. -/
theorem one_sub_sig_three (x : ℝ³) :
    1 - (sig x : EuclideanSpace ℝ (Fin 4)) 3 = 2 * (‖x‖ ^ 2 + 1)⁻¹ := by
  rw [sig_apply_three]
  have hs : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Stereographic projection from the pole: `w ↦ (w₀, w₁, w₂) / (1 − w₃)`. -/
def proj (w : EuclideanSpace ℝ (Fin 4)) : ℝ³ := (1 - w 3)⁻¹ • !₂[w 0, w 1, w 2]

/-- The coordinates of stereographic projection. -/
theorem proj_apply (w : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    proj w i = (1 - w 3)⁻¹ * w (Fin.castSucc i) := by
  fin_cases i <;> rfl

/-- Stereographic projection undoes `sig`. -/
theorem proj_sig (x : ℝ³) : proj (sig x) = x := by
  have hs : ‖x‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  rw [proj_apply, one_sub_sig_three]
  fin_cases i
  · show (2 * (‖x‖ ^ 2 + 1)⁻¹)⁻¹ * ((‖x‖ ^ 2 + 1)⁻¹ * (2 * x 0)) = x 0
    field_simp
  · show (2 * (‖x‖ ^ 2 + 1)⁻¹)⁻¹ * ((‖x‖ ^ 2 + 1)⁻¹ * (2 * x 1)) = x 1
    field_simp
  · show (2 * (‖x‖ ^ 2 + 1)⁻¹)⁻¹ * ((‖x‖ ^ 2 + 1)⁻¹ * (2 * x 2)) = x 2
    field_simp

/-- Inverse stereographic projection is injective. -/
theorem sig_injective : Function.Injective sig := by
  intro x y h
  rw [← proj_sig x, ← proj_sig y, h]

/-- The height of a point of the sphere is `1` only at the pole. -/
theorem three_ne_one (w : 𝕊³) (hw : w ≠ pole) : (w : EuclideanSpace ℝ (Fin 4)) 3 ≠ 1 := by
  intro h3
  apply hw
  have hn : ‖(w : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.1 w.2]
    norm_num
  rw [norm_sq_four, h3] at hn
  set w0 := (w : EuclideanSpace ℝ (Fin 4)) 0
  set w1 := (w : EuclideanSpace ℝ (Fin 4)) 1
  set w2 := (w : EuclideanSpace ℝ (Fin 4)) 2
  have e0 : w0 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
  have e1 : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w2]
  have e2 : w2 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
  apply Subtype.ext
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact h3

/-- `sig` undoes stereographic projection away from the pole. -/
theorem sig_proj (w : 𝕊³) (hw : w ≠ pole) : sig (proj w) = w := by
  set v := (w : EuclideanSpace ℝ (Fin 4)) with hv
  have ha : 1 - v 3 ≠ 0 := sub_ne_zero.2 (three_ne_one w hw).symm
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [hv, mem_sphere_zero_iff_norm.1 w.2]
    norm_num
  rw [norm_sq_four] at hn
  have hk : ‖proj v‖ ^ 2 + 1 = 2 / (1 - v 3) := by
    rw [norm_sq_three, proj_apply, proj_apply, proj_apply]
    show ((1 - v 3)⁻¹ * v 0) ^ 2 + ((1 - v 3)⁻¹ * v 1) ^ 2 + ((1 - v 3)⁻¹ * v 2) ^ 2 + 1
      = 2 / (1 - v 3)
    field_simp
    linear_combination hn
  have hu : (‖proj v‖ ^ 2 + 1)⁻¹ = (1 - v 3) / 2 := by
    rw [hk, inv_div]
  apply Subtype.ext
  ext i
  fin_cases i
  · show (‖proj v‖ ^ 2 + 1)⁻¹ * (2 * proj v 0) = v 0
    rw [hu, proj_apply]
    field_simp
    rfl
  · show (‖proj v‖ ^ 2 + 1)⁻¹ * (2 * proj v 1) = v 1
    rw [hu, proj_apply]
    field_simp
    rfl
  · show (‖proj v‖ ^ 2 + 1)⁻¹ * (2 * proj v 2) = v 2
    rw [hu, proj_apply]
    field_simp
    rfl
  · show (‖proj v‖ ^ 2 + 1)⁻¹ * (‖proj v‖ ^ 2 - 1) = v 3
    rw [hu, show ‖proj v‖ ^ 2 - 1 = ‖proj v‖ ^ 2 + 1 - 2 by ring, hk]
    field_simp
    ring

/-- `sig` never hits the pole. -/
theorem sig_ne_pole (x : ℝ³) : sig x ≠ pole := by
  intro h
  have h3 : (sig x : EuclideanSpace ℝ (Fin 4)) 3 = 1 :=
    congrArg (fun w : 𝕊³ => (w : EuclideanSpace ℝ (Fin 4)) 3) h
  have h2 := one_sub_sig_three x
  rw [h3] at h2
  have : 0 < (‖x‖ ^ 2 + 1)⁻¹ := by positivity
  linarith

/-- The range of inverse stereographic projection is the sphere without the pole. -/
theorem range_sig : Set.range sig = {pole}ᶜ := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    exact sig_ne_pole x
  · intro hw
    exact ⟨proj w, sig_proj w hw⟩

/-- Stereographic projection is continuous on the sphere without the pole. -/
theorem continuous_proj_compl :
    Continuous fun w : {w : 𝕊³ // w ≠ pole} => proj ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) := by
  have hc : Continuous fun w : {w : 𝕊³ // w ≠ pole} => ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hi : ∀ i, Continuous fun w : {w : 𝕊³ // w ≠ pole} =>
      ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) i :=
    fun i => (EuclideanSpace.proj i).continuous.comp hc
  have hd : Continuous fun w : {w : 𝕊³ // w ≠ pole} =>
      (1 - ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ :=
    (continuous_const.sub (hi 3)).inv₀ fun w => sub_ne_zero.2 (three_ne_one w.1 w.2).symm
  have hv : Continuous fun w : {w : 𝕊³ // w ≠ pole} =>
      (!₂[((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) 0, ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) 1,
        ((w.1 : 𝕊³) : EuclideanSpace ℝ (Fin 4)) 2] : ℝ³) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact hi 0
    · exact hi 1
    · exact hi 2
  exact hd.smul hv

/-- Inverse stereographic projection as a homeomorphism of `ℝ³` onto the sphere without the
pole. -/
def toCompl : ℝ³ ≃ₜ {w : 𝕊³ // w ≠ pole} where
  toFun x := ⟨sig x, sig_ne_pole x⟩
  invFun w := proj w.1
  left_inv x := proj_sig x
  right_inv w := Subtype.ext (sig_proj w.1 w.2)
  continuous_toFun := continuous_sig.subtype_mk _
  continuous_invFun := continuous_proj_compl

/-- Inverse stereographic projection is an embedding. -/
theorem isEmbedding_sig : Topology.IsEmbedding sig :=
  Topology.IsEmbedding.subtypeVal.comp toCompl.isEmbedding

/-- The homeomorphism of the one-point compactification of `ℝ³` onto the 3-sphere: `sig` on
`ℝ³`, the point at infinity to the pole. -/
def sphereHomeo : OnePoint ℝ³ ≃ₜ 𝕊³ :=
  OnePoint.equivOfIsEmbeddingOfRangeEq pole sig isEmbedding_sig range_sig

/-- On a point of `ℝ³` the homeomorphism `sphereHomeo` is inverse stereographic
projection. -/
theorem sphereHomeo_coe (x : ℝ³) : sphereHomeo (x : OnePoint ℝ³) = sig x := rfl

/-- A homeomorphism of `ℝ³` extends to the one-point compactification. -/
def extOnePoint (ψ : ℝ³ ≃ₜ ℝ³) : OnePoint ℝ³ ≃ₜ OnePoint ℝ³ :=
  Homeomorph.onePointCongr ψ

/-- The extension of a homeomorphism of `ℝ³` agrees with it on `ℝ³`. -/
theorem extOnePoint_coe (ψ : ℝ³ ≃ₜ ℝ³) (x : ℝ³) :
    extOnePoint ψ (x : OnePoint ℝ³) = ((ψ x : ℝ³) : OnePoint ℝ³) := rfl

/-- A homeomorphism of `ℝ³` extends, through inverse stereographic projection, to one of
`S³`. -/
theorem extend_sphere : TrefoilR3.owed_extend_sphere := by
  intro ψ
  refine ⟨sphereHomeo.symm.trans ((extOnePoint ψ).trans sphereHomeo), fun x => ?_⟩
  have h : sphereHomeo.symm (sig x) = (x : OnePoint ℝ³) := by
    rw [Homeomorph.symm_apply_eq, sphereHomeo_coe]
  simp only [Homeomorph.trans_apply, h, extOnePoint_coe, sphereHomeo_coe]

end TrefoilR3.SphereExtend
