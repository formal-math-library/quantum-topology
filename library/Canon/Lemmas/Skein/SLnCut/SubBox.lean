/-
Sub-boxes of the standard half-box at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.Wall.HalfPlaneSqueeze
import Canon.Lemmas.Skein.Wall.ChartStretch

/-!
# Sub-boxes of the standard half-box

An affine map with positive diagonal linear part which keeps the wall carries the standard
half-box to a smaller one at the wall; a chart at a wall composed with it is again one.

## Main definitions

* `Skein.WallTangle.SubBox`: the data of the map; `Skein.WallTangle.SubBox.map`: the map.

## Main results

* `Skein.WallTangle.SubBox.isOrientedHalfDisc`, `isHeightChange`: the composed chart.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

/-- A sub-box: the scales across the wall, along it and of the heights, with the position and the
height of its centre. -/
structure SubBox where
  /-- The scale across the wall. -/
  lam : ℝ
  /-- The scale along the wall. -/
  mu : ℝ
  /-- The scale of the heights. -/
  nu : ℝ
  /-- The position of the centre. -/
  y₀ : ℝ
  /-- The height of the centre. -/
  h₀ : ℝ
  lam_pos : 0 < lam
  mu_pos : 0 < mu
  nu_pos : 0 < nu
  lam_lt : lam < 1
  mu_le : |y₀| + 3 * mu ≤ 3
  nu_le : |h₀| + 3 * nu ≤ 3

namespace SubBox

variable (B : SubBox)

/-- The affine map of the sub-box in coordinates. -/
def toModel (x : ModelVec) : ModelVec :=
  (!₂[B.lam * x.1 0, B.y₀ + B.mu * x.1 1], B.h₀ + B.nu * x.2)

/-- The affine map of the plane. -/
def toPlane (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[B.lam * x 0, B.y₀ + B.mu * x 1]

/-- The affine map of the half-plane. -/
def toHalf (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨B.toPlane x.1, by simpa [toPlane] using mul_nonneg B.lam_pos.le x.2⟩

/-- The affine change of heights. -/
def toHeight (h : ℝ) : ℝ :=
  B.h₀ + B.nu * h

/-- The map of the thickened half-plane. -/
def map : EuclideanHalfSpace 2 × ℝ → EuclideanHalfSpace 2 × ℝ :=
  Prod.map B.toHalf B.toHeight

/-- The map acts on model points through its linear model. -/
theorem map_modelPoint {x : ModelVec} (hx : 0 ≤ x.1 0) :
    B.map (modelPoint x) = modelPoint (B.toModel x) := by
  have h1 : (modelPoint x).1.1 = x.1 := congrArg Prod.fst (coe_modelPoint hx)
  refine Prod.ext (Subtype.ext ?_) rfl
  have h2 : 0 ≤ (B.toModel x).1 0 := by
    simpa [toModel] using mul_nonneg B.lam_pos.le hx
  rw [show (modelPoint (B.toModel x)).1.1 = (B.toModel x).1 from
    congrArg Prod.fst (coe_modelPoint h2)]
  show B.toPlane (modelPoint x).1.1 = _
  rw [h1]
  rfl

/-- The standard half-ball goes into the standard half-box. -/
theorem image_standardHalfBall_subset :
    B.map '' standardHalfBall ⊆ modelPoint '' {x | (∀ l, |x.1 l| ≤ 3) ∧ |x.2| ≤ 3 ∧
      0 ≤ x.1 0 ∧ x.1 0 < 3} := by
  rintro _ ⟨p, ⟨hp, hh⟩, rfl⟩
  have h0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  refine ⟨B.toModel (p.1.1, p.2), ⟨fun l => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have hl := hp l
    fin_cases l
    · show |B.lam * p.1.1 0| ≤ 3
      rw [abs_mul, abs_of_pos B.lam_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) B.lam_lt.le).trans hl
    · show |B.y₀ + B.mu * p.1.1 1| ≤ 3
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos B.mu_pos]
      have := mul_le_mul_of_nonneg_left (hp 1) B.mu_pos.le
      linarith [B.mu_le]
  · show |B.h₀ + B.nu * p.2| ≤ 3
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos B.nu_pos]
    have := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hh.1, hh.2⟩ : |p.2| ≤ 3) B.nu_pos.le
    linarith [B.nu_le]
  · exact mul_nonneg B.lam_pos.le h0
  · show B.lam * p.1.1 0 < 3
    have := le_of_abs_le (hp 0)
    nlinarith [B.lam_lt, B.lam_pos]
  · rw [← B.map_modelPoint (x := (p.1.1, p.2)) h0, modelPoint_coe]

/-- The planar part of the map is smooth. -/
theorem contDiff_toPlane : ContDiff ℝ ∞ B.toPlane := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_euclidean.1 contDiff_id 0)
  · exact contDiff_const.add (contDiff_const.mul (contDiff_euclidean.1 contDiff_id 1))

/-- The planar part preserves orientation. -/
theorem det_fderiv_toPlane_pos (z : EuclideanSpace ℝ (Fin 2)) :
    0 < LinearMap.det (fderiv ℝ B.toPlane z :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => !₂[B.lam * x 0, B.mu * x 1]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun a x => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have h : B.toPlane = fun x => L x + !₂[0, B.y₀] := by
    funext x
    ext i
    fin_cases i <;> simp [L, toPlane, add_comm]
  rw [h, (L.hasFDerivAt.add_const _).fderiv, HalfPlaneBoundary.det_eq]
  simpa [L] using mul_pos B.lam_pos B.mu_pos

/-- The map of the half plane agrees with the planar part. -/
theorem model_toHalf {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Set.range (𝓡∂ 2)) :
    (𝓡∂ 2) (B.toHalf ((𝓡∂ 2).symm y)) = B.toPlane y := by
  obtain ⟨x, rfl⟩ := hy
  rw [(𝓡∂ 2).left_inv]
  rfl

/-- The map of the half plane is smooth. -/
theorem contMDiff_toHalf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ B.toHalf := by
  rw [Manifold.contMDiff_modelSpace_iff]
  exact B.contDiff_toPlane.contDiffOn.congr fun y hy => B.model_toHalf hy

/-- The map of the half-box is smooth. -/
theorem contMDiff_map :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ B.map :=
  B.contMDiff_toHalf.prodMap
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)

/-- Composing a height change with the height part gives a height change. -/
theorem isHeightChange {f : ℝ → ℝ} (hf : IsHeightChange f) : IsHeightChange (f ∘ B.toHeight) := by
  have hd : ∀ h, HasDerivAt B.toHeight B.nu h := fun h =>
    (((hasDerivAt_id h).const_mul B.nu).const_add B.h₀).congr_deriv (mul_one _)
  refine ⟨hf.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun h => ?_⟩
  rw [((hf.1.differentiable (by simp) _).hasDerivAt.comp h (hd h)).deriv]
  exact mul_pos (hf.2 _) B.nu_pos

/-- The map of the half plane is injective. -/
theorem toHalf_injective : Function.Injective B.toHalf := by
  intro x y h
  have h' : B.toPlane x.1 = B.toPlane y.1 := congrArg Subtype.val h
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · simpa [toPlane, B.lam_pos.ne'] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  · simpa [toPlane, B.mu_pos.ne'] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S}

omit [FiniteDimensional ℝ E] in
/-- An oriented half-disc composed with the map is one. -/
theorem isOrientedHalfDisc (hψ : IsOrientedHalfDisc o ψ) :
    IsOrientedHalfDisc o (ψ ∘ B.toHalf) := by
  obtain ⟨h1, h2, h3, h4⟩ := hψ
  have hp : halfPlaneOrientation.Preserves halfPlaneOrientation B.toHalf :=
    (Manifold.Orientation.preserves_ofModel_iff _ B.contMDiff_toHalf.continuous
      (B.contDiff_toPlane.differentiable (by simp)) fun _ hy => B.model_toHalf hy).2
      fun _ => B.det_fderiv_toPlane_pos _
  refine ⟨h1.comp B.contMDiff_toHalf, fun x => (h2 _).comp (hp x)
    (h1.mdifferentiableAt (by simp)) (B.contMDiff_toHalf.mdifferentiableAt (by simp)), ?_,
    fun x => ?_⟩
  · refine h3.comp B.toHalf_injective.injOn fun x hx => fun l => ?_
    obtain ⟨v, ⟨hl, -, hv0, -⟩, hv⟩ :=
      B.image_standardHalfBall_subset ⟨(x, 0), ⟨hx, by norm_num⟩, rfl⟩
    rw [← show v.1 = (B.toHalf x).1 from (congrArg Prod.fst (coe_modelPoint hv0)).symm.trans
      (congrArg (fun p : EuclideanHalfSpace 2 × ℝ => p.1.1) hv)]
    exact hl l
  · rw [Function.comp_apply, h4]
    show B.lam * x.1 0 = 0 ↔ _
    simp [B.lam_pos.ne']

end SubBox

end WallTangle

end Skein
