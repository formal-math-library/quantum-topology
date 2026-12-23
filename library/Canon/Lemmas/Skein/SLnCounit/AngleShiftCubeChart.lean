/-
The cube of the pictures at one vertex.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShiftCubeFigures
import Canon.Lemmas.Skein.SLnCounit.AngleShiftDeform

/-!
# The cube about a vertex

A cube of the size `η²` about a vertex, with its second and third coordinates along the plane seen
along the framing, carries the figure of a picture to the part of the resolved drawing with that
picture that lies in it.

## Main definitions

* `Skein.SLnCounit.vertexCube`: the map of the cube.
* `Skein.SLnCounit.legCurve`: a leg of a picture in space, by the time of the picture.

## Main results

* `Skein.SLnCounit.map_planeRibbon`: the image of a ribbon of the picture.
* `Skein.SLnCounit.BentFits.vertexCube_mem`: the cube lies in the ball of the vertex.
-/

open CategoryTheory Set Filter RibbonGraphB Metric
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {n : ℕ} [NeZero n] {N : Net n}

/-- The cube of the pictures at the vertex `c`: the point `(a, b, t)` has the coordinates
`η² (b - 5/8)` and `η² (t - 7/10)` in the plane of the vertex and `η² (a - 1/2)` along the
framing. -/
def vertexCube (D : Drawing N) (C : Choice N) (η : ℝ) (c : Fin N.vertices) (w : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
    (η ^ 2 * (w.2.1 - 5 / 8), η ^ 2 * (w.2.2 - 7 / 10), η ^ 2 * (w.1 - 1 / 2))

/-- The leg `x` of a picture in space, by the time of the picture. -/
def legCurve (D : Drawing N) (C : Choice N) (η : ℝ) (c : Fin N.vertices) (P : LegPicture n)
    (x : N.legs c) (τ : ℝ) : ℝ × ℝ × ℝ :=
  chartPoint (vertexPos D c) (C.up c) (vertexFrame D c)
    (η ^ 2 * (P.curve ((C.legOrder c).symm x) τ).1, η ^ 2 * (P.curve ((C.legOrder c).symm x) τ).2,
      legLift D C c x.1 * (η ^ 2 / legSpeed D C c x.1 * (τ * smoothStep 5 6 τ)))

variable {D : Drawing N} {C : Choice N} {η : ℝ} {c : Fin N.vertices} {P : LegPicture n}

/-- The cube at a point of a picture. -/
theorem vertexCube_cubePoint (p : ℝ × ℝ) :
    vertexCube D C η c (cubePoint p) =
      chartPoint (vertexPos D c) (C.up c) (vertexFrame D c) (η ^ 2 * p.1, η ^ 2 * p.2, 0) := by
  simp [vertexCube, cubePoint]

/-- The map of the cube is smooth. -/
theorem contDiff_vertexCube : ContDiff ℝ ∞ (vertexCube D C η c) := by
  unfold vertexCube chartPoint
  fun_prop

/-- The derivative of the map of the cube. -/
theorem fderiv_vertexCube (w d : ℝ × ℝ × ℝ) :
    fderiv ℝ (vertexCube D C η c) w d =
      chartPoint 0 (C.up c) (vertexFrame D c) (η ^ 2 * d.2.1, η ^ 2 * d.2.2, η ^ 2 * d.1) := by
  set A : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  set B : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set T : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (η ^ 2 • B).smulRight (cross (C.up c) (vertexFrame D c)) + (η ^ 2 • T).smulRight (C.up c) +
      (η ^ 2 • A).smulRight (vertexFrame D c)
  have e : vertexCube D C η c = fun w => vertexCube D C η c 0 + L w := funext fun w => by
    simp [vertexCube, chartPoint, L, A, B, T]
    module
  rw [e, fderiv_const_add, L.fderiv]
  simp [L, A, B, T, chartPoint]

/-- A piece of a leg is the leg at the time of the picture. -/
theorem bentPiece_eq_legCurve (x : N.legs c) (u : ℝ) :
    bentPiece D C η c P 1 x.1 u = legCurve D C η c P x
      (legTime η (legSpeed D C c x.1) (P.start ((C.legOrder c).symm x)) u) := by
  rw [bentPiece_of_attach x.2]
  simp [LegPicture.leg, legCurve, legRise]

/-- A leg is differentiable. -/
theorem differentiable_legCurve {θ : Fin n → ℝ} (hP : P.IsGood θ) (x : N.legs c) :
    Differentiable ℝ (legCurve D C η c P x) := by
  have h1 : Differentiable ℝ (P.curve ((C.legOrder c).symm x)) :=
    (hP.curve_contDiff _).differentiable (by simp)
  have h2 : Differentiable ℝ (smoothStep 5 6) := (contDiff_smoothStep 5 6).differentiable (by simp)
  unfold legCurve chartPoint
  fun_prop

/-- The velocity of a piece of a leg. -/
theorem deriv_bentPiece {θ : Fin n → ℝ} (hP : P.IsGood θ) (x : N.legs c) (u : ℝ) :
    deriv (bentPiece D C η c P 1 x.1) u =
      (legSpeed D C c x.1 / η ^ 2 -
          P.start ((C.legOrder c).symm x) * deriv (smoothStep 0 η) u) •
        deriv (legCurve D C η c P x)
          (legTime η (legSpeed D C c x.1) (P.start ((C.legOrder c).symm x)) u) := by
  rw [funext (bentPiece_eq_legCurve x)]
  exact ((differentiable_legCurve hP x _).hasDerivAt.scomp u
    (hasDerivAt_legTime η _ _ u)).deriv

/-- Curves that agree near the times of the parameters, framed by positive multiples of the same
vectors, have the same figures. -/
theorem curveFigureOn_congr_eventually {K : Type*} [Category K] {I : Set ℝ}
    {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ} {l : ℝ} (hl : 0 < l) (hγ : ∀ s ∈ I, γ =ᶠ[𝓝 s] γ')
    (hν : ∀ s ∈ I, ν s = l • ν' s) (σ : ℝ) (X : K) :
    curveFigureOn I γ ν σ X = curveFigureOn I γ' ν' σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨s, hs, a, ha, b * l, mul_pos hb hl, e, by
      rw [(hγ s hs).self_of_nhds, (hγ s hs).deriv_eq, hν s hs, smul_smul]⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨s, hs, a, ha, b / l, div_pos hb hl, e, by
      rw [(hγ s hs).self_of_nhds, (hγ s hs).deriv_eq, hν s hs, smul_smul,
        div_mul_cancel₀ b hl.ne']⟩

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The image of a ribbon of a picture in the cube.** -/
theorem map_planeRibbon (hη : 0 < η) {θ : Fin n → ℝ} (hP : P.IsGood θ) (x : N.legs c) (σ : ℝ) :
    (planeRibbon v (Icc (P.start ((C.legOrder c).symm x)) (17 / 10))
        (fun s => P.curve ((C.legOrder c).symm x) s + (5 / 8, 7 / 10)) σ :
          Figure (VectorCat R n v)).map (vertexCube D C η c) =
      curveFigureOn (Icc (P.start ((C.legOrder c).symm x)) (17 / 10)) (legCurve D C η c P x)
        (fun _ => vertexFrame D c) σ (colour v) := by
  have hd : Differentiable ℝ
      fun s => P.curve ((C.legOrder c).symm x) s + ((5 / 8, 7 / 10) : ℝ × ℝ) :=
    ((hP.curve_contDiff _).differentiable (by simp)).add_const _
  rw [planeRibbon, curveFigureOn_map (contDiff_vertexCube.differentiable (by simp))
    ((differentiable_const _).prodMk hd)]
  refine curveFigureOn_congr_eventually (pow_pos hη 2) (fun s hs => ?_) (fun s _ => ?_) σ _
  · filter_upwards [eventually_lt_nhds (show s < 5 by linarith [hs.2])] with t ht
    show vertexCube D C η c (cubePoint (P.curve ((C.legOrder c).symm x) t)) = _
    rw [vertexCube_cubePoint, legCurve,
      smoothStep_of_le (show (5 : ℝ) < 6 by norm_num) ht.le]
    simp
  · rw [fderiv_vertexCube]
    simp [chartPoint]

namespace BentFits

variable {δ : ℝ} {r : Fin N.vertices → ℝ} (h : BentFits D C η c δ r)
include h

/-- The map of the cube is injective. -/
theorem vertexCube_injective : Function.Injective (vertexCube D C η c) := by
  intro w w' e
  have e := chartPoint_injective (h.fits.cross_vertex_ne_zero c) _ e
  have h0 := (pow_pos h.fits.pos 2).ne'
  simp only [Prod.mk.injEq, mul_right_inj' h0, sub_left_inj] at e
  exact Prod.ext e.2.2 (Prod.ext e.1 e.2.1)

/-- The map of the cube keeps the orientation. -/
theorem det_vertexCube (w : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (vertexCube D C η c) w (1, 0, 0))
      (fderiv ℝ (vertexCube D C η c) w (0, 1, 0))
      (fderiv ℝ (vertexCube D C η c) w (0, 0, 1)) := by
  have hdet := mul_pos (pow_pos h.fits.pos 6) (det3_cross_pos (h.fits.cross_vertex_ne_zero c))
  simp only [fderiv_vertexCube, chartPoint, det3, mul_one, mul_zero, zero_smul, add_zero,
    zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
  linarith

/-- The cube lies in the ball of the vertex. -/
theorem vertexCube_mem {w : ℝ × ℝ × ℝ} (hw : w ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    vertexCube D C η c w ∈ closedBall (vertexPos D c) (r c) := by
  set x := (N.legEquiv c 0)
  have hη := h.fits.pos
  have h1 := (h.scale _ x.2).le_one
  have h3 := (h.scale _ x.2).speed_pos
  obtain ⟨⟨a0, b0, t0⟩, a1, b1, t1⟩ := hw
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a0 b0 t0 a1 b1 t1
  refine chartPoint_mem_closedBall ?_ (h.room _ x.2)
  have habs : ∀ y, |y| ≤ 1 → |η ^ 2 * y| ≤
      (5 + legSpeed D C c x.1 + 2 * |legLift D C c x.1|) * η := by
    intro y hy
    rw [abs_mul, abs_of_nonneg (sq_nonneg η)]
    refine (mul_le_of_le_one_right (sq_nonneg η) hy).trans ?_
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right ?_ hη.le
    linarith [abs_nonneg (legLift D C c x.1)]
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact max_le (habs _ (abs_le.2 ⟨by linarith, by linarith⟩))
    (max_le (habs _ (abs_le.2 ⟨by linarith, by linarith⟩))
      (habs _ (abs_le.2 ⟨by linarith, by linarith⟩)))

/-- A point of a leg in the cube is a point of the picture in the square. -/
theorem curve_mem_of_legCurve_mem {x : N.legs c} {τ : ℝ}
    (hm : legCurve D C η c P x τ ∈ vertexCube D C η c '' Icc 0 1) :
    P.curve ((C.legOrder c).symm x) τ + (5 / 8, 7 / 10) ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨w, hw, e⟩ := hm
  have e := chartPoint_injective (h.fits.cross_vertex_ne_zero c) _ e
  have h0 := (pow_pos h.fits.pos 2).ne'
  simp only [Prod.mk.injEq, mul_right_inj' h0] at e
  have e' : P.curve ((C.legOrder c).symm x) τ + ((5 / 8, 7 / 10) : ℝ × ℝ) = w.2 :=
    Prod.ext (by simp [← e.1]) (by simp [← e.2.1])
  rw [e']
  exact ⟨hw.1.2, hw.2.2⟩

end BentFits

end Skein.SLnCounit

end
