/-
The chart of the dented thickened surface around a strand which crosses a thin pillar.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.Turn
import Canon.Lemmas.Skein.Relative.CocorePush.Pillar
import Canon.Lemmas.Skein.Relative.IsoGeneric
import Canon.Lemmas.Skein.Fibred.Charts

/-!
# The chart around a strand in crossing position

Let `D` be a smooth embedding of the plane in a surface `F`, let `c` be a point of the plane,
`e` a unit vector, `ρ > 0` a scale and `τ` a smooth height function with values in `(3/4, 1)`.
The map

`strandChart D c e ρ τ (X, Y, Z) = (D (c + 2ρX e + 2ρY turn e), height)`

of `ℝ³` to the thickened surface `F × [0, 1]`, whose height is `τ` of the point of the plane
for `Z = 0` and runs through `(3/4, 1)` with `Z`, is an injective local diffeomorphism.  In it
the standard cylinder is the pillar over the disc of radius `ρ` about `c`, the vertical lines
are the lines over the points of the plane, and a set in crossing position
(`Skein.Dent.IsCrossingPosition`) with the height function `τ` is the straight flat strip
`Skein.slideStrip 0`.

## Main definitions

* `Skein.Dent.strandPlane`, `Skein.Dent.strandLevel`, `Skein.Dent.strandChart`: the chart.

## Main results

* `Skein.Dent.contMDiff_strandChart`, `Skein.Dent.injective_strandChart`,
  `Skein.Dent.bijective_mfderiv_strandChart`: the chart is an injective local diffeomorphism.
* `Skein.Dent.strandChart_mem_pillar_iff`, `Skein.Dent.strandChart_mem_dented_sdiff_pillar`,
  `Skein.Dent.strandChart_mem_interior_dented`: the pillar in the chart.
* `Skein.Dent.inter_image_strandChart`, `Skein.Dent.inter_image_strandChart_centre`: a set in
  crossing position and its centre lines in the chart.
-/

open Set Function

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Skein

namespace Dent

variable {F : Type*} {D : EuclideanSpace ℝ (Fin 2) → F} {c e : EuclideanSpace ℝ (Fin 2)}
  {ρ : ℝ} {τ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-! ### The plane coordinates -/

/-- The point of the plane with the coordinates `(2ρ p₀, 2ρ p₁)` in the frame `e`, `turn e`
at `c`. -/
def strandPlane (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  c + (2 * ρ * p 0) • e + (2 * ρ * p 1) • turn e

/-- The point of the plane depends smoothly on the coordinates. -/
theorem contDiff_strandPlane (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    ContDiff ℝ ∞ (strandPlane c e ρ) := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  unfold strandPlane
  exact (contDiff_const.add ((contDiff_const.mul (hk 0)).smul contDiff_const)).add
    ((contDiff_const.mul (hk 1)).smul contDiff_const)

/-- The first coordinate of a point of the plane in the frame of the chart. -/
theorem inner_strandPlane_sub (he : ‖e‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪strandPlane c e ρ p - c, e⟫ = 2 * ρ * p 0 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  unfold strandPlane
  rw [add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_turn_left, hee]
  ring

/-- The second coordinate of a point of the plane in the frame of the chart. -/
theorem inner_strandPlane_sub_turn (he : ‖e‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ⟪strandPlane c e ρ p - c, turn e⟫ = 2 * ρ * p 1 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  unfold strandPlane
  rw [add_assoc, add_sub_cancel_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_turn, inner_turn_turn, hee]
  ring

/-- The distance of a point of the plane from the centre of the chart. -/
theorem norm_strandPlane_sub (he : ‖e‖ = 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖strandPlane c e ρ p - c‖ ^ 2 = (2 * ρ) ^ 2 * (p 0 * p 0 + p 1 * p 1) := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h := inner_self_smul_eq e (strandPlane c e ρ p - c)
  rw [hee, one_smul, inner_strandPlane_sub he, inner_strandPlane_sub_turn he] at h
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [h]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm _ e,
    real_inner_comm _ (turn e), inner_strandPlane_sub he, inner_strandPlane_sub_turn he]
  ring

/-- Every point of the plane has coordinates in the frame of the chart. -/
theorem strandPlane_of_inner (he : ‖e‖ = 1) (hρ : ρ ≠ 0) (v : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) :
    strandPlane c e ρ !₂[⟪v - c, e⟫ / (2 * ρ), ⟪v - c, turn e⟫ / (2 * ρ), z] = v := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h := inner_self_smul_eq e (v - c)
  rw [hee, one_smul] at h
  unfold strandPlane
  have h0 : (!₂[⟪v - c, e⟫ / (2 * ρ), ⟪v - c, turn e⟫ / (2 * ρ), z] :
      EuclideanSpace ℝ (Fin 3)) 0 = ⟪v - c, e⟫ / (2 * ρ) := rfl
  have h1 : (!₂[⟪v - c, e⟫ / (2 * ρ), ⟪v - c, turn e⟫ / (2 * ρ), z] :
      EuclideanSpace ℝ (Fin 3)) 1 = ⟪v - c, turn e⟫ / (2 * ρ) := rfl
  rw [h0, h1, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hρ),
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hρ), add_assoc, ← h, add_sub_cancel]

/-- The point of the plane with coordinates in the frame `-e`, `turn (-e)` is the point with the
opposite coordinates in the frame `e`, `turn e`. -/
theorem strandPlane_neg (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    strandPlane c (-e) ρ p = strandPlane c e ρ !₂[-p 0, -p 1, p 2] := by
  have h0 : (!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0 = -p 0 := rfl
  have h1 : (!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1 = -p 1 := rfl
  have ht : turn (-e) = -turn e := by
    have := turn_smul (-1) e
    rwa [neg_one_smul, neg_one_smul] at this
  unfold strandPlane
  rw [h0, h1, ht, smul_neg, smul_neg, mul_neg, mul_neg, neg_smul, neg_smul]

/-! ### The heights -/

/-- The level `(7 + z / √(1 + z²)) / 8` of the unit interval at the coordinate `z`: a smooth
increasing map of the line onto the open interval `(3/4, 1)`. -/
def strandLevel (z : ℝ) : unitInterval :=
  ⟨(7 + OpenPartialHomeomorph.univUnitBall z) / 8, by
    have h : (OpenPartialHomeomorph.univUnitBall z : ℝ) ∈ Metric.ball (0 : ℝ) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
    constructor <;> linarith [h.1, h.2]⟩

/-- The value of the level at the coordinate `z`. -/
theorem coe_strandLevel (z : ℝ) :
    (strandLevel z : ℝ) = (7 + OpenPartialHomeomorph.univUnitBall z) / 8 :=
  rfl

/-- The levels of the chart lie strictly between `3/4` and `1`. -/
theorem strandLevel_mem_Ioo (z : ℝ) : (strandLevel z : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := by
  have h : (OpenPartialHomeomorph.univUnitBall z : ℝ) ∈ Metric.ball (0 : ℝ) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
  rw [coe_strandLevel]
  constructor <;> linarith [h.1, h.2]

/-- The coordinate of a level of the unit interval: the inverse of `Skein.Dent.strandLevel` on
the open interval `(3/4, 1)`. -/
def strandCoord (t : unitInterval) : ℝ :=
  OpenPartialHomeomorph.univUnitBall.symm (8 * (t : ℝ) - 7)

/-- The coordinate of the level of a coordinate is that coordinate. -/
theorem strandCoord_strandLevel (z : ℝ) : strandCoord (strandLevel z) = z := by
  unfold strandCoord
  rw [coe_strandLevel, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0), add_sub_cancel_left]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z)

/-- Different coordinates have different levels. -/
theorem injective_strandLevel : Injective strandLevel :=
  LeftInverse.injective strandCoord_strandLevel

/-- The levels depend smoothly on the coordinate. -/
theorem contMDiff_strandLevel : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ strandLevel := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => (7 + (OpenPartialHomeomorph.univUnitBall z : ℝ)) / 8 :=
    (contDiff_const.add OpenPartialHomeomorph.contDiff_univUnitBall).div_const 8
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨h1.continuous.subtype_mk _, h1.contMDiff⟩

/-- The coordinate depends smoothly on the level, at the levels of the chart. -/
theorem contMDiffAt_strandCoord (z : ℝ) :
    ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ strandCoord (strandLevel z) := by
  have hmem : 8 * (strandLevel z : ℝ) - 7 ∈ Metric.ball (0 : ℝ) 1 := by
    have h := strandLevel_mem_Ioo z
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [h.1, h.2]
  have h1 : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univUnitBall.symm : ℝ → ℝ)
      (8 * (strandLevel z : ℝ) - 7) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => 8 * s - 7) (strandLevel z : ℝ) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (OpenPartialHomeomorph.univUnitBall.symm (8 * s - 7) : ℝ))
      (strandLevel z : ℝ) :=
    (h1.comp (strandLevel z : ℝ) h2).contMDiffAt
  exact h3.comp (strandLevel z) contMDiff_subtypeVal_Icc.contMDiffAt

/-- The coordinate of the height `τ v`, for a height function `τ` with values in `(3/4, 1)`. -/
def strandHeight (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  OpenPartialHomeomorph.univUnitBall.symm (8 * τ v - 7)

/-- The coordinate of the height `τ v` depends smoothly on `v`. -/
theorem contDiff_strandHeight (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) :
    ContDiff ℝ ∞ (strandHeight τ) := by
  have hmem : ∀ v, 8 * τ v - 7 ∈ Metric.ball (0 : ℝ) 1 := fun v => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hτ1 v).1, (hτ1 v).2]
  exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp_contDiff
    ((contDiff_const.mul hτ).sub contDiff_const) hmem

/-- The level of the coordinate of the height `τ v` is `τ v`. -/
theorem coe_strandLevel_strandHeight (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 2)) : (strandLevel (strandHeight τ v) : ℝ) = τ v := by
  have hmem : 8 * τ v - 7 ∈ (OpenPartialHomeomorph.univUnitBall (E := ℝ)).target := by
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(hτ1 v).1, (hτ1 v).2]
  rw [coe_strandLevel]
  unfold strandHeight
  rw [OpenPartialHomeomorph.univUnitBall.right_inv hmem]
  ring

/-! ### The chart -/

/-- The chart around a strand in crossing position: the point `(X, Y, Z)` of `ℝ³` goes to the
point of the thickened surface over `D (c + 2ρX e + 2ρY turn e)` whose height has the
coordinate `Z` above the coordinate of the height `τ`. -/
def strandChart (D : EuclideanSpace ℝ (Fin 2) → F) (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : F × unitInterval :=
  (D (strandPlane c e ρ p), strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2))

/-- A left inverse of the chart. -/
def strandChartInv (D : EuclideanSpace ℝ (Fin 2) → F) (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (τ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : F × unitInterval) : EuclideanSpace ℝ (Fin 3) :=
  (⟪invFun D x.1 - c, e⟫ / (2 * ρ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (⟪invFun D x.1 - c, turn e⟫ / (2 * ρ)) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
    (strandCoord x.2 - strandHeight τ (invFun D x.1)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

/-- The left inverse recovers the coordinates of the points of the chart. -/
theorem strandChartInv_strandChart (hD : Injective D) (he : ‖e‖ = 1) (hρ : ρ ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    strandChartInv D c e ρ τ (strandChart D c e ρ τ p) = p := by
  have hinv : invFun D (D (strandPlane c e ρ p)) = strandPlane c e ρ p :=
    leftInverse_invFun hD _
  have h2ρ : (2 * ρ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hρ
  unfold strandChartInv strandChart
  simp only [hinv, inner_strandPlane_sub he, inner_strandPlane_sub_turn he,
    strandCoord_strandLevel, add_sub_cancel_left]
  ext k
  fin_cases k <;> simp [mul_div_cancel_left₀ _ h2ρ]

/-- The chart is injective. -/
theorem injective_strandChart (hD : Injective D) (he : ‖e‖ = 1) (hρ : ρ ≠ 0) :
    Injective (strandChart D c e ρ τ) :=
  LeftInverse.injective (strandChartInv_strandChart hD he hρ)

/-! ### Smoothness -/

section Smooth

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace F] [ChartedSpace H' F]

/-- The chart is smooth. -/
theorem contMDiff_strandChart
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ (strandChart D c e ρ τ) := by
  have hk2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (hD.contMDiff.comp (contDiff_strandPlane c e ρ).contMDiff).prodMk
    (contMDiff_strandLevel.comp
      (((contDiff_strandHeight hτ hτ1).comp (contDiff_strandPlane c e ρ)).add hk2).contMDiff)

/-- The left inverse of the chart is smooth at the points of the image of the chart. -/
theorem contMDiffAt_strandChartInv (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) (p : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (strandChartInv D c e ρ τ)
      (strandChart D c e ρ τ p) := by
  have hopen := isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hinv : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun x : F × unitInterval => invFun D x.1) (strandChart D c e ρ τ p) := by
    have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (invFun D)
        (D (strandPlane c e ρ p)) :=
      (Dent.contMDiffOn_invFun hJ hD).contMDiffAt
        (hopen.isOpen_range.mem_nhds (mem_range_self _))
    exact h1.comp (strandChart D c e ρ τ p) (contMDiffAt_fst (I := J) (J := 𝓡∂ 1))
  have ha : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => ⟪w - c, e⟫ / (2 * ρ) :=
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).div_const _
  have hb : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => ⟪w - c, turn e⟫ / (2 * ρ) :=
    ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).div_const _
  have hc : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun x : F × unitInterval => strandCoord x.2) (strandChart D c e ρ τ p) :=
    ContMDiffAt.comp (g := strandCoord) (f := Prod.snd) (strandChart D c e ρ τ p)
      (contMDiffAt_strandCoord _) (contMDiffAt_snd (I := J) (J := 𝓡∂ 1))
  have hh : ContMDiffAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun x : F × unitInterval => strandHeight τ (invFun D x.1)) (strandChart D c e ρ τ p) :=
    (contDiff_strandHeight hτ hτ1).contMDiff.contMDiffAt.comp _ hinv
  exact (((ha.contMDiff.contMDiffAt.comp _ hinv).smul contMDiffAt_const).add
    ((hb.contMDiff.contMDiffAt.comp _ hinv).smul contMDiffAt_const)).add
    ((hc.sub hh).smul contMDiffAt_const)

/-- The differentials of the chart are bijective. -/
theorem bijective_mfderiv_strandChart (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (he : ‖e‖ = 1)
    (hρ : ρ ≠ 0) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1))
      (strandChart D c e ρ τ) p) := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  refine Fibred.bijective_mfderiv_of_leftInverse ?_
    ((contMDiff_strandChart hD c e ρ hτ hτ1).mdifferentiableAt (by simp))
    ((contMDiffAt_strandChartInv hJ hD c e ρ hτ hτ1 p).mdifferentiableAt (by simp))
    (strandChartInv_strandChart hD.isEmbedding.injective he hρ)
  rw [Module.finrank_prod, hJ]
  simp

end Smooth

/-! ### The pillar and the cocores in the chart -/

section Pillar

/-- The points of the standard ball lie over the disc of radius `9ρ` about `c`. -/
theorem norm_strandPlane_sub_le (he : ‖e‖ = 1) (hρ : 0 < ρ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) : ‖strandPlane c e ρ p - c‖ ≤ 9 * ρ := by
  have h := norm_strandPlane_sub (c := c) (ρ := ρ) he p
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have hq0 : p 0 * p 0 ≤ 9 := by nlinarith [h0.1, h0.2]
  have hq1 : p 1 * p 1 ≤ 9 := by nlinarith [h1.1, h1.2]
  have h2 : ‖strandPlane c e ρ p - c‖ ^ 2 ≤ (9 * ρ) ^ 2 := by
    rw [h]
    nlinarith [mul_nonneg (sq_nonneg ρ) (by linarith : 0 ≤ 18 - (p 0 * p 0 + p 1 * p 1))]
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- The points of the standard ball lie over the open unit disc. -/
theorem strandPlane_mem_ball (he : ‖e‖ = 1) (hρ : 0 < ρ) (hcρ : ‖c‖ + 9 * ρ < 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    strandPlane c e ρ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [mem_ball_zero_iff]
  have h1 := norm_strandPlane_sub_le (c := c) he hρ hp
  have h2 := norm_add_le (strandPlane c e ρ p - c) c
  rw [sub_add_cancel] at h2
  linarith

/-- In the chart the pillar over the disc of radius `ρ` about `c` is the standard cylinder. -/
theorem strandChart_mem_pillar_iff (hD : Injective D) (he : ‖e‖ = 1) (hρ : 0 < ρ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    strandChart D c e ρ τ p ∈ pillar D c ρ ↔ p ∈ standardCylinder := by
  have h := norm_strandPlane_sub (c := c) (ρ := ρ) he p
  have hlev := (strandLevel_mem_Ioo (strandHeight τ (strandPlane c e ρ p) + p 2)).1.le
  have hiff : strandChart D c e ρ τ p ∈ pillar D c ρ ↔ ‖strandPlane c e ρ p - c‖ ≤ ρ := by
    constructor
    · rintro ⟨⟨v, hv, hvp⟩, -⟩
      rw [← hD hvp, ← dist_eq_norm]
      exact hv
    · intro hle
      exact ⟨⟨_, by rwa [Metric.mem_closedBall, dist_eq_norm], rfl⟩, hlev⟩
  rw [hiff]
  constructor
  · intro hle
    have h2 : ‖strandPlane c e ρ p - c‖ ^ 2 ≤ ρ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [h] at h2
    change p 0 * p 0 + p 1 * p 1 ≤ 1 / 4
    nlinarith [mul_pos hρ hρ]
  · intro hp
    have hp' : p 0 * p 0 + p 1 * p 1 ≤ 1 / 4 := hp
    have h2 : ‖strandPlane c e ρ p - c‖ ^ 2 ≤ ρ ^ 2 := by
      rw [h]
      nlinarith [mul_pos hρ hρ]
    exact abs_le_of_sq_le_sq' h2 hρ.le |>.2

/-- The chart meets the cocore over a point `q` exactly in the vertical line over `q`. -/
theorem strandChart_mem_cocore_iff (hD : Injective D) (p : EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 2)) :
    strandChart D c e ρ τ p ∈ cocore D q ↔ strandPlane c e ρ p = q :=
  ⟨fun h => hD h.1, fun h =>
    ⟨congrArg D h, (strandLevel_mem_Ioo (strandHeight τ (strandPlane c e ρ p) + p 2)).1.le⟩⟩

/-- The part of the standard ball outside the standard cylinder goes to the dented thickened
surface outside the pillar. -/
theorem strandChart_mem_dented_sdiff_pillar (hD : Injective D) (he : ‖e‖ = 1) (hρ : 0 < ρ)
    (hcρ : ‖c‖ + 9 * ρ < 1) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall)
    (hpc : p ∉ standardCylinder) : strandChart D c e ρ τ p ∈ dented D \ pillar D c ρ :=
  ⟨Or.inr ⟨⟨_, Metric.ball_subset_closedBall (strandPlane_mem_ball he hρ hcρ hp), rfl⟩,
    (strandLevel_mem_Ioo _).1.le⟩, fun h => hpc ((strandChart_mem_pillar_iff hD he hρ p).1 h)⟩

variable [TopologicalSpace F]

/-- The image of the standard ball lies in the interior of the dented thickened surface. -/
theorem strandChart_mem_interior_dented (hD : Topology.IsOpenEmbedding D) (he : ‖e‖ = 1)
    (hρ : 0 < ρ) (hcρ : ‖c‖ + 9 * ρ < 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardBall) : strandChart D c e ρ τ p ∈ interior (dented D) := by
  have hopen : IsOpen ((D '' Metric.ball 0 1) ×ˢ {t : unitInterval | 3 / 4 < (t : ℝ)}) :=
    (hD.isOpenMap _ Metric.isOpen_ball).prod
      (isOpen_lt continuous_const continuous_subtype_val)
  refine interior_maximal ?_ hopen
    ⟨⟨_, strandPlane_mem_ball he hρ hcρ hp, rfl⟩, (strandLevel_mem_Ioo _).1⟩
  rintro x ⟨⟨v, hv, hvx⟩, hx⟩
  exact Or.inr ⟨⟨v, Metric.ball_subset_closedBall hv, hvx⟩,
    le_of_lt (show (3 / 4 : ℝ) < (x.2 : ℝ) from hx)⟩

end Pillar

/-! ### A set in crossing position in the chart -/

section Crossing

variable {K : Set (F × unitInterval)}

/-- A set which over the square of the chart is the graph of `τ` over the straight strip is, in
the chart, the straight flat strip. -/
theorem inter_image_strandChart (hρ : 0 < ρ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1)
    (hK : ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      ((D (c + x • e + y • turn e), t) ∈ K ↔
        |y| ≤ ρ / 2 ∧ (t : ℝ) = τ (c + x • e + y • turn e))) :
    K ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' (slideStrip 0 ∩ standardBall) := by
  have hbd : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ standardBall → ∀ k : Fin 3,
      |2 * ρ * p k| ≤ 6 * ρ := by
    intro p hp k
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ)]
    nlinarith [hp k]
  have hiff : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ standardBall →
      (strandChart D c e ρ τ p ∈ K ↔ p ∈ slideStrip 0) := by
    intro p hp
    have h := hK (2 * ρ * p 0) (2 * ρ * p 1)
      (strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2)) (hbd p hp 0) (hbd p hp 1)
    have hy : |2 * ρ * p 1| ≤ ρ / 2 ↔ |p 1| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ)]
      constructor <;> intro h' <;> nlinarith
    have hz : (strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2) : ℝ) =
        τ (strandPlane c e ρ p) ↔ p 2 = 0 := by
      rw [← coe_strandLevel_strandHeight hτ1 (strandPlane c e ρ p)]
      constructor
      · intro h'
        have h2 := injective_strandLevel (Subtype.ext h')
        linarith
      · intro h'
        rw [h', add_zero]
    have hstrip : p ∈ slideStrip 0 ↔ p 2 = 0 ∧ |p 1| ≤ 1 / 4 := by
      change (p 2 = 0 ∧ |p 1 - 0 * plateau (p 0)| ≤ 1 / 4) ↔ _
      rw [zero_mul, sub_zero]
    rw [hstrip, ← hy, ← hz, and_comm]
    exact h
  ext x
  constructor
  · rintro ⟨hxK, p, hp, rfl⟩
    exact ⟨p, ⟨(hiff p hp).1 hxK, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpS, hp⟩, rfl⟩
    exact ⟨(hiff p hp).2 hpS, p, hp, rfl⟩

/-- A set which over the square of the chart is the graph of `τ` over the middle line of the strip
is, in the chart, the first coordinate axis. -/
theorem inter_image_strandChart_centre (hρ : 0 < ρ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1)
    {C : Set (F × unitInterval)}
    (hC : ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      ((D (c + x • e + y • turn e), t) ∈ C ↔
        y = 0 ∧ (t : ℝ) = τ (c + x • e + y • turn e))) :
    C ∩ strandChart D c e ρ τ '' standardBall =
      strandChart D c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall) := by
  have hiff : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ standardBall →
      (strandChart D c e ρ τ p ∈ C ↔ p 2 = 0 ∧ p 1 = 0) := by
    intro p hp
    have hbd : ∀ k : Fin 3, |2 * ρ * p k| ≤ 6 * ρ := fun k => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ρ)]
      nlinarith [hp k]
    refine (hC (2 * ρ * p 0) (2 * ρ * p 1)
      (strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2)) (hbd 0) (hbd 1)).trans ?_
    have hy : 2 * ρ * p 1 = 0 ↔ p 1 = 0 := by simp [hρ.ne']
    rw [hy, and_comm]
    refine and_congr_left fun _ => ?_
    change (strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2) : ℝ) =
      τ (strandPlane c e ρ p) ↔ _
    rw [← coe_strandLevel_strandHeight hτ1 (strandPlane c e ρ p)]
    exact ⟨fun h => by linarith [injective_strandLevel (Subtype.ext h)],
      fun h => by rw [h, add_zero]⟩
  ext x
  constructor
  · rintro ⟨hxC, p, hp, rfl⟩
    exact ⟨p, ⟨(hiff p hp).1 hxC, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpS, hp⟩, rfl⟩
    exact ⟨(hiff p hp).2 hpS, p, hp, rfl⟩

/-- The points of such a set in the pillar lie in the image of the standard ball. -/
theorem mem_image_strandChart_of_mem_pillar (he : ‖e‖ = 1) (hρ : 0 < ρ)
    (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1)
    (hK : ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      ((D (c + x • e + y • turn e), t) ∈ K ↔
        |y| ≤ ρ / 2 ∧ (t : ℝ) = τ (c + x • e + y • turn e)))
    {x : F × unitInterval} (hx : x ∈ K) (hxp : x ∈ pillar D c ρ) :
    x ∈ strandChart D c e ρ τ '' standardBall := by
  obtain ⟨⟨v, hv, hvx⟩, -⟩ := hxp
  rw [Metric.mem_closedBall, dist_eq_norm] at hv
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  -- the coordinates of `v` in the frame of the chart
  have hco : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → |⟪v - c, u⟫ / (2 * ρ)| ≤ 1 / 2 := by
    intro u hu
    have h1 := abs_real_inner_le_norm (v - c) u
    rw [hu, mul_one] at h1
    rw [abs_div, abs_of_pos h2ρ, div_le_iff₀ h2ρ]
    linarith
  set p : EuclideanSpace ℝ (Fin 3) :=
    !₂[⟪v - c, e⟫ / (2 * ρ), ⟪v - c, turn e⟫ / (2 * ρ), 0] with hpdef
  have hpv : strandPlane c e ρ p = v := strandPlane_of_inner he hρ.ne' v 0
  have hp0 : p 0 = ⟪v - c, e⟫ / (2 * ρ) := rfl
  have hp1 : p 1 = ⟪v - c, turn e⟫ / (2 * ρ) := rfl
  have hp2 : p 2 = 0 := rfl
  have hpB : p ∈ standardBall := by
    rw [mem_standardBall_iff, hp0, hp1, hp2, abs_zero]
    exact ⟨(hco e he).trans (by norm_num),
      (hco (turn e) (by rw [norm_turn, he])).trans (by norm_num), by norm_num⟩
  have hmem : (D (c + (2 * ρ * p 0) • e + (2 * ρ * p 1) • turn e), x.2) ∈ K := by
    have : c + (2 * ρ * p 0) • e + (2 * ρ * p 1) • turn e = v := hpv
    rw [this, hvx]
    exact hx
  have hbd : ∀ k : Fin 3, |2 * ρ * p k| ≤ 6 * ρ := by
    intro k
    rw [abs_mul, abs_of_pos h2ρ]
    nlinarith [hpB k]
  have ht := ((hK _ _ _ (hbd 0) (hbd 1)).1 hmem).2
  refine ⟨p, hpB, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change D (strandPlane c e ρ p) = x.1
    rw [hpv, hvx]
  · change (strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2) : ℝ) = (x.2 : ℝ)
    rw [hp2, add_zero, coe_strandLevel_strandHeight hτ1, ht]
    rfl

end Crossing

end Dent

end Skein
