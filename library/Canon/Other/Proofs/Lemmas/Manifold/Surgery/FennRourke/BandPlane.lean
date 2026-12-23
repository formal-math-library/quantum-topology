import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSquare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.BandArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ChartMotion

/-!
# The plane of a band

The plane `z = 0` of a band chart, the vectors that point above it, and what a motion of the
plane does to sets and vectors of space in the chart.

## Main definitions

* `Canon.bandPlane`: the point of space with given coordinates in the plane of the band.
* `Canon.flipHalf`: the plane with one half turned over onto the other.
* `Canon.IsRaised`: a vector with positive third coordinate in the frame of the chart.

## Main results

* `Canon.IsBandChart.exists_bandMotion`
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Manifold

namespace Canon

open UnknotTube (point horiz)

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point of the plane `z = 0` of a chart with horizontal coordinates `z`. -/
def bandPlane (φ : E → E) (z : ℂ) : E := φ (point z 0)

/-- The vector `w` at the point `bandPlane φ z` points above the plane of the band. -/
def IsRaised (φ : E → E) (z : ℂ) (w : E) : Prop :=
  ∃ a : E, 0 < a 2 ∧ w = fderiv ℝ φ (point z 0) a

/-- An end of a side lies in the plane of the band. -/
lemma bandSideEnd_eq_point (a y : ℝ) : bandSideEnd a y = point ⟨a, y⟩ 0 := rfl

/-- A point at height zero is determined by its horizontal part. -/
lemma point_horiz_of_eq_zero {q : E} (h : q 2 = 0) : point (horiz q) 0 = q := by
  conv_rhs => rw [← UnknotTube.point_horiz q, h]

/-- The square of the band in horizontal coordinates. -/
lemma point_mem_bandSquare {z : ℂ} : point z 0 ∈ bandSquare ↔ |z.re| ≤ 2 ∧ |z.im| ≤ 2 := by
  simp [bandSquare, bandCube, point, Fin.forall_fin_succ]

/-- The plane with its second coordinate multiplied by `τ`. -/
def flipHalf (τ : ℝ) (z : ℂ) : ℂ := ⟨z.re, τ * z.im⟩

lemma contDiff_flipHalf (τ : ℝ) : ContDiff ℝ ∞ (flipHalf τ) :=
  UnknotTube.contDiff_mk Complex.reCLM.contDiff (contDiff_const.mul Complex.imCLM.contDiff)

/-- Reflecting twice gives the point back. -/
lemma flipHalf_flipHalf {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) (z : ℂ) :
    flipHalf τ (flipHalf τ z) = z := by
  rcases hτ with rfl | rfl <;> simp [flipHalf]

variable {φ : E → E} {z : ℂ} {w w' : E}

/-- A vertical framing points above the plane of the band. -/
lemma SpatialFramedLink.IsVerticalInCube.isRaised {γ v : ℝ → E}
    (h : SpatialFramedLink.IsVerticalInCube φ γ v) {t : ℝ} (hz : point z 0 ∈ bandSquare)
    (e : bandPlane φ z = γ t) : IsRaised φ z (v t) := by
  obtain ⟨c, hc, hv⟩ := h t _ hz.1 e
  exact ⟨c • EuclideanSpace.single 2 1, by simpa using hc, by rw [hv, map_smul]⟩

/-- Positive multiples of raised vectors are raised. -/
lemma IsRaised.smul_pos (h : IsRaised φ z w) {c : ℝ} (hc : 0 < c) : IsRaised φ z (c • w) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨c • a, by simpa using mul_pos hc ha, by rw [map_smul]⟩

/-- Between two raised vectors all are raised. -/
lemma IsRaised.combination (h : IsRaised φ z w) (h' : IsRaised φ z w') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsRaised φ z ((1 - u) • w + u • w') := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  refine ⟨(1 - u) • a + u • b, ?_, by rw [map_add, map_smul, map_smul]⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa using ha
  · nlinarith [mul_pos h0 hb, hu.2]

namespace IsBandChart

variable (hφ : IsBandChart φ)
include hφ

/-- Different coordinates give different points. -/
lemma injective_bandPlane : Injective (bandPlane φ) := fun z z' h => by
  simpa using congrArg horiz (hφ.injective h)

/-- The plane of the band is a smooth image of the plane. -/
lemma contDiff_bandPlane : ContDiff ℝ ∞ (bandPlane φ) :=
  hφ.smooth.comp (UnknotTube.contDiff_point.comp (contDiff_id.prodMk contDiff_const))

/-- The velocity of a curve in the plane of the band. -/
lemma hasDerivAt_bandPlane {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => bandPlane φ (f x)) (fderiv ℝ φ (point (f t) 0) (point v 0)) t := by
  have h : HasDerivAt (fun x => point (f x) 0) (point v 0) t := by
    have hre : HasDerivAt (fun x => (f x).re) v.re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
    have him : HasDerivAt (fun x => (f x).im) v.im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
    have hlin : ∀ w : ℂ, point w 0 =
        w.re • EuclideanSpace.single 0 (1 : ℝ) + w.im • EuclideanSpace.single 1 (1 : ℝ) :=
      fun w => by
      ext i; fin_cases i <;> simp [point]
    simpa only [hlin] using (hre.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
      (him.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  exact (hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h

/-- A raised vector is not along the plane. -/
lemma ne_smul_of_isRaised (h : IsRaised φ z w) (v : ℂ) (d : ℝ) :
    w ≠ d • fderiv ℝ φ (point z 0) (point v 0) := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [← map_smul]
  intro e
  have := congrArg (fun b : E => b 2) (hφ.deriv_injective _ e)
  simp [point] at this
  linarith

/-- Combinations of two fields with weights in `[0, 1]` are not along a curve if neither of them
is and either the second is a positive multiple of the first or both point above the plane of the
band, in which the curve runs. -/
lemma combination_ne_smul {γ' : E} (hw : ∀ d : ℝ, w ≠ d • γ')
    (h : (∃ c : ℝ, 0 < c ∧ w' = c • w) ∨
      ∃ (z : ℂ) (v : ℂ), γ' = fderiv ℝ φ (point z 0) (point v 0) ∧ IsRaised φ z w ∧ IsRaised φ z w')
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (d : ℝ) : (1 - u) • w + u • w' ≠ d • γ' := by
  rcases h with ⟨c, hc, rfl⟩ | ⟨z, v, rfl, h1, h2⟩
  · intro e
    have hne : 1 - u + u * c ≠ 0 := by
      rcases hu.2.lt_or_eq with h | h
      · nlinarith [mul_nonneg hu.1 hc.le]
      · rw [h]; simpa using hc.ne'
    refine hw ((1 - u + u * c)⁻¹ * d) ?_
    rw [mul_smul, ← e, smul_smul u, ← add_smul, inv_smul_smul₀ hne]
  · exact hφ.ne_smul_of_isRaised (h1.combination h2 hu) v d

/-- A motion of the plane with compact support, cut off at height `h`, moves the plane of the band
as it moves the plane, keeps raised vectors raised and fixes what is outside its slab. -/
theorem exists_bandMotion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hfix : ∀ s, ∀ x ∉ K, T.toFun s x = x) {h : ℝ} (hh : 0 < h) :
    ∃ θ : AmbientIsotopy, (∀ z, θ.toFun 1 (bandPlane φ z) = bandPlane φ (T.toFun 1 z)) ∧
      (∀ z w, IsRaised φ z w →
        IsRaised φ (T.toFun 1 z) (fderiv ℝ (θ.toFun 1) (bandPlane φ z) w)) ∧
      ∀ x ∉ φ '' {q | horiz q ∈ K ∧ |q 2| ≤ h},
        θ.toFun 1 x = x ∧ fderiv ℝ (θ.toFun 1) x = ContinuousLinearMap.id ℝ E := by
  obtain ⟨θ, hout, hmove, -⟩ := Slide.exists_ambientIsotopy_chartMotion hφ.smooth hφ.injective
    hφ.deriv_injective T hK hfix hh
  set S : Set E := φ '' {q | horiz q ∈ K ∧ |q 2| ≤ h}
  have hS : IsClosed S := by
    refine (IsCompact.image ?_ hφ.smooth.continuous).isClosed
    have : {q : E | horiz q ∈ K ∧ |q 2| ≤ h} =
        (fun p : ℂ × ℝ => point p.1 p.2) '' (K ×ˢ Icc (-h) h) := by
      ext q
      exact ⟨fun ⟨hq, hz⟩ => ⟨(horiz q, q 2), ⟨hq, abs_le.1 hz⟩, UnknotTube.point_horiz q⟩,
        fun ⟨⟨w, z⟩, ⟨hw, hz⟩, e⟩ => e ▸ ⟨by simpa using hw, by simpa using abs_le.2 hz⟩⟩
    rw [this]
    exact (hK.prod isCompact_Icc).image UnknotTube.contDiff_point.continuous
  refine ⟨θ, fun z => ?_, fun z w hw => ?_, fun x hx => ⟨hout 1 x hx, ?_⟩⟩
  · show θ.toFun 1 (φ (point z 0)) = _
    rw [hmove 1 _ (by simpa using (half_pos hh).le)]
    simp [Slide.planeLift, bandPlane]
  · obtain ⟨a, ha, rfl⟩ := hw
    set L : E → E := Slide.planeLift (T.toFun 1) with hL
    have hT : ContDiff ℝ ∞ (T.toFun 1) := (T.contMDiff_toFun_apply 1).contDiff
    have hLs : ContDiff ℝ ∞ L := UnknotTube.contDiff_point.comp
      ((hT.comp UnknotTube.contDiff_horiz).prodMk (UnknotTube.contDiff_coord 2))
    have hev : θ.toFun 1 ∘ φ =ᶠ[𝓝 (point z 0)] φ ∘ L := by
      filter_upwards [(isOpen_lt (UnknotTube.contDiff_coord 2).continuous.abs
        continuous_const).mem_nhds (show |point z 0 2| < h / 2 by simpa using half_pos hh)]
        with q hq
      exact hmove 1 q hq.le
    have h1 := ((θ.smooth_at 1).differentiable (by simp) (φ (point z 0))).hasFDerivAt.comp
      (point z 0) (hφ.smooth.differentiable (by simp) _).hasFDerivAt
    have h2 := ((hφ.smooth.differentiable (by simp) _).hasFDerivAt.comp (point z 0)
      (hLs.differentiable (by simp) _).hasFDerivAt).congr_of_eventuallyEq hev
    have h3 := DFunLike.congr_fun (h1.unique h2) a
    have hLz : L (point z 0) = point (T.toFun 1 z) 0 := by simp [hL, Slide.planeLift]
    simp only [ContinuousLinearMap.comp_apply, hLz] at h3
    refine ⟨fderiv ℝ L (point z 0) a, ?_, h3⟩
    set π : E →L[ℝ] ℝ := EuclideanSpace.proj 2
    have h4 : HasFDerivAt (fun q : E => π (L q)) (π.comp (fderiv ℝ L (point z 0))) (point z 0) :=
      π.hasFDerivAt.comp (point z 0) (hLs.differentiable (by simp) _).hasFDerivAt
    have h5 : (fun q : E => π (L q)) = π := funext fun q => Slide.planeLift_apply_two (T.toFun 1) q
    rw [h5] at h4
    have h6 : fderiv ℝ L (point z 0) a 2 = a 2 :=
      DFunLike.congr_fun (h4.unique π.hasFDerivAt) a
    exact h6.symm ▸ ha
  · have he : θ.toFun 1 =ᶠ[𝓝 x] id := by
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy using hout 1 y hy
    rw [he.fderiv_eq, fderiv_id]

end IsBandChart

end Canon
