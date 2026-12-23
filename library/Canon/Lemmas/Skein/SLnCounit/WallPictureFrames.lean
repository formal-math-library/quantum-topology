/-
The curves of a picture at the wall and of a diagram in the column, in the cube.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCounit.WallExchange
import Canon.Lemmas.Skein.SLnCounit.WallParts
import Canon.Lemmas.Skein.SLnCut.WallPictures

/-!
# Framed points of wall pictures and figures of curves in the column

A curve of a picture at the wall with upward framing, changed by a map of the coordinates and
scaled into the cube, has the framed points of the image curve.  The column keeps the framing
towards the viewer of a ribbon up to positive multiples, and in the upper half it is the middle
of a row of three on the plane of the centres.

## Main results

* `Skein.SLnCounit.image_wallFrame_iUnion`: the framed points of several oriented curves.
* `Skein.SLnCounit.lowFigure_framedSet`: framed points of a curve as a figure.
* `Skein.SLnCounit.map_column_curveFigureOn`: a ribbon in the column.
* `Skein.SLnCounit.map_middleTop_of_planar`: planar figures in the upper half of the column.
-/

open CategoryTheory Set RibbonGraphB Skein.WebPicture
open scoped Manifold ContDiff Topology

noncomputable section

universe w u

namespace Skein.SLnCounit

/-- **Oriented curves with upward framing in the cube**: the part over `B` of such curves goes to
the framed points of their images at the times at which they are in `B`. -/
theorem image_wallFrame_iUnion {ι : Type*} (r : ℝ) (φ : ModelVec → ModelVec)
    {g g' : ι → ℝ → ModelVec} {K : Set ℝ}
    (hg : ∀ i, ∀ t ∈ K, HasDerivWithinAt (g i) (g' i t) K t) (hx : ∀ i, ∀ t ∈ K, 0 ≤ (g i t).1 0)
    (hK : UniqueDiffOn ℝ K) (b : Bool) (B : Set (EuclideanHalfSpace 2 × ℝ)) :
    wallFrame r φ '' (oriented b (⋃ i, framedPoints (modelCurve (g i) fun _ => (0, 1)) K) ∩
        pairsOver B) =
      ⋃ i, framedSet {t ∈ K | modelPoint (g i t) ∈ B} (fun t => wallMap r (φ (g i t)))
        (fun t => outward b • wallLin r (fderiv ℝ φ (g i t) (g' i t)))
        fun t => wallLin r (fderiv ℝ φ (g i t) (0, 1)) := by
  have hsign : (bif b then (1 : ℝ) else -1) = outward b := by cases b <;> simp [outward]
  have hor : oriented b (⋃ i, framedPoints (modelCurve (g i) fun _ => (0, 1)) K) =
      ⋃ i, ⋃ t ∈ K, upPairs (g i t) (outward b • g' i t) := by
    ext x
    simp only [fun i => framedPoints_modelCurve_up (hg i) (hx i) hK, mem_oriented_iff, mem_iUnion,
      ← hsign, ← oriented_upPairs]
  have key : ∀ i, ∀ t ∈ K, ∀ (a c d : ℝ)
      (x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)),
      x = ⟨modelPoint (g i t), a • (outward b • g' i t),
        c • ((0, 1) : ModelVec) + d • (outward b • g' i t)⟩ →
      wallFrame r φ x = (wallMap r (φ (g i t)),
        a • (outward b • wallLin r (fderiv ℝ φ (g i t) (g' i t))),
        c • wallLin r (fderiv ℝ φ (g i t) (0, 1)) +
          d • (outward b • wallLin r (fderiv ℝ φ (g i t) (g' i t)))) := by
    rintro i t ht a c d x rfl
    show (wallMap r (φ (wallCoord (modelPoint (g i t)))),
      wallLin r (fderiv ℝ φ (wallCoord (modelPoint (g i t))) (a • (outward b • g' i t) : ModelVec)),
      wallLin r (fderiv ℝ φ (wallCoord (modelPoint (g i t)))
        (c • ((0, 1) : ModelVec) + d • (outward b • g' i t) : ModelVec))) = _
    rw [show wallCoord (modelPoint (g i t)) = g i t from coe_modelPoint (hx i t ht)]
    simp only [map_add, map_smul]
  rw [hor]
  refine Set.ext fun z => ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    obtain ⟨i, hxA⟩ := mem_iUnion.1 hxA
    obtain ⟨t, ht, a, c, d, ha, hc, rfl⟩ := mem_iUnion₂.1 hxA
    rw [key i t ht a c d _ rfl]
    exact mem_iUnion.2 ⟨i, t, ⟨ht, hxB⟩, rfl, a, c, d, ha, hc, rfl, rfl⟩
  · obtain ⟨i, t, ⟨ht, htB⟩, hp, a, c, d, ha, hc, h1, h2⟩ := mem_iUnion.1 hz
    refine ⟨_, ⟨mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨t, ht, a, c, d, ha, hc, rfl⟩⟩, htB⟩,
      (key i t ht a c d _ rfl).trans ?_⟩
    exact Prod.ext hp.symm (Prod.ext h1.symm h2.symm)

/-- Framed points do not change when the frames are replaced by frames of the same framed
points. -/
theorem framedSet_congr {K : Set ℝ} {c c' v v' ν ν' : ℝ → ℝ × ℝ × ℝ} (hc : EqOn c c' K)
    (hv : ∀ t ∈ K, SameFrame (v t) (ν t) (v' t) (ν' t)) :
    framedSet K c v ν = framedSet K c' v' ν' := by
  ext z
  exact exists_congr fun t => and_congr_right fun ht => by
    rw [hc ht]
    exact and_congr_right fun _ => ⟨((hv t ht).symm).trans, (hv t ht).trans⟩

/-- **The framed points of a curve, as a figure in the lower half.** -/
theorem lowFigure_framedSet {R : Type u} [CommRing R] {n : ℕ} (v : Rˣ) (K : Set ℝ)
    (γ ν : ℝ → ℝ × ℝ × ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lowFigure (R := R) (n := n) v (framedSet K γ (fun t => σ • deriv γ t) ν) =
      (curveFigureOn K γ ν σ (colour v)).map (squeeze false) := by
  refine congrArg (Figure.map (squeeze false)) (Prod.ext (Set.ext fun z => ?_) rfl)
  constructor
  · rintro ⟨⟨p, τ, μ⟩, ⟨t, ht, rfl, a, b, c, ha, hb, rfl, rfl⟩, rfl⟩
    exact ⟨t, ht, a, ha, b, hb, c * σ, by simp [smul_smul]⟩
  · rintro ⟨t, ht, a, ha, b, hb, e, rfl⟩
    exact ⟨(γ t, (a * σ) • deriv γ t, b • ν t + e • deriv γ t),
      ⟨t, ht, rfl, a, b, e / σ, ha, hb, by simp [smul_smul],
        by simp [smul_smul, div_mul_cancel₀ e hσ]⟩, rfl⟩

variable {C : Type u} [Category.{w} C]

/-- Positive multiples of the framing give the same figure. -/
theorem curveFigureOn_smul_framing (I : Set ℝ) (γ ν : ℝ → ℝ × ℝ × ℝ) {l : ℝ → ℝ}
    (hl : ∀ s ∈ I, 0 < l s) (σ : ℝ) (X : C) :
    curveFigureOn I γ (fun s => l s • ν s) σ X = curveFigureOn I γ ν σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨s, hs, a, ha, b * l s, mul_pos hb (hl s hs), e, by rw [smul_smul]⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨s, hs, a, ha, b / l s, div_pos hb (hl s hs), e, by
      rw [smul_smul, div_mul_cancel₀ b (hl s hs).ne']⟩

variable {r' ρ : ℝ} {Z : ℝ → ℝ}

/-- **A ribbon framed towards the viewer in the column** is framed towards the viewer. -/
theorem map_column_curveFigureOn (hr : 0 < r') (hr' : r' ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r' Z) (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (I : Set ℝ) (σ : ℝ) (X : C) :
    ((curveFigureOn I γ (fun _ => (1, 0, 0)) σ X).map (squeeze top)).map (column r' ρ Z) =
      curveFigureOn I (column r' ρ Z ∘ squeeze top ∘ γ) (fun _ => (1, 0, 0)) σ X := by
  rw [curveFigureOn_map_squeeze top hγ, curveFigureOn_map
    ((contDiff_column hZ.contDiff).differentiable (by simp))
    (((contDiff_squeeze top).differentiable (by simp)).comp hγ)]
  simp only [zero_div, fderiv_column_horizontal hZ.contDiff, mul_one, mul_zero]
  refine Eq.trans ?_ (curveFigureOn_smul_framing I _ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
    (l := fun s => columnWidth r' ρ (Z (squeeze top (γ s)).2.2))
    (fun s _ => (columnWidth_mem hr hr' hρ _).1) σ X)
  simp

/-- **Planar figures in the upper half.**  On the plane of the centres, for ribbons framed
towards the viewer, the middle of a row of three is the column. -/
theorem map_middleTop_of_planar (hr : 0 < r') (hr' : r' ≤ 1 / 32) (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hZ : IsColumnLevel r' Z) {ι : Type*} {F : Figure C} {γ : ι → ℝ → ℝ × ℝ × ℝ} {σ : ι → ℝ}
    {X : ι → C} (hF : F.1 = ⋃ i, (curveFigure (γ i) (fun _ => (1, 0, 0)) (σ i) (X i)).1)
    (hγ : ∀ i, Differentiable ℝ (γ i))
    (hmem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (γ i s).1 = 1 / 2 ∧ 0 ≤ (γ i s).2.2)
    (hsq : ∀ w ∈ F.2, ∀ q, (w.1 q).1 = 1 / 2 ∧ 0 ≤ (w.1 q).2.2) :
    F.map middleTop = (F.map (squeeze true)).map (column r' ρ Z) := by
  have hpt : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 ∧ 0 ≤ p.2.2 →
      column r' ρ Z (squeeze true p) = middleTop p := fun p hp => by
    have h1 : 1 / 2 ≤ (1 + p.2.2) / 2 := by linarith [hp.2]
    have h2 : columnShare ((1 + p.2.2) / 2) = 1 := smoothStep_of_ge (by norm_num) (by linarith)
    simp only [column, squeeze, middleTop, level, if_true, hp.1, sub_self, mul_zero, add_zero,
      hZ.eq_self _ (by linarith : (45 : ℝ) / 100 ≤ (1 + p.2.2) / 2), columnMid, columnDepth, h2]
    exact Prod.ext rfl (Prod.ext (by ring) rfl)
  have hmid : ∀ p, HasFDerivAt middleTop ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((1 / 4 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p := fun p => by
    refine hasFDerivAt_fst.prodMk (HasFDerivAt.prodMk ?_ ?_)
    · exact ((hasFDerivAt_snd.fst.const_mul (1 / 4 : ℝ)).const_add (1 / 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp; ring)
    · exact ((hasFDerivAt_snd.snd.const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => by simp; ring)
  have hd : Differentiable ℝ middleTop := fun p => (hmid p).differentiableAt
  refine Prod.ext ?_ ?_
  · show _ '' F.1 = _ '' (_ '' F.1)
    rw [hF, image_iUnion, image_iUnion, image_iUnion]
    refine iUnion_congr fun i => ?_
    show ((curveFigure (γ i) _ (σ i) (X i)).map middleTop).1 =
      (((curveFigure (γ i) _ (σ i) (X i)).map (squeeze true)).map (column r' ρ Z)).1
    rw [curveFigure, map_column_curveFigureOn hr hr' hρ hZ true (hγ i),
      curveFigureOn_map hd (hγ i)]
    refine congrArg Prod.fst ((curveFigureOn_congr zero_lt_one
      (hd.comp (hγ i))
      (((contDiff_column hZ.contDiff).differentiable (by simp)).comp
        (((contDiff_squeeze true).differentiable (by simp)).comp (hγ i)))
      (fun s hs => (hpt _ (hmem i s hs)).symm) (fun s _ => ?_) _ _).trans rfl)
    simp [(hmid _).fderiv]
  · show _ '' F.2 = _ '' (_ '' F.2)
    rw [image_image]
    exact image_congr fun w hw => Prod.ext (funext fun q => (hpt _ (hsq w hw q)).symm) rfl

end Skein.SLnCounit

end
