/-
The mean image at a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.TransposedEdges
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GaugeFixing
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ImageForms

/-!
# The mean image at a seam

The mean of the image forms and of the signed transpose of those with the normal negated is, at a
width, the mean pull-back by the profile maps of that width.  At a collapsed pair it is half the
sum of the image forms and of the signed transposed image forms; so it has flat parts there.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.meanImageWidthForm`: the mean, with a width.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.pullback_slice_meanImage`: its slices.
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_meanImage`

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Metric Function BVBFV
open scoped Manifold ContDiff Topology
open QuantisationTheory.BVBFV.SeamRegularisation
open FieldTheoryResults.BVBFV (angularPullback transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)}

/-- The mean of the image forms and of the signed transpose of those with the normal negated, the
width being the last variable. -/
def meanImageWidthForm (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (es : P.M → Coord N)
    (t : P.M → ℝ) (ν : Coord N) : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  fun x => (2⁻¹ : ℝ) • (imageWidthForm A es t ν x + (-1 : ℝ) ^ (n + 2) •
    Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (fun x : (P.M × P.M) × ℝ => (x.1.swap, x.2)) (imageWidthForm A es t (-ν)) x)

variable {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → Coord N} {t : P.M → ℝ}
  {ν : Coord N} {W : Set P.M}

/-- A slice of the image forms with a width is the image form of that width. -/
theorem pullback_slice_imageWidth (h : IsSeamFrame A es t ν W) {τ : ℝ} (hτ : 0 < τ)
    (y : P.M × P.M) :
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, τ))
        (imageWidthForm A es t ν) y = imageForm A es t ν τ y := by
  rw [← h.pullback_slice_family hτ]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [imageWidthForm, Manifold.pullback_apply, Manifold.pullback_apply, Manifold.pullback_apply]
  refine congrArg _ (funext fun i => ?_)
  have hd : MDifferentiableAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      (fun x : (P.M × P.M) × ℝ => (x.1, Real.log x.2)) (y, τ) :=
    mdifferentiableAt_fst.prodMk
      ((mdifferentiableAt_iff_differentiableAt.2 (Real.differentiableAt_log hτ.ne')).comp
        (f := Prod.snd) (y, τ) mdifferentiableAt_snd)
  exact (DFunLike.congr_fun (mfderiv_comp y hd
    ((Manifold.contMDiff_slice τ).mdifferentiable (by simp) y)) (v i)).symm

/-- **At a width the mean image is the mean pull-back by the profile maps.** -/
theorem pullback_slice_meanImage (h : IsSeamFrame A es t ν W) {τ : ℝ} (hτ : 0 < τ)
    (y : P.M × P.M) :
    Manifold.pullback ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
        (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) (fun y : P.M × P.M => (y, τ))
        (meanImageWidthForm A es t ν) y =
      meanPullback A (profileMap es t ν τ) (profileMap es t (-ν) τ) y := by
  have h' := h.neg_normal
  set II := ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)
  set I₂ := (𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := (Manifold.pullback_apply _ _ _ _).symm.trans
    (DFunLike.congr_fun (pullback_slice_imageWidth h hτ y) v)
  have h2 := (Manifold.pullback_apply _ _ _ _).symm.trans
    (DFunLike.congr_fun (pullback_slice_imageWidth h' hτ y.swap) fun i => ((v i).2, (v i).1))
  have hs : MDifferentiableAt II II (fun x : (P.M × P.M) × ℝ => (x.1.swap, x.2)) (y, τ) :=
    (((FieldTheoryResults.BVBFV.contMDiff_swap _).mdifferentiableAt (by simp)).comp (f := Prod.fst) (y, τ)
      mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hsl : ∀ z : P.M × P.M, MDifferentiableAt I₂ II (fun z : P.M × P.M => (z, τ)) z :=
    (Manifold.contMDiff_slice τ).mdifferentiable (by simp)
  have hw : MDifferentiableAt I₂ I₂ (Prod.swap : P.M × P.M → P.M × P.M) y :=
    (FieldTheoryResults.BVBFV.contMDiff_swap _).mdifferentiableAt (by simp)
  have hder : ∀ i, mfderiv II II (fun x : (P.M × P.M) × ℝ => (x.1.swap, x.2)) (y, τ)
      (mfderiv I₂ II (fun y : P.M × P.M => (y, τ)) y (v i)) =
      mfderiv I₂ II (fun y : P.M × P.M => (y, τ)) y.swap ((v i).2, (v i).1) := fun i => by
    refine (DFunLike.congr_fun (mfderiv_comp y hs (hsl y)) (v i)).symm.trans ?_
    refine (DFunLike.congr_fun (mfderiv_comp y (hsl y.swap) hw) (v i)).trans ?_
    refine congrArg (mfderiv I₂ II (fun y : P.M × P.M => (y, τ)) y.swap) ?_
    rw [show (Prod.swap : P.M × P.M → P.M × P.M) = fun z => (z.2, z.1) from rfl,
      mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
    rfl
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  refine (congrArg₂ (fun p q : ℝ => (2⁻¹ : ℝ) * (p + (-1) ^ (n + 2) * q)) h1
    ((Manifold.pullback_apply _ _ _ _).trans ((congrArg _ (funext hder)).trans h2))).trans ?_
  simp only [imageForm, neg_neg, meanPullback, Pi.smul_apply, Pi.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, transposeForm_apply,
    smul_eq_mul]
  rfl

variable {seam : Set P.M} {c : Fin k → P.M} {e : Fin m → P.N}
  {s : Set (ConfigurationVector (n + 1) k m)} {K : SeamCentring P seam W t c e s}
  {z : ConfigurationVector (n + 1) k m} {a b : Fin k}
  (z₀ : P.M) {x y : Coord (n + 2)} (hx : x ∈ interior (extChartAt (𝓡∂ (n + 2)) z₀).target)
  (hy : y ∈ interior (extChartAt (𝓡∂ (n + 2)) z₀).target)

include hx hy in
/-- The mean image read in a chart. -/
theorem formInChartB_meanImageWidthForm (τ : ℝ)
    (v : Fin (n + 1) → (Coord (n + 2) × Coord (n + 2)) × ℝ) :
    Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) ((z₀, z₀), (0 : ℝ))
        (meanImageWidthForm A es t ν) ((x, y), τ) v =
      (2⁻¹ : ℝ) * (Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((z₀, z₀), (0 : ℝ)) (imageWidthForm A es t ν) ((x, y), τ) v +
        (-1) ^ (n + 2) * Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
          ((z₀, z₀), (0 : ℝ)) (imageWidthForm A es t (-ν)) ((y, x), τ)
            fun i => ((v i).1.swap, (v i).2)) := by
  set II := ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)
  set φ := extChartAt (𝓡∂ (n + 2)) z₀
  obtain ⟨htar, hsym, hnb, hrange⟩ := pairWidth_chart z₀ hx hy τ
  let f : (P.M × P.M) × ℝ → (P.M × P.M) × ℝ := fun q => (q.1.swap, q.2)
  let Sw : (Coord (n + 2) × Coord (n + 2)) × ℝ →L[ℝ] (Coord (n + 2) × Coord (n + 2)) × ℝ :=
    ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)).prodMap
      (ContinuousLinearMap.id ℝ ℝ)
  have hf : MDifferentiableAt II II f
      ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ)) :=
    (((FieldTheoryResults.BVBFV.contMDiff_swap _).mdifferentiableAt (by simp)).comp (f := Prod.fst) _
      mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
  have hfz : f ((extChartAt II ((z₀, z₀), (0 : ℝ))).symm ((x, y), τ)) ∈
      (extChartAt II ((z₀, z₀), (0 : ℝ))).source := by
    rw [hsym]
    simp only [II, f, Prod.swap_prod_mk, extChartAt_prod, PartialEquiv.prod_source,
      extChartAt_model_space_eq_id, PartialEquiv.refl_source, mem_prod, mem_univ, and_true]
    exact ⟨φ.map_target (interior_subset hy), φ.map_target (interior_subset hx)⟩
  have hev : extChartAt II ((z₀, z₀), (0 : ℝ)) ∘ f ∘ (extChartAt II ((z₀, z₀), (0 : ℝ))).symm
      =ᶠ[𝓝 ((x, y), τ)] Sw := by
    filter_upwards [hnb] with q hq
    simp only [II, f, Sw, Function.comp_apply, extChartAt_prod, PartialEquiv.prod_coe,
      PartialEquiv.prod_coe_symm, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    exact Prod.ext (Prod.ext (φ.right_inv (interior_subset hq.1.2))
      (φ.right_inv (interior_subset hq.1.1))) rfl
  have key : Manifold.formInChartB II ((z₀, z₀), (0 : ℝ))
      (Manifold.pullback II II f (imageWidthForm A es t (-ν))) ((x, y), τ) v =
      Manifold.formInChartB II ((z₀, z₀), (0 : ℝ)) (imageWidthForm A es t (-ν)) ((y, x), τ)
        fun i => ((v i).1.swap, (v i).2) := by
    rw [formInChartB_pullback_apply_eq htar hfz hf, fderivWithin_of_mem_nhds hrange,
      hev.fderiv_eq, Sw.fderiv, hev.eq_of_nhds]
    rfl
  rw [← key]
  unfold Manifold.formInChartB
  simp only [meanImageWidthForm]
  rfl

variable (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs : ∀ x, A.s x = 0)
  (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v) (hz : z ∈ K.coords '' s)
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

omit hx hy in
include hW hfr heW hs hgr hz hab in
/-- **The mean image has flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_meanImage : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (meanImageWidthForm A es t ν) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨-, -, hsb, hc, -⟩ := mem_collapsedPairs.1 hab
  obtain ⟨hcentre, hpatch⟩ := K.patch_congr _ _ hc
  obtain ⟨hbase, hzb⟩ := K.base_mem_of_mem_seamSet hW hz hsb
  obtain ⟨hψt, -, -⟩ := K.mapsTo_patch_symm hbase
  obtain ⟨S₁, hS₁, h₁⟩ := SeamCentring.hasFlatParts_image hW hfr heW hs hgr hz hab
  obtain ⟨S₂, hS₂, h₂⟩ := SeamCentring.hasFlatParts_image_transpose hW hfr heW hs hgr hz hab
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1
    ((K.patch (Sum.inl b)).open_target.mem_nhds hzb)
  obtain ⟨S₃, hS₃, -, r₁, hr₁, hrad⟩ := SeamCentring.exists_collapsedMargin hab hρ
  refine ⟨S₁ ∩ (S₂ ∩ S₃), inter_mem hS₁ (inter_mem hS₂ hS₃), ?_⟩
  refine ((((h₁.mono fun x hx => ⟨hx.1.1, hx.2⟩).add ((h₂.mono fun x hx =>
    ⟨hx.1.2.1, hx.2⟩).smul ((-1) ^ (n + 2)))).smul (2⁻¹ : ℝ))).congr hr₁
      fun w hw hw1 σ _ r hr => ?_
  obtain ⟨hu, hv⟩ := hrad w hw.1.2.2 hw1 r hr
  ext u
  simp only [Pi.smul_apply, Pi.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, smul_eq_mul, SeamCentring.pairReading,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, hcentre, hpatch]
  exact formInChartB_meanImageWidthForm (K.centre (Sum.inl b)) (hψt (hρU hu)) (hψt (hρU hv)) _ _

end QuantisationTheory.BVBFV.ClusterLimit

end
