import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence
import Canon.Other.Proofs.Lemmas.Manifold.LocalGauge
import Canon.Other.Proofs.Lemmas.Manifold.PureGauge
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Pullbacks of connections

A flat connection pulls back along every smooth map of a vector space to a form without curvature,
and a connection pulls back along a smooth map of manifolds to a connection.

## Main statements

* `Canon.MatrixOneForm.IsSmooth.contDiffAt_pullback`
* `Canon.IsFlatConnection.curvature_pullback`
* `Canon.IsSUConnection.comap`
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ} {A : MatrixOneForm I M n}
  {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Pullbacks compose. -/
theorem MatrixOneForm.pullback_comap {p : N → M} {F : V → N} {z : V}
    (hp : MDifferentiableAt I' I p (F z)) (hF : MDifferentiableAt 𝓘(ℝ, V) I' F z) (v : V) :
    (A.comap I' p).pullback F z v = A.pullback (p ∘ F) z v := by
  show A (p (F z)) _ = A (p (F z)) _
  rw [mfderiv_comp z hp hF]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The pullback read in a preferred chart. -/
theorem MatrixOneForm.pullback_eq_extChartAt {F : V → M} {z₀ : V}
    (hF : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt 𝓘(ℝ, V) I F z) :
    ∀ᶠ z in 𝓝 z₀, extChartAt I (F z₀) (F z) ∈ (extChartAt I (F z₀)).target ∧
      ∀ v, A.pullback F z v = A.pullback (extChartAt I (F z₀)).symm (extChartAt I (F z₀) (F z))
        (fderiv ℝ (extChartAt I (F z₀) ∘ F) z v) := by
  set e := extChartAt I (F z₀)
  have hs : ∀ᶠ z in 𝓝 z₀, F z ∈ e.source :=
    hF.self_of_nhds.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  filter_upwards [hF, hs.eventually_nhds] with z hz hzs
  have hzs' := hzs.self_of_nhds
  refine ⟨e.map_source hzs', fun v ↦ ?_⟩
  have hn := (isOpen_extChartAt_target_of_boundaryless (F z₀)).mem_nhds (e.map_source hzs')
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I e.symm (e (F z)) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) (F z₀)).contMDiffAt hn).mdifferentiableAt (by simp)
  have hchart : MDifferentiableAt I 𝓘(ℝ, E) e (F z) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hcomp := (hsymm.hasMFDerivAt.comp z (hchart.comp z hz).hasMFDerivAt).congr_of_eventuallyEq
    (f₁ := F) (hzs.mono fun w hw ↦ (e.left_inv hw).symm)
  show A (F z) (mfderiv 𝓘(ℝ, V) I F z v) = A (e.symm (e (F z))) _
  rw [hcomp.mfderiv, ← mfderiv_eq_fderiv, e.left_inv hzs']
  rfl

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The form in a chart, entry by entry, as continuous linear forms. -/
theorem exists_chartEntries (hA : A.IsSmooth) (x : M) (i j : Fin n) :
    ∃ l : E → E →L[ℝ] ℂ, ContDiffOn ℝ ∞ l (extChartAt I x).target ∧
      ∀ y w, l y w = A.pullback (extChartAt I x).symm y w i j := by
  let l : E → E →L[ℝ] ℂ := fun y ↦ LinearMap.toContinuousLinearMap
    ((Matrix.entryLinearMap ℝ ℂ i j).comp ((A ((extChartAt I x).symm y)).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm y).toLinearMap))
  exact ⟨l, contDiffOn_clm_apply.2 fun w ↦ hA x w i j, fun _ _ ↦ rfl⟩

/-- Pullbacks of smooth forms along smooth maps are smooth. -/
theorem MatrixOneForm.IsSmooth.contDiffAt_pullback (hA : A.IsSmooth) {F : V → M} {z₀ : V}
    (hF : ContMDiffAt 𝓘(ℝ, V) I ∞ F z₀) (v : V) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z ↦ A.pullback F z v i j) z₀ := by
  have hF1 : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt 𝓘(ℝ, V) I F z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hF.of_le (by simp)) |>.mono
      fun z hz ↦ hz.mdifferentiableAt one_ne_zero
  set e := extChartAt I (F z₀)
  have hφ : ContDiffAt ℝ ∞ (e ∘ F) z₀ :=
    ((contMDiffAt_extChartAt (x := F z₀)).comp z₀ hF).contDiffAt
  obtain ⟨l, hl, hlv⟩ := exists_chartEntries hA (F z₀) i j
  have hl0 := hl.contDiffAt (x := (e ∘ F) z₀) ((isOpen_extChartAt_target_of_boundaryless _).mem_nhds
    (e.map_source (mem_extChartAt_source _)))
  refine ((hl0.comp z₀ hφ).clm_apply
    ((hφ.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v)))).congr_of_eventuallyEq ?_
  filter_upwards [MatrixOneForm.pullback_eq_extChartAt (A := A) hF1] with z hz
  rw [hz.2 v, ← hlv]
  rfl

/-- **A flat connection pulls back to forms without curvature.** -/
theorem IsFlatConnection.curvature_pullback (hA : IsFlatConnection A) {F : V → M} {z₀ : V}
    (hF : ContMDiffAt 𝓘(ℝ, V) I ∞ F z₀) (u v : V) : curvature (A.pullback F) z₀ u v = 0 := by
  have hF1 : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt 𝓘(ℝ, V) I F z :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hF.of_le (by simp)) |>.mono
      fun z hz ↦ hz.mdifferentiableAt one_ne_zero
  set e := extChartAt I (F z₀)
  set φ := e ∘ F
  have hφ : ContDiffAt ℝ ∞ φ z₀ := ((contMDiffAt_extChartAt (x := F z₀)).comp z₀ hF).contDiffAt
  have hy : φ z₀ ∈ e.target := e.map_source (mem_extChartAt_source _)
  have hev := MatrixOneForm.pullback_eq_extChartAt (A := A) hF1
  set b := A.pullback e.symm
  have hd : ∀ u v, directionalDerivative (A.pullback F) z₀ u v =
      directionalDerivative b (φ z₀) (fderiv ℝ φ z₀ u) (fderiv ℝ φ z₀ v) +
        b (φ z₀) (fderiv ℝ (fderiv ℝ φ) z₀ u v) := fun u v ↦ by
    ext i j
    obtain ⟨l, hl, hlv⟩ := exists_chartEntries hA.1 (F z₀) i j
    have hl0 := hl.contDiffAt (x := φ z₀)
      ((isOpen_extChartAt_target_of_boundaryless _).mem_nhds hy)
    have h1 := ((hl0.differentiableAt (by simp)).hasFDerivAt.comp z₀
      (hφ.differentiableAt (by simp)).hasFDerivAt)
    have h2 := ((hφ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
    have he : (fun z ↦ A.pullback F z v i j) =ᶠ[𝓝 z₀] fun z ↦ l (φ z) (fderiv ℝ φ z v) :=
      hev.mono fun z hz ↦ (congrFun (congrFun (hz.2 v) i) j).trans (hlv _ _).symm
    have h3 := h1.clm_apply (h2.clm_apply (hasFDerivAt_const v z₀))
    simp only [Function.comp_def] at h3
    simp only [Matrix.add_apply, directionalDerivative, Matrix.of_apply, he.fderiv_eq, h3.fderiv]
    have hb : ∀ w, (fun y ↦ b y w i j) = fun y ↦ l y w := fun w ↦
      funext fun y ↦ (hlv y w).symm
    rw [hb, fderiv_clm_apply (hl0.differentiableAt (by simp)) (differentiableAt_const _),
      show b (φ z₀) (fderiv ℝ (fderiv ℝ φ) z₀ u v) i j = _ from (hlv _ _).symm]
    simp [add_comm]
  have hval : ∀ v, A.pullback F z₀ v = b (φ z₀) (fderiv ℝ φ z₀ v) := hev.self_of_nhds.2
  have hs : fderiv ℝ (fderiv ℝ φ) z₀ u v = fderiv ℝ (fderiv ℝ φ) z₀ v u :=
    ((hφ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq u v
  have h0 : curvature b (φ z₀) (fderiv ℝ φ z₀ u) (fderiv ℝ φ z₀ v) = 0 := hA.2 _ _ hy _ _
  rw [← h0, curvature, curvature, hd, hd, hval, hval, hs]
  abel

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] [BoundarylessManifold I' N]

/-- The pullback of a connection along a smooth map is one. -/
theorem IsSUConnection.comap (hA : IsSUConnection A) {p : N → M} (hp : ContMDiff I' I ∞ p) :
    IsSUConnection (A.comap I' p) := by
  refine ⟨fun _ _ ↦ hA.conjTranspose_eq_neg _ _, fun _ _ ↦ hA.trace_eq_zero _ _,
    fun x v i j y hy ↦ ?_⟩
  have hop : IsOpen (extChartAt I' x).target := isOpen_extChartAt_target_of_boundaryless x
  have hs : ∀ z ∈ (extChartAt I' x).target,
      ContMDiffAt 𝓘(ℝ, E') I' ∞ (extChartAt I' x).symm z := fun z hz ↦
    (contMDiffOn_extChartAt_symm x).contMDiffAt (hop.mem_nhds hz)
  refine ((hA.contDiffOn.contDiffAt_pullback ((hp _).comp y (hs y hy)) v i j).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [hop.mem_nhds hy] with z hz
  rw [MatrixOneForm.pullback_comap ((hp _).mdifferentiableAt (by simp))
    ((hs z hz).mdifferentiableAt (by simp))]

end Canon

end
