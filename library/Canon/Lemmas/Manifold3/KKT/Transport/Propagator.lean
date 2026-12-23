/-
Propagators under orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Lemmas.Manifold3.KKT.Transport.Extension
import Canon.Lemmas.Manifold3.KKT.Transport.Frame
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Propagators under diffeomorphisms

An orientation-preserving diffeomorphism `Φ : M → N` carries a propagator `η` for a framing `τ`
to the pull-back of `η` by `Φ⁻¹ × Φ⁻¹`, a propagator for the image of `τ`.  At the diagonal the
change of coordinates lifts to the polar coordinates by Hadamard's lemma.

## Main definitions

* `Manifold.formImage Φ η`: the image of a form on pairs of points.

## Main result

* `Manifold.IsPropagator.image`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The image of a form on pairs of points under a diffeomorphism. -/
def formImage (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) (Prod.map Φ.symm Φ.symm) η

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The value of the image of a form. -/
theorem formImage_apply (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x y : N)
    (v : Fin 2 → E₃ × E₃) :
    formImage Φ η (x, y) v = η (Φ.symm x, Φ.symm y) fun i =>
      (mfderiv (𝓡 3) (𝓡 3) Φ.symm x (v i).1, mfderiv (𝓡 3) (𝓡 3) Φ.symm y (v i).2) := by
  have h := mfderiv_prodMap (p := (x, y)) (f := Φ.symm) (g := Φ.symm)
    (Φ.symm.mdifferentiable (by simp) x) (Φ.symm.mdifferentiable (by simp) y)
  show η (Φ.symm x, Φ.symm y) (fun i => mfderiv ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3))
    (Prod.map Φ.symm Φ.symm) (x, y) (v i)) = _
  erw [h]
  rfl

/-- A form smooth near the coordinates of every point of an open set, each read in its own
chart, is smooth there read in every chart. -/
theorem contDiffOn_formInChartB_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {k : ℕ}
    {η : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {s : Set X}
    (h : ∀ x ∈ s, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x))
    (x₀ : X) :
    ContDiffOn ℝ ∞ (formInChartB I x₀ η)
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' s) := by
  rintro z ⟨hz, hzs⟩
  have hzr : z ∈ range I := extChartAt_target_subset_range x₀ hz
  suffices hh : ContDiffWithinAt ℝ ∞ (formInChartB I x₀ η) (range I) z from
    hh.mono (inter_subset_left.trans (extChartAt_target_subset_range x₀))
  have heq := formInChart_eventuallyEq_pullback η x₀ hz
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hsrc : z ∈ ((extChartAt I x₀).symm ≫ extChartAt I ((extChartAt I x₀).symm z)).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, mem_extChartAt_source _⟩
  have hφ := contDiffWithinAt_ext_coord_change (I := I) (n := ∞)
    ((extChartAt I x₀).symm z) x₀ hsrc
  have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I ((extChartAt I x₀).symm z) η
      ((extChartAt I ((extChartAt I x₀).symm z) ∘ (extChartAt I x₀).symm) z')) (range I) z :=
    ContDiffWithinAt.comp (g := formInChartB I ((extChartAt I x₀).symm z) η) (t := range I) z
      (h _ hzs) hφ fun _ _ => mem_range_self _
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
    (h1.prodMk (hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr))

/-- A form smooth in every chart on an open set is smooth near the coordinates of each of its
points, read in the chart there. -/
theorem contDiffWithinAt_formInChartB_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {k : ℕ}
    {η : (x : X) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {s : Set X} (hs : IsOpen s) {x : X}
    (hx : x ∈ s)
    (h : ContDiffOn ℝ ∞ (formInChartB I x η)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x) := by
  refine (h _ ⟨mem_extChartAt_target x, by simpa using hx⟩).mono_of_mem_nhdsWithin ?_
  refine inter_mem (extChartAt_target_mem_nhdsWithin x) (mem_nhdsWithin_of_mem_nhds ?_)
  refine (continuousAt_extChartAt_symm (I := I) x).preimage_mem_nhds ?_
  rw [extChartAt_to_inv]
  exact hs.mem_nhds hx

section Value

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The image form pulled back by the image of a map of parameters is the form pulled back by
the map. -/
theorem formImage_comp_mfderiv (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (Q : P → N × N)
    (q : P) :
    (formImage Φ η (Q q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q) =
      (η (Prod.map Φ.symm Φ.symm (Q q))).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) (Prod.map Φ.symm Φ.symm ∘ Q) q) := by
  have h := mfderiv_diffeomorph_comp (Φ.symm.prodCongr Φ.symm) Q q
  rw [show mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) (Prod.map Φ.symm Φ.symm ∘ Q) q = _ from h]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A boundary value of a form gives the same boundary value of its image through the image of
the map of parameters. -/
theorem HasBoundaryValue.image (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Q : P → M × M}
    {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ} {G : P → E₃}
    (h : HasBoundaryValue η Q dom depth G) :
    HasBoundaryValue (formImage Φ η) (Prod.map Φ Φ ∘ Q) dom depth G := by
  obtain ⟨F, hF, hint, hface⟩ := h
  refine ⟨F, hF, fun q hq hpos => ?_, hface⟩
  have e : Prod.map Φ.symm Φ.symm ∘ (Prod.map Φ Φ ∘ Q) = Q :=
    funext fun x => Prod.ext (Φ.symm_apply_apply _) (Φ.symm_apply_apply _)
  rw [hint q hq hpos, formImage_comp_mfderiv, e]
  exact congrArg (fun p : M × M => (η p).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q)) (congrFun e q).symm

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The image form pulled back by a map of parameters, computed through a change of parameters
`R` which covers it. -/
theorem comp_fderiv_eq_formImage {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) {Q : P → N × N}
    {QM : P' → M × M} {R : P → P'} {x : P} (hR : DifferentiableAt ℝ R x)
    (hQM : MDifferentiableAt 𝓘(ℝ, P') ((𝓡 3).prod (𝓡 3)) QM (R x))
    (hev : QM ∘ R =ᶠ[𝓝 x] Prod.map Φ.symm Φ.symm ∘ Q) :
    ((η (QM (R x))).compContinuousLinearMap
        (show P' →L[ℝ] E₃ × E₃ from
          mfderiv 𝓘(ℝ, P') ((𝓡 3).prod (𝓡 3)) QM (R x))).compContinuousLinearMap (fderiv ℝ R x) =
      (formImage Φ η (Q x)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x) := by
  rw [formImage_comp_mfderiv, ← hev.mfderiv_eq]
  have hv : (Prod.map Φ.symm Φ.symm (Q x)) = QM (R x) := hev.self_of_nhds.symm
  have h1 : mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) (QM ∘ R) x =
      (show P' →L[ℝ] E₃ × E₃ from mfderiv 𝓘(ℝ, P') ((𝓡 3).prod (𝓡 3)) QM (R x)).comp
        (fderiv ℝ R x) :=
    (mfderiv_comp x hQM hR.mdifferentiableAt).trans
      (congrArg (fun L : P →L[ℝ] P' =>
        (show P' →L[ℝ] E₃ × E₃ from mfderiv 𝓘(ℝ, P') ((𝓡 3).prod (𝓡 3)) QM (R x)).comp L)
        mfderiv_eq_fderiv)
  rw [h1, hv]
  rfl

/-- The pull-back of a form smooth near a point by a map of parameters smooth near a preimage is
smooth there. -/
theorem contDiffAt_comp_mfderiv {Q : P → N × N} {q : P}
    (hQ : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) ∞ Q x)
    {θ : (p : N × N) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) (Q q) θ)
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) (Q q) (Q q))) :
    ContDiffAt ℝ ∞ (fun x => ((θ (Q x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x) : P [⋀^Fin 2]→L[ℝ] ℝ)) q := by
  have h := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, P)) hQ hθ
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  have e : formInChartB 𝓘(ℝ, P) q (pullback 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q θ) =
      fun x => ((θ (Q x)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x) : P [⋀^Fin 2]→L[ℝ] ℝ) := by
    funext x
    ext v
    simp only [formInChart_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq]
    show θ (Q x) (fun i => mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x
      (tangentCoordChange 𝓘(ℝ, P) q x x (v i))) = _
    refine congrArg (θ (Q x)) (funext fun i => ?_)
    exact congrArg (fun u : P => mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x u)
      (congrArg (fun T : P →L[ℝ] P => T (v i)) (tangentCoordChange_modelSpace_eq_id 𝓘(ℝ, P) q x x))
  rwa [e, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] at h

end Value

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The change of coordinates of a diffeomorphism between the chart at `c'` and the chart at
`c`. -/
def transition (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) : E₃ → E₃ :=
  extChartAt (𝓡 3) c ∘ Φ.symm ∘ (extChartAt (𝓡 3) c').symm

/-- The domain of the change of coordinates. -/
def transitionDomain (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) : Set E₃ :=
  (extChartAt (𝓡 3) c').target ∩
    (Φ.symm ∘ (extChartAt (𝓡 3) c').symm) ⁻¹' (extChartAt (𝓡 3) c).source

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The domain of the change of coordinates is open. -/
theorem isOpen_transitionDomain (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) :
    IsOpen (transitionDomain Φ c c') :=
  (Φ.symm.continuous.comp_continuousOn (continuousOn_extChartAt_symm c')).isOpen_inter_preimage
    (isOpen_extChartAt_target c') (isOpen_extChartAt_source c)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The point of coordinates `transition z` is the preimage of the point of coordinates `z`. -/
theorem symm_transition (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) {z : E₃}
    (hz : z ∈ transitionDomain Φ c c') :
    (extChartAt (𝓡 3) c).symm (transition Φ c c' z) = Φ.symm ((extChartAt (𝓡 3) c').symm z) :=
  (extChartAt (𝓡 3) c).left_inv hz.2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The change of coordinates takes its domain into the image of the chart at `c`. -/
theorem transition_mem_target (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) {z : E₃}
    (hz : z ∈ transitionDomain Φ c c') : transition Φ c c' z ∈ (extChartAt (𝓡 3) c).target :=
  (extChartAt (𝓡 3) c).map_source hz.2

/-- The change of coordinates is smooth on its domain. -/
theorem contDiffOn_transition (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) :
    ContDiffOn ℝ ∞ (transition Φ c c') (transitionDomain Φ c c') := by
  have h : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (transition Φ c c') (transitionDomain Φ c c') := by
    refine (contMDiffOn_extChartAt (x := c)).comp ?_ fun z hz => ?_
    · exact Φ.symm.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt_symm c').mono inter_subset_left)
    · simpa [extChartAt_source] using hz.2
  exact contMDiffOn_iff_contDiffOn.1 h

/-- The derivative of the change of coordinates: the differential of `Φ⁻¹` between the changes
of coordinates of tangent vectors. -/
theorem fderiv_transition (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) {z : E₃}
    (hz : z ∈ transitionDomain Φ c c') (v : E₃) :
    fderiv ℝ (transition Φ c c') z v =
      tangentCoordChange (𝓡 3) (Φ.symm ((extChartAt (𝓡 3) c').symm z)) c
          (Φ.symm ((extChartAt (𝓡 3) c').symm z))
        (mfderiv (𝓡 3) (𝓡 3) Φ.symm ((extChartAt (𝓡 3) c').symm z)
          (tangentCoordChange (𝓡 3) c' ((extChartAt (𝓡 3) c').symm z)
            ((extChartAt (𝓡 3) c').symm z) v)) := by
  set p := (extChartAt (𝓡 3) c').symm z with hp
  have hps : p ∈ (chartAt E₃ c').source := by
    have := (extChartAt (𝓡 3) c').map_target hz.1
    rwa [extChartAt_source, ← hp] at this
  have hps' : Φ.symm p ∈ (chartAt E₃ c).source := by
    simpa [extChartAt_source, hp] using hz.2
  have hzp : extChartAt (𝓡 3) c' p = z := (extChartAt (𝓡 3) c').right_inv hz.1
  have e1 : mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c').symm z =
      tangentCoordChange (𝓡 3) c' p p := by
    have := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hps
    rwa [hzp, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at this
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c').symm z := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz.1
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c) (Φ.symm p) :=
    mdifferentiableAt_extChartAt hps'
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (Φ.symm ∘ (extChartAt (𝓡 3) c').symm) z :=
    (Φ.symm.mdifferentiable (by simp) _).comp z h1
  have e : mfderiv (𝓡 3) (𝓡 3) (transition Φ c c') z =
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c) (Φ.symm p)).comp
        ((mfderiv (𝓡 3) (𝓡 3) Φ.symm p).comp
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c').symm z)) := by
    rw [show transition Φ c c' = extChartAt (𝓡 3) c ∘ (Φ.symm ∘ (extChartAt (𝓡 3) c').symm)
      from rfl, mfderiv_comp z h3 h2, mfderiv_comp z (Φ.symm.mdifferentiable (by simp) _) h1]
    rfl
  rw [← mfderiv_eq_fderiv, e, e1, mfderiv_extChartAt_eq_tangentCoordChange hps']
  rfl

/-- The direction in the image framing is the direction in the framing of the transported
vector. -/
theorem framedDirection_mapFraming (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (c : M) (c' : N) {z : E₃}
    (hz : z ∈ transitionDomain Φ c c') (v : E₃) :
    framedDirection c' (mapFraming Φ (by simp) τ) (z, v) =
      framedDirection c τ (transition Φ c c' z, fderiv ℝ (transition Φ c c') z v) := by
  simp only [framedDirection, symm_transition Φ c c' hz, fderiv_transition Φ c c' hz]
  set p := (extChartAt (𝓡 3) c').symm z
  have hps : Φ.symm p ∈ (extChartAt (𝓡 3) c).source := hz.2
  set w := tangentCoordChange (𝓡 3) c' p p v
  set u : E₃ := mfderiv (𝓡 3) (𝓡 3) Φ.symm p w with hu
  have hback : tangentCoordChange (𝓡 3) c (Φ.symm p) (Φ.symm p)
      (tangentCoordChange (𝓡 3) (Φ.symm p) c (Φ.symm p) u) = u :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source (Φ.symm p), hps⟩,
      mem_extChartAt_source (Φ.symm p)⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source (Φ.symm p)))
  refine ((mapFraming Φ (by simp) τ p).symm_apply_eq.2 ?_).trans
    (congrArg₂ (fun (m : M) (x : E₃) => ((τ m).symm x : E₃))
      (symm_transition Φ c c' hz).symm hback.symm)
  show (w : E₃) = mapFraming Φ (by simp) τ p ((τ (Φ.symm p)).symm u)
  rw [mapFraming_eq_mfderiv, LinearEquiv.apply_symm_apply]
  have h : (mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm p)).comp (mfderiv (𝓡 3) (𝓡 3) Φ.symm p) =
      ContinuousLinearMap.id ℝ E₃ := by
    rw [← mfderiv_comp p (Φ.mdifferentiable (by simp) _) (Φ.symm.mdifferentiable (by simp) _)]
    have e : (Φ ∘ Φ.symm : N → N) = id := funext Φ.apply_symm_apply
    rw [e]
    exact mfderiv_id
  exact (congrArg (fun L : E₃ →L[ℝ] E₃ => L w) h).symm

/-- The derivative of the change of coordinates is injective. -/
theorem fderiv_transition_ne_zero (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (c : M) (c' : N) {z : E₃}
    (hz : z ∈ transitionDomain Φ c c') {v : E₃} (hv : v ≠ 0) :
    fderiv ℝ (transition Φ c c') z v ≠ 0 := by
  intro h
  have hrev : Φ ((extChartAt (𝓡 3) c).symm (transition Φ c c' z)) ∈
      (extChartAt (𝓡 3) c').source := by
    rw [symm_transition Φ c c' hz, Φ.apply_symm_apply]
    exact (extChartAt (𝓡 3) c').map_target hz.1
  have hev : (fun x => transition Φ.symm c' c (transition Φ c c' x)) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_transitionDomain Φ c c').mem_nhds hz] with x hx
    show extChartAt (𝓡 3) c' (Φ ((extChartAt (𝓡 3) c).symm (transition Φ c c' x))) = x
    rw [symm_transition Φ c c' hx, Φ.apply_symm_apply]
    exact (extChartAt (𝓡 3) c').right_inv hx.1
  have hd1 : DifferentiableAt ℝ (transition Φ c c') z :=
    ((contDiffOn_transition Φ c c').differentiableOn (by simp)).differentiableAt
      ((isOpen_transitionDomain Φ c c').mem_nhds hz)
  have hd2 : DifferentiableAt ℝ (transition Φ.symm c' c) (transition Φ c c' z) :=
    ((contDiffOn_transition Φ.symm c' c).differentiableOn (by simp)).differentiableAt
      ((isOpen_transitionDomain Φ.symm c' c).mem_nhds ⟨transition_mem_target Φ c c' hz, hrev⟩)
  have hc := (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).congr_of_eventuallyEq
    (hev.symm : id =ᶠ[𝓝 z] _)
  have := congrArg (fun L : E₃ →L[ℝ] E₃ => L v) (hc.unique (hasFDerivAt_id z))
  simp [h] at this
  exact hv this.symm

/-- The direction in a smooth frame is smooth in the coordinates of the point and the vector. -/
theorem contDiffAt_framedDirection {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {U : Set M}
    (hU : IsOpen U)
    (h : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U)
    (x₀ : M) {w : E₃ × E₃} (hw : w.1 ∈ (extChartAt (𝓡 3) x₀).target)
    (hwU : (extChartAt (𝓡 3) x₀).symm w.1 ∈ U) :
    ContDiffAt ℝ ∞ (framedDirection x₀ τ) w := by
  set p₀ := (extChartAt (𝓡 3) x₀).symm w.1
  have hp₀ : p₀ ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hw
  have hp₀c : p₀ ∈ (chartAt E₃ x₀).source := by simpa [extChartAt_source] using hp₀
  set c : Fin 3 → E₃ → E₃ := fun i z =>
    tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀ ((extChartAt (𝓡 3) x₀).symm z)
      (τ ((extChartAt (𝓡 3) x₀).symm z) (EuclideanSpace.single i 1)) with hc
  have hci : ∀ i, ContDiffAt ℝ ∞ (c i) w.1 := by
    intro i
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun p => (⟨p, τ p (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M)) p₀ :=
      (h.contMDiffOn i).contMDiffAt (hU.mem_nhds hwU)
    have h2 := (Bundle.Trivialization.contMDiffAt_section_iff
      (trivializationAt E₃ (TangentSpace (𝓡 3)) x₀)
      (by simpa [TangentBundle.trivializationAt_baseSet] using hp₀c)).1 h1
    have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm w.1 :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hw)
    have h3 := contMDiffAt_iff_contDiffAt.1 (h2.comp w.1 hs)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hw] with z hz
    rfl
  set L : E₃ → E₃ →L[ℝ] E₃ := fun z => ∑ i : Fin 3,
    (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (c i z) with hL
  have hLd : ContDiffAt ℝ ∞ L w.1 := by
    simp only [hL]
    exact ContDiffAt.sum fun i _ =>
      ((ContinuousLinearMap.smulRightL ℝ E₃ E₃ (EuclideanSpace.proj (𝕜 := ℝ) i)).contDiff.contDiffAt).comp
        w.1 (hci i)
  have hLe : ∀ z, ∀ v : E₃, L z v = tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
      ((extChartAt (𝓡 3) x₀).symm z) (τ ((extChartAt (𝓡 3) x₀).symm z) v) := by
    intro z v
    let A : E₃ →ₗ[ℝ] E₃ := (tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
      ((extChartAt (𝓡 3) x₀).symm z)).toLinearMap.comp
        (τ ((extChartAt (𝓡 3) x₀).symm z)).toLinearMap
    have hA : ((L z : E₃ →L[ℝ] E₃) : E₃ →ₗ[ℝ] E₃) = A := by
      refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      show L z (EuclideanSpace.single j 1) = c j z
      simp [hL, PiLp.single_apply, ite_smul]
    exact congrArg (fun T : E₃ →ₗ[ℝ] E₃ => T v) hA
  classical
  set K : E₃ → E₃ ≃ₗ[ℝ] E₃ := fun z =>
    if hz : (extChartAt (𝓡 3) x₀).symm z ∈ (extChartAt (𝓡 3) x₀).source then
      (τ ((extChartAt (𝓡 3) x₀).symm z)).trans
        { toFun := tangentCoordChange (𝓡 3) ((extChartAt (𝓡 3) x₀).symm z) x₀
              ((extChartAt (𝓡 3) x₀).symm z)
          invFun := tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
              ((extChartAt (𝓡 3) x₀).symm z)
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun v => (tangentCoordChange_comp
              ⟨⟨mem_extChartAt_source _, hz⟩, mem_extChartAt_source _⟩).trans
                (tangentCoordChange_self (mem_extChartAt_source _))
          right_inv := fun v => (tangentCoordChange_comp
              ⟨⟨hz, mem_extChartAt_source _⟩, hz⟩).trans (tangentCoordChange_self hz) }
    else LinearEquiv.refl ℝ E₃ with hK
  have hKz : ∀ z, (extChartAt (𝓡 3) x₀).symm z ∈ (extChartAt (𝓡 3) x₀).source →
      L z = ((K z).toContinuousLinearEquiv : E₃ →L[ℝ] E₃) := by
    intro z hz
    ext1 v
    rw [hLe, hK]
    simp only [dif_pos hz]
    rfl
  have hinv : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (L z)) w.1 := by
    refine ContDiffAt.comp (g := (ContinuousLinearMap.inverse : (E₃ →L[ℝ] E₃) → E₃ →L[ℝ] E₃))
      (f := L) w.1 ?_ hLd
    rw [hKz w.1 hp₀]
    exact contDiffAt_map_inverse _
  have hfin : ContDiffAt ℝ ∞ (fun q : E₃ × E₃ => ContinuousLinearMap.inverse (L q.1) q.2) w :=
    (ContDiffAt.comp (g := fun z => ContinuousLinearMap.inverse (L z)) (f := Prod.fst) w hinv
      (contDiff_fst.contDiffAt (x := w))).clm_apply (contDiff_snd.contDiffAt (x := w))
  refine hfin.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ q in 𝓝 w, q.1 ∈ (extChartAt (𝓡 3) x₀).target :=
    continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hw)
  filter_upwards [hev] with q hq
  have hs := (extChartAt (𝓡 3) x₀).map_target hq
  rw [hKz q.1 hs, ContinuousLinearMap.inverse_equiv]
  show framedDirection x₀ τ q = (K q.1).symm q.2
  simp only [hK, dif_pos hs, framedDirection]
  rfl

/-- A smooth map agreeing near `z` with a given one and defined on the whole space. -/
theorem exists_contDiff_eventuallyEq {ψ : E₃ → E₃} {U : Set E₃} (hU : IsOpen U) {z : E₃}
    (hz : z ∈ U) (hψ : ContDiffOn ℝ ∞ ψ U) :
    ∃ g : E₃ → E₃, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] ψ := by
  obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz)
  let χ : ContDiffBump z := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun x => χ x • ψ x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact χ.contDiff.contDiffAt.smul (hψ.contDiffAt (hU.mem_nhds hx))
    · have hev : (fun x => χ x • ψ x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          fun h => hx (hsub h)] with y hy
        have hd : ε ≤ dist y z := le_of_lt (not_le.1 hy)
        rw [χ.zero_of_le_dist hd, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [show χ x = 1 from hx]

section Faces

variable [T2Space M] [T2Space N]

/-- The projection of the parameters of the diagonal face to the point and the vector. -/
def diagonalProj : E₃ × ℝ × E₃ →L[ℝ] E₃ × E₃ :=
  (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)).prod
    ((ContinuousLinearMap.snd ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃)))

/-- The inclusion of the point and the vector in the parameters, at depth zero. -/
def diagonalIncl : E₃ × E₃ →L[ℝ] E₃ × ℝ × E₃ :=
  (ContinuousLinearMap.fst ℝ E₃ E₃).prod
    ((0 : E₃ × E₃ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ E₃ E₃))

/-- Hadamard's lemma for the increments of a smooth map: they are `t` times a smooth function of
`(z, t, ω)`, which at `t = 0` is the derivative at `z` of the map applied to `ω`. -/
theorem exists_polarLift {g : E₃ → E₃} (hg : ContDiff ℝ ∞ g) :
    ∃ Δ : E₃ × ℝ × E₃ → E₃, ContDiff ℝ ∞ Δ ∧
      (∀ q, q.2.1 • Δ q = g (polarMap q).2 - g q.1) ∧
      ∀ (z w : E₃), Δ (z, 0, w) = fderiv ℝ g z w := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine ⟨fun q : E₃ × ℝ × E₃ =>
      ∫ s in (0 : ℝ)..1, fderiv ℝ g (q.1 + s • q.2.1 • q.2.2) q.2.2,
    contDiff_intervalIntegral_of_contDiff
      (ψ := fun (q : E₃ × ℝ × E₃) (s : ℝ) => fderiv ℝ g (q.1 + s • q.2.1 • q.2.2) q.2.2) ?_, fun q => ?_,
    fun z w => ?_⟩
  · exact (hD.comp (contDiff_fst.fst.add
      (contDiff_snd.smul (contDiff_fst.snd.fst.smul contDiff_fst.snd.snd)))).clm_apply
        contDiff_fst.snd.snd
  · have hf : ContDiff ℝ ∞ fun x => g (q.1 + x) := hg.comp (contDiff_const.add contDiff_id)
    have h := Hadamard.meanFDeriv_apply hf (q.2.1 • q.2.2)
    rw [add_zero] at h
    show q.2.1 • _ = g (q.1 + q.2.1 • q.2.2) - g q.1
    rw [← h, Hadamard.meanFDeriv, ContinuousLinearMap.intervalIntegral_apply,
      ← intervalIntegral.integral_smul]
    · refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [fderiv_comp_add_left, map_smul]
    · exact (((hf.fderiv_right (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp
        (continuous_id.smul continuous_const)).intervalIntegrable 0 1)
  · simp

/-- The image of a propagator's boundary value on the diagonal. -/
theorem HasDiagonalValue.image {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {e : E₃ → M} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) {e 0}ᶜ)
    (h : ∀ c, HasDiagonalValue η e τ c) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hsm : ∀ p : N × N, p.1 ≠ p.2 → p.1 ≠ Φ (e 0) → p.2 ≠ Φ (e 0) →
      ContDiffWithinAt ℝ ∞ (formInChartB ((𝓡 3).prod (𝓡 3)) p (formImage Φ η))
        (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) p p))
    (c' : N) :
    HasDiagonalValue (formImage Φ η) (Φ ∘ e) (mapFraming Φ (by simp) τ) c' := by
  classical
  set φ := extChartAt (𝓡 3) c' with hφ
  set Q : E₃ × ℝ × E₃ → N × N :=
    fun q => (φ.symm (polarMap q).1, φ.symm (polarMap q).2) with hQ
  set dom := polarDomain c' ∩ {q | φ.symm (polarMap q).1 ≠ (Φ ∘ e) 0 ∧
      φ.symm (polarMap q).2 ≠ (Φ ∘ e) 0} with hdom
  set f : E₃ × ℝ × E₃ → (E₃ × ℝ × E₃) [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (formImage Φ η (Q q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) Q q) with hf
  set W : Set E₃ := φ.target ∩ φ.symm ⁻¹' {(Φ ∘ e) 0}ᶜ with hW
  have hWo : IsOpen W := (continuousOn_extChartAt_symm c').isOpen_inter_preimage
    (isOpen_extChartAt_target c') isOpen_compl_singleton
  have hp2 : Continuous fun q : E₃ × ℝ × E₃ => (polarMap q).2 :=
    continuous_fst.add (continuous_snd.fst.smul continuous_snd.snd)
  set O : Set (E₃ × ℝ × E₃) := {q | q.1 ∈ W ∧ (polarMap q).2 ∈ W ∧ q.2.2 ≠ 0} with hO
  have hOo : IsOpen O := (hWo.preimage continuous_fst).inter ((hWo.preimage hp2).inter
    (isOpen_compl_singleton.preimage continuous_snd.snd))
  have hdomO : ∀ q, q ∈ dom ↔ q ∈ O ∧ 0 ≤ q.2.1 := fun q =>
    ⟨fun hq => ⟨⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2.1, hq.2.2⟩, hq.1.2.2.2⟩, hq.1.2.2.1⟩,
      fun hq => ⟨⟨hq.1.1.1, hq.1.2.1.1, hq.2, hq.1.2.2⟩, hq.1.1.2, hq.1.2.1.2⟩⟩
  set T : Set (E₃ × ℝ × E₃) := {q ∈ dom | 0 < q.2.1} with hT
  have hQsm : ∀ q ∈ O, ∀ᶠ x in 𝓝 q,
      ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) ∞ Q x := by
    intro q hq
    filter_upwards [hOo.mem_nhds hq] with x hx
    have h1 : ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) (𝓡 3) ∞ (fun q : E₃ × ℝ × E₃ => φ.symm q.1) x :=
      ((contMDiffOn_extChartAt_symm c').contMDiffAt
        ((isOpen_extChartAt_target c').mem_nhds hx.1.1)).comp x
          (contDiff_fst (𝕜 := ℝ)).contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) (𝓡 3) ∞
        (fun q : E₃ × ℝ × E₃ => φ.symm (polarMap q).2) x :=
      ((contMDiffOn_extChartAt_symm c').contMDiffAt
        ((isOpen_extChartAt_target c').mem_nhds hx.2.1.1)).comp x
          ((contDiff_fst (𝕜 := ℝ)).add (contDiff_snd.fst.smul contDiff_snd.snd)).contMDiff.contMDiffAt
    exact h1.prodMk h2
  have hfT : ∀ q ∈ O, 0 < q.2.1 → ContDiffAt ℝ ∞ f q := by
    intro q hq hpos
    refine contDiffAt_comp_mfderiv (hQsm q hq) (hsm _ (fun heq => hq.2.2 ?_) hq.1.2 hq.2.1.2)
    have h1 : q.1 = q.1 + q.2.1 • q.2.2 := φ.symm.injOn hq.1.1 hq.2.1.1 heq
    have h2 : q.2.1 • q.2.2 = 0 := by simpa using h1
    exact (smul_eq_zero.1 h2).resolve_left hpos.ne'
  have hloc : ∀ q ∈ dom, ∃ U, IsOpen U ∧ q ∈ U ∧
      ∃ G : E₃ × ℝ × E₃ → (E₃ × ℝ × E₃) [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ G (dom ∩ U) ∧ (∀ x ∈ T ∩ U, G x = f x) ∧
        (q.2.1 = 0 → ∀ a b : E₃ × ℝ × E₃, a.2.1 = 0 → b.2.1 = 0 →
          G q ![a, b] = solidAngleForm (framedDirection c' (mapFraming Φ (by simp) τ) (q.1, q.2.2))
            ![fderiv ℝ (fun x : E₃ × ℝ × E₃ =>
                framedDirection c' (mapFraming Φ (by simp) τ) (x.1, x.2.2)) q a,
              fderiv ℝ (fun x : E₃ × ℝ × E₃ =>
                framedDirection c' (mapFraming Φ (by simp) τ) (x.1, x.2.2)) q b]) := by
    intro q hq
    obtain ⟨hqO, hq0⟩ := (hdomO q).1 hq
    rcases hq0.lt_or_eq with hpos | hzero
    · exact ⟨O ∩ {x | 0 < x.2.1}, hOo.inter (isOpen_lt continuous_const continuous_snd.fst),
        ⟨hqO, hpos⟩, f, fun x hx => (hfT x hx.2.1 hx.2.2).contDiffWithinAt, fun x _ => rfl,
        fun h0 => absurd h0 hpos.ne'⟩
    set c : M := Φ.symm (φ.symm q.1) with hc
    set ψ := transition Φ c c' with hψ
    have hzD : q.1 ∈ transitionDomain Φ c c' := ⟨hqO.1.1, mem_extChartAt_source c⟩
    obtain ⟨g, hg, hgψ⟩ := exists_contDiff_eventuallyEq (isOpen_transitionDomain Φ c c') hzD
      (contDiffOn_transition Φ c c')
    obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem hgψ
      ((isOpen_transitionDomain Φ c c').inter hWo |>.mem_nhds ⟨hzD, hqO.1⟩))
    have hVg : ∀ z ∈ V, g z = ψ z := fun z hz => (hV hz).1
    have hVd : ∀ z ∈ V, fderiv ℝ g z = fderiv ℝ ψ z := fun z hz =>
      (eventuallyEq_of_mem (hVo.mem_nhds hz) hVg).fderiv_eq
    have hVM : ∀ z ∈ V, g z ∈ (extChartAt (𝓡 3) c).target ∧
        (extChartAt (𝓡 3) c).symm (g z) = Φ.symm (φ.symm z) ∧
        (extChartAt (𝓡 3) c).symm (g z) ≠ e 0 := by
      intro z hz
      obtain ⟨hzD', hzW⟩ := (hV hz).2
      rw [hVg z hz, hψ, symm_transition Φ c c' hzD']
      refine ⟨transition_mem_target Φ c c' hzD', rfl, fun h' => hzW.2 ?_⟩
      show φ.symm z = Φ (e 0)
      rw [← h', Φ.apply_symm_apply]
    obtain ⟨Δ, hΔ, hΔeq, hΔ0⟩ := exists_polarLift hg
    set R : E₃ × ℝ × E₃ → E₃ × ℝ × E₃ := fun x => (g x.1, x.2.1, Δ x) with hR
    have hRd : ContDiff ℝ ∞ R := (hg.comp contDiff_fst).prodMk (contDiff_snd.fst.prodMk hΔ)
    have hRp : ∀ x, (polarMap (R x)).2 = g (polarMap x).2 := fun x => by
      show g x.1 + x.2.1 • Δ x = _
      rw [hΔeq]
      abel
    set U : Set (E₃ × ℝ × E₃) :=
      {x | x.1 ∈ V ∧ (polarMap x).2 ∈ V ∧ x.2.2 ≠ 0 ∧ Δ x ≠ 0} with hU
    have hUo : IsOpen U := (hVo.preimage continuous_fst).inter ((hVo.preimage hp2).inter
      ((isOpen_compl_singleton.preimage continuous_snd.snd).inter
        (isOpen_compl_singleton.preimage hΔ.continuous)))
    have hq1 : (polarMap q).2 = q.1 := by
      show q.1 + q.2.1 • q.2.2 = q.1
      rw [← hzero, zero_smul, add_zero]
    have hqU : q ∈ U := by
      refine ⟨hzV, by rw [hq1]; exact hzV, hqO.2.2, ?_⟩
      have : q = (q.1, 0, q.2.2) := Prod.ext rfl (Prod.ext hzero.symm rfl)
      rw [this, hΔ0, hVd _ hzV]
      exact fderiv_transition_ne_zero Φ c c' hzD hqO.2.2
    obtain ⟨F, hF, hFint, hFface⟩ := h c
    have hmaps : ∀ x ∈ dom ∩ U, R x ∈ polarDomain c ∩
        {y | (extChartAt (𝓡 3) c).symm (polarMap y).1 ≠ e 0 ∧
          (extChartAt (𝓡 3) c).symm (polarMap y).2 ≠ e 0} := by
      intro x hx
      refine ⟨⟨(hVM _ hx.2.1).1, ?_, ((hdomO x).1 hx.1).2, hx.2.2.2.2⟩, (hVM _ hx.2.1).2.2, ?_⟩
      · rw [hRp]
        exact (hVM _ hx.2.2.1).1
      · rw [hRp]
        exact (hVM _ hx.2.2.1).2.2
    refine ⟨U, hUo, hqU, fun x => (F (R x)).compContinuousLinearMap (fderiv ℝ R x), ?_, ?_, ?_⟩
    · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (f := fun x => (F (R x), fderiv ℝ R x))
        ((hF.comp hRd.contDiffOn hmaps).prodMk
          (hRd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffOn)
    · rintro x ⟨⟨hxd, hxpos⟩, hxU⟩
      set QM : E₃ × ℝ × E₃ → M × M := fun y =>
        ((extChartAt (𝓡 3) c).symm (polarMap y).1, (extChartAt (𝓡 3) c).symm (polarMap y).2)
      have hev : QM ∘ R =ᶠ[𝓝 x] Prod.map Φ.symm Φ.symm ∘ Q := by
        filter_upwards [hUo.mem_nhds hxU] with y hy
        refine Prod.ext (hVM _ hy.1).2.1 ?_
        show (extChartAt (𝓡 3) c).symm (polarMap (R y)).2 = _
        rw [hRp]
        exact (hVM _ hy.2.1).2.1
      have hint := hFint (R x) (hmaps x ⟨hxd, hxU⟩) fun _ => hxpos
      have hQMd : MDifferentiableAt 𝓘(ℝ, E₃ × ℝ × E₃) ((𝓡 3).prod (𝓡 3)) QM (R x) := by
        have hmem := hmaps x ⟨hxd, hxU⟩
        have h1 : ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) (𝓡 3) ∞
            (fun y : E₃ × ℝ × E₃ => (extChartAt (𝓡 3) c).symm y.1) (R x) :=
          ((contMDiffOn_extChartAt_symm c).contMDiffAt
            ((isOpen_extChartAt_target c).mem_nhds hmem.1.1)).comp _
              (contDiff_fst (𝕜 := ℝ)).contMDiff.contMDiffAt
        have hp : ContDiff ℝ ∞ fun y : E₃ × ℝ × E₃ => (polarMap y).2 :=
          contDiff_fst.add (contDiff_snd.fst.smul contDiff_snd.snd)
        have h2 : ContMDiffAt 𝓘(ℝ, E₃ × ℝ × E₃) (𝓡 3) ∞
            (fun y : E₃ × ℝ × E₃ => (extChartAt (𝓡 3) c).symm (polarMap y).2) (R x) :=
          ((contMDiffOn_extChartAt_symm c).contMDiffAt
            ((isOpen_extChartAt_target c).mem_nhds hmem.1.2.1)).comp (R x)
              hp.contMDiff.contMDiffAt
        exact (h1.prodMk h2).mdifferentiableAt (by simp)
      show (F (R x)).compContinuousLinearMap (fderiv ℝ R x) = f x
      rw [hint]
      exact comp_fderiv_eq_formImage Φ η ((hRd.differentiable (by simp)) x) hQMd hev
    · intro h0 a b ha hb
      set π := diagonalProj
      set ι := diagonalIncl
      have hqι : ι (π q) = q := Prod.ext rfl (Prod.ext h0.symm rfl)
      have hRι : ∀ p : E₃ × E₃, R (ι p) = (g p.1, 0, fderiv ℝ g p.1 p.2) := fun p =>
        Prod.ext rfl (Prod.ext rfl (hΔ0 p.1 p.2))
      have hRt : ∀ v : E₃ × ℝ × E₃, (fderiv ℝ R q v).2.1 = v.2.1 := by
        intro v
        have h1 : (fun x => (R x).2.1) = fun x : E₃ × ℝ × E₃ => x.2.1 := rfl
        have h2 := ((hRd.differentiable (by simp)) q).hasFDerivAt.snd.fst
        rw [h1] at h2
        exact (congrArg (fun L : E₃ × ℝ × E₃ →L[ℝ] ℝ => L v)
          (h2.unique (hasFDerivAt_id q).snd.fst)).trans rfl
      have hRq : (R q).2.1 = 0 := h0
      have hτ' := isLocalFrameOn_mapFraming_preimage Φ hτ
      have hz' : φ.symm q.1 ∈ Φ.symm ⁻¹' ({e 0}ᶜ : Set M) := by
        intro h'
        refine hqO.1.2 (show φ.symm q.1 = Φ (e 0) from ?_)
        rw [← (show Φ.symm (φ.symm q.1) = e 0 from h'), Φ.apply_symm_apply]
      have hd' : DifferentiableAt ℝ (framedDirection c' (mapFraming Φ (by simp) τ)) (π q) :=
        (contDiffAt_framedDirection (isOpen_compl_singleton.preimage Φ.symm.continuous) hτ' c'
          (w := π q) hqO.1.1 hz').differentiableAt (by simp)
      have hdM : DifferentiableAt ℝ (framedDirection c τ) (π (R q)) :=
        (contDiffAt_framedDirection isOpen_compl_singleton hτ c (w := π (R q))
          (hVM _ hzV).1 (hVM _ hzV).2.2).differentiableAt (by simp)
      have hev : (fun p => framedDirection c τ (π (R (ι p)))) =ᶠ[𝓝 (π q)]
          framedDirection c' (mapFraming Φ (by simp) τ) := by
        filter_upwards [(hVo.preimage continuous_fst).mem_nhds
          (show π q ∈ Prod.fst ⁻¹' V from hzV)] with p hp
        rw [hRι]
        show framedDirection c τ (g p.1, fderiv ℝ g p.1 p.2) = _
        rw [hVg _ hp, hVd _ hp]
        exact (framedDirection_mapFraming Φ τ c c' (hV hp).2.1 p.2).symm
      have hval : framedDirection c τ (π (R q)) =
          framedDirection c' (mapFraming Φ (by simp) τ) (π q) := by
        have := hev.self_of_nhds
        simp only [hqι] at this
        exact this
      have hder : ∀ v : E₃ × ℝ × E₃, v.2.1 = 0 →
          fderiv ℝ (fun y => framedDirection c τ (π y)) (R q) (fderiv ℝ R q v) =
            fderiv ℝ (fun y => framedDirection c' (mapFraming Φ (by simp) τ) (π y)) q v := by
        intro v hv
        have hvι : ι (π v) = v := Prod.ext rfl (Prod.ext hv.symm rfl)
        have hA : HasFDerivAt (fun y => framedDirection c τ (π y))
            (fderiv ℝ (fun y => framedDirection c τ (π y)) (R q)) (R q) :=
          (hdM.comp (R q) π.differentiableAt).hasFDerivAt
        have hB := (hA.comp q ((hRd.differentiable (by simp)) q).hasFDerivAt)
        rw [← hqι] at hB
        have hC := (hB.comp (π q) ι.hasFDerivAt).congr_of_eventuallyEq hev.symm
        rw [hqι] at hC
        have hD : HasFDerivAt (fun y => framedDirection c' (mapFraming Φ (by simp) τ) (π y))
            ((fderiv ℝ (framedDirection c' (mapFraming Φ (by simp) τ)) (π q)).comp π) q :=
          hd'.hasFDerivAt.comp q π.hasFDerivAt
        rw [hD.fderiv, hC.fderiv]
        simp only [ContinuousLinearMap.comp_apply, hvι]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        show ⇑(fderiv ℝ R q) ∘ ![a, b] = ![fderiv ℝ R q a, fderiv ℝ R q b] from
          funext fun i => by fin_cases i <;> rfl]
      refine (hFface 0 (R q) (hmaps q ⟨hq, hqU⟩) hRq _ _ ((hRt a).trans ha)
        ((hRt b).trans hb)).trans ?_
      show solidAngleForm (framedDirection c τ (π (R q)))
          ![fderiv ℝ (fun y => framedDirection c τ (π y)) (R q) (fderiv ℝ R q a),
            fderiv ℝ (fun y => framedDirection c τ (π y)) (R q) (fderiv ℝ R q b)] = _
      rw [hval, hder a ha, hder b hb]
      rfl
  choose! U hUo hqU G hG hGf hGface using hloc
  have hdense : dom ⊆ closure T := by
    intro q hq
    obtain ⟨hqO, hq0⟩ := (hdomO q).1 hq
    have hlim : Tendsto (fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((0, 1, 0) : E₃ × ℝ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hOo.mem_nhds hqO), self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < (q + s • ((0, 1, 0) : E₃ × ℝ × E₃)).2.1 := by
      have hs0' : (0 : ℝ) < s := hs0
      simp
      linarith
    exact ⟨(hdomO _).2 ⟨hs, hpos.le⟩, hpos⟩
  obtain ⟨F', hF', hFT, hFG⟩ := exists_extension_of_local (S := dom) (T := T) hdense
    (fun q hq => hq.1) f (G := G)
    (fun q hq => by
      filter_upwards [inter_mem_nhdsWithin dom ((hUo q hq).mem_nhds (hqU q hq))] with x hx hxT
        using hGf q hq x ⟨hxT, hx.2⟩)
    (fun q hq => ⟨U q, hUo q hq, hqU q hq, hG q hq⟩)
  refine ⟨F', hF', fun q hq hpos => hFT q ⟨hq, hpos 0⟩, fun _ q hq h0 a b ha hb => ?_⟩
  rw [hFG q hq]
  exact hGface q hq h0 a b ha hb

omit [T2Space M] in
/-- The image of a propagator's boundary value where the first point tends to infinity. -/
theorem HasFirstInfinityValue.image
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {e : E₃ → M} {r : ℝ} (he : ContinuousOn e (Metric.ball 0 r))
    (h : ∀ c, HasFirstInfinityValue η e r c) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hes : ∀ w ∈ Metric.ball (0 : E₃) r, MDifferentiableAt (𝓡 3) (𝓡 3) e w) (c' : N) :
    HasFirstInfinityValue (formImage Φ η) (Φ ∘ e) r c' := by
  classical
  set φ := extChartAt (𝓡 3) c' with hφ
  set Q : ℝ × E₃ × E₃ → N × N := fun q => ((Φ ∘ e) (q.1 • q.2.1), φ.symm q.2.2) with hQ
  set dom : Set (ℝ × E₃ × E₃) := {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧
      q.2.2 ∈ φ.target ∧ φ.symm q.2.2 ≠ (Φ ∘ e) 0 ∧
      φ.symm q.2.2 ≠ (Φ ∘ e) (q.1 • q.2.1)} with hdom
  set W : Set E₃ := φ.target ∩ φ.symm ⁻¹' {(Φ ∘ e) 0}ᶜ
  have hWo : IsOpen W := (continuousOn_extChartAt_symm c').isOpen_inter_preimage
    (isOpen_extChartAt_target c') isOpen_compl_singleton
  set O : Set (ℝ × E₃ × E₃) :=
    ({q | q.2.1 ≠ 0} ∩ {q | ‖q.1 • q.2.1‖ < r} ∩ {q | q.2.2 ∈ W}) ∩
      (fun q : ℝ × E₃ × E₃ => (φ.symm q.2.2, (Φ ∘ e) (q.1 • q.2.1))) ⁻¹' {p | p.1 ≠ p.2}
  have hsmul : Continuous fun q : ℝ × E₃ × E₃ => q.1 • q.2.1 :=
    continuous_fst.smul continuous_snd.fst
  have hOo : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage ?_ ?_ (isOpen_ne_fun continuous_fst continuous_snd)
    · refine (ContinuousOn.comp (continuousOn_extChartAt_symm c') continuous_snd.snd.continuousOn
        fun q hq => hq.2.1).prodMk ?_
      exact Φ.continuous.comp_continuousOn (he.comp hsmul.continuousOn fun q hq => by
        simpa using hq.1.2)
    · exact ((isOpen_compl_singleton.preimage continuous_snd.fst).inter
        (isOpen_lt hsmul.norm continuous_const)).inter (hWo.preimage continuous_snd.snd)
  have hdomO : ∀ q, q ∈ dom ↔ q ∈ O ∧ 0 ≤ q.1 := fun q =>
    ⟨fun hq => ⟨⟨⟨⟨hq.2.1, hq.2.2.1⟩, hq.2.2.2.1, hq.2.2.2.2.1⟩, hq.2.2.2.2.2⟩, hq.1⟩,
      fun hq => ⟨hq.2, hq.1.1.1.1, hq.1.1.1.2, hq.1.1.2.1, hq.1.1.2.2, hq.1.2⟩⟩
  set f : ℝ × E₃ × E₃ → (ℝ × E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (formImage Φ η (Q q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × E₃ × E₃) ((𝓡 3).prod (𝓡 3)) Q q) with hf
  set T : Set (ℝ × E₃ × E₃) := {q ∈ dom | 0 < q.1} with hT
  have hloc : ∀ q ∈ dom, ∃ U, IsOpen U ∧ q ∈ U ∧
      ∃ G : ℝ × E₃ × E₃ → (ℝ × E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ G (dom ∩ U) ∧ (∀ x ∈ T ∩ U, G x = f x) ∧
        (q.1 = 0 → ∀ a b : ℝ × E₃ × E₃, a.1 = 0 → b.1 = 0 →
          G q ![a, b] = solidAngleForm (-q.2.1)
            ![fderiv ℝ (fun x : ℝ × E₃ × E₃ => -x.2.1) q a,
              fderiv ℝ (fun x : ℝ × E₃ × E₃ => -x.2.1) q b]) := by
    intro q hq
    obtain ⟨hqO, hq0⟩ := (hdomO q).1 hq
    set c : M := Φ.symm (φ.symm q.2.2) with hc
    have hzD : q.2.2 ∈ transitionDomain Φ c c' := ⟨hqO.1.2.1, mem_extChartAt_source c⟩
    obtain ⟨g, hg, hgψ⟩ := exists_contDiff_eventuallyEq (isOpen_transitionDomain Φ c c') hzD
      (contDiffOn_transition Φ c c')
    obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem hgψ
      ((isOpen_transitionDomain Φ c c').mem_nhds hzD))
    have hVg : ∀ z ∈ V, g z ∈ (extChartAt (𝓡 3) c).target ∧
        (extChartAt (𝓡 3) c).symm (g z) = Φ.symm (φ.symm z) := by
      intro z hz
      rw [show g z = transition Φ c c' z from (hV hz).1]
      exact ⟨transition_mem_target Φ c c' (hV hz).2, symm_transition Φ c c' (hV hz).2⟩
    set R : ℝ × E₃ × E₃ → ℝ × E₃ × E₃ := fun x => (x.1, x.2.1, g x.2.2) with hR
    have hRd : ContDiff ℝ ∞ R :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk (hg.comp contDiff_snd.snd))
    obtain ⟨F, hF, hFint, hFface⟩ := h c
    set U : Set (ℝ × E₃ × E₃) := {x | x.2.2 ∈ V}
    have hUo : IsOpen U := hVo.preimage continuous_snd.snd
    have hmaps : ∀ x ∈ dom ∩ U, R x ∈ {y : ℝ × E₃ × E₃ | 0 ≤ y.1 ∧ y.2.1 ≠ 0 ∧
        ‖y.1 • y.2.1‖ < r ∧ y.2.2 ∈ (extChartAt (𝓡 3) c).target ∧
        (extChartAt (𝓡 3) c).symm y.2.2 ≠ e 0 ∧
        (extChartAt (𝓡 3) c).symm y.2.2 ≠ e (y.1 • y.2.1)} := by
      rintro x ⟨⟨h1, h2, h3, h4, h5, h6⟩, hxV⟩
      refine ⟨h1, h2, h3, (hVg _ hxV).1, fun h' => h5 ?_, fun h' => h6 ?_⟩
      · show φ.symm x.2.2 = Φ (e 0)
        rw [← h', (hVg _ hxV).2, Φ.apply_symm_apply]
      · show φ.symm x.2.2 = Φ (e (x.1 • x.2.1))
        rw [← h', (hVg _ hxV).2, Φ.apply_symm_apply]
    refine ⟨U, hUo, hzV, fun x => (F (R x)).compContinuousLinearMap (fderiv ℝ R x), ?_, ?_, ?_⟩
    · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (f := fun x => (F (R x), fderiv ℝ R x))
        ((hF.comp hRd.contDiffOn hmaps).prodMk
          (hRd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).contDiffOn)
    · rintro x ⟨⟨hxd, hxpos⟩, hxU⟩
      set QM : ℝ × E₃ × E₃ → M × M := fun y =>
        (e (y.1 • y.2.1), (extChartAt (𝓡 3) c).symm y.2.2)
      have hev : QM ∘ R =ᶠ[𝓝 x] Prod.map Φ.symm Φ.symm ∘ Q := by
        filter_upwards [hUo.mem_nhds hxU] with y hy
        exact Prod.ext (Φ.symm_apply_apply _).symm (hVg _ hy).2
      have hmem := hmaps x ⟨hxd, hxU⟩
      have hQMd : MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × E₃) ((𝓡 3).prod (𝓡 3)) QM (R x) := by
        have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × E₃) (𝓡 3)
            (fun y : ℝ × E₃ × E₃ => e (y.1 • y.2.1)) (R x) :=
          (hes _ (by simpa using hmem.2.2.1)).comp (R x)
            ((contDiff_fst.smul contDiff_snd.fst : ContDiff ℝ ∞
              fun y : ℝ × E₃ × E₃ => y.1 • y.2.1).differentiable (by simp) _).mdifferentiableAt
        have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × E₃ × E₃) (𝓡 3)
            (fun y : ℝ × E₃ × E₃ => (extChartAt (𝓡 3) c).symm y.2.2) (R x) :=
          (((contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
            ((isOpen_extChartAt_target c).mem_nhds hmem.2.2.2.1)).mdifferentiableAt
              (by simp)).comp (R x) (differentiableAt_snd (𝕜 := ℝ)).snd.mdifferentiableAt
        exact h1.prodMk h2
      show (F (R x)).compContinuousLinearMap (fderiv ℝ R x) = f x
      rw [hFint (R x) hmem fun _ => hxpos]
      exact comp_fderiv_eq_formImage Φ η ((hRd.differentiable (by simp)) x) hQMd hev
    · intro h0 a b ha hb
      have hd := ((hRd.differentiable (by simp)) q).hasFDerivAt
      have hR1 : ∀ v, (fderiv ℝ R q v).1 = v.1 := fun v => by
        have h2 := (hd.fst : HasFDerivAt (fun x : ℝ × E₃ × E₃ => x.1) _ q)
        exact congrArg (fun L : ℝ × E₃ × E₃ →L[ℝ] ℝ => L v) (h2.unique hasFDerivAt_fst)
      have hR2 : ∀ v, (fderiv ℝ R q v).2.1 = v.2.1 := fun v => by
        have h2 := (hd.snd.fst : HasFDerivAt (fun x : ℝ × E₃ × E₃ => x.2.1) _ q)
        exact congrArg (fun L : ℝ × E₃ × E₃ →L[ℝ] E₃ => L v)
          (h2.unique ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst))
      have hneg : ∀ x v : ℝ × E₃ × E₃,
          fderiv ℝ (fun y : ℝ × E₃ × E₃ => -y.2.1) x v = -v.2.1 := fun x v => by
        have h2 : HasFDerivAt (fun y : ℝ × E₃ × E₃ => -y.2.1) _ x :=
          (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fst.neg
        rw [h2.fderiv]
        rfl
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        show ⇑(fderiv ℝ R q) ∘ ![a, b] = ![fderiv ℝ R q a, fderiv ℝ R q b] from
          funext fun i => by fin_cases i <;> rfl]
      refine (hFface 0 (R q) (hmaps q ⟨hq, hzV⟩) h0 _ _ ((hR1 a).trans ha)
        ((hR1 b).trans hb)).trans ?_
      simp only [hneg, hR2]
      rfl
  choose! U hUo hqU G hG hGf hGface using hloc
  have hdense : dom ⊆ closure T := by
    intro q hq
    obtain ⟨hqO, hq0⟩ := (hdomO q).1 hq
    have hlim : Tendsto (fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • ((1, 0, 0) : ℝ × E₃ × E₃) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (hOo.mem_nhds hqO), self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < (q + s • ((1, 0, 0) : ℝ × E₃ × E₃)).1 := by
      have hs0' : (0 : ℝ) < s := hs0
      simp
      linarith
    exact ⟨(hdomO _).2 ⟨hs, hpos.le⟩, hpos⟩
  obtain ⟨F', hF', hFT, hFG⟩ := exists_extension_of_local (S := dom) (T := T) hdense
    (fun q hq => hq.1) f (G := G)
    (fun q hq => by
      filter_upwards [inter_mem_nhdsWithin dom ((hUo q hq).mem_nhds (hqU q hq))] with x hx hxT
        using hGf q hq x ⟨hxT, hx.2⟩)
    (fun q hq => ⟨U q, hUo q hq, hqU q hq, hG q hq⟩)
  refine ⟨F', hF', fun q hq hpos => hFT q ⟨hq, hpos 0⟩, fun _ q hq h0 a b ha hb => ?_⟩
  rw [hFG q hq]
  exact hGface q hq h0 a b ha hb

/-- **The image of a propagator under an orientation-preserving diffeomorphism is a propagator
for the image of the framing.** -/
theorem IsPropagator.image {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}
    {e : E₃ → M} {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsPropagator o e r τ η) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) :
    IsPropagator o' (Φ ∘ e) r (mapFraming Φ (by simp) τ) (formImage Φ η) := by
  obtain ⟨hstd, hsm, hcl, hanti, hfaces, hinf, hfast⟩ := h
  obtain ⟨he, hr, hr1, hfr, -, -⟩ := id hstd
  have hball : Metric.ball (0 : E₃) r ⊆ Metric.ball 0 1 := Metric.ball_subset_ball hr1
  set s : Set (M × M) := {p | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0}
  set s' : Set (N × N) := {p | p.1 ≠ p.2 ∧ p.1 ≠ (Φ ∘ e) 0 ∧ p.2 ≠ (Φ ∘ e) 0}
  have hs : IsOpen s := (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_compl_singleton.preimage continuous_fst).inter
      (isOpen_compl_singleton.preimage continuous_snd))
  have hmap : ∀ p ∈ s', Prod.map Φ.symm Φ.symm p ∈ s := by
    intro p hp
    refine ⟨fun h' => hp.1 (Φ.symm.injective h'), fun h' => hp.2.1 ?_, fun h' => hp.2.2 ?_⟩
    · exact (Φ.apply_symm_apply _).symm.trans (congrArg Φ h')
    · exact (Φ.apply_symm_apply _).symm.trans (congrArg Φ h')
  have hΨ : ContMDiff ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞ (Prod.map Φ.symm Φ.symm) :=
    Φ.symm.contMDiff.prodMap Φ.symm.contMDiff
  have hat : ∀ p ∈ s', ContDiffWithinAt ℝ ∞
      (formInChartB ((𝓡 3).prod (𝓡 3)) p (formImage Φ η))
      (range ((𝓡 3).prod (𝓡 3))) (extChartAt ((𝓡 3).prod (𝓡 3)) p p) := fun p hp =>
    contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun x => hΨ x)
      (contDiffWithinAt_formInChartB_of_contDiffOn hs (hmap p hp) (hsm _))
  refine ⟨hstd.image Φ hΦ, fun p₀ => contDiffOn_formInChartB_of_forall hat p₀, ?_, ?_,
    fun c' => ⟨HasDiagonalValue.image hfr (fun c => (hfaces c).1) Φ
      (fun p h1 h2 h3 => hat p ⟨h1, h2, h3⟩) c', ?_⟩, ?_, ?_⟩
  · intro p h1 h2 h3
    have hp := hmap p ⟨h1, h2, h3⟩
    have hd := ((contDiffWithinAt_formInChartB_of_contDiffOn hs hp (hsm _)).differentiableWithinAt
      (by simp))
    rw [formImage, extDeriv_pullback_apply (Eventually.of_forall fun x => hΨ x) hd]
    ext v
    rw [pullback_apply, hcl _ hp.1 hp.2.1 hp.2.2]
    rfl
  · intro x y h1 h2 h3 a b a' b'
    have hp := hmap (x, y) ⟨h1, h2, h3⟩
    refine ((formImage_apply Φ η y x ![(b, a), (b', a')]).trans ?_).trans
      (congrArg Neg.neg (formImage_apply Φ η x y ![(a, b), (a', b')])).symm
    have key := hanti (Φ.symm x) (Φ.symm y) hp.1 hp.2.1 hp.2.2
      (mfderiv (𝓡 3) (𝓡 3) Φ.symm x a) (mfderiv (𝓡 3) (𝓡 3) Φ.symm y b)
      (mfderiv (𝓡 3) (𝓡 3) Φ.symm x a') (mfderiv (𝓡 3) (𝓡 3) Φ.symm y b')
    refine Eq.trans ?_ (key.trans ?_)
    · exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    · exact congrArg Neg.neg (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  · exact HasFirstInfinityValue.image
      (fun w hw => (((he.1 ⟨w, hball hw⟩).mdifferentiableAt (by simp)).continuousAt).continuousWithinAt)
      (fun c => (hfaces c).2) Φ
      (fun w hw => (he.1 ⟨w, hball hw⟩).mdifferentiableAt (by simp)) c'
  · exact HasBoundaryValue.image Φ hinf
  · exact HasBoundaryValue.image Φ hfast

end Faces

end Manifold

end
