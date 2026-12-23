/-
Forms carried down along a local diffeomorphism.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Descent of forms along a local diffeomorphism

A form on an open set on which a map is a local diffeomorphism comes from a form on the image as
soon as it takes the same values on tangent vectors with the same images.  The form below is
defined on the whole target and is zero outside the image.

## Main definitions and results

* `Manifold.descendForm`: the form.
* `Manifold.pullback_descendForm`, `Manifold.IsSmoothFormOn.descendForm`: its pull-back and
  smoothness.
* `Manifold.eqOn_image_of_pullback_eqOn`: forms on the image are determined by their pull-backs.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {k : ℕ} {Φ : P → N} {D : Set P} {α : (x : P) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

omit [IsManifold I ∞ P] [IsManifold I' ∞ N] in
/-- The derivative of a local diffeomorphism is bijective. -/
theorem bijective_mfderiv_of_isLocalDiffeomorphAt {x : P}
    (h : IsLocalDiffeomorphAt I I' ∞ Φ x) : Function.Bijective (mfderiv I I' Φ x) := by
  rw [← h.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective

variable (I I') in
/-- The form takes the same values on tangent vectors with the same images. -/
def IsDescending (Φ : P → N) (D : Set P) (α : (x : P) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, Φ x = Φ x' → ∀ (v : Fin k → E) (w : Fin k → E),
    (∀ i, (show E →L[ℝ] E' from mfderiv I I' Φ x) (v i) =
      (show E →L[ℝ] E' from mfderiv I I' Φ x') (w i)) →
    (show E [⋀^Fin k]→L[ℝ] ℝ from α x) v = (show E [⋀^Fin k]→L[ℝ] ℝ from α x') w

variable (I I') in
open scoped Classical in
/-- The form on the target of a map with the given pull-back on `D`, zero outside the image. -/
def descendForm (Φ : P → N) (D : Set P) (α : (x : P) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ := fun y =>
  if h : y ∈ Φ '' D then
    show E' [⋀^Fin k]→L[ℝ] ℝ from (show E [⋀^Fin k]→L[ℝ] ℝ from α h.choose).compContinuousLinearMap
      (ContinuousLinearMap.inverse (show E →L[ℝ] E' from mfderiv I I' Φ h.choose))
  else 0

omit [IsManifold I ∞ P] [IsManifold I' ∞ N] in
/-- The pull-back of the descended form is the form. -/
theorem pullback_descendForm (hΦ : ∀ x ∈ D, IsLocalDiffeomorphAt I I' ∞ Φ x)
    (hα : IsDescending I I' Φ D α) {x : P} (hx : x ∈ D) :
    pullback I I' Φ (descendForm I I' Φ D α) x = α x := by
  have h : Φ x ∈ Φ '' D := mem_image_of_mem Φ hx
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hval : descendForm I I' Φ D α (Φ x) = (show E' [⋀^Fin k]→L[ℝ] ℝ from
      (show E [⋀^Fin k]→L[ℝ] ℝ from α h.choose).compContinuousLinearMap
        (ContinuousLinearMap.inverse (show E →L[ℝ] E' from mfderiv I I' Φ h.choose))) := dif_pos h
  rw [pullback_apply, hval]
  obtain ⟨hc, hcx⟩ := h.choose_spec
  refine hα _ hc _ hx hcx _ _ fun i => ?_
  set L : E ≃L[ℝ] E' := (hΦ _ hc).mfderivToContinuousLinearEquiv (n := ∞) (by simp) with hL
  have hL' : (show E →L[ℝ] E' from mfderiv I I' Φ h.choose) = (L : E →L[ℝ] E') :=
    ((hΦ _ hc).mfderivToContinuousLinearEquiv_coe (by simp)).symm
  show (show E →L[ℝ] E' from mfderiv I I' Φ h.choose)
    ((show E →L[ℝ] E' from mfderiv I I' Φ h.choose).inverse
      ((show E →L[ℝ] E' from mfderiv I I' Φ x) (v i))) =
      (show E →L[ℝ] E' from mfderiv I I' Φ x) (v i)
  rw [hL', ContinuousLinearMap.inverse_equiv]
  exact L.apply_symm_apply _

omit [IsManifold I ∞ P] [IsManifold I' ∞ N] in
/-- A form with a given pull-back agrees with the descended form on the image. -/
theorem eqOn_image_of_pullback_eqOn (hΦ : ∀ x ∈ D, IsLocalDiffeomorphAt I I' ∞ Φ x)
    {η η' : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ x ∈ D, pullback I I' Φ η x = pullback I I' Φ η' x) {y : N} (hy : y ∈ Φ '' D) :
    η y = η' y := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine ContinuousAlternatingMap.ext fun w => ?_
  choose v hv using fun i => (bijective_mfderiv_of_isLocalDiffeomorphAt (hΦ x hx)).2 (w i)
  have h2 := congrArg (fun θ : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => θ v) (h x hx)
  simp only [pullback_apply, hv] at h2
  exact h2

/-- The descended form is smooth on the image of an open set. -/
theorem IsSmoothFormOn.descendForm (hD : IsOpen D)
    (hΦ : ∀ x ∈ D, IsLocalDiffeomorphAt I I' ∞ Φ x) (h : IsSmoothFormOn I D α)
    (hα : IsDescending I I' Φ D α) :
    IsSmoothFormOn I' (Φ '' D) (Manifold.descendForm I I' Φ D α) := by
  rintro _ ⟨x, hx, rfl⟩
  set g := (hΦ x hx).localInverse with hg
  have hgx : g (Φ x) = x := (hΦ x hx).localInverse_left_inv (hΦ x hx).localInverse_mem_target
  set W := g.source ∩ g ⁻¹' D with hW
  have hWo : IsOpen W :=
    (hΦ x hx).localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage g.open_source hD
  have hxW : Φ x ∈ W := ⟨(hΦ x hx).localInverse_mem_source, by rwa [mem_preimage, hgx]⟩
  have hgs : ∀ y ∈ W, ContMDiffAt I' I ∞ g y := fun y hy =>
    (hΦ x hx).localInverse_contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy.1)
  refine ((h.pullback (f := g) hWo hgs fun y hy => hy.2).congr hWo fun y hy => ?_) _ hxW
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hfg : Φ (g y) = y := (hΦ x hx).localInverse_right_inv hy.1
  have h3 : mfderiv I' I' (Φ ∘ g) y = (mfderiv I I' Φ (g y)).comp (mfderiv I' I g y) :=
    mfderiv_comp y ((hΦ _ hy.2).mdifferentiableAt (by simp))
      ((hgs y hy).mdifferentiableAt (by simp))
  have h4 : Φ ∘ g =ᶠ[𝓝 y] id :=
    eventually_of_mem (g.open_source.mem_nhds hy.1) fun z hz =>
      (hΦ x hx).localInverse_right_inv hz
  have h5 : (show E' →L[ℝ] E' from mfderiv I' I' (Φ ∘ g) y) = ContinuousLinearMap.id ℝ E' := by
    have := h4.mfderiv_eq (I := I') (I' := I')
    rw [mfderiv_id] at this
    exact this
  have key : ∀ y' : N, y' = y → ∀ u : Fin k → E',
      (show E' [⋀^Fin k]→L[ℝ] ℝ from Manifold.descendForm I I' Φ D α y') u =
        (show E' [⋀^Fin k]→L[ℝ] ℝ from Manifold.descendForm I I' Φ D α y) u := by
    rintro _ rfl u
    rfl
  show _ = Manifold.pullback I' I g α y w
  rw [pullback_apply, ← pullback_descendForm hΦ hα hy.2, pullback_apply]
  refine ((key _ hfg w).symm.trans (congrArg (fun u : Fin k → E' =>
    (show E' [⋀^Fin k]→L[ℝ] ℝ from Manifold.descendForm I I' Φ D α (Φ (g y))) u)
    (funext fun i => ?_))).trans rfl
  exact (congrArg (fun T : E' →L[ℝ] E' => T (w i)) (h3.symm.trans h5) :).symm

/-- The exterior derivative of the descended form is the descent of the exterior derivative. -/
theorem pullback_extDeriv_descendForm (hD : IsOpen D)
    (hΦ : ∀ x ∈ D, IsLocalDiffeomorphAt I I' ∞ Φ x) (h : IsSmoothFormOn I D α)
    (hα : IsDescending I I' Φ D α) {x : P} (hx : x ∈ D) :
    pullback I I' Φ (Manifold.extDeriv I' (Manifold.descendForm I I' Φ D α)) x =
      Manifold.extDeriv I α x := by
  have h1 := (h.descendForm hD hΦ hα).extDeriv_pullback hD (fun z hz => (hΦ z hz).contMDiffAt)
    (mapsTo_image Φ D) hx
  rw [← h1]
  exact extDeriv_congr_of_eqOn hD (fun z hz => pullback_descendForm hΦ hα hz) hx

end Manifold
