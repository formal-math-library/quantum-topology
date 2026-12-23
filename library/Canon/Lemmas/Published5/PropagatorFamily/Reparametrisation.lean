/-
Families of forms with a new parameter.
-/
import Canon.Lemmas.Manifold3.KKT.Family
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.PropagatorModels.GaussForm

/-!
# A new parameter

The parameter of a family of forms on pairs of points is replaced by a smooth function of another
one.  Boundary values are carried over.

## Main definitions

* `Published5.retime φ`: the map `(t, x) ↦ (φ t, x)`.

## Main results

* `Manifold3.KKT.ExtendsAs.retime`: the boundary values of the new family.
-/

open Set Manifold Manifold3.KKT
open Manifold.PropagatorSanity (pullSolid)
open scoped ContDiff

noncomputable section

namespace Published5

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ}
  {Ω : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
  {B : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ} {φ : ℝ → ℝ}

/-- The map `(t, x) ↦ (φ t, x)`. -/
def retime (φ : ℝ → ℝ) {X : Type*} (q : ℝ × X) : ℝ × X := (φ q.1, q.2)

/-- It is smooth on the product with a vector space. -/
theorem contDiff_retime (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (retime φ : ℝ × P → ℝ × P) :=
  (hφ.comp contDiff_fst).prodMk contDiff_snd

/-- It is smooth on the product with the pairs of points. -/
theorem contMDiff_retime (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff familyModel familyModel ∞ (retime φ : ℝ × M × M → ℝ × M × M) :=
  (hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

/-- The values of a family with a new parameter. -/
theorem pullback_retime_apply (hφ : ContDiff ℝ ∞ φ) (q : ℝ × M × M)
    (v w : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    pullback familyModel familyModel (retime φ) Ω q ![v, w] =
      Ω (retime φ q) ![(fderiv ℝ φ q.1 v.1, v.2), (fderiv ℝ φ q.1 w.1, w.2)] := by
  have hd := (((hφ.differentiable (by simp) q.1).hasFDerivAt.hasMFDerivAt.comp q
    (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) q)).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) q)).mfderiv
  have h : ∀ v : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (mfderiv familyModel familyModel (retime φ) q v : ℝ × EuclideanSpace ℝ (Fin 3) ×
        EuclideanSpace ℝ (Fin 3)) = (fderiv ℝ φ q.1 v.1, v.2) := fun v =>
    congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => L v) hd
  refine (pullback_apply (retime φ) Ω q ![v, w]).trans
    (congrArg (Ω (retime φ q)) (funext fun i => ?_))
  fin_cases i
  · exact h v
  · exact h w

/-- The boundary values of a family with a new parameter. -/
theorem _root_.Manifold3.KKT.ExtendsAs.retime (h : ExtendsAs Ω Q dom depth B)
    (hφ : ContDiff ℝ ∞ φ) (hQ : ∀ q ∈ dom, (∀ i, 0 < depth i q) →
      MDifferentiableAt 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q q) :
    ExtendsAs (pullback familyModel familyModel (Published5.retime φ) Ω) Q dom depth fun q =>
      (B (Published5.retime φ q)).compContinuousLinearMap (fderiv ℝ (Published5.retime φ) q) := by
  obtain ⟨F, hF, hin, hf⟩ := h
  have hr := contDiff_retime (P := P) hφ
  refine ⟨fun q => (F (Published5.retime φ q)).compContinuousLinearMap
    (fderiv ℝ (Published5.retime φ) q), ?_, fun q hq hpos => ?_, fun i q hq h0 a b ha hb => ?_⟩
  · exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp hr.contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩).prodMk
        (hr.fderiv_right (m := ∞) le_rfl).contDiffOn)
  · have hJ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2))
        (t, q.2) := fun t => mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst |>.prodMk
      ((hQ q.2 hq hpos).comp (t, q.2)
        (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd))
    have h₁ := (hJ (φ q.1)).hasMFDerivAt.comp q
      (hr.differentiable (by simp) q).hasFDerivAt.hasMFDerivAt
    have h₂ := ((contMDiff_retime hφ).mdifferentiable (by simp) (q.1, Q q.2)).hasMFDerivAt.comp q
      (hJ q.1).hasMFDerivAt
    have h₃ := congrArg (fun L : ℝ × P →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      (show (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ from
        Ω (φ q.1, Q q.2)).compContinuousLinearMap L) (h₁.mfderiv.symm.trans h₂.mfderiv)
    exact (congrArg (fun α : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ =>
      α.compContinuousLinearMap (fderiv ℝ (Published5.retime φ) q))
        (hin (Published5.retime φ q) hq hpos)).trans h₃
  · have hd : ∀ a, (fderiv ℝ (Published5.retime φ) q a).2 = a.2 := fun a =>
      congrArg (fun L : ℝ × P →L[ℝ] P => L a)
        (((hr.differentiable (by simp) q).hasFDerivAt.snd).unique hasFDerivAt_snd)
    have he : ∀ α : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ,
        α.compContinuousLinearMap (fderiv ℝ (Published5.retime φ) q) ![a, b] =
          α ![fderiv ℝ (Published5.retime φ) q a, fderiv ℝ (Published5.retime φ) q b] := fun α =>
      congrArg α (funext fun j => by fin_cases j <;> rfl)
    rw [he, he]
    exact hf i (Published5.retime φ q) hq h0 _ _ (by rw [hd, ha]) (by rw [hd, hb])

end Published5
