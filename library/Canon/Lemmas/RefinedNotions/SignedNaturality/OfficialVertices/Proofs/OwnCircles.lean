/-
Changes of circles of a vertex as changes of circles of the theory of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TriangleSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CircleLowerHoms

/-!
# Changes of circles of a vertex

The isomorphism of the Floer groups over the integers that the triangles of a step make is, on the
signed complexes, the change of the circles of the theory, followed by the diffeomorphism of the
surfaces.

## Main results

* `RefinedNotions.SignedNaturality.officialHom_comp_circleUpperHom`: changes of the upper circles.
* `RefinedNotions.SignedNaturality.officialHom_comp_circleLowerHom`: changes of the lower circles.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {ε : n.diagram.Generator → ℤˣ} {ε' : n'.diagram.Generator → ℤˣ}
  (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
  (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
  {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}

/-- **Changes of the upper circles** of a vertex. -/
theorem officialHom_comp_circleUpperHom
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedUpperMap σ o o' e.toLinearMap) (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![n.diagram.lower, n.diagram.upper, σ.third] {0} {1, 2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      (isDiagramFamily_lower _) hc hx (ownSurface n hd)}
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hW} :
    officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫
      circleUpperHom (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H (ownPath n hd)
        q ≫ circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW := by
  obtain ⟨φ, ⟨Δ, h₁, h₂, hφ⟩, e'⟩ := exists_upper_comp_ownIso h h' he hΨ H hq (hW := hW)
  refine e'.trans (congrArg (fun z => (ownIso hd h).hom ≫ z ≫ circleCarry (0 : Fin 1) (0 : Fin 1)
    hq hW) (circleUpperHom_eq (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H.choose
      (i := 0) (j := 1) (l := 2) H (mem_singleton _) ?_ ?_ h₁ h₂ hφ).symm)
  all_goals simp

/-- **Changes of the lower circles** of a vertex. -/
theorem officialHom_comp_circleLowerHom
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedLowerMap σ o o' e.toLinearMap) (hΨ : ∀ p, Ψ p = σ.surfaceEquiv p)
    {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) σ.third} {hx}
    (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
      (spinTuples s n.diagram) ![σ.third, n.diagram.lower, n.diagram.upper] {0, 1} {2})
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
      hc (isDiagramFamily_upper _) hx (ownSurface n hd)}
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hW} :
    officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫
      circleLowerHom (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H (ownPath n hd)
        q ≫ circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW := by
  obtain ⟨φ, ⟨Δ, h₁, h₂, hφ⟩, e'⟩ := exists_lower_comp_ownIso h h' he hΨ H hq (hW := hW)
  refine e'.trans (congrArg (fun z => (ownIso hd h).hom ≫ z ≫ circleCarry (0 : Fin 1) (0 : Fin 1)
    hq hW) (circleLowerHom_eq (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H.choose
      (i := 0) (j := 1) (l := 2) H (mem_insert _ _) ?_ ?_ h₁ h₂ hφ).symm)
  all_goals simp

end RefinedNotions.SignedNaturality
