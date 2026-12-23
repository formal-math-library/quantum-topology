/-
Adding the crossing of other circles on the torus, for the signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.ClassMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.TurnedCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.SameCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SignedSurfaces

/-!
# Signed groups and other circles on the torus

When isotopies carry a transitive system of signed groups to itself, their morphisms are the
identifications of the system.  So the map `x ↦ x × {p}` for the crossing of the coordinate circles
of the torus and the identification with the groups for the images of these circles give the map for
the image of the crossing.

## Main results

* `RefinedNotions.SignedNaturality.circleCarry_eq_vertexIso`: the morphisms of isotopies.
* `RefinedNotions.SignedNaturality.IsCrossingHom.comp_vertexIso`: other circles on the torus.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {m : Fin E.k}

/-- **The morphisms of isotopies** are the identifications. -/
theorem circleCarry_eq_vertexIso {S : TupleSystem E}
    {R : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {a₀ b₀ : CircleFamily E} (hS : DependsOnCircles S) (hR : IsSidedClass m S R)
    (hE : HasReferences m R a₀ b₀)
    (H : ∀ X : SurfaceMotion E, X.IsTrivial → X.Carries m S R a₀ b₀ S R a₀ b₀) {X : SurfaceMotion E}
    (hX : X.IsTrivial) {v w : CircleVertex m .hat S R a₀ b₀}
    (hv : IsCarried X.map v.path w.path) (W : C(E.Surface, Circle)) :
    circleCarry m m hv (hX.agreeOn _ (cls W)) =
      ((circleTheory W m).vertexIso hR hE v w).hom := by
  have h : cls W = cls (classMap (cls W)) := (cls_classMap _).symm
  have hr : IsCarried (.refl _ _ _) v.path v.path :=
    isCarried_refl_of_isCopy (P := E) hv.diagram.one (hR.isClassClosed v) (.refl _)
  have hV : AgreeOn X.map (circleSpan v.lower ⊓ circleSpan v.upper) (cls W)
      (cls (classMap (cls W))) := by
    rw [← h]
    exact hX.agreeOn _ _
  have e : circleCarry m m hv (hX.agreeOn _ _) =
      ((circleTheory (classMap (cls W)) m).vertexIso hR hE v w).hom :=
    signedSurfaces.carryVertex_eq_of_isTrivial hS hR hE H hX (κ := cls W) hv
  have e₁ : circleCarry m m hv (hX.agreeOn _ (cls W)) ≫ (circleTwist m h w.path).hom =
      circleCarry m m hv hV := circleCarry_comp_circleTwist
  have e₂ : (circleTwist m h v.path).hom ≫ circleCarry m m hv (hX.agreeOn _ _) =
      circleCarry m m hv hV := by
    rw [circleTwist_hom_eq hr (hW := agreeOn_refl h _)]
    exact circleCarry_comp ..
  rw [e, ← e₁] at e₂
  exact (cancel_mono (circleTwist m h w.path).hom).1
    (e₂.symm.trans ((circleNaturalIso m h).vertexIso_comp hR hE v w).symm)

/-- **Other circles on the torus**: with the identification of the groups for the coordinate circles
and for their images the map `x ↦ x × {p}` for the crossing `p` of the coordinate circles is the map
for the image of `p`. -/
theorem IsCrossingHom.comp_vertexIso {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
    {hc : IsShrunkCoordinate c N.coord (1 / 2)} {u : C(E.Surface, Circle)}
    {u' : C((N.model hc).Surface, Circle)}
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) {S : TupleSystem E}
    {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    (hNa : N.Misses a) (hNb : N.Misses b)
    {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)
    {α β : Circle → AngleTorus} (hα : range α = σ '' range torusLower)
    (hβ : range β = σ '' range torusUpper) {S' : TupleSystem (N.model hc)}
    {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
      Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hQ' : IsSidedClass (E := N.model hc) m S' Q')
    (hR' : HasReferences (E := N.model hc) m Q' a₀' b₀') (hS' : DependsOnCircles S')
    (hX' : ∀ X : SurfaceMotion (N.model hc), X.IsTrivial → X.Carries m S' Q' a₀' b₀' S' Q' a₀' b₀')
    {X : MarkedSurface (N.model hc).Surface}
    {h₀ : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
    {h₁ : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
    {h₀₁ : CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
    {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc a α)}
    {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc b β)}
    {h₀₁' : CurveFamily.Crosses (N.addCircle hc a α) (N.addCircle hc b β)} {ra rb hs ra' rb' hs'}
    (q : CirclePath (E := N.model hc) S' h₀ h₁ h₀₁ ((N.torusMotion hc hσ).marked X))
    (q' : CirclePath (E := N.model hc) S' h₀' h₁' h₀₁' X) (hq : q.2.1 = q'.2.1) {g}
    (hg : IsCrossingHom m u u' (AngleTorus.mk 1 1) r q g) :
    IsCrossingHom m u u' (σ (AngleTorus.mk 1 1)) r q'
      (g ≫ ((circleTheory (E := N.model hc) u' m).vertexIso (f := .hat) hQ' hR'
        ⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, _, q⟩
        ⟨_, _, h₀', h₁', h₀₁', ra', rb', hs', _, q'⟩).hom) := by
  have hσ' := N.isTrivial_torusMotion hc hσ
  have hv := isCarried_torusMotion hσ hS' (hX' _ hσ') hNa hNb hα hβ ra rb hQ' hs hq
  rw [← circleCarry_eq_vertexIso (E := N.model hc) hS' hQ' hR' hX' hσ' hv u']
  exact hg.comp_torusMotion hσ hS' (hX' _ hσ') hNa hNb hα hβ ra rb hu' hv _

end RefinedNotions.SignedNaturality
