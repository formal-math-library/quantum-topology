/-
The homology of a balanced diagram and of a closed diagram it lies in.
-/
import Canon.Lemmas.SharedLemmasB.FilledDiagram
import Canon.Lemmas.SharedLemmasB.FilledSurface.Homology
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity

/-!
# Sutured Floer homology of a manifold without a ball

For a balanced diagram inside the diagram of a closed three-manifold, away from the basepoint and
with a connected rest, the complex of the balanced diagram is the hat complex of the closed one
(Juhász, *Holomorphic discs and sutured manifolds*, Proposition 9.1).

## Main results

* `SharedLemmasB.IsFilledBy.nonempty_homologyModTwo_equiv`: over the field with two elements.
* `SharedLemmasB.IsFilledBy.exists_restriction_homology`: over `ℤ`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace SharedLemmasB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {D : Sutured.BalancedDiagram γ} [Nonempty D.Surface]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o' : Manifold.Orientation (𝓡 3) Y}
  {T : Sutured.SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {H : AnalyticDiagram o'}
  {e : OpenPartialHomeomorph D.Surface H.Surface} {G : D.SymProduct → H.SymProduct}

/-- The path has finitely many orbits of discs that the hat complex of the diagram counts. -/
abbrev HasFiniteHatOrbits (H : AnalyticDiagram o') (J' : H.StructurePath) : Prop :=
  ∀ x y : H.Generator, Finite (FilledDiscs.Orbits J'
    (IsFilling.IsHatClass H.lower H.upper H.basepoint (x := x.1) (y := y.1)))

namespace IsFilledBy

variable (h : IsFilledBy T H e G) (hcon : IsPreconnected e.targetᶜ)

include h hcon

/-- **Over the field with two elements** the homology of the balanced diagram is the hat homology of
the closed one, for paths that correspond. -/
theorem nonempty_homologyModTwo_equiv (J : T.Path) {J' : H.StructurePath}
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J')
    (hc : CarriesPath G J.1 J') (hfin : HasFiniteHatOrbits H J') :
    Nonempty (D.homologyModTwo T J ≃ₗ[ZMod 2] hatFloerHomology (range ∘ H.lower) (range ∘ H.upper)
      (fun _ : Fin 1 => H.basepoint) J') := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  obtain ⟨hα, hβ, hαβ⟩ := DiagramClasses.isCurveFamily_and_crosses H.isDiagram
    (a := H.lower) (b := H.upper) fun _ _ => ⟨rfl, rfl⟩
  have key := h.toIsFilling.nonempty_differentialHomology_equiv D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse hα hβ hαβ h.image_lower h.image_upper hF'.1.2.2.1
    h.basepoint_notMem hcon J.2.1.1.1 hJ' hc hfin
  have hP : D.IsCounted = fun _ _ φ => IsFilling.IsRigidClass D.lower D.upper φ :=
    funext fun x => funext fun y => funext fun φ => propext (FarFloer.Sutured.isCounted_iff φ)
  unfold Sutured.BalancedDiagram.homologyModTwo
  rw [hP]
  exact key

/-- **Over the integers** the homology of the balanced diagram is the hat homology of the closed
one, for paths that correspond and the systems of orientations of the closed diagram, which restrict
to the balanced one. -/
theorem exists_restriction_homology : ∃ res : H.Orientations → T.Orientations,
    (∀ (or : H.Orientations) (J : T.Path) (J' : H.StructurePath),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J' →
      CarriesPath G J.1 J' → HasFiniteHatOrbits H J' → ∀ (A : Set D.Generator)
        (A' : Set H.Generator), (∀ x (x' : H.Generator), G x.1 = x' → (x ∈ A ↔ x' ∈ A')) →
        Nonempty (T.homology J (res or) A ≃+ CoherentOrientation.signedHomology or J'
          (fun _ _ φ => IsFilling.IsHatClass H.lower H.upper H.basepoint φ) A')) ∧
    ∀ or or' : H.Orientations, H.AreEquivalent or or' univ →
      T.AreEquivalentOrientations (res or) (res or') := by
  obtain ⟨F', hF'⟩ := id H.exists_isNearlySymmetric
  obtain ⟨hα, hβ, hαβ⟩ := DiagramClasses.isCurveFamily_and_crosses H.isDiagram
    (a := H.lower) (b := H.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨res, hsign, heq⟩ := h.exists_restriction
  refine ⟨res, fun or J J' hJ' hc hfin A A' hA => ?_, heq⟩
  have key := h.toIsFilling.nonempty_signedHomology_equiv D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse hα hβ hαβ h.image_lower h.image_upper hF'.1.2.2.1
    h.basepoint_notMem hcon J.2.1.1.1 hJ' hc (res or) or (hsign or J J' hJ' hc) hfin hA
  have hP : D.IsCounted = fun _ _ φ => IsFilling.IsRigidClass D.lower D.upper φ :=
    funext fun x => funext fun y => funext fun φ => propext (FarFloer.Sutured.isCounted_iff φ)
  unfold Sutured.SurfaceFloerData.homology
  rw [hP]
  exact key

end IsFilledBy

end SharedLemmasB
