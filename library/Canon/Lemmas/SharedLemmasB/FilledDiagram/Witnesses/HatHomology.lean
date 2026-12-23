/-
The homology of a balanced diagram and the hat Heegaard Floer homology of the closed diagram.
-/
import Canon.HeegaardFloer.IntegralHomology.Sanity
import Canon.Lemmas.SharedLemmasB.FilledDiagram.Homology

/-!
# Sutured Floer homology and hat Heegaard Floer homology

The hat group over `ℤ` of a diagram of a closed manifold is the homology of the signed complex on
its generators, so it is the group of a balanced diagram that lies in the closed one.

## Main results

* `SharedLemmasB.IsFilledBy.exists_restriction_integralHomology`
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

/-- **The group over `ℤ` of the balanced diagram is the hat group of the closed one.** -/
theorem IsFilledBy.exists_restriction_integralHomology (h : IsFilledBy T H e G)
    (hcon : IsPreconnected e.targetᶜ) : ∃ res : H.Orientations → T.Orientations,
    (∀ (or : H.Orientations) (J : T.Path) (J' : H.StructurePath),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk H.nearDiagonal H.metric J' →
      CarriesPath G J.1 J' → HasFiniteHatOrbits H J' → ∀ (A : Set D.Generator)
        (A' : Set H.Generator), (∀ x (x' : H.Generator), G x.1 = x' → (x ∈ A ↔ x' ∈ A')) →
        Nonempty (T.homology J (res or) A ≃+ H.integralHomology or J' .hat A')) ∧
    ∀ or or' : H.Orientations, H.AreEquivalent or or' univ →
      T.AreEquivalentOrientations (res or) (res or') := by
  obtain ⟨res, hres, heq⟩ := h.exists_restriction_homology hcon
  refine ⟨res, fun or J J' hJ' hc hfin A A' hA => ?_, heq⟩
  obtain ⟨E⟩ := hres or J J' hJ' hc hfin A A' hA
  obtain ⟨E'⟩ := IntegralHomologySanity.integralHomology_hat_equiv_signedHomology or J' A'
  exact ⟨E.trans E'.symm⟩

end SharedLemmasB
