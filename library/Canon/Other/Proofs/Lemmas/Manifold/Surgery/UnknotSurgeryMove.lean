import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Framing.Reparam
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnitCircleStep
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryExamples
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Surgery on a unit circle keeps the manifold

The twisted link and the link with a unit circle framed `±1` are glued onto one manifold by a
unit circle step. Hence Fenn–Rourke equivalent links present the same oriented manifold.

## Main results

* `Canon.SpatialFramedLink.IsUnitCircleSurgery.exists_common_presentation`
* `Canon.SpatialFramedLink.IsFennRourkeEquivalent.exists_diffeomorph`
* `Canon.SpatialFramedLink.IsFennRourkeEquivalent.areOrientedHomeomorphic`
* `Canon.SpatialFramedLink.IsBlowUp.areOrientedHomeomorphic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SpatialFramedLink

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o' : ManifoldOrientation (𝓡 3) N} {A B L L' : SpatialFramedLink}

/-- Surgery on a horizontal unit circle framed `±1` keeps the manifold: one manifold is presented
by both links. -/
theorem IsUnitCircleSurgery.exists_common_presentation (h : A.IsUnitCircleSurgery B) :
    ∃ X : ClosedOrientedManifold 3,
      A.IsSurgeryPresentation X.orientation ∧ B.IsSurgeryPresentation X.orientation :=
  let ⟨_, X, _, _, hA, gA, gB, _⟩ := h.exists_isUnitCircleStep
  ⟨X, gA.isSurgeryPresentation.of_isIsotopicUnoriented hA, gB.isSurgeryPresentation⟩

/-- Surgery on an unknot framed `±1` keeps the manifold: one manifold is presented by both
links. -/
theorem IsUnknotSurgery.exists_common_presentation (h : L.IsUnknotSurgery L') :
    ∃ X : ClosedOrientedManifold 3,
      L.IsSurgeryPresentation X.orientation ∧ L'.IsSurgeryPresentation X.orientation :=
  let ⟨_, _, hA, hAB, hB⟩ := h
  let ⟨X, hXA, hXB⟩ := hAB.exists_common_presentation
  ⟨X, hXA.of_isIsotopicUnoriented hA, hXB.of_isIsotopicUnoriented hB.symm⟩

/-- Surgery on an unknot framed `±1` keeps the manifold up to homeomorphism. -/
theorem IsUnknotSurgery.areOrientedHomeomorphic (h : L.IsUnknotSurgery L')
    (hL : L.IsSurgeryPresentation o) (hL' : L'.IsSurgeryPresentation o') :
    AreOrientedHomeomorphic o o' :=
  let ⟨_, hX, hX'⟩ := h.exists_common_presentation
  (hL.areOrientedHomeomorphic hX).trans (hX'.areOrientedHomeomorphic hL')

/-- A blow-up does not change the manifold presented. -/
theorem IsBlowUp.areOrientedHomeomorphic (h : L.IsBlowUp L') (hL : L.IsSurgeryPresentation o)
    (hL' : L'.IsSurgeryPresentation o') : AreOrientedHomeomorphic o o' :=
  (h.isUnknotSurgery.areOrientedHomeomorphic hL' hL).symm

/-- A Fenn–Rourke move keeps the manifold. -/
theorem IsFennRourkeMove.areOrientedHomeomorphic (h : L.IsFennRourkeMove L')
    (hL : L.IsSurgeryPresentation o) (hL' : L'.IsSurgeryPresentation o') :
    AreOrientedHomeomorphic o o' :=
  h.elim (fun h => h.areOrientedHomeomorphic hL hL')
    fun h => (h.areOrientedHomeomorphic hL' hL).symm

/-- Fenn–Rourke equivalent framed links present orientation-preservingly diffeomorphic closed
manifolds. -/
theorem IsFennRourkeEquivalent.exists_diffeomorph (h : L.IsFennRourkeEquivalent L') :
    ∀ {X Y : ClosedOrientedManifold 3}, L.IsSurgeryPresentation X.orientation →
      L'.IsSurgeryPresentation Y.orientation →
      ∃ f : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
        IsOrientationPreserving X.orientation Y.orientation f := by
  have htrans : ∀ {X Y Z : ClosedOrientedManifold 3},
      (∃ f : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
        IsOrientationPreserving X.orientation Y.orientation f) →
      (∃ f : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.carrier,
        IsOrientationPreserving Y.orientation Z.orientation f) →
      ∃ f : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.carrier,
        IsOrientationPreserving X.orientation Z.orientation f :=
    fun ⟨f, hf⟩ ⟨g, hg⟩ => ⟨f.trans g, IsOrientationPreserving.comp (g := ⇑g) (f := ⇑f) hg hf
      (g.mdifferentiable (by simp)) (f.mdifferentiable (by simp))⟩
  induction h with
  | rel A B h =>
    intro X Y hX hY
    rcases h with h | h | h
    · exact hX.exists_diffeomorph (hY.of_isIsotopicUnoriented h)
    · obtain ⟨Z, hZ, hZ'⟩ := h.exists_common_presentation
      exact htrans (hX.exists_diffeomorph hZ) (hZ'.exists_diffeomorph hY)
    · obtain ⟨Z, hZ', hZ⟩ := h.exists_common_presentation
      exact htrans (hX.exists_diffeomorph hZ) (hZ'.exists_diffeomorph hY)
  | refl => exact fun hX hY => hX.exists_diffeomorph hY
  | symm _ _ _ ih =>
    intro X Y hX hY
    obtain ⟨f, hf⟩ := ih hY hX
    exact ⟨f.symm, hf.symm_diffeomorph⟩
  | trans _ P _ _ _ ih₁ ih₂ =>
    intro X Y hX hY
    obtain ⟨Z, hZ⟩ := P.exists_isSurgeryPresentation
    exact htrans (ih₁ hX hZ) (ih₂ hZ hY)

/-- Fenn–Rourke equivalent framed links present orientation-preservingly homeomorphic
manifolds. -/
theorem IsFennRourkeEquivalent.areOrientedHomeomorphic (h : L.IsFennRourkeEquivalent L')
    (hL : L.IsSurgeryPresentation o) (hL' : L'.IsSurgeryPresentation o') :
    AreOrientedHomeomorphic o o' := by
  obtain ⟨X, hX⟩ := L.exists_isSurgeryPresentation
  obtain ⟨Y, hY⟩ := L'.exists_isSurgeryPresentation
  obtain ⟨f, hf⟩ := h.exists_diffeomorph hX hY
  exact ((hL.areOrientedHomeomorphic hX).trans ⟨f.toHomeomorph,
    isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp)) hf⟩).trans
      (hY.areOrientedHomeomorphic hL')

end Canon.SpatialFramedLink
