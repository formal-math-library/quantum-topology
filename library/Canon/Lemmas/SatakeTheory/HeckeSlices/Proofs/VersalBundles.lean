import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootExtension
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedPoints

/-!
# Bundles of versal points with roots

The bundle of a versal point of a gerbe of square roots is versal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
open LanglandsSpectral SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory.HeckeSlices.FramedPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens}
  {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

/-- The bundle of a point with a frame. -/
abbrev bundle {B : ClassicalPrestack k}
    {π : B.toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory}
    (c : FramedPoint hV hs π) :
    FramedPoint hV hs (BasedFunctor.id (bunStack X (hopfGroup k H)).toBasedCategory) :=
  ⟨π.obj c.point, c.position, c.le_preimage, c.frame⟩

/-- **Bundles of versal points with a root are versal.** -/
theorem IsVersal.bundle {L : StackLine (bunStack X (hopfGroup k H))} {N : ℕ}
    {c : FramedPoint hV hs (squareRootGerbeProj L)} (hc : c.IsVersal N) : c.bundle.IsVersal N := by
  rintro t t₀ ⟨p, hp, hp'⟩ hs hz ⟨f, hf, hf'⟩
  obtain ⟨M₀, hM₀, sq₀, hs₀, f, rfl⟩ := exists_squareRootPoint_push c.point f
  obtain ⟨M, hM, sq, hs', p, rfl⟩ := exists_root_of_thickening ⟨t₀.point, M₀, hM₀, sq₀, hs₀⟩ p hs hz
  obtain ⟨g, hg⟩ := hc (t := ⟨⟨t.point, M, hM, sq, hs'⟩, t.position, t.le_preimage, t.frame⟩)
    (t₀ := ⟨⟨t₀.point, M₀, hM₀, sq₀, hs₀⟩, t₀.position, t₀.le_preimage, t₀.frame⟩) ⟨p, hp, hp'⟩
    hs hz ⟨f, hf, hf'⟩
  exact ⟨⟨g.hom.point, g.position_comp, g.frame_comp⟩, congrArg SquareRootPoint.Hom.point hg⟩

end SatakeTheory.HeckeSlices.FramedPoint

end
