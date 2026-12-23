import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.PointwiseEquivalences
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.EvaluationFibresAffine

/-!
# Isomorphisms and pointwise equivalences of prestacks

Isomorphisms of prestacks are pointwise equivalences, and pointwise equivalences are equivalences
on points.
-/

universe u

open CategoryTheory SSet

variable {k : Type u} [Field k]

/-- An isomorphism is a pointwise equivalence. -/
theorem DerivedGeometry.Prestack.isPointwiseEquivalence_of_isIso {k : Type u} [CommRing k]
    {W Y : Prestack k} (f : W ⟶ Y) [IsIso f] : IsPointwiseEquivalence f :=
  isPointwiseEquivalence_of_rlp (
    have : IsIso (Hom.points f) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f))
    MorphismProperty.rlp_of_isIso _ _)

open DerivedGeometry DerivedGeometry.Prestack