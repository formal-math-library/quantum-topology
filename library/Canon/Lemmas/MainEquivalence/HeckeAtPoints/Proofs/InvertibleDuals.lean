import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.TwistCovectors
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.DualActions
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.InvertibleActions

/-!
# Actions of the duals of invertible representations

The duals of invertible representations of the dual group act on half-twisted crystals at a point of
the curve by equivalences.

## Main results

* `SatakeTheory.MainEquivalence.isUnit_of_exactPairing`: duals have invertible sheaves.
* `SatakeTheory.MainEquivalence.IsDualAction.isEquivalence`: they act by equivalences.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Duals of invertible representations** have invertible sheaves. -/
theorem isUnit_of_exactPairing {k Hd : Type u} [Field k] [CharZero k] [CommRing Hd]
    [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    (hη : IsClassifyingStack k Hd η) {V V' : FDComod.{u, u} k Hd} (p : ExactPairing V V')
    (hV : IsUnit (toSkeleton V)) {v : SheafClasses BG}
    (hv : IsRepresentationClass η (degreeZero V') v) : IsUnit v := by
  obtain ⟨G, hG⟩ := exists_isRealisation hη
  obtain ⟨W, ⟨i⟩, ⟨j⟩⟩ := (isUnit_toSkeleton_iff V).1 hV
  obtain ⟨e⟩ := p.nonempty_rightDual_iso_of_tensorIso i j
  rw [hv.unique hη (hG.isRepresentationClass_sheaves V')]
  exact isUnit_toSkeleton_obj hG.sheaves ((isUnit_toSkeleton_iff V').2
    ⟨V, ⟨tensorIsoUnitOfIso e j⟩, ⟨tensorIsoUnitOfIso' e i⟩⟩)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : IsSatakeMap P Pd η S}

include hH

/-- **Duals of invertible representations** act by equivalences. -/
theorem IsDualAction.isEquivalence (hη : IsClassifyingStack k Hd η) {x : point k ⟶ schemeDeRham X}
    {V : FDComod.{u, u} k Hd} (hV : IsUnit (toSkeleton V))
    {W : HoHalfTwisted L ⥤ HoHalfTwisted L} (hW : IsDualAction hS x V W) : W.IsEquivalence := by
  obtain ⟨χ, hχ, hl, a, ha, -, p, O, V', v, -, -, ⟨h⟩, hv, hO, rfl⟩ := hW
  exact isEquivalence_hoActionAtPoint hH (hS := hS) ha p
    (hO ▸ (isUnit_of_exactPairing hη h hV hv).map (pullbackClass _))

end SatakeTheory.MainEquivalence

end
