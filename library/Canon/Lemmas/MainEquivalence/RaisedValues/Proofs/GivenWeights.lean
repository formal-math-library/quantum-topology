import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.RepresentationBound
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Step
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.GivenColours

/-!
# Representations with a given weight

For each dominant cocharacter `l` the Satake functor takes an irreducible representation of the dual
group to a sheaf of weight `l`.

## Main results

* `SatakeTheory.MainEquivalence.exists_representationSheaf_of_isDominant`.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack HopfAlgebra
  LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.Tori SSet
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  (hHd : IsReductive k Hd)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include hH hHd hdual hη hS in
/-- **Representations with a given weight.** -/
theorem exists_representationSheaf_of_isDominant {l : Λ →+ ℤ} (hl : P.toBorelTorus.IsDominant l) :
    ∃ O : RepresentationSheaf X η,
      (∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
        IsRepresentationClass η (degreeZero V) c ∧
          sheafClass O.1 = pullbackClass (entryValue X BG ⟨0⟩) c) ∧
      ∀ hM x, IsSimpleOfWeightAt P.toBorelTorus ((S ≫ (automorphicFamily k H X).ι).app _
        ((fromSpreadSheaves X BG 0).app _ O.1).1) hM x l := by
  obtain ⟨μ, rfl⟩ : ∃ m : Module.Dual ℤ Λ, m.toAddMonoidHom = l := ⟨l.toIntLinearMap, rfl⟩
  obtain ⟨V, _, hV⟩ := exists_simple_isHighestWeight_of_isDominant hH hHd hdual hl
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨O, hO⟩ :=
    exists_sheafClass_eq (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (c V))
  refine ⟨⟨O, V, c V, hc V, hO⟩, ⟨V, c V, ?_, hc V, hO⟩,
    hS.2.2.2.1 V μ _ inferInstance hV (isGivenByRepresentation_ofComodule (hc V) hO)⟩
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact id_nonzero V (FDComod.hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _))

end SatakeTheory.MainEquivalence
