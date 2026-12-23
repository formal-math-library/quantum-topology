import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.Local.Proofs.SatakeClasses
import Canon.Lemmas.MainEquivalence.Local.UnitValues

/-!
# Satake functors keep units, joined first or last

The value of a Satake functor at the trivial representation can be dropped after it has been joined
to a half-twisted sheaf, before or after the steps of the sheaf.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.MainEquivalence.exists_dropUnit_of_isSatakeMap`
-/

universe w u

open CategoryTheory MonoidalCategory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  LanglandsTheory InfinityCat Simplicial FactorisationOperad
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke SatakeTheory.OneLabel
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {BG : Prestack k}
  {hq : IsCoCartesianFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  [ConnectedSpace (PrimeSpectrum A)]

/-- **Satake functors keep units, joined first or last.** -/
theorem exists_dropUnit_of_isSatakeMap (θ : CanonicalSquareRoot X.hom)
    (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A) (hdual : P.IsDual Pd)
    (hη : IsClassifyingStack k A η)
    (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
      R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    [Quasicategory (localHeckeSheaves k H X)]
    (hΦ : PreservesValuesAndColimits (representationFamily.proj X BG)
      (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (S ≫ (automorphicFamily k H X).ι))
    (hP : HasTuples (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))) {c : FactorisationColour.{u + 1}}
    (hc : c.isHecke = true) (j : c.Label) (p : Equiv.Perm (Fin 2)) :
    ∃ u : ∀ N, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj N = single c → halfTwisted k H X N →
        ((imageFunctor hq hP R hΦ).add hP N (𝟙_ _) ⟶ N),
      (∀ N hN h, (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian (attachStep hc j p)
          (u N hN h)) ∧
        ∀ N N' hN hN' h h' (f : N ⟶ N'), (indexFunctor (sheafFamily.proj
          (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))).IsHomLift
            (𝟙 (single c)) f → (imageFunctor hq hP R hΦ).addMap hP f (𝟙 (𝟙_ _)) ≫ u N' hN' h' =
              u N hN h ≫ f := by
  have := hA.1
  have := hH.1
  have : Algebra.FiniteType k A := inferInstance
  have : Algebra.FinitePresentation k H := inferInstance
  have hL := (leftFibrations_chains (X := X) hH).1
  have (Z : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Z.obj) := HasDerivedCategory.standard _
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨T⟩ := nonempty_constructedSatake hH 𝒜 F₀ hL hA hE hloc hpull hEc hE₀ hext hdual hη
  have hC : LanglandsSatake.IsDeltaAtBasePoint T.realisation P.toBorelTorus
      (T.system.obj (𝟙_ _)) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (T.isIntersectionCohomologySystem 0 _ inferInstance
        (isHighestWeight_zero FDComod.finrank_tensorUnit fun _ => rfl))
  have hN := isUnitCrystal_toCrystals hE₀ hH T.crystals T.crystal_eq hC (I := Fin 2) 0 1
  obtain ⟨e, he⟩ : ∃ e : T.functor.toFunctor.obj (𝟙_ _) ≅
      (mapHo (T.map ≫ (automorphicFamily k H X).ι)).obj (R.toFunctor.obj (𝟙_ _)),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) e.hom := by
    obtain ⟨v, hv, hv'⟩ := hR (𝟙_ _)
    rw [hv]
    exact T.exists_iso hv'
  obtain ⟨i, hi⟩ := exists_iso_unit hq hL hH T.isSatakeMap hη hR hS
  exact OneLabelFunctor.exists_dropUnit_of_unitIso
    (exists_dropUnit_stepSheaf hq hN hP (congrArg (·.obj (𝟙_ _)) T.toFunctor_eq) hc j p) (e ≪≫ i)
    (IsHomLift.comp_of_lift_id _ (steps 1) e.hom i.hom)

end SatakeTheory.MainEquivalence

end
