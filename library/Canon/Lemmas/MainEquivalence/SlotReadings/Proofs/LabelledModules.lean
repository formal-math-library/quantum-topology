import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralReading
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.PlainFibreMaps

/-!
# Modules read as sheaves

A map of the parts without scalars of a family and of the spectral family takes modules with labels
to sheaves on local systems with points.  On homotopy categories they are read as these sheaves.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_module`
-/

universe u

open CategoryTheory Limits SSet Simplicial DerivedGeometry DerivedGeometry.Prestack InfinityCat
  InfinityCat.Operators LanglandsStatement AlgebraicGeometry SatakeTheory.CoarseFunctor
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

private theorem exists_iso_of_fiber {𝒦 𝒳 𝒮 : Type*} [Category* 𝒦] [Category* 𝒳] [Category* 𝒮]
    {p : 𝒳 ⥤ 𝒮} {S : 𝒮} {A B : 𝒦 ⥤ p.Fiber S} (θ : A ≅ B) {F G : 𝒦 ⥤ 𝒳}
    (h : F = A ⋙ Functor.Fiber.fiberInclusion) (h' : B ⋙ Functor.Fiber.fiberInclusion = G) :
    ∃ e : F ≅ G, ∀ x, p.IsHomLift (𝟙 S) (e.hom.app x) := by
  subst h h'
  exact ⟨Functor.isoWhiskerRight θ _, fun x => (θ.hom.app x).2⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {W : Prestack k} (hm : IsCoCartesianFamily (moduleFamilyProj k)) {A K : SSet.{u + 1}}
  {Q : A ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X W)}
  (hΦ : Φ ≫ plainProj (spectralFamily.proj X W) = plainProj Q) {n : ℕ}

/-- **Modules with labels are read as their sheaves.** -/
theorem exists_iso_module [Quasicategory K]
    {N : K ⟶ (fibre Q (nerveEquiv.symm (moduleObject.{u + 1} n)) : SSet.{u + 1})}
    {M : K ⟶ QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n)))}
    (h : AreNaturallyEquivalent (M ≫ fromTupleSheaves X W n)
      (N ≫ plainFibreMap hΦ (PlainOperator.moduleObject n))) :
    ∃ e : mapHo (N ≫ (plainFibreIso Q (PlainOperator.moduleObject n)).inv ≫ (fibre _ _).ι) ⋙
        mapHo (Φ ≫ pullback.fst _ _) ≅ mapHo M ⋙ underlyingToColours (qcohMonoidal hm _) ⋙
          (spectralReading x₀ W hm).module n,
      ∀ x, (indexFunctor (spectralFamily.proj X W)).IsHomLift (𝟙 (moduleObject.{u + 1} n))
        (e.hom.app x) := by
  have : Quasicategory (fibre (spectralFamily.proj X W)
      (nerveEquiv.symm (moduleObject.{u + 1} n)) : SSet.{u + 1}) :=
    (isEquivalence_fromTupleSheaves X W n).2.1
  obtain ⟨θ⟩ := h.nonempty_iso_hoFunctor
  have a₁ : (N ≫ (plainFibreIso Q (PlainOperator.moduleObject n)).inv ≫ (fibre _ _).ι) ≫
      Φ ≫ pullback.fst _ _ = (N ≫ plainFibreMap hΦ (PlainOperator.moduleObject n)) ≫
        (fibre (spectralFamily.proj X W) _).ι := by
    have key := plainFibreMap_ι hΦ (PlainOperator.moduleObject n)
    have key' := congrArg (N ≫ ·) key
    have e := Category.assoc N (plainFibreMap hΦ (PlainOperator.moduleObject n))
      (fibre (spectralFamily.proj X W) _).ι
    refine Eq.trans ?_ (key'.symm.trans e.symm)
    exact (Category.assoc N _ _).trans (congrArg (N ≫ ·) (Category.assoc _ _ _))
  have e₁ : mapHo (N ≫ (plainFibreIso Q (PlainOperator.moduleObject n)).inv ≫ (fibre _ _).ι) ⋙
      mapHo (Φ ≫ pullback.fst _ _) = (mapHo (N ≫ plainFibreMap hΦ (PlainOperator.moduleObject n)) ⋙
        fibreToFiber (spectralFamily.proj X W) (nerveEquiv.symm (moduleObject.{u + 1} n))) ⋙
          Functor.Fiber.fiberInclusion :=
    (mapHo_comp _ _).symm.trans ((congrArg mapHo a₁).trans (mapHo_comp _ _))
  have e₂ : (mapHo (M ≫ fromTupleSheaves X W n) ⋙ fibreToFiber (spectralFamily.proj X W)
      (nerveEquiv.symm (moduleObject.{u + 1} n))) ⋙ Functor.Fiber.fiberInclusion =
        mapHo M ⋙ underlyingToColours (qcohMonoidal hm _) ⋙ (spectralReading x₀ W hm).module n := by
    have e₃ : mapHo (fromTupleSheaves X W n ≫ (fibre _ _).ι) =
      underlyingToColours (qcohMonoidal hm _) ⋙ (spectralReading x₀ W hm).module n :=
        (toColours_comp_sheafModule W hm n).symm
    have e₄ := congrArg mapHo (Category.assoc M (fromTupleSheaves X W n) (fibre _ _).ι)
    exact (mapHo_comp _ _).symm.trans (e₄.trans ((mapHo_comp _ _).trans
      (congrArg (mapHo M ⋙ ·) e₃)))
  exact exists_iso_of_fiber (Functor.isoWhiskerRight θ.symm _) e₁ e₂

end SatakeTheory.MainEquivalence

end
