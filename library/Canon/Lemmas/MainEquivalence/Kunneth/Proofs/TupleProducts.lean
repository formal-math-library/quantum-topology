import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CrystalGenerators
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorSheaves
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedProducts

/-!
# Adjoints with tuples of points

Let a functor from half-twisted crystals on the stack of bundles to sheaves on local systems have a
left adjoint, and let a functor with new labels agree with it on exterior products with crystals on
the tuples of points of the curve.  Then it has a left adjoint, too, and the left adjoints agree on
exterior products.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `MainEquivalence.localizingClosure_degreeZeroSources_tuplesDeRham`,
  `MainEquivalence.localizingClosure_degreeZeroTargets_tuplesDeRham`: generators of the crystals on
  tuples of points.
* `MainEquivalence.exists_leftAdjoint_tuples`: left adjoints with new labels.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor AlgebraicGeometry LanglandsStatement ClassicalLanglands SatakeTheory.Tori
  SatakeTheory.ModuleFibre AlgebraicGeometry.BeilinsonDrinfeld
open CartesianMonoidalCategory (fst snd lift comp_lift whiskerLeft_fst_assoc whiskerLeft_snd_assoc)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace MainEquivalence

/-- Powers of a smooth proper scheme are smooth and proper. -/
theorem smooth_isProper_power {k : CommRingCat.{u}} (X : Over (Spec k)) [Smooth X.hom]
    [IsProper X.hom] (ι : Type u) [Finite ι] :
    Smooth (power X ι).hom ∧ IsProper (power X ι).hom :=
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  ⟨property_power_hom @Smooth inferInstance ι, property_power_hom @IsProper inferInstance ι⟩

section Tuples

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] (ι : Type u) [Finite ι]
  (F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι)))

/-- Compact sources of maps in degree zero only generate the crystals on tuples of points. -/
theorem localizingClosure_degreeZeroSources_tuplesDeRham : (degreeZeroSources.{u}
    (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι)))).localizingClosure.{u} F :=
  have ⟨_, _⟩ := smooth_isProper_power X ι
  localizingClosure_degreeZeroSources (power X ι) (isPointwiseEquivalence_tuplesToPower X ι) F

/-- Targets of maps in degree zero only generate the crystals on tuples of points. -/
theorem localizingClosure_degreeZeroTargets_tuplesDeRham : (degreeZeroTargets.{u}
    (StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι)))).localizingClosure.{u} F :=
  have ⟨_, _⟩ := smooth_isProper_power X ι
  localizingClosure_degreeZeroTargets (power X ι) (isPointwiseEquivalence_tuplesToPower X ι) F

end Tuples

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))} {BG : Prestack k} {ι : Type u} [Finite ι]
  [Nonempty ι]

/-- **Left adjoints with new labels.** -/
theorem exists_leftAdjoint_tuples (hG : HopfAlgebra.IsReductive k (A := H)) (hL : IsDetLine L)
    (hS : IsPerfectArtinStack (localSystems X BG)) {m}
    (hm' : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct m)
    {E : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X ι)}
    (hE : E ≫ (halfTwistedProd L _).ι = lift
      (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ m) {m'}
    (hm'' : (qcohMonoidal hm (localSystemsWithTuples X BG ι)).IsTensorProduct m')
    {c₀ : (halfTwisted L : SSet.{u + 1}) ⟶ (QCoh (localSystems X BG) : SSet.{u + 1})}
    (hc₀ : SSet.PreservesSmallColimits.{u} c₀)
    {c₁ : (halfTwistedProd L (pointsStack X ι) : SSet.{u + 1}) ⟶
      (QCoh (localSystemsWithTuples X BG ι) : SSet.{u + 1})}
    (hc₁ : SSet.PreservesSmallColimits.{u} c₁)
    (h : AreNaturallyEquivalent (E ≫ c₁) (lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
        (snd _ _ ≫ c₀ ≫ underlyingPullback (forgetTuple X BG ι)) ≫ m'))
    {e₀ : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj₀ : e₀ ⊣ StableHomotopy.map _ _ c₀) :
    ∃ (e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) ⥤
        StableHomotopy (isStableCategory_halfTwistedProd L (pointsStack X ι)))
      (_ : e₁ ⊣ StableHomotopy.map _ _ c₁),
      Nonempty (StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
          (isStableCategory_qcoh (localSystems X BG))
          (isStableCategory_qcoh (localSystemsWithTuples X BG ι)) (exteriorSheaves m') ⋙
          (Functor.whiskeringRight _ _ _).obj e₁ ≅
        StableHomotopy.map₂ (isStableCategory_qcoh (tuplesDeRham X ι))
            (isStableCategory_halfTwisted L)
            (isStableCategory_halfTwistedProd L (pointsStack X ι)) E ⋙
          (Functor.whiskeringLeft _ _ _).obj e₀) := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  obtain ⟨_, hT⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have := Fintype.ofFinite ι
  have e : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ◁ c₀ ≫ lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
      (snd _ _ ≫ underlyingPullback (prod.fst (localSystems X BG) (tuplesDeRham X ι))) = lift
      (fst _ _ ≫ underlyingPullback (prod.snd (localSystems X BG) (tuplesDeRham X ι)))
      (snd _ _ ≫ c₀ ≫ underlyingPullback (forgetTuple X BG ι)) := by
    rw [comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc]
    rfl
  exact exists_leftAdjoint hq (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι) (isGeneratingProduct_halfTwisted hG hm' hE hL)
    (isGeneratingProduct_sheaves hm'' hq hS hT) hc₀ hc₁ ((congrArg (AreNaturallyEquivalent _)
      ((congrArg (· ≫ m') e.symm).trans (Category.assoc _ _ _))).mp h)
    (hasCompactGenerators_tuplesDeRham hm ι)
    (localizingClosure_degreeZeroSources_tuplesDeRham X ι) adj₀

end MainEquivalence
