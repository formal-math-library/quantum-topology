import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.GerbeBunPresentable
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TwistedCohomologyField
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HalfTwistedProducts
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.HalfTwistedLine

/-!
# Exterior products with half-twisted crystals on bundles

The exterior products of half-twisted crystals on the stack of bundles with crystals on the tuples
of points of a curve give a map of two variables to the half-twisted crystals on bundles with a
tuple of points.  Tensoring the complexes over the base field with a half-twisted crystal has a
right adjoint.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.CoarseFunctor.exists_exteriorPairs`: the exterior products.
* `SatakeTheory.CoarseFunctor.exists_isLeftAdjoint_halfTwisted`: multiples of a half-twisted crystal.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite Limits InfinityCat LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsTheory LanglandsSpectral.RankOne SatakeTheory.ModuleFibre
  InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- Each sheaf is a pullback along an isomorphism. -/
theorem surjective_underlyingPullback {Y Z : Prestack k} (f : Y ⟶ Z) [IsIso f] :
    Function.Surjective ((underlyingPullback f).app (op ⦋0⦌)) := fun G =>
  ⟨(underlyingPullback (inv f)).app _ G, by
    have h : underlyingPullback (inv f) ≫ underlyingPullback f = 𝟙 _ := by
      rw [← Prestack.underlyingPullback_comp, IsIso.hom_inv_id, Prestack.underlyingPullback_id]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, h, NatTrans.id_app,
      ConcreteCategory.id_apply]⟩

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {L : StackLine (bunStack X (hopfGroup k H))}

section

variable {ι : Type u} {T}
  (hT : (qcohMonoidal hm ((squareRootGerbe L).prod (pointsStack X ι)).deRham).IsTensorProduct T)

include hT

/-- The classes of exterior products with half-twisted crystals. -/
theorem sheafClass_exteriorPair (N : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌)
    (B : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    sheafClass ((lift (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
      (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ T).app (op ⦋0⦌)
        (N, B)) =
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst _ _))
        (sheafClass B.1) *
      pullbackClass (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd _ _))
        (sheafClass ((underlyingPullback (stackTuples X _)).app _ N)) := by
  refine (sheafClass_tensorProduct hm hT _ _).trans ((mul_comm _ _).trans (congrArg₂ (· * ·)
    (pullbackClass_sheafClass _ _).symm ((pullbackClass_sheafClass _ _).symm.trans ?_)))
  rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass]
  rfl

/-- **The exterior products of half-twisted crystals** on bundles with crystals on tuples of
points. -/
theorem exists_exteriorPairs :
    ∃ b : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X ι),
      b ≫ (halfTwistedProd L _).ι = lift
        (fst _ _ ≫ underlyingPullback (Tori.tuplePart (squareRootGerbe L) ι))
        (snd _ _ ≫ halfTwistedFst L (pointsStack X ι) ≫ (halfTwistedProd L _).ι) ≫ T ∧
      ∀ x ∈ Tori.twistedExteriorCrystals L (pointsStack X ι), ∃ N B,
        Nonempty (hoObj (b.app (op ⦋0⦌) (N, B)) ≅ hoObj x) := by
  have hc := sheafClass_exteriorPair hT
  refine ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun V => (vertex_mem_fullSubcomplex_iff _).1
    (Tori.mem_halfTwistedProd_of_sheafClass L _ V.2.2 _ (hc V.1 V.2))), Subcomplex.lift_ι _ _,
      fun x hx => ?_⟩
  obtain ⟨B, G, hx⟩ := hx
  have := isIso_stackTuples X ι
  obtain ⟨N, rfl⟩ := surjective_underlyingPullback (stackTuples X ι) G
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X ι)).deRham
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwistedProd L (pointsStack X ι)).ι).toFunctor.Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  obtain ⟨a⟩ := sheafClass_eq_iff.1 ((hc N B).trans hx.symm)
  exact ⟨N, B, ⟨(hoFunctor.map (halfTwistedProd L _).ι).toFunctor.preimageIso a⟩⟩

end

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom]

/-- **Tensoring complexes with a half-twisted crystal** has a right adjoint. -/
theorem exists_isLeftAdjoint_halfTwisted (hG : HopfAlgebra.IsReductive k H)
    (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌) :
    ∃ Ψ : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) ⥤
        hoFunctor.obj (halfTwisted L : SSet.{u + 1}),
      Ψ.IsLeftAdjoint ∧ Nonempty (Ψ ⋙ (hoFunctor.map (halfTwisted L).ι).toFunctor ⋙
          hoToColours hm (squareRootGerbe L).deRham ≅
        hoToColours hm (point k) ⋙ pullbackColourMap hm (toPoint (squareRootGerbe L).deRham) ⋙
          tensorRight ((hoToColours hm _).obj (hoObj A.1))) := by
  let W := (squareRootGerbe L).deRham
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct (qcohMonoidal hm W)
  let f := (Tori.twistedPullback hm (toPoint W) T A.1).hom
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L,
      Ψ ≫ (halfTwisted L).ι = f := by
    refine ⟨Subcomplex.lift f (range_le_fullSubcomplex _ fun V =>
      (vertex_mem_fullSubcomplex_iff _).1 (Tori.mem_halfTwisted_of_sheafClass_eq_mul A.2
        (pullbackClass (toPoint _) (sheafClass V)) ?_)), Subcomplex.lift_ι _ _⟩
    rw [pullbackClass_pullbackClass, toPoint_ext (_ ≫ toPoint _) (toPoint W), mul_comm]
    exact Tori.sheafClass_twistedPullback (toPoint W) hT A.1 V
  obtain ⟨⟨_, hW⟩, hW'⟩ := isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L
  have hf : SSet.PreservesSmallColimits.{u} f := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_underlyingPullback_field _) ((hW' T hT).1 A.1)
  have := quasicategory_qcoh (point k)
  obtain ⟨g, ⟨adj⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨_, ‹_›, isPresentable_qcoh_point ‹_›⟩) (Y := ⟨_, ‹_›, hW⟩) f).1 hf
  have := quasicategory_qcoh W
  obtain ⟨_, _⟩ : (hoFunctor.map (halfTwisted L).ι).toFunctor.Full ∧
      (hoFunctor.map (halfTwisted L).ι).toFunctor.Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  refine ⟨(hoFunctor.map Ψ).toFunctor, (adj.homotopyCategoryAdjunction.restrictFullyFaithful
    (.id _) (.ofFullyFaithful (hoFunctor.map (halfTwisted L).ι).toFunctor)
      (eqToIso ?_) (Functor.rightUnitor _).symm).isLeftAdjoint,
    nonempty_iso_of_twistedPullback hT (hΨ ▸ areNaturallyEquivalent_refl _)⟩
  exact (congrArg (fun f => (hoFunctor.map f).toFunctor) hΨ.symm).trans
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp Ψ _))

end SatakeTheory.CoarseFunctor
