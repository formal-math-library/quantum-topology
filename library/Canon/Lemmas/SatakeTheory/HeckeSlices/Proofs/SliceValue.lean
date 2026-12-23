import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ValuePush

/-!
# Values of colours at a bundle as direct images from its modifications

The value of a Hecke colour on a half-twisted crystal is a direct image from the chains by which the
colour acts.  At a bundle with a root and a point of the curve these chains are the modifications of
the bundle with a root at the bundle before.  The change of the sign of this root does nothing on
the product of the crystal of the colour and the given one, so the value at the bundle is a direct
image from its modifications.

## Main definitions

* `SatakeTheory.HeckeSlices.chainsTo`: the chains by which a colour acts with a given last bundle.
* `SatakeTheory.HeckeSlices.chainsToSlice`: their modifications.

## Main results

* `SatakeTheory.HeckeSlices.exists_isPushed_slice`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits ClassicalLanglands SSet InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.Tori MonoidalCategory CartesianMonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.Transforms SatakeTheory.Transforms.Crystals
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (pointSpec pointFunctor)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

noncomputable section

namespace SatakeTheory.HeckeSlices

/-- One colour acts at one label. -/
theorem isStep_id : IsStep (ρ := mapOperation (colourAction.{u + 1} 0
    (id : Fin (0 + 1) → Fin (0 + 1)))) fun _ : PUnit.{u + 1} => (0 : Fin (0 + 1)) :=
  isStep_label id

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

section Chains

variable (e : (squareRootGerbe L).obj)
  (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X)

/-- The bundle with its root and a point of the curve. -/
abbrev tuplePoint : (rootedTuples L (0 + 1)).obj := actionTuple id e fun _ => x

/-- The chains by which a colour acts with a given last bundle. -/
abbrev chainsTo : ClassicalPrestack k := actionChains id e fun _ => x

/-- They are chains. -/
abbrev chainsToι : (chainsTo e x).toBasedCategory ⥤ᵇ
    (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).toBasedCategory :=
  actionChainsι id e fun _ => x

/-- Their modifications. -/
abbrev chainsToSlice : (chainsTo e x).toBasedCategory ⥤ᵇ
    (Hecke.targetSlice (bundleAt e) (oneTuple x)).toBasedCategory :=
  actionSlice id e fun _ => x

end Chains

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌)
  (hH : HopfAlgebra.IsReductive k H) (hb : IsColourValue hS hG b)
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
  (hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} 0) v₀)
  (h₀ : ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O)).1.1 = ⟨_, v₀, hv₀⟩)
  {F : HoHalfTwisted L}

include hH hb h₀

variable {e : (squareRootGerbe L).obj} (he : Algebra.FiniteType k (bundleAt e).algebra)
  (he' : IsReduced (bundleAt e).algebra) (x : specOver (bundleAt e).algebra ⟶ X)

include he he' in
/-- **The value of a colour at a bundle is a direct image from its modifications.** -/
theorem exists_isPushed_slice {A : Type u} [CommRing A] [Algebra k A]
    (α : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).obj F))
    (β : A →ₐ[k] End ((StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)
      (halfTwistedProd L _).ι).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).obj F)))
    (h : ∀ a, ∃ f : F ⟶ F, (StableHomotopy.map _ _ (halfTwisted L).ι).map f = α a ∧
      (StableHomotopy.map (isStableCategory_halfTwistedProd L _) (isStableCategory_qcoh _)
        (halfTwistedProd L _).ι).map ((StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_halfTwistedProd L _) (lift (SSet.const O) (𝟙 _) ≫ b)).map f) = β a) :
    ∃ (P : Crystals (Hecke.targetSlice (bundleAt e) (oneTuple x))) (π : A →ₐ[k] End P),
      IsPushed (Y := schemePoints (pointSpec (tuplePoint e x))) (sliceBase (bundleAt e) x) π
        (mapAction (pull (pointFunctor _ (𝟙 (pointSpec (tuplePoint e x)))))
          (mapAction (ofStable _) β)) ∧
      ∃ i : (pull (chainsToSlice e x)).obj P ≅
          (pull (chainsToι e x)).obj (colourCrystal hG hv₀) ⊗
            (pull ((chainsToι e x).comp (firstRoot L))).obj
              ((ofStable _).obj ((StableHomotopy.map (isStableCategory_halfTwisted L)
                (isStableCategory_qcoh (squareRootGerbe L).deRham) (halfTwisted L).ι).obj F)),
        ∀ a, mapAction (pull (chainsToSlice e x)) π a ≫ i.hom =
          i.hom ≫ tensorAction _ (mapAction (pull ((chainsToι e x).comp (firstRoot L)))
            (mapAction (ofStable _) α)) a := by
  have (W : ClassicalPrestack k) := Prestack.quasicategory_qcoh W.deRham
  refine exists_isPushed_actionSlice hH (isPushed_value O hH hb hv₀ h₀ α β h) ?_ he he' fun _ => x
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective F
  refine hoCentre_app_eq_id_of_hasProductArrow (F := F.1) (hb.hasProductArrow O hH hv₀ h₀ F) ?_
  rw [← Prestack.pullbackClass_sheafClass, pullbackClass_deRhamMap_comp]
  refine congrArg _ ?_
  rw [Prestack.pullbackClass_sheafClass]
  rfl

end SatakeTheory.HeckeSlices

end
