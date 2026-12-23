import Canon.Lemmas.SatakeTheory.Tori.RightAdjoints.Proofs.TransportColimits

/-!
# Pushes of sheaves on the operations over an output

Sheaves on the operations over an output have pushes that preserve small colimits in each variable
when the operations are the dg points of a prestack with a universally left adjointable map to the
points over the identity of the output.

## Main results

* `SatakeTheory.hasOutputPush_of_dgPoints`
* `SatakeTheory.hasOutputPush_of_transport`: operations that are chains in a category.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  DerivedGeometry InfinityCat LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}

section Spaces

variable {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {σ : ComposableArrows O 1}
  {c : Fin (π.obj (σ.obj 1)).card} {X V : Prestack k}
  (I : (Prestack.dgPoints X : SSet.{u + 1}) ≅ partSpace ω (startPart (σ := σ) c))
  (hI : I.hom ≫ partSpace.base ω β _ = Prestack.dgPoints.algebra X)
  (T : PartTransport ω β (pushHom (σ := σ) c))

include hI

/-- **Pushes from a universally left adjointable map** of prestacks. -/
theorem hasOutputPush_of_dgPoints {φ : X ⟶ V} (hφ : Prestack.IsUniversallyLeftAdjointable φ)
    (I' : (Prestack.dgPoints V : SSet.{u + 1}) ≅ partSpace ω (endPart (σ := σ) c))
    (hI' : I'.hom ≫ partSpace.base ω β _ = Prestack.dgPoints.algebra V)
    (hT : I.hom ≫ T.target = Prestack.dgPointsMap φ ≫ I'.hom) : HasOutputPush ω β (σ := σ) c := by
  have := quasicategory_moduleBase k
  refine ⟨_, _, _, _, _, _, I, I'.inv, hasCocontinuousPush_dgPointsMap hφ, hI,
    (Iso.inv_comp_eq I').2 hI'.symm,
    MarkedPair.descends_of_isIso (innerFibration_moduleFamilyProj k) _, T,
    fst _ _ ≫ I.inv ≫ Prestack.dgPointsMap φ, ?_, ι₀_fst_assoc _ _, ?_⟩
  · rw [Category.assoc, Category.assoc]
    exact fst _ _ ≫= ((I.inv ≫= Prestack.dgPointsMap_algebra φ).trans
      ((Iso.inv_comp_eq I).2 hI.symm))
  · exact (ι₁_fst_assoc _ _).trans ((Iso.inv_comp_eq I).2
      (((Iso.eq_comp_inv I').2 hT.symm).trans (Category.assoc _ _ _)))

end Spaces

section Transport

variable {C : Type (u + 1)} [Category.{u} C] {q : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
  {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}

include hc hW in
/-- **Pushes of chains**, from universal left adjointability of their transport. -/
theorem hasOutputPush_of_transport {i : Fin (π.obj (σ.obj 1)).card}
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport q hlift hfac ((SubOperation.toOperation σ).map (pushHom i))))) :
    HasOutputPush (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (σ := σ)
      i := by
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport hlift hfac hc hW (pushHom i)
  exact hasOutputPush_of_dgPoints (Hecke.fibreSpaceIso hlift hfac hc hW _)
    (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _) T hU (Hecke.fibreSpaceIso hlift hfac hc hW _)
    (Hecke.fibreSpaceIso_hom_base hlift hfac hc hW _) hT

end Transport

end SatakeTheory

end
