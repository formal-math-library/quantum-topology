import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CollidingSteps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CommonValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.DiscLabels
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LabelledDiscClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartClasses

/-!
# Values of a colour where its labels collide

Let the labels of a Hecke colour collide along a map and be disjoint else, and let the colour have
values along the map.  Then its sheaf on chains is the product of these values at the steps.

## Main results

* `SatakeTheory.MainEquivalence.pullbackClass_labelsDiscSheaf_eq_prod`: families of chains over the
  operation that identifies labels.
* `SatakeTheory.MainEquivalence.CollidingSteps.pullbackClass_eq_prod`: a chain with steps.
* `SatakeTheory.MainEquivalence.CollidingSteps.pullbackClass_labelsChainSheaf`: a chain on the curve.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  ClassicalLanglands DerivedGeometry LanglandsTheory LanglandsTheory.Hecke InfinityCat SSet Simplicial
open SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass pullbackClass_pullbackClass)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

variable {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}

/-- The step of the operation that identifies labels goes to the output. -/
theorem positionMap_identifyApart (hq : Function.Surjective q) (a : Fin 1) :
    InfinityCat.positionMap FactorisationOperad.toFinPtd
      (identifyLabels.{u + 1} q hq ≫ separateLabels r) a = some (0 : Fin 1) := by
  obtain rfl := Subsingleton.elim (α := Fin 1) a 0
  exact FactorisationOperad.comp_eq_some (f := (identifyLabels.{u + 1} q hq).index)
    (g := (separateLabels.{u + 1} r).index) (b := (0 : Fin 1)) rfl rfl

/-- The operation that identifies labels has one step. -/
theorem joinsApart_identifyApart {hq : Function.Surjective q} :
    JoinsApart (toOutputIdentity (0 : Fin 1) (identifyLabels.{u + 1} q hq ≫ separateLabels r)) :=
  joinsApart_toOutputPart (ρ := identifyApart hq) fun _ _ => Subsingleton.elim (α := Fin 1) _ _

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (hH : IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {hq : Function.Surjective q}
  {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
  {hv₀ : IsCorrespondenceSection
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (colourChain.{u} n) v₀}
  {T : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌} (hT : T.1 = ⟨_, v₀, hv₀⟩)
  {c : Fin (r + 1) → SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham}
  (hc : HasValuesAlong hL T hq c)

include hH hA hT hc

/-- **The value of a colour where its labels collide** is the product of its values along the map of
labels. -/
theorem pullbackClass_labelsDiscSheaf_eq_prod {Q : ClassicalPrestack k}
    {F : Q.toBasedCategory ⥤ᵇ (localFibre hL (identifyApart hq)).toBasedCategory}
    {F' : Q.toBasedCategory ⥤ᵇ (localFibre hL (apartSteps r)).toBasedCategory}
    (α : F.comp (localTransport hL (toOutputIdentity (0 : Fin 1)
        (identifyLabels q hq ≫ separateLabels r))) ⟶
      F'.comp (localTransport hL (toOutputIdentity (0 : Fin 1) (separateSteps r))))
    {E : ∀ j : Fin (r + 1), Q.toBasedCategory ⥤ᵇ (localFibre hL
      (operationAtOutput (SatakeTheory.positionMap (steps (r + 1)) j) (0 : Fin 1))).toBasedCategory}
    (β : ∀ j, (E j).comp (localTransport hL (toMember (steps (r + 1)) j)) ⟶
      F'.comp (localTransport hL (toStep r j))) :
    pullbackClass (deRhamMap (F.comp (localTransport hL (toInputIdentity
        (positionMap_identifyApart hq 0))))) (sheafClass (labelsDiscSheaf hL hv₀)) =
      ∏ j, pullbackClass (deRhamMap ((E j).comp (localTransport hL (toAlone (steps (r + 1)) j))))
        (c j) := by
  obtain ⟨x, y, θ, θ', hθ, hθ', hz⟩ := hc
  have hx := IsHomLift.domain_eq (twistedIndex k H X) (identifyLabels q hq ≫ separateLabels r) θ
  have hx' := IsHomLift.domain_eq (twistedIndex k H X) (separateSteps r) θ'
  have key := prod_pullbackClass_eq_of_isStronglyCocartesian hL hH
    (f := identifyLabels q hq ≫ separateLabels r) (f' := separateSteps r)
    (positionMap_identifyApart hq) (positionMap_separateSteps r) joinsApart_identifyApart
    (joinsApart_toOutputPart (ρ := apartSteps r) (eq_of_meets_apartSteps r)) hθ hθ' hx hx' α
  rw [sheafClass_labelsDiscSheaf hL hv₀ hT hx]
  refine ((Fin.prod_univ_one _).symm.trans key).trans (Finset.prod_congr rfl fun j _ => ?_)
  obtain ⟨z, χ, hz, hχ, hc⟩ := hz j
  have hp := fun {V W T : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ T.toBasedCategory) (c : SheafClasses T.deRham) =>
      (congrArg (pullbackClass · c) (deRhamMap_comp F G)).trans
        (pullbackClass_pullbackClass ..).symm
  have ht := fun {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ) (s) =>
    (pullbackClass_pullbackClass (deRhamMap (localTransport hL f)) (chainsIso hL σ).hom s).trans
      ((congrArg (pullbackClass · s) (chainsIso_pointTransport hL f).symm).trans
        (pullbackClass_pullbackClass _ _ s).symm)
  refine (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans (β j)).symm _).trans
    ((hp (E j) _ _).trans (Eq.trans ?_ (hp (E j) _ _).symm))
  refine congrArg (pullbackClass (deRhamMap (E j))) ((ht (toMember (steps (r + 1)) j) _).trans
    (Eq.trans ?_ ((congrArg _ hc.symm).trans (ht (toAlone (steps (r + 1)) j) _)).symm))
  exact congrArg _ (pullbackClass_toMember hL hH hA (S := steps (r + 1)) j hχ hx' hz)

namespace CollidingSteps

/-- **The value of a colour at a chain whose labels collide** is the product of its values at the
steps. -/
theorem pullbackClass_eq_prod {v : (localFibre hL (identity (heckeColour.{u} n))).obj}
    (K : CollidingSteps hL hq v) {R : CommAlgCat.{u} k}
    (f : (localFibre hL (identity (heckeColour.{u} n))).p.obj v ⟶ R) :
    pullbackClass (deRhamMap (pointsAlong v f)) (sheafClass (labelsDiscSheaf hL hv₀)) =
      ∏ j, pullbackClass (deRhamMap ((pointsAlong (K.member j) (eqToHom (K.obj_member j) ≫ f)).comp
        (localTransport hL (aloneStep r j)))) (c j) := by
  obtain ⟨α⟩ := nonempty_pointsAlong_transport hL K.isMapOver_toChain K.obj_whole (χ := f) rfl
  obtain ⟨α'⟩ := nonempty_pointsAlong_transport_transport hL
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL)
      (toOutputPart (identifyApart hq)) K.whole)
    K.isMapOver_join (φ := eqToHom K.obj_whole ≫ f) (ψ := eqToHom K.obj_apart ≫ f)
    (K.obj_whole.trans K.obj_apart.symm) (by simp)
  have β (j) := nonempty_pointsAlong_transport_transport hL (K.isMapOver_toStep j)
    (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) (LocalHecke.toStep r j) K.apart)
      (φ := eqToHom (K.obj_member j) ≫ f) (ψ := eqToHom K.obj_apart ≫ f)
        ((K.obj_member j).trans K.obj_apart.symm) (by simp)
  refine (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) _).symm.trans ?_
  exact pullbackClass_labelsDiscSheaf_eq_prod hL hH hA hT hc α' fun j => (β j).some

end CollidingSteps

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ}
  {e : Fin (n + 1) → Fin s}

/-- **The value of the sheaf of a colour** at a chain on the curve is the product of its values at
the steps. -/
theorem CollidingSteps.pullbackClass_labelsChainSheaf {a b : (labelsActionFibre L e).obj}
    (m : a ⟶ b) (K : CollidingSteps hL hq ((labelsChainDisc hL hG e).obj a)) :
    pullbackClass (deRhamMap (pointsTo b)) (sheafClass (labelsChainSheaf hG e hv₀)) =
      ∏ j, pullbackClass (deRhamMap ((pointsAlong (K.member j) (eqToHom ((K.obj_member j).trans
        ((labelsChainDisc hL hG e).w_obj a)) ≫ (labelsActionFibre L e).p.map m)).comp
          (localTransport hL (aloneStep r j)))) (c j) := by
  have h := K.pullbackClass_eq_prod hL hH hA hT hc
    (eqToHom ((labelsChainDisc hL hG e).w_obj a) ≫ (labelsActionFibre L e).p.map m)
  simp only [eqToHom_trans_assoc] at h
  refine Eq.trans ?_ h
  have hD : (localFibre hL (identity (heckeColour.{u} n))).p.IsHomLift
      ((labelsActionFibre L e).p.map m) ((labelsChainDisc hL hG e).map m) :=
    ((labelsChainDisc hL hG e).isHomLift_iff _ _).2 (.map m)
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := .id _) (G' := labelsChainDisc hL hG e)
    (f := eqToHom ((labelsChainDisc hL hG e).w_obj a) ≫ (labelsActionFibre L e).p.map m)
      (m := (labelsChainDisc hL hG e).map m) ((IsHomLift.lift_eqToHom_comp_iff ..).2 hD)
  have hp := fun {V W T : ClassicalPrestack k} (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ T.toBasedCategory) (c : SheafClasses T.deRham) =>
      (congrArg (pullbackClass · c) (deRhamMap_comp F G)).trans
        (pullbackClass_pullbackClass ..).symm
  refine Eq.trans ?_ (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) _).symm
  rw [sheafClass_labelsChainSheaf, labelsSheaf_eq_pullback hL, ← Prestack.pullbackClass_sheafClass]
  exact (congrArg (pullbackClass (deRhamMap (pointsTo b))) (hp _ _ _).symm).trans (hp _ _ _).symm

end SatakeTheory.MainEquivalence

end
