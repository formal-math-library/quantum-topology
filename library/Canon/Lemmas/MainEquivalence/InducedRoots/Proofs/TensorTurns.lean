import Canon.Lemmas.MainEquivalence.Families.Proofs.TensorArrows
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedParts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.KernelSheaves
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PairClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PairsBesideUnit

/-!
# Products of colours that are tensor products

Two colours act on the module in turn.  Their product is read as a universal arrow from the pair of
the colours to the inverse image of one colour along the chains of their join.  On a part of the
chains where universal arrows from the tensor product of the kernels are isomorphisms, the product
is the tensor product.

## Main results

* `MainEquivalence.nonempty_turn_joinOfPair`: the chain by which the join acts.
* `MainEquivalence.isUniversalArrow_restrict_joined`: products that are tensor products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.MainEquivalence
  SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.Operators (IsUniversalArrow)

namespace MainEquivalence

/-- Colours that act at all labels of the module act as their join. -/
theorem toJointAction_comp_toJoinAction {C : FactorisationOperad.{u + 1}} {n : ℕ}
    (s : C ⟶ (heckeObject n).points) :
    ModuleOperation.toOperation.map (toJointAction s) ≫
        ModuleOperation.toOperation.map (toJoinAction s id) =
      ModuleOperation.toOperation.map (toOneStep s) ≫
        ModuleOperation.toOperation.map (toWholeAction n) :=
  InfinityCat.Operation.Hom.ext (relabelModule_comp_ofPoints s Fin.elim0) rfl

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L R : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X φ))}
  {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L}
  {hχ' : IsDetRatio χ'} (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ' hχ'))) {n r t : ℕ}
  {q : Fin (n + r + 1 + 1) → Fin (t + 1)} (hq : Function.Surjective q)

omit [IsAlgClosed k] in
variable (i) in
/-- **The chain by which the join of two colours acts**, for induced pairs. -/
theorem nonempty_turn_joinOfPair :
    Nonempty (((imagedPairsPart i hG hM (toJointAction (pairJoin q hq))).comp
        (imagedCurve i hG hM _)).comp (rootedCurveTransport L (toJoinAction (pairJoin q hq) id)) ⟶
      (imagedPairsPart i hG hM (toOneStep (pairJoin q hq))).comp
        ((imagedPairsPart i hG hM (toWholeAction t)).comp (imagedCurve i hG hM _))) := by
  obtain ⟨N⟩ := nonempty_imagedCurve_transport i hG hM (toJoinAction (pairJoin q hq) id)
  have e : (imagedPairsPart i hG hM (toJointAction (pairJoin q hq))).comp
      (imagedPairsPart i hG hM (toJoinAction (pairJoin q hq) id)) =
        (imagedPairsPart i hG hM (toOneStep (pairJoin q hq))).comp
          (imagedPairsPart i hG hM (toWholeAction t)) :=
    (imagedAlong_comp _ _).symm.trans ((congrArg imagedAlong
      (toJointAction_comp_toJoinAction (pairJoin q hq))).trans (imagedAlong_comp _ _))
  have e' := congrArg (·.comp (imagedCurve i hG hM (mapOperation (colourAction t id)))) e
  refine ⟨?_ ≫ eqToHom e'⟩
  exact BasedCategory.whiskerLeft (imagedPairsPart i hG hM (toJointAction (pairJoin q hq))) N

variable [CharZero k] {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {ℛ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P} (hR : ℛ.IsRead) (hP : ℛ.HasProducts)
  {T K₁ K₂ K : 𝒳} (hT : P.obj T = (pairObject.{u + 1} n r).points)
  (hK₁ : P.obj K₁ = (heckeObject n).points) (hK₂ : P.obj K₂ = (heckeObject r).points)
  (hK : P.obj K = (heckeObject t).points)
  {a₁ : T ⟶ K₁} (ha₁ : P.IsStronglyCocartesian (keepFirst n r) a₁)
  {a₂ : T ⟶ K₂} (ha₂ : P.IsStronglyCocartesian (actFirstMap n r).points a₂)
  {a : T ⟶ K} (ha : P.IsStronglyCocartesian (pairJoin q hq) a)

include hR hP ha₁ ha₂ ha in
/-- **The product of two colours is their tensor product** on a part of the chains where universal
arrows from the tensor product of their kernels are isomorphisms. -/
theorem isUniversalArrow_restrict_joined {S : ClassicalPrestack k}
    (j : S.toBasedCategory ⥤ᵇ (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory)
    {f : SheafClasses (labelsActionFibre L (id ∘ q ∘ leftLabel n r)).deRham}
    (hf : IsClassOf (imagedCurve i hG hM _) (ℛ.acting (A := ⟨_, t + 1⟩)
      (colourAction n (id ∘ q ∘ leftLabel n r)) (i := (0 : Fin 1)) rfl hK₁) f)
    {f' : SheafClasses (labelsActionFibre L (id ∘ q ∘ rightLabel n r)).deRham}
    (hf' : IsClassOf (imagedCurve i hG hM _) (ℛ.acting (A := ⟨_, t + 1⟩)
      (colourAction r (id ∘ q ∘ rightLabel n r)) (i := (0 : Fin 1)) rfl hK₂) f')
    (h : ∀ {M : sheafColours (pairFibre L q hq id).deRham}
      {N : sheafColours (labelsActionFibre L id).deRham}
      {ζ : M ⟶ (colourPullback (deRhamMap (joinOfPair L q hq id))).obj N},
        (colourPullback (deRhamMap (joinOfPair L q hq id))).IsUniversalArrowTo ζ →
          toSkeleton M = pullbackClass (deRhamMap (firstOfPair L q hq id)) f *
            pullbackClass (deRhamMap (laterOfPair L q hq id)) f' →
          IsIso ((colourPullback (deRhamMap ((j.comp (imagedCurve i hG hM _)).comp
            (turnTransport L q hq)))).map ζ)) :
    IsUniversalArrow (valuePositions S.deRham)
      ((restrictImaged j).map (ℛ.joined hT hK ha.toIsHomLift)) := by
  obtain ⟨α⟩ := nonempty_turn_joinOfPair i hG hM hq
  obtain ⟨N⟩ := nonempty_imagedCurve_transport i hG hM (toJointAction (pairJoin q hq))
  have hs (i : Fin 2) : (pairJoin.{u} q hq).index i = some (0 : Fin 1) := match i with
    | 0 => rfl
    | 1 => rfl
  refine isUniversalArrow_restrict
    (Φ := (imagedPairsPart i hG hM (toJointAction (pairJoin q hq))).comp (imagedCurve i hG hM _))
    (Ψ := (imagedPairsPart i hG hM (toWholeAction t)).comp (imagedCurve i hG hM _))
    (b₀ := joinOfPair L q hq id)
    ((isPointEquivalence_toJointAction i hG hM _).comp (isPointEquivalence_imagedCurve i hG hM _))
    ((isPointEquivalence_imagedPairsPart i hG hM (isPointEquivalence_toWholeAction L t)).comp
      (isPointEquivalence_imagedCurve i hG hM _)) α j (RootTuple.part_output _)
    (ℛ.isHomLift_joined hT hK ha.toIsHomLift) (hP hs hT hK ha)
    (f := pullbackClass (deRhamMap (firstOfPair L q hq id)) f *
      pullbackClass (deRhamMap (laterOfPair L q hq id)) f') (fun {M} m hm hm' => ?_)
    fun {M M' ζ} hζ hM' => ?_
  · have h₁ := toSkeleton_pair hR (U := fun ρ => rootedCurveFibre L ρ) (imagedCurve i hG hM)
      (fun o => rootedCurveTransport L o) (nonempty_imagedCurve_transport i hG hM) q hq hT hK₁ hK₂
      ha₁ ha₂ (isPointEquivalence_imagedCurve i hG hM) (firstAloneHom L q hq id) hf hf' hm hm'
    rw [← pullbackClass_eq_of_natTrans N, pullbackClass_deRhamMap_comp]
    exact h₁
  · obtain ⟨e⟩ := nonempty_colourPullback_iso (BasedCategory.whiskerLeft j N)
    exact (NatIso.isIso_map_iff e ζ).1 (h hζ hM')

end MainEquivalence

end
