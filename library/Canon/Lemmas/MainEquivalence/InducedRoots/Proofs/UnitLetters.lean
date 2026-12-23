import Canon.Lemmas.MainEquivalence.Families.Proofs.RestrictedTuples
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.ImagedTransports
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PairClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UnitTupleKernel

/-!
# The trivial colour beside another one

Let `M → G` be a map of groups.  Two Hecke colours act on the module in turn.  On the induced pairs
of chains where one of the two changes nothing, the trivial colour of this step is read as the unit.

## Main results

* `MainEquivalence.actionDisc_obj_mem_agreeing`: the discs of trivial modifications.
* `MainEquivalence.IsActionKernelClass.pullbackClass_eq_one`: the kernel of the trivial colour is
  the unit along trivial modifications.
* `MainEquivalence.isClassOf_second_one`, `MainEquivalence.isClassOf_first_one`: the trivial colour
  acts second, or first.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SSet InfinityCat HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory SatakeTheory.LocalHecke SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass SheafClasses)

noncomputable section

/-- Tuples of values in one position are units on a part where their class is trivial. -/
theorem SatakeTheory.MainEquivalence.IsClassOf.pull_one {k : Type u} [Field k] [CharZero k]
    {P Q U V : ClassicalPrestack k} {Ψ : Q.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {z : ((SSet.truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    {g : SheafClasses V.deRham} {J : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (Φ : P.toBasedCategory ⥤ᵇ U.toBasedCategory) (h : IsClassOf Ψ z g)
    (e : pullbackClass (deRhamMap (J.comp Ψ)) g = 1) :
    IsClassOf Φ ((SegalFibration.mapHo (pullValues (deRhamMap J))).obj z) 1 := by
  obtain ⟨N, i, hN⟩ := h.pull (Φ := BasedFunctor.id _) (t := J.comp Ψ) (𝟙 (J.comp Ψ))
  exact ⟨N, i, hN.trans ((congrArg _ e).trans ((map_one _).trans (map_one _).symm))⟩

namespace MainEquivalence

section Discs

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {n s : ℕ}
  {e : Fin (n + 1) → Fin s} {Z : ClassicalPrestack k}
  {D : Z.toBasedCategory ⥤ᵇ (labelsActionFibre L e).toBasedCategory}
  {V : Z.toBasedCategory ⥤ᵇ (droppedPairs L n e).toBasedCategory}
  (β : D ⟶ V.comp (colouredSection L n e))

include β in
/-- **The discs of trivial modifications** have equal bundles. -/
theorem actionDisc_obj_mem_agreeing (z : Z.obj) :
    (actionDisc hG hL e).obj (D.obj z) ∈ agreeing hL Set.univ :=
  mem_agreeing_of_hom hL ((actionDisc hG hL e).map ((invTransformation β).toNatTrans.app z))
    ((labelsChainDisc_mem_agreeing_iff hG hL _).2 (hasTrivialModification_actedSection _))

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {Pd : BorelTorus k Hd (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hH : IsReductive k H) (hS : IsSatakeMap P Pd η S)

include hL hH hS β in
/-- **The kernel of the trivial colour is the unit** along trivial modifications. -/
theorem IsActionKernelClass.pullbackClass_eq_one {f : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG e 1 f) : pullbackClass (deRhamMap D) f = 1 := by
  rw [pullbackClass_eq_of_natTrans β, pullbackClass_deRhamMap_comp,
    (pullbackClass_colouredSection_eq_one_iff n e).2 (h.pullbackClass_unchangedBundles hL hH hS),
    map_one]

end Discs

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {π : H →ₐc[k] H'} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {χ' : RatioFamily.{u, u + 1} L'}
  {hχ' : IsDetRatio χ'} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hM : leftFibrations (nerveMap (HeckeChain.toBase χ' hχ')))
  (hL' : leftFibrations (nerveMap (RootedChainPoint.toBase k H' X))) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B : BorelTorus k H' Λ} {Bd : BorelTorus k Hd (Module.Dual ℤ Λ)} {BM : Prestack k}
  {η : classifyingPoints k Hd ⟶ BM.obj}
  {S : representationFamily X BM ⟶ (automorphicFamily k H' X : SSet.{u + 1})}
  (hH' : IsReductive k H') (hS : IsSatakeMap B Bd η S)
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {ℛ : ColourReadings (InducedPair.exists_isHomLift (i := i) hG hM)
    (InducedPair.existsUnique_factor (i := i) hG hM) P} (hR : ℛ.IsRead)
  {n r t : ℕ} {q : Fin (n + r + 1 + 1) → Fin (t + 1)} (hq : Function.Surjective q)
  {T K : 𝒳} (hT : P.obj T = (pairObject.{u + 1} n r).points) {Z U : ClassicalPrestack k}
  {J : Z.toBasedCategory ⥤ᵇ (imagedPairs i hG hM (joinedAction (pairJoin q hq))).toBasedCategory}
  (Φ : Z.toBasedCategory ⥤ᵇ U.toBasedCategory)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H')] in
include hR in
/-- A colour of a pair, at the chains of the pair: the labels of the module do not matter. -/
theorem isClassOf_joined {j : Fin 2} {hj hj'} {f : SheafClasses (pairFibre L' q hq id).deRham}
    (h : IsClassOf (imagedCurve i hG hM _) (ℛ.acting (A := ⟨(pairObject n r).points, t + 1⟩)
      (joinBeside (pairJoin q hq) (t + 1) ≫ colourAction t id) (i := j) hj' hT) f)
    (e : pullbackClass (deRhamMap ((J.comp (imagedCurve i hG hM _)).comp (turnTransport L' q hq)))
      f = 1) :
    IsClassOf Φ ((restrictImaged J).obj (ℛ.acting (A := ⟨(pairObject n r).points, 0⟩)
      (joinedAction (pairJoin q hq)).hom (i := j) hj hT)) 1 := by
  let g : (⟨(pairObject.{u + 1} n r).points, 0⟩ : PlainOperator.{u + 1}) ⟶ ⟨_, t + 1⟩ :=
    relabelModule _ Fin.elim0
  have ha : P.IsStronglyCocartesian (PlainOperator.colours.map g) (𝟙 T) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P _ _ _ _ _ (𝟙 T) (IsHomLift.id hT)
      inferInstance
  refine (isClassOf_acting hR (toJointAction (pairJoin q hq)) rfl (isKeptColour_relabelModule
    (P := (pairObject.{u + 1} n r).points) Fin.elim0 j) rfl hj hj' hT hT ha
      (fun ρ => imagedCurve i hG hM ρ) (fun o => rootedCurveTransport L' o)
        (fun o => nonempty_imagedCurve_transport i hG hM o) h).pull_one Φ ?_
  rw [← pullbackClass_deRhamMap_comp]
  exact e

section Second

variable (hK : P.obj K = (heckeObject r).points) {a : T ⟶ K}
  (ha : P.IsStronglyCocartesian (actFirstMap n r).points a)
  {V : Z.toBasedCategory ⥤ᵇ (droppedPairs L' r (id ∘ q ∘ rightLabel n r)).toBasedCategory}
  (β : ((J.comp (imagedCurve i hG hM _)).comp (turnTransport L' q hq)).comp
    (laterOfPair L' q hq id) ⟶ V.comp (colouredSection L' r _))
  {f : SheafClasses (labelsActionFibre L' (id ∘ q ∘ rightLabel n r)).deRham}
  (h : IsClassOf (imagedCurve i hG hM _) (ℛ.acting (A := ⟨_, t + 1⟩)
    (colourAction r (id ∘ q ∘ rightLabel n r)) (i := (0 : Fin 1)) rfl hK) f)
  (hf : IsActionKernelClass S hM (id ∘ q ∘ rightLabel n r) 1 f)

include hL' hH' hS hR ha β h hf in
/-- **The trivial colour acts second** as the unit where the second step is trivial. -/
theorem isClassOf_second_one (hj) : IsClassOf Φ ((restrictImaged J).obj
    (ℛ.acting (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin q hq)).hom
      (i := (1 : Fin 2)) hj hT)) 1 := by
  have hj' : ((joinBeside (pairJoin.{u} q hq) (t + 1) ≫
      colourAction t id).act (1 : Fin 2)).isSome :=
    (congrArg Option.isSome (compAct_of_index (joinBeside (pairJoin q hq) (t + 1))
      (colourAction t id) (a := (1 : Fin 2)) (b := (0 : Fin 1)) rfl)).trans rfl
  refine isClassOf_joined i hG hM hR hq hT Φ (hj' := hj') (isClassOf_second hR
    (fun ρ => imagedCurve i hG hM ρ) (fun o => rootedCurveTransport L' o)
      (fun o => nonempty_imagedCurve_transport i hG hM o) q hq id hT hK ha h _) ?_
  rw [← pullbackClass_deRhamMap_comp]
  exact hf.pullbackClass_eq_one hL' β hH' hS

end Second

section First

variable (hK : P.obj K = (heckeObject n).points) {a : T ⟶ K}
  (ha : P.IsStronglyCocartesian (keepFirst n r) a)
  {V : Z.toBasedCategory ⥤ᵇ (droppedPairs L' n (id ∘ q ∘ leftLabel n r)).toBasedCategory}
  (β : ((J.comp (imagedCurve i hG hM _)).comp (turnTransport L' q hq)).comp
    (firstOfPair L' q hq id) ⟶ V.comp (colouredSection L' n _))
  {f : SheafClasses (labelsActionFibre L' (id ∘ q ∘ leftLabel n r)).deRham}
  (h : IsClassOf (imagedCurve i hG hM _) (ℛ.acting (A := ⟨_, t + 1⟩)
    (colourAction n (id ∘ q ∘ leftLabel n r)) (i := (0 : Fin 1)) rfl hK) f)
  (hf : IsActionKernelClass S hM (id ∘ q ∘ leftLabel n r) 1 f)

include hL' hH' hS hR ha β h hf in
/-- **The trivial colour acts first** as the unit where the first step is trivial. -/
theorem isClassOf_first_one (hj) : IsClassOf Φ ((restrictImaged J).obj
    (ℛ.acting (A := ⟨(pairObject n r).points, 0⟩) (joinedAction (pairJoin q hq)).hom
      (i := (0 : Fin 2)) hj hT)) 1 := by
  have hj' : ((joinBeside (pairJoin.{u} q hq) (t + 1) ≫
      colourAction t id).act (0 : Fin 2)).isSome :=
    (congrArg Option.isSome (compAct_of_index (joinBeside (pairJoin q hq) (t + 1))
      (colourAction t id) (a := (0 : Fin 2)) (b := (0 : Fin 1)) rfl)).trans rfl
  refine isClassOf_joined i hG hM hR hq hT Φ (hj' := hj') (isClassOf_first hR
    (fun ρ => imagedCurve i hG hM ρ) (fun o => rootedCurveTransport L' o)
      (fun o => nonempty_imagedCurve_transport i hG hM o) q hq id hT hK ha
        (isPointEquivalence_imagedCurve i hG hM) (firstAloneHom L' q hq id) h _) ?_
  rw [← pullbackClass_deRhamMap_comp]
  exact hf.pullbackClass_eq_one hL' β hH' hS

end First

end MainEquivalence

end
