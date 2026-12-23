import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LetterClasses
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.PairClasses

/-!
# The class of two sheaves that act in turn

Two colours act on the module in turn, and are read at chains with chosen images.  The class of
their tensor product comes from the chains on the curve, where it is the product of the classes of
both colours.  For sheaves on the tuples of points of a curve with values in the dual group these
are the classes of their kernels.

## Main results

* `MainEquivalence.nonempty_imagedPart_transport`: parts of chains with chosen images.
* `SatakeTheory.MainEquivalence.toSkeleton_turn`: the class of two colours.
* `SatakeTheory.MainEquivalence.toSkeleton_turn_sheaves`: the class of two sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral
  LanglandsStatement.HeckeActionOperad HopfAlgebra SatakeTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open InfinityCat.Operators (IsUniversalArrow)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.ModuleFibre (colourAction chainProjection chainTransport projectionTransport)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {ρ σ : ModuleOperation.{u + 1}}

/-- **Parts of chains with chosen images** are parts of chains on the curve. -/
theorem nonempty_imagedPart_transport (o : ρ ⟶ σ) :
    Nonempty (((imagedFibre hG ρ).comp (chainProjection hG ρ)).comp (rootedCurveTransport L o) ⟶
      (imagedPart hG o).comp ((imagedFibre hG σ).comp (chainProjection hG σ))) := by
  have a : (imagedFibre hG ρ).comp (chainTransport hG o) ⟶
      (imagedPart hG o).comp (imagedFibre hG σ) :=
    (imagedArrows (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG)
        (ModuleOperation.toOperation.map o)).toTransport
  exact ⟨BasedCategory.whiskerLeft (imagedFibre hG ρ) (projectionTransport hG o) ≫
    BasedCategory.whiskerRight a (chainProjection hG σ)⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

/-- Classes along isomorphic maps. -/
theorem IsClassOf.of_hom {k : Type u} [Field k] [CharZero k] {P U : ClassicalPrestack k}
    {Φ Ψ : P.toBasedCategory ⥤ᵇ U.toBasedCategory}
    {x : ((SSet.truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {f : SheafClasses U.deRham} (h : IsClassOf Φ x f) (t : Φ ⟶ Ψ) : IsClassOf Ψ x f :=
  let ⟨N, j, hN⟩ := h
  ⟨N, j, hN.trans (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans t) f)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n r t : ℕ}
  (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)

section Colours

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {R : ColourReadings (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) P} (hR : R.IsRead) {T K₁ K₂ : 𝒳}
  (hT : P.obj T = (pairObject.{u + 1} n r).points) (hK₁ : P.obj K₁ = (heckeObject n).points)
  (hK₂ : P.obj K₂ = (heckeObject r).points) {a : T ⟶ K₁}
  (ha : P.IsStronglyCocartesian (keepFirst n r) a) {b : T ⟶ K₂}
  (hb : P.IsStronglyCocartesian (actFirstMap n r).points b)

include hR ha hb in
/-- **The class of two colours that act in turn**, on the curve. -/
theorem toSkeleton_turn
    {f : SheafClasses (labelsActionFibre L (id ∘ q ∘ leftLabel n r)).deRham}
    (hf : IsClassOf ((imagedFibre hG _).comp (chainProjection hG _))
      (R.acting (A := ⟨(heckeObject n).points, t + 1⟩) (colourAction n (id ∘ q ∘ leftLabel n r))
        (i := (0 : Fin 1)) rfl hK₁) f)
    {g : SheafClasses (labelsActionFibre L (id ∘ q ∘ rightLabel n r)).deRham}
    (hg : IsClassOf ((imagedFibre hG _).comp (chainProjection hG _))
      (R.acting (A := ⟨(heckeObject r).points, t + 1⟩) (colourAction r (id ∘ q ∘ rightLabel n r))
        (i := (0 : Fin 1)) rfl hK₂) g)
    {M : sheafColours (imagedChains hG (joinedAction (pairJoin q hq))).deRham}
    {m : R.letters hT (pairJoin q hq) ⟶ ((valueColours _).obj M).1}
    (hm : IsUniversalArrow (valuePositions _) m)
    (hm' : (valuePositions _).IsHomLift ((RootTuple.part _).map
      ((RootTuple.along (toJoined (pairJoin q hq))).map
        (RootTuple.operation (joinedColours (pairJoin q hq))))) m) :
    toSkeleton M = pullbackClass (deRhamMap ((imagedFibre hG _).comp (chainProjection hG _)))
      (pullbackClass (deRhamMap (turnTransport L q hq))
        (pullbackClass (deRhamMap (firstOfPair L q hq id)) f *
          pullbackClass (deRhamMap (laterOfPair L q hq id)) g)) :=
  toSkeleton_pair hR (fun ρ => (imagedFibre hG ρ).comp (chainProjection hG ρ))
    (fun o => rootedCurveTransport L o) (nonempty_imagedPart_transport hG) q hq hT hK₁ hK₂ ha hb
    (fun ρ => .comp (isPointEquivalence_forgetImages _ _ (existsUnique_factor_of_leftFibrations hG)
      _) (isPointEquivalence_chainProjection hG ρ)) (firstAloneHom L q hq id) hf hg hm hm'

end Colours

/-- The functor that carries chains to themselves changes nothing. -/
def imagedActionFibre {n s : ℕ} (e : Fin (n + 1) → Fin s) :
    imagedAction (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (L := L) hG (F := 𝟭 _)
        (Functor.id_comp _) e ⟶ (imagedFibre hG _).comp (chainProjection hG _) where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  isHomLift' x := IsHomLift.id (BasedFunctor.w_obj _ x)

variable {W : Prestack k} {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X W)
    (automorphicFamily.proj k H X) S)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {K : SheafColours (indexFunctor (representationFamily.proj X W)) (colourPullbacks hm)
    (labelledSpreads X W) (firstLabels X W) (secondLabels X W)}
  (hK : K = (representationReading X W hm).sheafColours rfl) (z : RepresentationsAlone hχ S)

include hK

omit [IsAlgClosed k] in
/-- The class of a sheaf that acts. -/
theorem isClassOf_acting_sheaf {n s : ℕ} {e : Fin (n + 1) → Fin s}
    {A : sheafColours (spreadPrestack X W (Labels.{u} n))}
    {f : SheafClasses (labelsActionFibre L e).deRham}
    (hf : IsActionKernelClass S hG e (toSkeleton A) f) (h) :
    IsClassOf ((imagedFibre hG _).comp (chainProjection hG _))
      ((z.readings (satakeReadings hS hG hL hA (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) (F := 𝟭 _) (Functor.id_comp _))).acting
          (A := ⟨(heckeObject n).points, s⟩) (colourAction n e) (i := (0 : Fin 1)) rfl
            (K := (K.colour ⟨n, Fin.elim0⟩).obj A) h) f :=
  (exists_sheafColours_iso hK n).elim fun j hj => (isClassOf_acting_colour hS hG hL hA
    (Functor.id_comp _) hm z (fun f => K.isHomLift_map f) j hj hf h).of_hom (imagedActionFibre hG e)

/-- **The class of two sheaves that act in turn** is the product of those of their kernels. -/
theorem toSkeleton_turn_sheaves [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {A : sheafColours (spreadPrestack X W (Labels.{u} n))}
    {B : sheafColours (spreadPrestack X W (Labels.{u} r))} {T}
    {a : T ⟶ (K.colour ⟨n, Fin.elim0⟩).obj A} {b : T ⟶ (K.colour ⟨r, Fin.elim0⟩).obj B}
    (ha : (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian (keepFirst n r) a)
    (hb : (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
      (actFirstMap n r).points b)
    (hT : (indexFunctor (representationFamily.proj X W)).obj T = (pairObject n r).points)
    {f : SheafClasses (labelsActionFibre L (q ∘ leftLabel n r)).deRham}
    (hf : IsActionKernelClass S hG _ (toSkeleton A) f)
    {g : SheafClasses (labelsActionFibre L (q ∘ rightLabel n r)).deRham}
    (hg : IsActionKernelClass S hG _ (toSkeleton B) g)
    {M : sheafColours (imagedChains hG (joinedAction (pairJoin q hq))).deRham}
    {m : (z.readings (satakeReadings hS hG hL hA (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) (F := 𝟭 _) (Functor.id_comp _))).letters hT
        (pairJoin q hq) ⟶ ((valueColours _).obj M).1}
    (hx : IsUniversalArrow (valuePositions _) m)
    (hx' : (valuePositions _).IsHomLift ((RootTuple.part _).map
      ((RootTuple.along (toJoined (pairJoin q hq))).map
        (RootTuple.operation (joinedColours (pairJoin q hq))))) m) :
    toSkeleton M = pullbackClass (deRhamMap ((imagedFibre hG _).comp (chainProjection hG _)))
      (pullbackClass (deRhamMap (turnTransport L q hq))
        (pullbackClass (deRhamMap (firstOfPair L q hq id)) f *
          pullbackClass (deRhamMap (laterOfPair L q hq id)) g)) :=
  have k₁ := @IsHomLift.codomain_eq _ _ _ _ (indexFunctor _) _ _ _ _ _ _ ha.toIsHomLift
  have k₂ := @IsHomLift.codomain_eq _ _ _ _ (indexFunctor _) _ _ _ _ _ _ hb.toIsHomLift
  toSkeleton_turn hG q hq (ColourReadings.isRead_satakeReadings hS hG hL hA _ hH z) hT k₁ k₂ ha hb
    (isClassOf_acting_sheaf hG hS hL hA hK z hf k₁)
    (isClassOf_acting_sheaf hG hS hL hA hK z hg k₂) hx hx'

end SatakeTheory.MainEquivalence

end
