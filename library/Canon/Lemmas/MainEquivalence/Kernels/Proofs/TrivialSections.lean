import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibrewiseEquivalences
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TrivialSteps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedSection

/-!
# Trivial modifications as chains all whose bundles are equal

The trivial modifications of chains with a tuple of points at further labels are the chains all
whose bundles are equal, over the action of the colour.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_droppedPair_colouredSection`: the comparison.
* `SatakeTheory.MainEquivalence.pullbackClass_colouredSection_eq_one_iff`: a class is trivial on the
  trivial modifications when it is on the chains all whose bundles are equal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (exists_sheafClass_eq pullbackClass pullbackClass_pullbackClass
  pullbackClass_sheafClass SheafClasses sheafClass_eq_iff underlyingPullback)

namespace SatakeTheory

/-- **Classes of crystals are determined by their pullbacks along an equivalence.** -/
theorem IsPointEquivalence.injective_pullbackClass {k : Type u} [Field k] [CharZero k]
    {P Q : ClassicalPrestack k} {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (h : IsPointEquivalence F) : Function.Injective (pullbackClass (deRhamMap F)) := fun c d e => by
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨N, rfl⟩ := exists_sheafClass_eq d
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass] at e
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hF : InfinityCat.IsEquivalence (underlyingPullback (deRhamMap F)) :=
    ClassicalPrestack.isEquivalence_pullback_deRhamMap F fun R _ => h.isEquivalence_fibre R
  have := isEquivalence_hoFunctor_map hF
  exact sheafClass_eq_iff.2
    ⟨(SSet.hoFunctor.map (underlyingPullback (deRhamMap F))).toFunctor.preimageIso i⟩

namespace MainEquivalence

section Points

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {V W P Q : ClassicalPrestack k}

/-- Transformations of morphisms to tuples of points are unique. -/
theorem transformation_ext_points {A B : W.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
    (α β : A ⟶ B) (w : W.obj) : α.toNatTrans.app w = β.toNatTrans.app w :=
  have := α.isHomLift' w
  have := β.isHomLift' w
  CategoryOfElements.ext _ _ _
    ((IsHomLift.fac' (pointsStack X ι).p (𝟙 (W.p.obj w)) (α.toNatTrans.app w)).trans
      (IsHomLift.fac' (pointsStack X ι).p (𝟙 (W.p.obj w)) (β.toNatTrans.app w)).symm)

/-- **Morphisms to pairs over tuples of points** are isomorphic when their components are. -/
theorem nonempty_hom_of_pairs {F : V.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {G : V.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {p : P.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory}
    {q : Q.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory} {θ : F.comp p ⟶ G.comp q}
    (h : IsPointEquivalence (pairLift F G θ)) {A B : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (α : A.comp F ⟶ B.comp F) (β : A.comp G ⟶ B.comp G) : Nonempty (A ⟶ B) :=
  h.nonempty_hom_of_comp (A := A) (B := B) (pairLiftMap (p := p) (q := q) (θ := θ)
    (A' := A.comp F) (B' := A.comp G) (θ' := BasedCategory.whiskerLeft A θ) B α β fun w =>
      transformation_ext_points (BasedCategory.whiskerRight α p ≫ BasedCategory.whiskerLeft B θ)
        (BasedCategory.whiskerLeft A θ ≫ BasedCategory.whiskerRight β q) w)

end Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : StackLine (bunStack X (hopfGroup k H))}

section Idle

variable {Y₀ Y Z : HeckeActionOperad.{u + 1}}

/-- A chain by which no colour acts is a bundle with a root and a tuple of points. -/
theorem isPointEquivalence_startFunctor {ρ : ModuleOperation.{u + 1}} (h : IsIdle ρ) :
    IsPointEquivalence (startFunctor L ρ) :=
  have := h.faithful_startFunctor (L := L)
  have := h.full_startFunctor (L := L)
  .of_full_faithful (reachesPoints_startFunctor L ρ)

/-- A chain by which no colour acts is one over the identity. -/
theorem isPointEquivalence_toEnd {f₀ : Y₀ ⟶ Z} (h₀ : IsIdle (mapOperation f₀)) :
    IsPointEquivalence (rootedCurveTransport L (ModuleFibre.toEnd f₀)) := by
  have t := cutTupleTransport L (ModuleFibre.toEnd f₀) (GlobalCut.start _)
  rw [show relabel L (labels (ModuleFibre.toEnd f₀)) = BasedFunctor.id _ from Tori.relabel_id L _,
    cutTuple_lift L h₀] at t
  exact (isPointEquivalence_startFunctor (isIdle_identityOperation Z)).of_comp_hom
    (isPointEquivalence_startFunctor h₀) (invTransformation t)

variable {P₀ : FactorisationOperad.{u + 1}} {v₀ : MarkedFin.{u + 1} Unit}
  {f₀ : Y₀ ⟶ ⟨P₀, v₀, Z.size⟩} (h₀ : IsIdle (mapOperation f₀)) (f : Y ⟶ Z)

/-- The points of a chain all whose bundles are equal are those of the bundle. -/
def unchangedPoints : (unchangedChains L h₀ f).comp ((forgetCurveRoots L (mapOperation f)).comp
      (tupleFunctor X (hopfGroup k H) _)) ⟶
    (forgetCurveRoots L (mapOperation f₀)).comp (tupleFunctor X (hopfGroup k H) _) where
  app a := ⟨𝟙 a.1.chain.algebra, funext fun i => (congrFun (Functor.map_id_apply _ _ _) i).trans
    (congrArg a.1.chain.points (Fin.ext ((labelMap_eqToHom (operation_unchangedChain h₀ f a)
      _).trans (labelMap_eqToHom a.2 _).symm)))⟩
  naturality _ _ _ := CategoryOfElements.ext _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  isHomLift' _ := IsHomLift.of_fac' _ _ _ rfl rfl
    ((Category.id_comp _).trans (Category.id_comp _)).symm

end Idle

section Sections

/-- The chains all whose bundles are equal, over a map of tuples, from those without colours. -/
abbrev unchangedBundles {Y Z : HeckeActionOperad.{u + 1}} (f : Y ⟶ Z) :
    (rootedCurveFibre L (identityOperation Z)).toBasedCategory ⥤ᵇ
      (rootedCurveFibre L (mapOperation f)).toBasedCategory :=
  unchangedChains L (f₀ := 𝟙 Z) (isIdle_identityOperation Z) f

variable (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- A colour is forgotten and the module gets further labels. -/
abbrev droppedModule : ModuleOperation.{u + 1} := mapOperation (projectionMap n ≫ relabelModule _ e)

/-- No colour acts. -/
theorem isIdle_droppedModule : IsIdle (droppedModule.{u} n e) :=
  Set.eq_empty_of_forall_notMem fun _ h => nomatch h.1

/-- The projection is a part of it. -/
def toProjection : droppedModule.{u} n e ⟶ mapOperation (projectionMap n) :=
  partOfFac (𝟙 _) (projectionMap n) (relabelModule _ e) (Category.id_comp _)

/-- The chain over the projection and the tuple of points. -/
def droppedPair : (rootedCurveFibre L (droppedModule n e)).toBasedCategory ⥤ᵇ
    (droppedPairs L n e).toBasedCategory :=
  pairLift (rootedCurveTransport L (toProjection n e))
    ((forgetCurveRoots L _).comp (tupleFunctor X (hopfGroup k H) _))
    (invTransformation (tupleTransport L (toProjection n e)))

/-- Its root and tuple are those of the chain. -/
def droppedPairEnds : startFunctor L (droppedModule n e) ⟶
    (droppedPair (L := L) n e).comp (pairEnds L n e) :=
  (eqToHom (congrArg (cutTuple L) (start_eq_lift (toProjection n e) fun _ => rfl))) ≫
    prodLiftMap (rootTransport L (toProjection n e) (GlobalCut.start _)) (𝟙 _)

/-- **A chain by which no colour acts** is one over the projection with a tuple of points. -/
theorem isPointEquivalence_droppedPair : IsPointEquivalence (droppedPair (L := L) n e) :=
  .of_comp_hom (isPointEquivalence_pairEnds L n e)
    (isPointEquivalence_startFunctor (isIdle_droppedModule n e))
    (invTransformation (droppedPairEnds n e))

variable [IsAlgClosed k]

/-- **The trivial modifications with further labels** have equal bundles. -/
theorem nonempty_droppedPair_actedSection :
    Nonempty ((droppedPair n e).comp (actedSection L n e) ⟶
      unchangedChains L (isIdle_droppedModule n e) (heckeMap n ≫ relabelModule _ e)) := by
  obtain ⟨α⟩ := ((NatOver.transport _ (toHeckeMap n e)).factor (natOver_unchangedChains (L := L)
    (isIdle_droppedModule n e) (isIdle_projectionMap n) (toProjection n e) (toHeckeMap n e)
      fun _ => rfl) (Category.comp_id _)).nonempty_hom
  obtain ⟨β⟩ := (natOver_modifiedFunctor (L := L) n).nonempty_hom
  exact nonempty_hom_of_pairs (isPointEquivalence_actedPair L n e)
    (BasedCategory.whiskerLeft (droppedPair n e) (actedSectionHecke L n e) ≫
      invTransformation (α ≫
        BasedCategory.whiskerLeft (rootedCurveTransport L (toProjection n e)) β))
    (BasedCategory.whiskerLeft (droppedPair n e) (actedSectionTuple L n e) ≫
      invTransformation (unchangedPoints _ _))

/-- **The chains of trivial modifications** over the action of the colour have equal bundles. -/
theorem nonempty_droppedPair_colouredSection :
    Nonempty ((droppedPair n e).comp (colouredSection L n e) ⟶
      (rootedCurveTransport L (ModuleFibre.toEnd (projectionMap n ≫ relabelModule _ e))).comp
        (unchangedBundles (colourAction n e))) := by
  obtain ⟨α⟩ := nonempty_droppedPair_actedSection (L := L) n e
  obtain ⟨β⟩ := ((NatOver.transport _ (toColourAction n e)).factor (natOver_unchangedChains
    (L := L) (isIdle_droppedModule n e) (isIdle_identityOperation _)
      (ModuleFibre.toEnd (projectionMap n ≫ relabelModule _ e)) (toColourAction n e)
        fun _ => rfl) (Category.comp_id _)).nonempty_hom
  exact ⟨BasedCategory.whiskerRight α (rootedCurveTransport L (toColourAction n e)) ≫ β⟩

/-- **A class is trivial on the trivial modifications** exactly when it is on the chains all whose
bundles are equal. -/
theorem pullbackClass_colouredSection_eq_one_iff [CharZero k]
    {c : SheafClasses (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e))).deRham} :
    pullbackClass (deRhamMap (colouredSection L n e)) c = 1 ↔
      pullbackClass (deRhamMap (unchangedBundles (colourAction n e))) c = 1 := by
  obtain ⟨α⟩ := nonempty_droppedPair_colouredSection (L := L) n e
  have h {P Q R : ClassicalPrestack k} (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory)
      (G : Q.toBasedCategory ⥤ᵇ R.toBasedCategory) (c : SheafClasses R.deRham) :
      pullbackClass (deRhamMap F) (pullbackClass (deRhamMap G) c) =
        pullbackClass (deRhamMap (F.comp G)) c := by
    rw [Hecke.deRhamMap_comp, pullbackClass_pullbackClass]
  refine ((isPointEquivalence_droppedPair n e).injective_pullbackClass.eq_iff'
    (map_one _)).symm.trans ((Eq.congr_left ((h _ (colouredSection L n e) c).trans
      ((DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) c).trans (h _ _ c).symm))).trans
        ((isPointEquivalence_toEnd (isIdle_droppedModule n e)).injective_pullbackClass.eq_iff'
          (map_one _)))

end Sections

end MainEquivalence

end SatakeTheory

end
