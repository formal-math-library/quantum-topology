import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.TrivialGerbe
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.GerbePairs
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ActedChains
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartCentre

/-!
# Trivial modifications with further labels as a gerbe

Let one Hecke colour act on the module without labels, and let the module get further labels.  The
chains with trivial modification are the points of the gerbe of roots at the start over the chains
without the colour.  The root at the end is a section of this gerbe, and its sign changes the sign
of the root at the start.

## Main definitions

* `SatakeTheory.CoarseFunctor.pairSection`: the section by the root at a cut.
* `SatakeTheory.CoarseFunctor.actedGerbe`: the morphism of the gerbe to the chains.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_map_actedGerbe`
* `SatakeTheory.CoarseFunctor.exists_hom_actedGerbe`
* `SatakeTheory.CoarseFunctor.actedGerbe_map_gerbeCentre`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open LanglandsStatement.HeckeActionOperad (heckeMap)

namespace SatakeTheory.CoarseFunctor

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ : ModuleOperation.{u + 1}} {W Y Z : ClassicalPrestack k}
  (F : W.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) (D : GlobalCut ρ)
  (p : W.toBasedCategory ⥤ᵇ Z.toBasedCategory) (y : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The root at the cut of the first component of a pair. -/
def pairRoot (v : (fiberProduct p y).obj) :
    SquareRootPoint ((lineAtCut F D).pullback (fiberProductFst p y)) :=
  let P := ownRootPoint F D (FiberProductPoint.fst v)
  ⟨v, P.root, P.invertible, P.square, P.square_surjective⟩

/-- **The section by the root at the cut**, over a fibre product. -/
def pairSection : (fiberProduct p y).toBasedCategory ⥤ᵇ
    (squareRootGerbe ((lineAtCut F D).pullback (fiberProductFst p y))).toBasedCategory where
  obj v := pairRoot F D p y v
  map {v w} φ :=
    let m : SquareRootPoint.Hom (ownRootPoint F D (FiberProductPoint.fst v))
        (ownRootPoint F D (FiberProductPoint.fst w)) :=
      (ownSection F D).map (FiberProductPoint.Hom.fst φ)
    (⟨φ, m.root, m.root_smul, m.span_range_root, m.map_square⟩ :
      SquareRootPoint.Hom (pairRoot F D p y v) (pairRoot F D p y w))
  map_id v := SquareRootPoint.Hom.ext rfl
    (congrArg SquareRootPoint.Hom.root ((ownSection F D).map_id (FiberProductPoint.fst v)) :)
  map_comp φ ψ := SquareRootPoint.Hom.ext rfl (congrArg SquareRootPoint.Hom.root
    ((ownSection F D).map_comp (FiberProductPoint.Hom.fst φ) (FiberProductPoint.Hom.fst ψ)) :)
  w := rfl

/-- The map of roots is that of the first components. -/
theorem squareRootGerbeMap_map_pairSection {v w : (fiberProduct p y).obj} (φ : v ⟶ w) :
    (squareRootGerbeMap (fiberProductFst p y) (StackLine.Iso.refl _)).map
      ((pairSection F D p y).map φ) = (ownSection F D).map ((fiberProductFst p y).map φ) :=
  rfl

/-- **The root at the cut of a pair is that of its first component.** -/
theorem pairSection_comp_squareRootGerbeMap :
    (pairSection F D p y).comp (squareRootGerbeMap (fiberProductFst p y) (StackLine.Iso.refl _)) =
      (fiberProductFst p y).comp (ownSection F D) :=
  eq_of_toFunctor_eq (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ φ =>
    heq_of_eq (squareRootGerbeMap_map_pairSection F D p y φ))

end Sections

section Signs

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {ρ σ : ModuleOperation.{u + 1}} (o : ρ ⟶ σ)

/-- **The change of sign at the start goes to that of the transport**, when the lift of a cut is the
start exactly when the cut is. -/
theorem rootedCurveTransport_map_startCentre
    (h : ∀ c : GlobalCut σ, (c.lift o).1.inputs = ∅ ↔ c.1.inputs = ∅)
    (a : (rootedCurveFibre L ρ).obj) :
    (rootedCurveTransport L o).map ((startCentre L ρ).1.app a) =
      (startCentre L σ).1.app ((rootedCurveTransport L o).obj a) := by
  let b := (rootedCurveTransport L o).obj a
  let t := toTransport L o a
  have key : ∀ {ρ' σ' : ModuleOperation.{u + 1}} (e : ρ' = ρ) (e' : σ = σ')
      (c : GlobalCut σ'), (c.lift (eqToHom e ≫ o ≫ eqToHom e')).1.inputs = ∅ ↔
        c.1.inputs = ∅ := by
    rintro ρ' _ rfl rfl c
    simpa using h c
  have ht : t.chain.operation = eqToHom a.2 ≫ o ≫ eqToHom b.2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a)
  have e : ((startCentre L ρ).1.app a).1 ≫ t = t ≫ ((startCentre L σ).1.app b).1 :=
    cutNeg_naturality t fun c => ht ▸ key a.2 b.2.symm c
  have hu := existsUnique_transportMap (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) o ((startCentre L ρ).1.app a)
  refine Subtype.ext (hu.unique hu.choose_spec.1 ⟨?_, e.symm⟩)
  refine Prod.ext (eqToHom_refl _ rfl).symm ?_
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).symm
  exact ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl)).symm

end Signs

section Gerbe

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- The points at the labels of the colour of a chain over the projection. -/
abbrev droppedPoints : (rootedCurveFibre L (projectionOperation.{u} n)).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory :=
  (forgetCurveRoots L _).comp (tupleFunctor X (hopfGroup k H) _)

/-- The points at the labels of the colour of a chain over the Hecke map. -/
abbrev heckeTuple : (rootedCurveFibre L (UnitLocus.actingOperation.{u} n)).toBasedCategory ⥤ᵇ
    (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory :=
  (chainEnds L (isStep_heckeMap n)).comp (rootedModificationPoints L)

omit [IsAlgClosed k] in
/-- The labels of a trivial modification are those of the chain. -/
theorem labelAt_modified (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj)
    (i : Fin (n + 1)) :
    labelAt ((forgetCurveRoots L _).obj ((modifiedFunctor L n).obj a)) i =
      labelAt ((forgetCurveRoots L _).obj a) i :=
  Fin.ext ((labelMap_eqToHom (operation_modified a) i).trans (labelMap_eqToHom a.2 i).symm)

/-- A trivial modification keeps the points. -/
def updatedPoints : (updatedModified L n).comp (heckeTuple L n) ⟶
    (squareRootGerbeProj _).comp (droppedPoints L n) where
  app P := ⟨𝟙 _, (Functor.map_id_apply _ _ _).trans (funext fun i =>
    congrArg (P.point.1.chain.points ·) (labelAt_modified L n P.point i.down))⟩
  naturality _ _ m := CategoryOfElements.ext _ _ _ <| (Category.comp_id _).trans <| Eq.trans
    (congrArg (fun φ => GlobalChain.Hom.map φ.1) (rootsFunctorMap_spec (curveOfRoot _ _)
      (updatedRoots _ _) (updatedHom _ _) (updatedHom_point _ _) m).1) (Category.id_comp _).symm
  isHomLift' _ := IsHomLift.of_fac' _ _ _ rfl rfl
    ((Category.id_comp _).trans (Category.id_comp _)).symm

variable {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The chains over the projection with a tuple of points at further labels. -/
abbrev droppedPairs : ClassicalPrestack k :=
  fiberProduct (droppedPoints L n) (stepTuple X (actionLabels.{u} e))

/-- The line at the start of their trivial modifications. -/
abbrev pairLine : StackLine (droppedPairs L n e) :=
  (lineAtCut (modifiedFunctor L n) (GlobalCut.start _)).pullback (fiberProductFst _ _)

/-- The gerbe of roots at the start, in modifications with a tuple of points. -/
abbrev pairGerbe : (squareRootGerbe (pairLine L n e)).toBasedCategory ⥤ᵇ
    (fiberProduct (heckeTuple L n) (stepTuple X (actionLabels.{u} e))).toBasedCategory :=
  gerbePair (updatedModified L n) (updatedPoints L n) (StackLine.Iso.refl (pairLine L n e))

/-- The gerbe of roots at the start is that of chains with trivial modification. -/
theorem exists_actedGerbe : ∃ Φ : (squareRootGerbe (pairLine L n e)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (actedModule n e)).toBasedCategory,
      Nonempty (Φ.comp (actedPair L n e) ⟶ pairGerbe L n e) :=
  (isPointEquivalence_actedPair L n e).exists_lift _

/-- **The gerbe of roots at the start**, in the chains of the colour with further labels. -/
def actedGerbe : (squareRootGerbe (pairLine L n e)).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (actedModule n e)).toBasedCategory :=
  (exists_actedGerbe L n e).choose

/-- Its chains over the Hecke map and tuples. -/
def actedGerbePair : (actedGerbe L n e).comp (actedPair L n e) ⟶ pairGerbe L n e :=
  (exists_actedGerbe L n e).choose_spec.some

/-- **It is full and faithful.** -/
theorem bijective_map_actedGerbe {P Q : (squareRootGerbe (pairLine L n e)).obj} :
    Function.Bijective ((actedGerbe L n e).map :
      (P ⟶ Q) → ((actedGerbe L n e).obj P ⟶ (actedGerbe L n e).obj Q)) := by
  have : (updatedModified L n).toFunctor.Full := ⟨(bijective_map_updatedModified L n).2⟩
  have : (updatedModified L n).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ h => (bijective_map_updatedModified L n).1 h⟩
  have := full_gerbePair (updatedModified L n) (updatedPoints L n)
    (StackLine.Iso.refl (pairLine L n e))
  have := faithful_gerbePair (updatedModified L n) (updatedPoints L n)
    (StackLine.Iso.refl (pairLine L n e))
  exact (isPointEquivalence_actedPair L n e).bijective_map_of_comp_hom (actedGerbePair L n e)
    ⟨fun _ _ h => (pairGerbe L n e).toFunctor.map_injective h,
      (pairGerbe L n e).toFunctor.map_surjective⟩

/-- **It covers the chains with trivial modification.** -/
theorem exists_hom_actedGerbe (b : (rootedCurveFibre L (actedModule.{u} n e)).obj)
    (hb : UnitLocus.HasTrivialModification
      ((rootedCurveTransport L (toHeckeMap n e)).obj b).1.chain) :
    ∃ P, Nonempty ((actedGerbe L n e).obj P ⟶ b) := by
  obtain ⟨P, ⟨μ⟩⟩ := exists_hom_gerbePair (updatedModified L n) (updatedPoints L n)
    (StackLine.Iso.refl (pairLine L n e)) (b := (actedPair L n e).obj b)
    (exists_hom_updatedModified L n ((rootedCurveTransport L (toHeckeMap n e)).obj b) hb)
  obtain ⟨m, -⟩ := ((isPointEquivalence_actedPair L n e).1 ((actedGerbe L n e).obj P) b).2
    ((actedGerbePair L n e).toNatTrans.app P ≫ μ)
  exact ⟨P, ⟨m⟩⟩

omit [IsAlgClosed k] in
/-- The sign of the gerbe of trivial modifications is the change of sign at the start. -/
theorem updatedModified_map_gerbeCentre (P : (squareRootGerbe (lineAtCut (modifiedFunctor L n)
      (GlobalCut.start (UnitLocus.actingOperation.{u} n)))).obj) :
    (updatedModified L n).map ((gerbeCentre _).1.app P) =
      (startCentre L _).1.app ((updatedModified L n).obj P) := by
  refine Subtype.ext (map_gerbeNeg_updatedFunctor (modifiedFunctor L n) _ P
    (fun c => c.1.inputs = ∅) fun D => ?_)
  refine (lift_inputs_eq_empty_iff _ (operation_eq ((forgetCurveRoots L _).obj
    ((updatedModified L n).obj P))) rfl D).trans ⟨fun h => ?_, ?_⟩
  · exact Subtype.ext (GlobalNode.ext h D.2)
  · rintro rfl
    rfl

/-- **The sign of the gerbe is the change of sign at the start.** -/
theorem actedGerbe_map_gerbeCentre (P : (squareRootGerbe (pairLine L n e)).obj) :
    (actedGerbe L n e).map ((gerbeCentre (pairLine L n e)).1.app P) =
      (startCentre L (actedModule n e)).1.app ((actedGerbe L n e).obj P) := by
  let ν : P ⟶ P := (gerbeCentre (pairLine L n e)).1.app P
  let c : (actedGerbe L n e).obj P ⟶ (actedGerbe L n e).obj P :=
    (startCentre L (actedModule n e)).1.app ((actedGerbe L n e).obj P)
  let B := squareRootGerbeMap
    (fiberProductFst (droppedPoints L n) (stepTuple X (actionLabels.{u} e)))
    (StackLine.Iso.refl (pairLine L n e))
  let t : (actedPair L n e).obj ((actedGerbe L n e).obj P) ⟶ (pairGerbe L n e).obj P :=
    (actedGerbePair L n e).toNatTrans.app P
  have : IsIso t := isIso_transformation_app (actedGerbePair L n e) P
  have ht : (actedPair L n e).map ((actedGerbe L n e).map ν) ≫ t = t ≫ (pairGerbe L n e).map ν :=
    (actedGerbePair L n e).toNatTrans.naturality ν
  refine ((isPointEquivalence_actedPair L n e).1 _ _).1 ((cancel_mono t).1 (ht.trans ?_))
  have h₁ : (rootedCurveTransport L (toHeckeMap n e)).map c =
      (startCentre L _).1.app ((rootedCurveTransport L (toHeckeMap n e)).obj _) :=
    rootedCurveTransport_map_startCentre L (toHeckeMap n e) (lift_toHeckeMap n e) _
  have h₂ := updatedModified_map_gerbeCentre L n (B.obj P)
  have h₃ := (startCentre L (UnitLocus.actingOperation.{u} n)).1.naturality
    (FiberProductPoint.Hom.fst t)
  have hB : B.map ν = (gerbeCentre _).1.app (B.obj P) :=
    SquareRootPoint.Hom.ext rfl rfl
  refine FiberProductPoint.Hom.ext ?_ ?_
  · exact (congrArg (FiberProductPoint.Hom.fst t ≫ ·)
      ((congrArg (updatedModified L n).map hB).trans h₂)).trans
        (h₃.trans (congrArg (· ≫ FiberProductPoint.Hom.fst t) h₁.symm))
  · exact (Category.comp_id _).trans ((congrArg (· ≫ FiberProductPoint.Hom.snd t)
      (CategoryOfElements.ext _ _ _ rfl)).trans (Category.id_comp _)).symm

end Gerbe

end SatakeTheory.CoarseFunctor

end
