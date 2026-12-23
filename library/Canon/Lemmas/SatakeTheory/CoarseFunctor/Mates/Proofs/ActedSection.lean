import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.DroppedPairs
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# The section of trivial modifications with further labels

A chain without the colour, with a tuple of points at further labels, gives a trivial modification
with further labels.  The roots before and after the modification are the root of the chain, and the
points are those of the tuple.

## Main definitions

* `SatakeTheory.CoarseFunctor.actedSection`: the trivial modifications.
* `SatakeTheory.CoarseFunctor.actedSectionHecke`: their chains over the Hecke map.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_colouredSection_ends`: their roots and points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint)
open LanglandsStatement.HeckeActionOperad (heckeMap)

namespace SatakeTheory.CoarseFunctor

section Roots

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ)

/-- Maps of roots are compatible with the identifications of roots at equal cuts. -/
theorem root_comp_castPoint {A B : RootedGlobalChain.{u, u + 1} L} (g : A ⟶ B)
    {D D' : GlobalCut A.chain.operation} {c c' : GlobalCut B.chain.operation}
    (h : D = c.lift g.chain.operation) (h' : D' = c'.lift g.chain.operation) (e : c = c')
    (e' : D = D') :
    g.root h ≫ RootedGlobalChain.castPoint e = RootedGlobalChain.castPoint e' ≫ g.root h' := by
  subst e e'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identifications of roots at equal cuts lie over the identity. -/
theorem isHomLift_castPoint {A : RootedGlobalChain.{u, u + 1} L} {D c : GlobalCut A.chain.operation}
    (e : D = c) : (squareRootGerbe L).p.IsHomLift (𝟙 A.chain.algebra)
      (RootedGlobalChain.castPoint e : A.rootPoint D ⟶ A.rootPoint c) := by
  subst e
  exact IsHomLift.id rfl

/-- No colour acts in a chain over the projection, so that it has one cut. -/
theorem subsingleton_projectionCut (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    Subsingleton (GlobalCut a.1.chain.operation) :=
  subsingleton_globalCut (ForgetChain.idle_of_eq (toForgetOperation_eq a))

/-- The cut of a chain read at a cut of its trivial modification. -/
abbrev readCut (D : GlobalCut (UnitLocus.actingOperation.{u} n))
    (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    GlobalCut a.1.chain.operation :=
  (ForgetChain.actionReading (toForgetOperation_eq a)).cut
    (cutAt ((forgetCurveRoots L _).obj ((modifiedFunctor L n).obj a)) D)

/-- Its root is that at the start. -/
def castRead (D : GlobalCut (UnitLocus.actingOperation.{u} n))
    (a : (rootedCurveFibre L (projectionOperation.{u} n)).obj) :
    a.1.rootPoint (readCut L n D a) ⟶
      a.1.rootPoint (cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _)) :=
  RootedGlobalChain.castPoint ((subsingleton_projectionCut L n a).elim _ _)

/-- The map of roots of trivial modifications. -/
theorem rootFunctor_map_modified (D : GlobalCut (UnitLocus.actingOperation.{u} n))
    {a b : (rootedCurveFibre L (projectionOperation.{u} n)).obj} (φ : a ⟶ b) :
    ∃ h : readCut L n D a = (readCut L n D b).lift φ.1.chain.operation,
      (rootFunctor L D).map ((modifiedFunctor L n).map φ) = φ.1.root h :=
  ⟨_, rfl⟩

/-- **The roots of a trivial modification are those of the chain.** -/
def modifiedRoots (D : GlobalCut (UnitLocus.actingOperation.{u} n)) :
    (modifiedFunctor L n).comp (rootFunctor L D) ⟶
      rootFunctor L (GlobalCut.start (projectionOperation.{u} n)) where
  app a := castRead L n D a
  naturality a b φ := by
    obtain ⟨h, h'⟩ := rootFunctor_map_modified L n D φ
    exact (congrArg (· ≫ castRead L n D b) h').trans (root_comp_castPoint L φ.1 h _ _ _)
  isHomLift' a := isHomLift_castPoint L _

end Roots

section Section

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) (n : ℕ) {s : ℕ} (e : Fin (n + 1) → Fin s)

/-- The section of the gerbe by the roots of the chains. -/
abbrev pairRoots : (droppedPairs L n e).toBasedCategory ⥤ᵇ
    (squareRootGerbe (pairLine L n e)).toBasedCategory :=
  pairSection (modifiedFunctor L n) (GlobalCut.start _) _ _

/-- **The trivial modifications** of chains with a tuple of points at further labels. -/
abbrev actedSection : (droppedPairs L n e).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (actedModule.{u} n e)).toBasedCategory :=
  (pairRoots L n e).comp (actedGerbe L n e)

omit [IsAlgClosed k] in
/-- Their chains over the Hecke map are trivial modifications. -/
theorem pairRoots_comp : ((pairRoots L n e).comp (pairGerbe L n e)).comp (fiberProductFst _ _) =
    (fiberProductFst _ _).comp (modifiedFunctor L n) := by
  let B := squareRootGerbeMap (fiberProductFst (droppedPoints L n)
    (stepTuple X (actionLabels.{u} e))) (StackLine.Iso.refl (pairLine L n e))
  let S := ownSection (modifiedFunctor L n) (GlobalCut.start _)
  calc ((pairRoots L n e).comp (pairGerbe L n e)).comp (fiberProductFst _ _)
    _ = (pairRoots L n e).comp (B.comp (updatedModified L n)) :=
      (BasedFunctor.comp_assoc _ _ _).trans (congrArg (fun F => (pairRoots L n e).comp F)
        (gerbePair_comp_fst (updatedModified L n) (updatedPoints L n) (StackLine.Iso.refl _)))
    _ = ((fiberProductFst _ _).comp S).comp (updatedModified L n) :=
      (BasedFunctor.comp_assoc _ _ _).symm.trans (congrArg (fun F => BasedFunctor.comp F _)
        (pairSection_comp_squareRootGerbeMap (modifiedFunctor L n) (GlobalCut.start _) _ _))
    _ = (fiberProductFst _ _).comp (modifiedFunctor L n) :=
      (BasedFunctor.comp_assoc _ _ _).trans (congrArg (fun F => (fiberProductFst _ _).comp F)
        (ownSection_comp_updatedFunctor (modifiedFunctor L n) (GlobalCut.start _)))

/-- The chains over the Hecke map of trivial modifications with further labels. -/
def actedSectionHecke : (actedSection L n e).comp (rootedCurveTransport L (toHeckeMap n e)) ⟶
    (fiberProductFst _ _).comp (modifiedFunctor L n) :=
  BasedCategory.whiskerRight (BasedCategory.whiskerLeft (pairRoots L n e) (actedGerbePair L n e))
    (fiberProductFst _ _) ≫ eqToHom (pairRoots_comp L n e)

/-- Their tuple of points. -/
def actedSectionTuple : (actedSection L n e).comp
    ((forgetCurveRoots L (actedModule n e)).comp (tupleFunctor X (hopfGroup k H) _)) ⟶
      fiberProductSnd _ _ :=
  BasedCategory.whiskerRight (BasedCategory.whiskerLeft (pairRoots L n e) (actedGerbePair L n e))
    (fiberProductSnd _ _)

/-- Their roots. -/
def actedSectionRoots (c : GlobalCut (UnitLocus.actingOperation.{u} n)) :
    (actedSection L n e).comp (rootFunctor L (c.lift (toHeckeMap n e))) ⟶
      (fiberProductFst _ _).comp (rootFunctor L (GlobalCut.start (projectionOperation.{u} n))) :=
  BasedCategory.whiskerLeft (actedSection L n e) (rootTransport L (toHeckeMap n e) c) ≫
    BasedCategory.whiskerRight (actedSectionHecke L n e) (rootFunctor L c) ≫
      BasedCategory.whiskerLeft (fiberProductFst _ _) (modifiedRoots L n c)

/-- **At all cuts they have the same root and tuple.** -/
def actedSectionEnds (c : GlobalCut (UnitLocus.actingOperation.{u} n)) :
    (actedSection L n e).comp (cutTuple L (c.lift (toHeckeMap n e))) ⟶ pairEnds L n e :=
  prodLiftMap (actedSectionRoots L n e c) (actedSectionTuple L n e)

/-- The chains of the action of the colour at some labels. -/
abbrev colouredSection : (droppedPairs L n e).toBasedCategory ⥤ᵇ
    (rootedCurveFibre L (mapOperation (colourAction.{u + 1} n e))).toBasedCategory :=
  (actedSection L n e).comp (rootedCurveTransport L (toColourAction n e))

/-- **At the ends they have the same root and tuple.** -/
theorem nonempty_colouredSection_ends {D : GlobalCut (mapOperation (colourAction.{u + 1} n e))}
    {c : GlobalCut (UnitLocus.actingOperation.{u} n)}
    (h : D.lift (toColourAction n e) = c.lift (toHeckeMap n e)) :
    Nonempty ((colouredSection L n e).comp (cutTuple L D) ⟶ pairEnds L n e) := by
  have t := cutTupleTransport L (toColourAction n e) D
  rw [show relabel L (labels (toColourAction n e)) = BasedFunctor.id _ from relabel_id L _,
    h] at t
  let t' : (rootedCurveTransport L (toColourAction n e)).comp (cutTuple L D) ⟶
    cutTuple L (c.lift (toHeckeMap n e)) := invTransformation t
  exact ⟨BasedCategory.whiskerLeft (actedSection L n e) t' ≫ actedSectionEnds L n e c⟩

end Section

end SatakeTheory.CoarseFunctor

end
