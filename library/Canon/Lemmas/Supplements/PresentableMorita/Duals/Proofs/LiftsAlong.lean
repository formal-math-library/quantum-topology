import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.LiftDiagram
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidAdjoints

/-!
# Functors between diagrams of lifts

A map of fibrations that keeps coCartesian edges acts on the lifts of a diagram.  The image of an
object with duals has duals.

## Main definitions and results

* `Supplements.liftsAlong`
* `Supplements.liftsAlong_liftFibre`
* `Supplements.IsRigid.hasAdjointCells`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.Bridge InfinityCat InfinityCat.Rectification
open AdditionalLemmas.InfinityTwo (homValue_ext)
open SSet hiding core coreMap

noncomputable section

namespace Supplements

section Lifts

variable {I : Type u} [Category.{0} I]

/-- Maps over the base that keep coCartesian edges act on families of lifts. -/
def straightenMap {C C' : SSet.{u}} {p : C ⟶ nerve I} {p' : C' ⟶ nerve I} (f : C ⟶ C')
    (hf : f ≫ p' = p) (hc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge p' (f.app _ e)) :
    straighten p ⟶ straighten p' where
  app i :=
    { app := fun m => ↾fun s => ⟨s.1 ≫ f, by rw [Category.assoc, hf, s.2.1],
        fun v e => hc _ (s.2.2 v e)⟩
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

variable {V V' W W' : SSet.{u}} {w : W ⟶ V} {w' : W' ⟶ V'} {f : V ⟶ V'} {θ : W ⟶ W'}

/-- The map of base changes to a diagram. -/
def pullbackAlong (hθ : θ ≫ w' = w ≫ f) (A : nerve I ⟶ V) :
    pullback w A ⟶ pullback w' (A ≫ f) :=
  pullback.lift (pullback.fst _ _ ≫ θ) (pullback.snd _ _)
    (by rw [Category.assoc, hθ, pullback.condition_assoc])

/-- It keeps coCartesian edges. -/
theorem isCoCartesianEdge_pullbackAlong (hw : IsCoCartesianFibration w)
    (hw' : IsCoCartesianFibration w') (hθ : θ ≫ w' = w ≫ f)
    (hc : ∀ e, IsCoCartesianEdge w e → IsCoCartesianEdge w' (θ.app _ e)) (A : nerve I ⟶ V)
    (e : (pullback w A) _⦋1⦌) (he : IsCoCartesianEdge (pullback.snd w A) e) :
    IsCoCartesianEdge (pullback.snd w' (A ≫ f)) ((pullbackAlong hθ A).app _ e) := by
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hw'
    (IsPullback.of_hasPullback w' (A ≫ f)) _).1 ?_
  refine (congrArg (IsCoCartesianEdge w') (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := w') (g := A ≫ f) (pullback.fst w A ≫ θ) (pullback.snd w A)
      (by rw [Category.assoc, hθ, pullback.condition_assoc])) (op ⦋1⦌)) e)).mpr ?_
  exact hc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hw
    (IsPullback.of_hasPullback w A) e).2 he)

/-- **Maps of fibrations act on the lifts of a diagram.** -/
def liftsAlong (hw : IsCoCartesianFibration w) (hw' : IsCoCartesianFibration w')
    (hθ : θ ≫ w' = w ≫ f) (hc : ∀ e, IsCoCartesianEdge w e → IsCoCartesianEdge w' (θ.app _ e))
    (A : nerve I ⟶ V) : liftDiagram w A ⟶ liftDiagram w' (A ≫ f) :=
  straightenMap (pullbackAlong hθ A) (pullback.lift_snd _ _ _)
    (isCoCartesianEdge_pullbackAlong hw hw' hθ hc A)

/-- The value of a lift. -/
theorem liftFibre_ι (w : W ⟶ V) (A : nerve I ⟶ V) (i : I) :
    liftFibre w A i ≫ (fibre w _).ι = evalId _ i ≫ pullback.fst _ _ :=
  (Category.assoc _ _ _).trans (congrArg (evalPoint (pullback.snd w A) i ≫ ·)
    (fibreIsoOfIsPullback_hom_ι (IsPullback.of_hasPullback w A) (nervePoint i)))

/-- On values this is the given map. -/
theorem liftsAlong_liftFibre (hw : IsCoCartesianFibration w) (hw' : IsCoCartesianFibration w')
    (hθ : θ ≫ w' = w ≫ f) (hc : ∀ e, IsCoCartesianEdge w e → IsCoCartesianEdge w' (θ.app _ e))
    (A : nerve I ⟶ V) (i : I) :
    (liftsAlong hw hw' hθ hc A).app i ≫ liftFibre w' (A ≫ f) i =
      liftFibre w A i ≫ fibreMapOver f θ hθ (A.app _ (nervePoint i)) := by
  have h₁ : fibreMapOver f θ hθ (A.app _ (nervePoint i)) ≫ (fibre w' _).ι = (fibre w _).ι ≫ θ :=
    SSet.Subcomplex.lift_ι _ _
  have h₂ : (liftsAlong hw hw' hθ hc A).app i ≫ evalId (pullback.snd w' (A ≫ f)) i =
      evalId (pullback.snd w A) i ≫ pullbackAlong hθ A := rfl
  have h₃ : pullbackAlong hθ A ≫ pullback.fst w' (A ≫ f) = pullback.fst w A ≫ θ :=
    pullback.lift_fst _ _ _
  refine (cancel_mono (fibre w' ((A ≫ f).app _ (nervePoint i))).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (liftFibre_ι w' (A ≫ f) i)).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (liftFibre w A i ≫ ·) h₁)).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ θ) (liftFibre_ι w A i))).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

end Lifts

/-- The point of the space of chains that an object is. -/
theorem chainPoint_val {Φ : SimplicialObject SSet.{u}} (x : Φ _⦋1⦌ _⦋0⦌) :
    (chainPoint x).1 = (constPoint (Φ _⦋1⦌)).app (op ⦋0⦌) x :=
  homValue_ext fun _ f c => congrArg (fun g => (Φ _⦋1⦌).map g x)
    (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext (SSet.stdSimplex.objEquiv c) f.unop))

/-- **Images of objects with duals have duals.** -/
theorem IsRigid.hasAdjointCells {X X' : SimplicialObject SSet.{u}} (h : IsRigid X) (φ : X ⟶ X')
    {y : X' _⦋1⦌ _⦋0⦌} (hy : IsValue (φ.app (op ⦋1⦌)) y) :
    HasAdjointCells (X' ⋙ chainSpaces) (chainPoint y) := by
  obtain ⟨c, e, he⟩ := hy
  refine ((h (chainPoint c)).map (Functor.whiskerRight φ chainSpaces)).congr ?_
  refine SSet.π₀.sound (SSet.Edge.mk ((coreMap (constPoint (X' _⦋1⦌))).app _
    ⟨e.edge, mem_core_of_isInvertibleEdge e he⟩) ?_ ?_)
  · refine Subtype.ext (Eq.trans (b := (constPoint (X' _⦋1⦌)).app (op ⦋0⦌)
      ((X' _⦋1⦌).δ 1 e.edge)) ?_ ?_)
    · exact (NatTrans.naturality_apply (constPoint (X' _⦋1⦌))
        (SimplexCategory.δ (1 : Fin 2)).op e.edge).symm
    · rw [e.src_eq]
      exact (chainPoint_val _).symm.trans (homValue_ext fun _ _ z =>
        (NatTrans.naturality_apply (φ.app (op ⦋1⦌)) (SSet.stdSimplex.objEquiv z).op c).symm)
  · refine Subtype.ext (Eq.trans (b := (constPoint (X' _⦋1⦌)).app (op ⦋0⦌)
      ((X' _⦋1⦌).δ 0 e.edge)) ?_ ?_)
    · exact (NatTrans.naturality_apply (constPoint (X' _⦋1⦌))
        (SimplexCategory.δ (0 : Fin 2)).op e.edge).symm
    · rw [e.tgt_eq]
      exact (chainPoint_val y).symm

end Supplements

end
