import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.StartSign
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.StartRoots

/-!
# The sign of the root before all modifications

A chain with roots over an operation has a root at every cut.  Changing the sign of the root at the
start alone is an automorphism of all these chains.  When the target of a map of operations has one
cut and its lift comes after some modification, it is the sign of the gerbe of roots at the start
over the chains with their other roots.

## Main definitions

* `SatakeTheory.Tori.startCentre L ρ`: the change of sign.

## Main results

* `SatakeTheory.Tori.startRoots_map_startCentre`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral DerivedGeometry.ClassicalPrestack
open LanglandsStatement ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke AlgebraicGeometry

noncomputable section

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (L : StackLine (bunStack X (hopfGroup k H))) (ρ : ModuleOperation.{u + 1})

/-- The change of the sign of the root before all modifications, on the chains over an
operation. -/
def startCentre : (rootedCurveFibre L ρ).baseCenter :=
  fibreSign (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (fun a => startNeg a.1) (fun _ => rfl) fun φ =>
      cutNeg_naturality φ.1 fun c => lift_inputs_eq_empty_iff _ _
        (hom_operation ((forgetCurveRoots L ρ).map φ)) c

variable {L ρ}

/-- It changes the sign of the root at the start. -/
theorem rootHom_startCentre_start (a : (rootedCurveFibre L ρ).obj) :
    rootHom ((startCentre L ρ).1.app a) (GlobalCut.start ρ) =
      (gerbeNeg L).hom.app (a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a)
        (GlobalCut.start ρ))) := by
  refine SquareRootPoint.Hom.ext ((rootHom_point _ _).trans
    ((cutFunctor (GlobalCut.start ρ)).map_id _)) (AddMonoidHom.ext fun x => ?_)
  exact cutNeg_root_pos (A := a.1) _ ((lift_inputs_eq_empty_iff _ _ rfl _).2 rfl) x

/-- It keeps the root at a cut after some modification. -/
theorem rootHom_startCentre_of_nonempty (a : (rootedCurveFibre L ρ).obj) {D : GlobalCut ρ}
    (hD : D.1.inputs ≠ ∅) : rootHom ((startCentre L ρ).1.app a) D = 𝟙 _ := by
  refine SquareRootPoint.Hom.ext ((rootHom_point _ _).trans
    ((cutFunctor D).map_id _)) (AddMonoidHom.ext fun x => ?_)
  exact cutNeg_root_neg (A := a.1) _ (fun h => hD ((lift_inputs_eq_empty_iff _ _ rfl _).1 h)) x

variable {σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) [Subsingleton (GlobalCut σ)] (c : GlobalCut σ)
  (hc : (c.lift f).1.inputs ≠ ∅)

include hc in
/-- It is the identity on the chain with its other roots. -/
theorem toRootedTarget_map_startCentre (a : (rootedCurveFibre L ρ).obj) :
    (toRootedTarget f).map ((startCentre L ρ).1.app a) = 𝟙 _ := by
  have h : ((toRootedTarget f).map ((startCentre L ρ).1.app a)).fst =
      (𝟙 ((toRootedTarget f).obj a) : (toRootedTarget f).obj a ⟶ _).fst := rfl
  refine FiberProductPoint.Hom.ext h (hom_ext_rootHom_at c (forget_snd_eq f h) ?_)
  have := isIso_transportRoot f c a
  refine (cancel_epi (transportRoot f c a)).1 ((transportRoot_naturality f c _).trans ?_)
  rw [rootHom_startCentre_of_nonempty a hc]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

include hc in
/-- **It is the sign of the gerbe of roots at the start.** -/
theorem startRoots_map_startCentre (a : (rootedCurveFibre L ρ).obj) :
    (startRoots f (GlobalCut.start ρ)).map ((startCentre L ρ).1.app a) =
      (gerbeCentre (cutLine (L := L) f (fun _ : Fin 1 => GlobalCut.start ρ) 0)).1.app
        ((startRoots f (GlobalCut.start ρ)).obj a) :=
  SquareRootPoint.Hom.ext (toRootedTarget_map_startCentre f c hc a) (by
    have h := congrArg (fun m => SquareRootPoint.Hom.root m) (rootHom_startCentre_start a)
    exact h)

end SatakeTheory.Tori

end
