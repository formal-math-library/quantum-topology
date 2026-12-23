/-
The maps of state spaces induced by foams.
-/
import Canon.LinkPoly.FoamEvaluation.StateSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackAssoc

/-!
# The maps induced by foams

A foam from `Γ` to `Γ'` sends the class of a foam into `Γ` to the class of the composite.  This is
well defined, as the composite pairs with a foam out of `Γ'` as the first foam does with the other
composite.

## Main definitions

* `GlFoam.StateSpace.foamMap`: the map of state spaces of a foam.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

variable (N : ℕ) (k : Type) [CommRing k]

/-- Two foams pair to the evaluation of their composite. -/
theorem foamPairing_single {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) :
    foamPairing N k Γ (Finsupp.single F 1) (Finsupp.single G 1) =
      (F.stack G).toDecoratedFoam.polynomialValue N k := by
  simp [foamPairing]

/-- The evaluations of the two composites of three foams agree. -/
theorem polynomialValue_stack_assoc {Γ Γ' : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (W : FoamBetween Γ Γ') (G : FoamBetween Γ' PlaneWeb.empty) :
    ((F.stack W).stack G).toDecoratedFoam.polynomialValue N k =
      (F.stack (W.stack G)).toDecoratedFoam.polynomialValue N k := by
  have h : ((F.stack W).stack G).toDecoratedFoam.integralValue N =
      (F.stack (W.stack G)).toDecoratedFoam.integralValue N :=
    DecoratedFoam.integralValue_eq _ N (FoamBetween.isClosed_stack _ G) _
      ((DecoratedFoam.algebraMap_integralValue _ N (FoamBetween.isClosed_stack F (W.stack G))).trans
        (FoamBetween.evaluation_stack_assoc F W G N).symm)
  exact Subtype.ext (congrArg (MvPolynomial.map (Int.castRingHom k)) (congrArg Subtype.val h))

/-- Composing with a foam keeps the kernels of the pairings. -/
theorem ker_foamPairing_le {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') :
    LinearMap.ker (foamPairing N k Γ) ≤ (LinearMap.ker (foamPairing N k Γ')).comap
      (Finsupp.lmapDomain (SymPoly N k) (SymPoly N k) fun F => F.stack W) := by
  refine LinkPoly.UniversalConstruction.ker_le_comap _ _ _ fun v =>
    ⟨Finsupp.lmapDomain (SymPoly N k) (SymPoly N k) (fun G => W.stack G) v, fun u => ?_⟩
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single F a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | single G b =>
      simp [foamPairing, polynomialValue_stack_assoc]

namespace StateSpace

/-- The map of state spaces of a foam from `Γ` to `Γ'`: it sends the class of a foam into `Γ` to
the class of that foam followed by the given one.

See more: robert-wagner-closed-formula-evaluation p.40
Convention: the map is linear over the symmetric polynomials, the scalars of the state spaces, rather than over all polynomials in the variables. -/
noncomputable def foamMap {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ') :
    StateSpace N k Γ →ₗ[SymPoly N k] StateSpace N k Γ' :=
  Submodule.mapQ _ _ _ (ker_foamPairing_le N k W)

/-- The map of a foam on the class of a foam. -/
theorem foamMap_foamClass {Γ Γ' : PlaneWeb} (W : FoamBetween Γ Γ')
    (F : FoamBetween PlaneWeb.empty Γ) :
    foamMap N k W (foamClass N k F) = foamClass N k (F.stack W) := by
  simp [foamMap, foamClass]

end StateSpace

end GlFoam
