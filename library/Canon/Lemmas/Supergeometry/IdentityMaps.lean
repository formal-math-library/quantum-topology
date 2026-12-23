import Canon.Supergeometry.ModuleSheaf

/-!
# Maps of families over one parameter space

The maps of families over the identity of their parameter space are the operators.

## Main definitions

* `Supermanifold.ModuleSheaf.Cohomomorphism.id V`: the identity of a family.
* `Supermanifold.ModuleSheaf.Cohomomorphism.trans φ ψ`: the map `φ` followed by `ψ`.
* `Supermanifold.ModuleSheaf.Cohomomorphism.toOperator φ`: a map as an operator.

## Main results

* `Supermanifold.ModuleSheaf.Cohomomorphism.IsPullback.bijective`: pullbacks along the identity are
  isomorphisms.
-/

open TopologicalSpace

noncomputable section

universe u

namespace Supermanifold.ModuleSheaf.Cohomomorphism

variable {S : Supermanifold.{u}} {V W Z : ModuleSheaf S}

/-- The identity of a family. -/
protected def id (V : ModuleSheaf S) : Cohomomorphism (.id S) V V :=
  ⟨fun _ => .id _, fun _ => continuous_id, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The composite of two maps over the identity. -/
def trans (φ : Cohomomorphism (.id S) V W) (ψ : Cohomomorphism (.id S) W Z) :
    Cohomomorphism (.id S) V Z where
  app U := (ψ.app U).comp (φ.app U)
  continuous U := (ψ.continuous U).comp (φ.continuous U)
  natural h x := (congrArg _ (φ.natural h x)).trans (ψ.natural h _)
  app_smul U a x := (congrArg _ (φ.app_smul U a x)).trans (ψ.app_smul U a _)
  app_parity U x := (congrArg _ (φ.app_parity U x)).trans (ψ.app_parity U _)

/-- A map over the identity as an operator. -/
def toOperator (φ : Cohomomorphism (.id S) V W) : Operator V W where
  app U := { φ.app U with
    map_smul' := fun r x => by
      refine (congrArg (φ.app U) (algebraMap_smul (S.functions U) r x).symm).trans ?_
      exact (φ.app_smul U _ x).trans
        (algebraMap_smul (S.functions U) r (show W.sections U from φ.app U x)) }
  continuous := φ.continuous
  natural := φ.natural
  map_smul := φ.app_smul
  map_parity := φ.app_parity

/-- A pullback along the identity is an isomorphism. -/
theorem IsPullback.bijective {φ : Cohomomorphism (.id S) V W} (h : φ.IsPullback)
    (U : Opens S.space) : Function.Bijective (φ.app U) := by
  obtain ⟨L, hL, -⟩ := h V (.id V)
  have e : φ.toOperator.comp L = .id W :=
    (h W φ).unique (fun U x => congrArg (φ.app U) (hL U x)) fun _ _ => rfl
  exact Function.bijective_iff_has_inverse.2 ⟨L.app U, hL U,
    fun x => congrArg (fun L : Operator W W => L.app U x) e⟩

end Supermanifold.ModuleSheaf.Cohomomorphism

end
