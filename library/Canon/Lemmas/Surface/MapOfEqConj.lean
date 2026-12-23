/-
Induced maps of fundamental groups: identity, composition and homotopy.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Self-maps fixing a base point on the fundamental group

The identity induces the identity, composites induce composites, and homotopic self-maps fixing
the base point induce maps that differ by a conjugation.
-/

namespace Surface.MapOfEq

/-- The map induced on a fundamental group by the identity is the identity. -/
theorem mapOfEq_id {X : Type*} [TopologicalSpace X] {x : X} (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) rfl p = p := by
  rw [FundamentalGroup.mapOfEq_apply]
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  rfl

/-- The map induced by a composite of maps fixing the base point is the composite of the induced
maps. -/
theorem mapOfEq_comp_self {X : Type*} [TopologicalSpace X] {x : X} (f g : C(X, X))
    (hf : f x = x) (hg : g x = x) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (f.comp g) (show f (g x) = x by rw [hg, hf]) p =
      FundamentalGroup.mapOfEq f hf (FundamentalGroup.mapOfEq g hg p) := by
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  simp only [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext t
  rfl

/-- Homotopic maps fixing the base point induce maps that differ by a conjugation. -/
theorem exists_mapOfEq_eq_conj {X : Type*} [TopologicalSpace X] {x : X} {f g : C(X, X)}
    (H : f.Homotopy g) (hf : f x = x) (hg : g x = x) :
    ∃ δ : FundamentalGroup X x, ∀ p,
      FundamentalGroup.mapOfEq f hf p = δ * FundamentalGroup.mapOfEq g hg p * δ⁻¹ := by
  let q : Path x x := (H.evalAt x).cast hf.symm hg.symm
  let Q : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)
  have key : ∀ p, Q * FundamentalGroup.mapOfEq f hf p =
      FundamentalGroup.mapOfEq g hg p * Q := by
    intro p
    obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.mapOfEq_apply,
      FundamentalGroup.mapOfEq_apply]
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, Q,
      FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_trans]
    rw [Path.Homotopic.Quotient.eq]
    obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt H r
    refine ⟨(K.pathCast hf.symm hg.symm).cast ?_ ?_⟩ <;> (ext t; simp [q, Path.trans_apply])
  refine ⟨Q⁻¹, fun p => ?_⟩
  rw [inv_inv, mul_assoc, ← key, inv_mul_cancel_left]

end Surface.MapOfEq
