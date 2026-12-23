/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.TorusBundle.Existence
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Topology.EilenbergMacLane

/-!
# A closed aspherical manifold with a non-commutative fundamental group

The torus bundle with monodromy `-1` has the universal covering `ℝ² × ℝ`.  In its fundamental group
a loop in the fibre is inverted by a loop around the circle.

## Main results

* `TorusBundle.exists_isEilenbergMacLaneOneB_conj_ne`
-/

namespace TorusBundle

/-- A closed 3-manifold that is an Eilenberg–MacLane space.  Its fundamental group has an element
`b` with two different conjugates by an element `a` and its inverse, one of which does not commute
with `b`. -/
theorem exists_isEilenbergMacLaneOneB_conj_ne : ∃ (M : BordismB.ClosedOrientedManifold 3)
    (x : M.carrier) (a b : FundamentalGroup.Concat M.carrier x),
    IsEilenbergMacLaneOneB (FundamentalGroup.Concat M.carrier x) M.carrier ∧
      a⁻¹ * b * a ≠ a * b * a⁻¹ ∧ ¬ Commute b (a⁻¹ * b * a) := by
  obtain ⟨M, q, hq⟩ := Manifold3.exists_isTorusBundle (-1)⁻¹
  have hp := isQuotientCoveringMap_deck isOpenQuotientMap_torusProj torusProj_eq_iff
    (torusAutomorphism_torusProj _) hq.isPresentation
  rw [inv_inv] at hp
  have : PathConnectedSpace M.carrier := hp.surjective.pathConnectedSpace hp.continuous
  let f : FundamentalGroup.Concat M.carrier _ ≃* Deck (-1) :=
    (hp.fundamentalGroupEquiv ⟨0, rfl⟩).op.trans (MulEquiv.opOp _).symm
  let s : Deck (-1) := ⟨Pi.single 0 1, 0⟩
  let t : Deck (-1) := ⟨0, 1⟩
  have hs : s * s * (s * s) ≠ 1 := fun h => by
    rw [Deck.translation_mul, Deck.translation_mul] at h
    simpa [Deck.vec_one] using congrFun (congrArg Deck.vec h) 0
  have ht : SemiconjBy t s s⁻¹ :=
    (Deck.generator_mul_translation _).trans (congrArg (· * t) (eq_inv_of_mul_eq_one_left (by
      rw [Deck.translation_mul, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one, Matrix.neg_mulVec, Matrix.one_mulVec, neg_add_cancel]
      rfl)))
  have h₁ : s⁻¹ * t * s = (s * s)⁻¹ * t := by rw [mul_assoc, ht.eq, ← mul_assoc, mul_inv_rev]
  have h₂ : s * t * s⁻¹ = s * s * t := by
    rw [mul_assoc, ht.inv_right.eq, inv_inv, ← mul_assoc]
  refine ⟨M, _, f.symm s, f.symm t, ⟨this, fun y => ⟨?_, fun n hn => ?_⟩⟩, fun h => hs ?_,
    fun h => hs ?_⟩
  · exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y _).trans (MulEquiv.inv' _)⟩
  · obtain ⟨e, rfl⟩ := hp.surjective y
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact hp.isCoveringMap.subsingleton_homotopyGroup_base e
      (HomotopyGroup.subsingleton_of_contractibleSpace e)
  · simp only [← map_mul, ← map_inv, f.symm.injective.eq_iff, h₁, h₂, mul_left_inj] at h
    exact mul_eq_one_iff_inv_eq.2 h
  · have h := congrArg f h.eq
    simp only [← map_mul, ← map_inv, f.apply_symm_apply, h₁] at h
    rw [← mul_assoc, (ht.mul_right ht).inv_right.eq, mul_left_inj, mul_left_inj, ← mul_inv_rev,
      inv_inv] at h
    exact mul_eq_one_iff_eq_inv.2 h

end TorusBundle
