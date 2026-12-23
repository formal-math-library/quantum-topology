import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix
import Canon.Lemmas.MainEquivalence.Regular.BorelTangent
import Canon.Lemmas.SatakeTheory.Parabolic.Inner

/-!
# The weights of the adjoint representation

The homogeneous tangent vectors of a split reductive group have the degree zero or that of a root.

## Main result

* `HopfAlgebra.CellDatum.eq_zero_or_exists_root_eq`
-/

noncomputable section

universe u

open Multiplicative (ofAdd)
open PositiveGradedBialgebra SatakeTheory.Parabolic

namespace HopfAlgebra.CellDatum

variable {k H X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The torus acts on the values of tangent vectors at a homogeneous function. -/
theorem tangentAdjoint_tor_apply {R : Type u} [CommRing R] [Algebra k R] (t : Multiplicative X →* R)
    (v : tangentSpace k H R) {y : X} {a : H} (ha : a ∈ (innerAction D.torus).grading y) :
    (tangentAdjoint (D.tor t) v).1 a = t (ofAdd y) * v.1 a := by
  have h : tangentPoint (tangentAdjoint (D.tor t) v) =
      (innerAction D.torus).act ((inlAlgHom k R : R →* DualNumber R).comp t) (tangentPoint v) := by
    rw [tangentPoint_tangentAdjoint, D.map_tor]
    rfl
  have h' := congrArg (fun g ↦ (pointHom g a).snd) h
  simp only [CharacterAction.pointHom_act_apply, (innerAction D.torus).mem_grading.1 ha,
    AddMonoidAlgebra.coeff_single] at h'
  rw [Finsupp.sum_single_index (by simp)] at h'
  refine (snd_tangentAlgHom _ a).symm.trans (h'.trans ?_)
  change (tangentAlgHom v a * TrivSqZeroExt.inl (t (ofAdd y))).snd = _
  simp [mul_comm]

variable [CharZero k] [Module.Free ℤ X] [Finite ι]

/-- **The weights of the adjoint representation** are zero and the roots. -/
theorem eq_zero_or_exists_root_eq {ξ : PointDerivation k H} (h0 : ξ ≠ 0) {y : X}
    (h : IsHomogeneous (innerAction D.torus) ξ y) : y = 0 ∨ ∃ i, D.P.root i = y := by
  have := Fintype.ofFinite ι
  obtain ⟨c, a, hv⟩ := D.exists_bigCellTangent_eq (toTangent ξ)
  have hact (s : Multiplicative X →* k) :
      tangentAdjoint (D.tor s) (toTangent ξ) = s (ofAdd y) • toTangent ξ := by
    refine Subtype.ext (linearMap_ext_grading (innerAction D.torus) fun z f hf ↦ ?_)
    refine (D.tangentAdjoint_tor_apply s _ hf).trans ?_
    change s (ofAdd z) * PointDerivation.toForm k H ξ f =
      s (ofAdd y) * PointDerivation.toForm k H ξ f
    rcases eq_or_ne z y with rfl | hz
    · rfl
    · rw [h z hz f hf, mul_zero, mul_zero]
  have key (s : Multiplicative X →* k) :
      (c, fun i ↦ s (ofAdd (D.P.root i)) * a i) = s (ofAdd y) • (c, a) := by
    apply D.bigCellTangent_injective
    rw [map_smul, hv, ← hact, ← hv]
    exact (tangentAdjoint_torusPoint_bigCellTangent D.isRootHom s c a).symm
  by_cases ha : a = 0
  · left
    refine BorelTorus.eq_of_forall_character (k := k) fun s ↦ ?_
    have hc : c ≠ 0 := by
      rintro rfl
      rw [ha, Prod.mk_zero_zero, map_zero] at hv
      exact h0 (PointDerivation.ext fun f ↦ (LinearMap.congr_fun (congrArg Subtype.val hv) f).symm)
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hc
    have h1 : c x = s (ofAdd y) * c x := DFunLike.congr_fun (congrArg Prod.fst (key s)) x
    rw [ofAdd_zero, map_one]
    exact mul_right_cancel₀ hx (h1.symm.trans (one_mul _).symm)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    refine .inr ⟨i, BorelTorus.eq_of_forall_character (k := k) fun s ↦ ?_⟩
    have h1 := congrFun (congrArg Prod.snd (key s)) i
    exact mul_right_cancel₀ hi h1

end HopfAlgebra.CellDatum

end
