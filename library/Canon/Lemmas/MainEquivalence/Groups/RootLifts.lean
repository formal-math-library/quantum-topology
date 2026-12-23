import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Sl2Points
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootCurve
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.RootMoves
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints

/-!
# Lifts of root elements

A homomorphism of affine groups in characteristic zero that is bijective on Lie algebras need not be
surjective on points over a field that is not algebraically closed. But it reaches the root elements
of a split reductive group: they are exponentials of tangent vectors, and those lift.

## Main results

* `HopfAlgebra.IsRootHom.exists_comp_eq`: lifts of a root homomorphism.
* `HopfAlgebra.CellDatum.rootSubgroup_le_range_comap`: lifts of products of root elements.
-/

noncomputable section

open Coalgebra Polynomial

universe u

namespace HopfAlgebra

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {φ : H →ₐc[k] H'}

/-- Invariant derivations for a vector and its image. -/
theorem invariantDerivation_map (η : PointDerivation k H') (a : H) :
    invariantDerivation k H' η (φ a) =
      φ (invariantDerivation k H (PointDerivation.map φ η) a) := by
  rw [invariantDerivation_apply, invariantDerivation_apply]
  change TensorProduct.rid k H' ((PointDerivation.toForm k H' η).lTensor H' (comul (φ a))) =
    φ (TensorProduct.rid k H ((PointDerivation.toForm k H (PointDerivation.map φ η)).lTensor H
      (comul a)))
  rw [← CoalgHomClass.map_comp_comul_apply φ a]
  induction comul (R := k) a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp

variable [CharZero k] {X : Type*} [AddCommGroup X]

/-- **Root homomorphisms lift** along a homomorphism that is bijective on Lie algebras. -/
theorem IsRootHom.exists_comp_eq {T : H →ₐc[k] AddMonoidAlgebra k X} {α : X} {u : H →ₐ[k] k[X]}
    (hu : IsRootHom (T : H →ₐ[k] AddMonoidAlgebra k X) α u)
    (hφ : Function.Bijective (PointDerivation.map φ)) {l : X →+ k} (hl : l α ≠ 0) :
    ∃ u' : H' →ₐ[k] k[X], u'.comp (φ : H →ₐ[k] H') = u := by
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨η, hη⟩ := hφ.2 (PointDerivation.mk (lcoeff k 1 ∘ₗ u.toLinearMap) fun a b => by
    simp [mul_coeff_one, hu.coeff_zero])
  have hξ a : PointDerivation.toForm k H (PointDerivation.map φ η) a = (u a).coeff 1 := by
    rw [hη]
    rfl
  obtain ⟨h, hh⟩ := hφ.2 (torusLie T l)
  have hn : ⁅h, η⁆ = l α • η := by
    apply hφ.1
    rw [LieHom.map_lie, hh, map_smul]
    exact hu.lie_torusLie hξ l
  have hη := exists_iterate_invariantDerivation_eq_zero hl hn
  refine ⟨expCurve η hη, AlgHom.ext fun a => Polynomial.ext fun n => ?_⟩
  change (expCurve η hη (φ a)).coeff n = _
  induction n generalizing a with
  | zero =>
    rw [coeff_expCurve, hu.coeff_zero]
    simp
  | succ n ih =>
    have h₁ := congrArg (coeff · n) (hu.apply_invariantDerivation hξ a)
    have h₂ := congrArg (coeff · n) (expCurve_invariantDerivation η hη (φ a))
    simp only [invariantDerivation_map, ih, h₁, coeff_derivative] at h₂
    exact (mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) h₂).symm

namespace CellDatum

variable {ι Y : Type*} [AddCommGroup Y] (D : CellDatum k H ι X Y) {R : Type u} [CommRing R]
  [Algebra k R]

/-- **Products of root elements lift** along a homomorphism that is bijective on Lie algebras. -/
theorem rootSubgroup_le_range_comap (hφ : Function.Bijective (PointDerivation.map φ)) (S : Set ι) :
    (D.rootSubgroup S : Subgroup (Points k H R)) ≤ (Points.comap φ).range := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨i, -, r, rfl⟩
  obtain ⟨u, hu⟩ := (D.isRootHom i).exists_comp_eq hφ
    (l := (Int.castAddHom k).comp (D.P.coroot' i).toAddMonoidHom) (by simp)
  refine ⟨rootPoint u r, Points.toAlgHom_injective ?_⟩
  rw [x, ← hu]
  rfl

end CellDatum

end HopfAlgebra

end
