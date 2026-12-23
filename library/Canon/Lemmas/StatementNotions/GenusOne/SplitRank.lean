/-
The representations of an algebra that becomes split.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The representations of an algebra that becomes split

An algebra that becomes over `S` the endomorphism algebra of a free module of rank `n` has no
representations of dimension smaller than `n` over a point of `S`.

* `StatementNotions.GenusOne.finrank_le_of_isBaseChange`
-/

open Module

namespace StatementNotions.GenusOne

/-- **The representations of an algebra that becomes split** over `S`, over a point of `S`. -/
theorem finrank_le_of_isBaseChange {k R S A P : Type*} [Field k] [CommRing R] [CommRing S]
    [Algebra k S] [Algebra R S] [Ring A] [Algebra R A] [AddCommGroup P] [Module S P]
    [Module.Free S P] [Module.Finite S P] [Module R P] [IsScalarTower R S P]
    {e : A →ₐ[R] Module.End S P} (he : IsBaseChange S e.toLinearMap) (χ : S →ₐ[k] k) {n : ℕ}
    (hn : n ≠ 0) {θ : A →+* Matrix (Fin n) (Fin n) k}
    (hθ : ∀ r, θ (algebraMap R A r) = algebraMap k _ (χ (algebraMap R S r))) :
    finrank S P ≤ n := by
  have : Nontrivial S := (χ : S →+* k).domain_nontrivial
  let N := Matrix (Fin n) (Fin n) k
  have : NeZero n := ⟨hn⟩
  let _ : Algebra S N := ((algebraMap k N).comp (χ : S →+* k)).toAlgebra' fun s x =>
    Algebra.commutes (χ s) x
  let _ : Algebra R N := ((algebraMap k N).comp ((χ : S →+* k).comp (algebraMap R S))).toAlgebra'
    fun r x => Algebra.commutes (χ (algebraMap R S r)) x
  have : IsScalarTower R S N := .of_algebraMap_eq fun _ => rfl
  let L : Module.End S P →ₗ[S] N := he.lift { θ with commutes' := hθ : A →ₐ[R] N }.toLinearMap
  have hL a : L (e a) = θ a := he.lift_eq _ a
  have hmul U V : L (U * V) = L U * L V := by
    induction U using he.inductionOn with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | tmul a =>
      induction V using he.inductionOn with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | tmul b =>
        refine (congrArg L (map_mul e a b).symm).trans ?_
        exact (hL _).trans ((map_mul θ a b).trans (congrArg₂ _ (hL a).symm (hL b).symm))
      | smul s U hU => rw [mul_smul_comm, map_smul, hU, map_smul, mul_smul_comm]
      | add U V hU hV => rw [mul_add, map_add, hU, hV, map_add, mul_add]
    | smul s U hU => rw [smul_mul_assoc, map_smul, hU, map_smul, smul_mul_assoc]
    | add U V hU hV => rw [add_mul, map_add, hU, hV, map_add, add_mul]
  have hone : L 1 = 1 := by rw [← map_one e, hL, map_one]
  obtain h | h := eq_or_ne (finrank S P) 0
  · exact h ▸ n.zero_le
  have : NeZero (finrank S P) := ⟨h⟩
  let g : Matrix (Fin (finrank S P)) (Fin (finrank S P)) k →+* N :=
    ({ toFun := L, map_one' := hone, map_mul' := hmul, map_zero' := map_zero L,
       map_add' := map_add L } : Module.End S P →+* N).comp
      ((LinearMap.toMatrixAlgEquiv (finBasis S P)).symm.toRingEquiv.toRingHom.comp
        (algebraMap k S).mapMatrix)
  have hg c : g (algebraMap k _ c) = algebraMap k N c := by
    have h2 : (algebraMap k S).mapMatrix (algebraMap k _ c) =
        algebraMap S (Matrix (Fin (finrank S P)) (Fin (finrank S P)) S) (algebraMap k S c) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, apply_ite (algebraMap k S)]
    change L ((LinearMap.toMatrixAlgEquiv (finBasis S P)).symm ((algebraMap k S).mapMatrix _)) = _
    rw [h2, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hone]
    change algebraMap k N (χ (algebraMap k S c)) * 1 = _
    rw [mul_one, AlgHom.commutes]
    rfl
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := ({ g with commutes' := hg } : _ →ₐ[k] N).toLinearMap) g.injective
  rw [finrank_matrix, finrank_matrix, finrank_self, mul_one, mul_one, Fintype.card_fin,
    Fintype.card_fin] at h1
  exact Nat.mul_self_le_mul_self_iff.1 h1

end StatementNotions.GenusOne
