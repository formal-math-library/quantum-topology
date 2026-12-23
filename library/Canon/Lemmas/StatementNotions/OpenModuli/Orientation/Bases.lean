/-
Resolutions of complexes by bases of their cohomology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Product
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Swap
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Resolutions of complexes by bases of their cohomology

Bases of the cohomology groups of a complex in degrees `0` and `1` give a resolution with zero
differential.  So an element of the determinant line is determined by its values at pairs of bases.

## Main statements

* `StatementNotions.OpenModuli.isQuis_basisApprox`
* `StatementNotions.OpenModuli.detLine_basisApprox`
-/

open DetCohomology Module LinearMap Matrix

namespace StatementNotions.OpenModuli

universe u v

variable {R : Type u} [CommRing R] {M₀ M₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [Module R M₀] [Module R M₁] {d : M₀ →ₗ[R] M₁} {p q : ℕ}

/-- The resolution given by a basis of the cohomology in degree `0` and representatives of one in
degree `1`. -/
noncomputable abbrev basisApprox (b : Basis (Fin p) R (ker d)) (v : Fin q → M₁) : Approx d where
  cx := ⟨p, q, 0⟩
  ψ₀ := (ker d).subtype.comp b.equivFun.symm.toLinearMap
  ψ₁ := ofColumns v
  comm x := by
    rw [zero_mulVec, map_zero]
    exact (b.equivFun.symm x).2

theorem isQuis_basisApprox (b : Basis (Fin p) R (ker d)) (c : Basis (Fin q) R (M₁ ⧸ range d))
    {v : Fin q → M₁} (hv : ∀ i, (range d).mkQ (v i) = c i) : (basisApprox b v).IsQuis := by
  have hψ : (range d).mkQ.comp (ofColumns v) = c.equivFun.symm.toLinearMap := ext_single fun i => by
    simp [ofColumns_single, ← hv i]
  refine ⟨fun x _ hx => ?_, fun m hm => ⟨b.equivFun ⟨m, hm⟩, zero_mulVec _, ?_⟩,
    fun y m hy => ⟨0, ?_⟩, fun m => ⟨c.equivFun ((range d).mkQ m), ?_⟩⟩
  · exact b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext hx)
  · exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨m, hm⟩)
  · refine (mulVec_zero _).trans (c.equivFun.symm.map_eq_zero_iff.1 ?_).symm
    refine (LinearMap.congr_fun hψ y).symm.trans ?_
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, hy.symm⟩
  · have h := (LinearMap.congr_fun hψ (c.equivFun ((range d).mkQ m))).trans
      (c.equivFun.symm_apply_apply _)
    obtain ⟨n, hn⟩ := (Submodule.Quotient.eq (range d)).1 h.symm
    exact ⟨n, by rw [hn]; abel⟩

/-- The values of an element of the determinant line at pairs of bases transform by the determinants
of the changes of bases. -/
theorem detLine_basisApprox (ω : detLine d) (b b' : Basis (Fin p) R (ker d))
    (c c' : Basis (Fin q) R (M₁ ⧸ range d)) {v v' : Fin q → M₁}
    (hv : ∀ i, (range d).mkQ (v i) = c i) (hv' : ∀ i, (range d).mkQ (v' i) = c' i) :
    ω.1 ⟨basisApprox b' v', isQuis_basisApprox b' c' hv'⟩ =
      b'.det b * c.det c' * ω.1 ⟨basisApprox b v, isQuis_basisApprox b c hv⟩ := by
  have key : ∀ i, ∃ m, ofColumns v' (c'.toMatrix c *ᵥ Pi.single i 1) = v i + d m := fun i => by
    have h : (range d).mkQ (ofColumns v' (c'.toMatrix c *ᵥ Pi.single i 1)) =
        (range d).mkQ (v i) := by
      rw [hv, ofColumns, Basis.constr_apply_fintype, map_sum]
      simp only [map_smul, hv', Pi.basisFun_equivFun, LinearEquiv.refl_apply, mulVec_single_one]
      exact c'.sum_toMatrix_smul_self c i
    obtain ⟨m, hm⟩ := (Submodule.Quotient.eq (range d)).1 h
    exact ⟨m, by rw [hm]; abel⟩
  choose k hk using key
  have h₁ : (ofColumns v').comp (c'.toMatrix c).mulVecLin = ofColumns v + d.comp (ofColumns k) :=
    ext_single fun i => (hk i).trans (by simp [ofColumns_single])
  have hf : Approx.IsLift (basisApprox b v) (basisApprox b' v')
      ⟨b'.toMatrix b, c'.toMatrix c, (Matrix.zero_mul _).trans (Matrix.mul_zero _).symm⟩
      (ofColumns k) := by
    refine ⟨fun x => ?_, LinearMap.congr_fun h₁⟩
    change ((b'.equivFun.symm (b'.toMatrix b *ᵥ x) : ker d) : M₀) =
      (b.equivFun.symm x : ker d) + ofColumns k ((0 : Matrix (Fin q) (Fin p) R) *ᵥ x)
    rw [zero_mulVec, map_zero, add_zero]
    congr 1
    obtain ⟨m, rfl⟩ := b.equivFun.surjective x
    rw [b.equivFun.symm_apply_apply, LinearEquiv.symm_apply_eq]
    exact b.toMatrix_mulVec_repr b' m
  refine (ω.2 ⟨_, isQuis_basisApprox b c hv⟩ ⟨_, isQuis_basisApprox b' c' hv'⟩ _ _ hf).trans
    (congrArg (· * _) ?_)
  exact det_of_mul_eq_one _ (g₀ := b.toMatrix b') (Basis.toMatrix_mul_toMatrix_flip b' b)
    (Basis.toMatrix_mul_toMatrix_flip c' c)

end StatementNotions.OpenModuli
