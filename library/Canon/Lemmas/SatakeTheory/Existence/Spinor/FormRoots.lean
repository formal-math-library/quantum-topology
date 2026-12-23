import Canon.Lemmas.LinearAlgebra.PolynomialRoot
import Canon.Lemmas.SatakeTheory.Existence.Spinor.AdjointForm

/-!
# Two invariant forms on the Lie algebra differ by an automorphism

Over an algebraically closed field of characteristic zero every invariant form on the Lie algebra of
a group is another given one, moved by a self-adjoint automorphism of the adjoint representation.

## Main results

* `SatakeTheory.AdjointForm.exists_iso`: the automorphism.
-/

noncomputable section

universe u

open HopfAlgebra CategoryTheory TensorProduct Polynomial

/-- Maps of comodules in terms of the matrices of coefficients. -/
theorem FDComod.coact_comp_eq_iff {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {M N : FDComod k A} {m n : ℕ} (b : Module.Basis (Fin m) k M) (c : Module.Basis (Fin n) k N)
    (f : M →ₗ[k] N) : N.coact ∘ₗ f = f.rTensor A ∘ₗ M.coact ↔
      Matrix.of (coeff N c) * (LinearMap.toMatrix b c f).map (algebraMap k A) =
        (LinearMap.toMatrix b c f).map (algebraMap k A) * Matrix.of (coeff M b) := by
  have h₁ (i : Fin n) (j : Fin m) : coordTensor c A i ((N.coact ∘ₗ f) (b j)) =
      (Matrix.of (coeff N c) * (LinearMap.toMatrix b c f).map (algebraMap k A)) i j := by
    conv_lhs => rw [LinearMap.comp_apply, ← c.sum_repr (f (b j))]
    simp only [map_sum, map_smul, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply,
      LinearMap.toMatrix_apply, Algebra.smul_def]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h₂ (i : Fin n) (j : Fin m) : coordTensor c A i ((f.rTensor A ∘ₗ M.coact) (b j)) =
      ((LinearMap.toMatrix b c f).map (algebraMap k A) * Matrix.of (coeff M b)) i j := by
    rw [LinearMap.comp_apply, coact_basis M b]
    simp only [map_sum, LinearMap.rTensor_tmul, coordTensor_tmul, Matrix.mul_apply,
      Matrix.of_apply, Matrix.map_apply, LinearMap.toMatrix_apply, Algebra.smul_def]
  refine ⟨fun h => Matrix.ext fun i j => by rw [← h₁, ← h₂, h], fun h => b.ext fun j => ?_⟩
  rw [← sum_basis_tmul_coordTensor c ((N.coact ∘ₗ f) (b j)),
    ← sum_basis_tmul_coordTensor c ((f.rTensor A ∘ₗ M.coact) (b j))]
  exact Finset.sum_congr rfl fun i _ => by rw [h₁, h₂, h]

namespace SatakeTheory.AdjointForm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (F F' : AdjointForm k H)

/-- The matrix of the form in any basis is invariant. -/
theorem transpose_coeff_mul {n : ℕ} (b : Module.Basis (Fin n) k (adjointComodule k H)) :
    (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose *
      (LinearMap.BilinForm.toMatrix b F.form).map (algebraMap k H) *
        Matrix.of (FDComod.coeff (adjointComodule k H) b) =
      (LinearMap.BilinForm.toMatrix b F.form).map (algebraMap k H) := by
  have h := (FDComod.coact_comp_eq_iff b F.basis LinearMap.id).1 (by
    rw [LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp])
  rw [LinearMap.toMatrix_id_eq_basis_toMatrix] at h
  have hb := congrArg (fun N => N.map (algebraMap k H))
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix F.basis b F.form)
  simp only [Matrix.map_mul, toMatrix_form, Matrix.transpose_map] at hb
  rw [← hb]
  set P := (F.basis.toMatrix b).map (algebraMap k H)
  set C := Matrix.of (FDComod.coeff (adjointComodule k H) b)
  calc C.transpose * (P.transpose * F.matrix.map (algebraMap k H) * P) * C
    _ = (P * C).transpose * F.matrix.map (algebraMap k H) * (P * C) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [← h, Matrix.transpose_mul, Matrix.mul_assoc P.transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc P.transpose, F.invariant]

/-- Another invariant form in terms of the given one. -/
theorem exists_hom : ∃ φ : adjointComodule k H ⟶ adjointComodule k H, ∀ x y,
    F'.form x y = F.form x (FDComod.Hom.toLinearMap φ y) := by
  let f := algebraMap k H
  let C := Matrix.of (FDComod.coeff (adjointComodule k H) F.basis)
  let B := LinearMap.BilinForm.toMatrix F.basis F'.form
  have hB : C.transpose * B.map f * C = B.map f := F'.transpose_coeff_mul F.basis
  have hβ : F.matrix * F.matrix⁻¹ = 1 := Matrix.mul_nonsing_inv _ F.isUnit_det
  have hβ' : F.matrix⁻¹ * F.matrix = 1 := Matrix.nonsing_inv_mul _ F.isUnit_det
  have hC : C * (F.matrix⁻¹.map f * C.transpose * F.matrix.map f) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc C.transpose,
      F.invariant, ← Matrix.map_mul, hβ', Matrix.map_one _ (map_zero f) (map_one f)]
  refine ⟨FDComod.ofHom (Matrix.toLin F.basis F.basis (F.matrix⁻¹ * B))
    ((FDComod.coact_comp_eq_iff F.basis F.basis _).2 ?_), fun x y => ?_⟩
  · rw [LinearMap.toMatrix_toLin, Matrix.map_mul]
    calc C * (F.matrix⁻¹.map f * B.map f)
      _ = C * (F.matrix⁻¹.map f * C.transpose * (F.matrix * F.matrix⁻¹).map f * B.map f * C) := by
        rw [hβ, Matrix.map_one _ (map_zero f) (map_one f), Matrix.mul_one, Matrix.mul_assoc _ _ C,
          Matrix.mul_assoc, ← Matrix.mul_assoc C.transpose, hB]
      _ = C * (F.matrix⁻¹.map f * C.transpose * F.matrix.map f) *
          (F.matrix⁻¹.map f * B.map f * C) := by
        simp only [Matrix.map_mul, Matrix.mul_assoc]
      _ = F.matrix⁻¹.map f * B.map f * C := by rw [hC, Matrix.one_mul]
  · have h : F'.form = F.form.compRight (Matrix.toLin F.basis F.basis (F.matrix⁻¹ * B)) := by
      refine (LinearMap.BilinForm.toMatrix F.basis).injective ?_
      rw [← LinearMap.BilinForm.toMatrix_mul, toMatrix_form, ← Matrix.mul_assoc, hβ,
        Matrix.one_mul]
    exact LinearMap.congr_fun₂ h x y

/-- **Two invariant forms differ by a self-adjoint automorphism** of the adjoint representation. -/
theorem exists_iso [IsAlgClosed k] [CharZero k] :
    ∃ φ : adjointComodule k H ≅ adjointComodule k H,
      (∀ x y, F.form (FDComod.Hom.toLinearMap φ.hom x) (FDComod.Hom.toLinearMap φ.hom y) =
        F'.form x y) ∧
      ∀ x y, F.form (FDComod.Hom.toLinearMap φ.hom x) y =
        F.form x (FDComod.Hom.toLinearMap φ.hom y) := by
  obtain ⟨S, hS⟩ := F.exists_hom F'
  let s : Module.End k (adjointComodule k H) := FDComod.Hom.toLinearMap S
  have hself (x y : adjointComodule k H) : F.form (s x) y = F.form x (s y) := by
    rw [← hS, F'.form_comm, hS, F.form_comm]
  have hs : IsUnit s := by
    refine (LinearMap.isUnit_iff_ker_eq_bot s).2 (LinearMap.ker_eq_bot'.2 fun y hy => ?_)
    exact F'.eq_zero_of_form fun x => by
      rw [form_comm, hS]
      exact (congrArg _ hy).trans (map_zero _)
  obtain ⟨q, hq⟩ := Module.End.exists_aeval_pow_eq hs (n := 2) two_ne_zero
  have h (i : ℕ) : s ^ i ∈ FDComod.homSubmodule _ _ ⊓ F.form.selfAdjointSubmodule := by
    induction i with
    | zero => exact ⟨FDComod.id_mem _, LinearMap.isAdjointPair_one⟩
    | succ i ih =>
      refine ⟨pow_succ s i ▸ FDComod.comp_mem S.2 ih.1, ?_⟩
      have h := LinearMap.IsAdjointPair.mul ih.2 hself
      rwa [← pow_succ, ← pow_succ'] at h
  have hφ : aeval s q ∈ FDComod.homSubmodule _ _ ⊓ F.form.selfAdjointSubmodule := by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (h i)
  have hu := (Module.End.isUnit_iff _).1 ((isUnit_pow_iff two_ne_zero).1 (hq.symm ▸ hs))
  refine ⟨FDComod.isoOfLinearEquiv (LinearEquiv.ofBijective _ hu) hφ.1, fun x y => ?_, hφ.2⟩
  rw [hS]
  exact (hφ.2 x _).trans (congrArg (F.form x) (LinearMap.congr_fun ((pow_two _).symm.trans hq) y))

end SatakeTheory.AdjointForm
