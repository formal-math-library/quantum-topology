import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.MainEquivalence.AffineQuotient.DenseOrbits
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit
import Canon.MainEquivalence.AffineQuotient
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Linear functions on matrices

Pairs of invertible matrices act on matrices from both sides.  The linear functions on matrices are
a representation of these pairs, the exterior product of the vectors and of their dual.  It occurs
only once in all functions.

## Main results

* `MainEquivalence.hom_ext_of_injective_orbitMap`: equivariant families of functions are determined
  by their values at a point with a dense orbit.
* `MainEquivalence.IsGeneralLinear.exists_hom_functionComodule_of_basis`: the linear functions on
  matrices.
-/

universe u

open CategoryTheory FDComod HopfAlgebra SatakeTheory.DerivedFoundations TensorProduct

noncomputable section

namespace MainEquivalence

section Orbit

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k H R}

/-- Equivariant families of functions, on the orbit of a point `v`. -/
theorem antipode_orbitMap_apply (v : R →ₐ[k] k) {V : Comod.{u, u, u} k H} {f : V.carrier →ₗ[k] R}
    (hf : flipCoaction ∘ₗ c.coact.toLinearMap ∘ₗ f = f.rTensor H ∘ₗ V.coact) (x : V.carrier) :
    antipode k (orbitMap c v (f x)) =
      TensorProduct.lid k H ((v.toLinearMap ∘ₗ f).rTensor H (V.coact x)) := by
  have h : (TensorProduct.lid k H).toLinearMap ∘ₗ v.toLinearMap.rTensor H ∘ₗ flipCoaction =
      antipode k ∘ₗ (Algebra.TensorProduct.productMap (AlgHom.id k H)
        ((Algebra.ofId k H).comp v)).toLinearMap := by
    refine TensorProduct.ext' fun a r => ?_
    simp [flipCoaction, Algebra.ofId_apply, ← Algebra.commutes (v r), ← Algebra.smul_def]
  refine (LinearMap.congr_fun h (c.coact (f x))).symm.trans ?_
  rw [LinearMap.rTensor_comp]
  exact congrArg (fun t => TensorProduct.lid k H (v.toLinearMap.rTensor H t))
    (LinearMap.congr_fun hf x)

/-- Equivariant families of functions on an affine scheme with a dense orbit are determined by their
values at one point. -/
theorem hom_ext_of_injective_orbitMap {v : R →ₐ[k] k} (hv : Function.Injective (orbitMap c v))
    {V : Comod.{u, u, u} k H} {w w' : V ⟶ functionComodule c}
    (h : v.toLinearMap ∘ₗ w.1 = v.toLinearMap ∘ₗ w'.1) : w = w' := by
  refine Subtype.ext (LinearMap.ext fun x => hv
    (Function.LeftInverse.injective (Hopf.antipode_antipode_of_comm (R := k)) ?_))
  refine (antipode_orbitMap_apply v w.2 x).trans (.trans ?_ (antipode_orbitMap_apply v w'.2 x).symm)
  exact congrArg (fun g : V.carrier →ₗ[k] k => TensorProduct.lid k H (g.rTensor H (V.coact x))) h

end Orbit

namespace IsGeneralLinear

variable {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C] {n : ℕ} {u : Fin n → Fin n → C}
  (hu : IsGeneralLinear (k := k) u)

include hu

/-- Functions on matrices are determined by their values at invertible matrices. -/
theorem injective_orbitMap : Function.Injective (orbitMap hu.coaction
    (MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0)) :=
  hu.isOpenOrbit.injective_orbitMap fun h => Matrix.det_mvPolynomialX_ne_zero (Fin n) k
    (Ideal.span_singleton_eq_bot.1 h)

/-- **The linear functions on matrices** are the exterior product of the vectors and of their dual,
as a representation of the pairs of invertible matrices.  It occurs once in the functions. -/
theorem exists_hom_functionComodule_of_basis {U₁ U₂ : FDComod.{u, u} k C}
    (b₁ : Module.Basis (Fin n) k U₁) (b₂ : Module.Basis (Fin n) k U₂)
    (h₁ : ∀ i j, coeff U₁ b₁ i j = antipode k (u j i)) (h₂ : ∀ i j, coeff U₂ b₂ i j = u i j) :
    ∃ w : (externalTensor U₁ U₂).toComod ⟶ functionComodule hu.coaction,
      (∀ i j, w.1 (b₁ i ⊗ₜ b₂ j) = MvPolynomial.X (i, j)) ∧
        ∀ w' : (externalTensor U₁ U₂).toComod ⟶ functionComodule hu.coaction,
          ∃ a : k, w' = a • w := by
  let b : Module.Basis (Fin n × Fin n) k (externalTensor U₁ U₂) := b₁.tensorProduct b₂
  have hb (p : Fin n × Fin n) : (externalTensor U₁ U₂).coact (b p) =
      ∑ q : Fin n × Fin n, b q ⊗ₜ (antipode k (u p.1 q.1) ⊗ₜ u q.2 p.2) := by
    have h (q : Fin n × Fin n) : b q = b₁ q.1 ⊗ₜ b₂ q.2 := b₁.tensorProduct_apply' b₂ q
    rw [h]
    change tensorCoact _ _ _ = _
    rw [tensorCoact_tmul]
    change mulTensor k _ _ _ ((includeLeftBialgHom k C C).toLinearMap.lTensor _
      (U₁.coact (b₁ p.1)) ⊗ₜ (includeRightBialgHom k C C).toLinearMap.lTensor _
        (U₂.coact (b₂ p.2))) = _
    rw [coact_basis, coact_basis]
    simp only [h₁, h₂, map_sum, LinearMap.lTensor_tmul, sum_tmul, tmul_sum, mulTensor_tmul, h,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ ⊗ₜ ·) ?_
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
  let f : externalTensor U₁ U₂ →ₗ[k] MvPolynomial (Fin n × Fin n) k := b.constr k MvPolynomial.X
  have hf (p) : f (b p) = MvPolynomial.X p := b.constr_basis k _ p
  have hf' : flipCoaction ∘ₗ hu.coaction.coact.toLinearMap ∘ₗ f =
      f.rTensor (C ⊗[k] C) ∘ₗ (externalTensor U₁ U₂).coact := by
    refine b.ext fun p => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hf, hb, map_sum]
    refine (congrArg flipCoaction (MvPolynomial.aeval_X _ p)).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun q _ => ?_))
    rw [includeLeft_mul_antipode, LinearMap.rTensor_tmul, hf]
    refine congrArg (MvPolynomial.X (R := k) q ⊗ₜ[k] ·) ?_
    exact congrArg (antipode k (u p.1 q.1) ⊗ₜ[k] ·) (Hopf.antipode_antipode_of_comm (u q.2 p.2))
  refine ⟨⟨f, hf'⟩, fun i j => ?_, fun w' => ?_⟩
  · exact (congrArg f (b₁.tensorProduct_apply b₂ i j).symm).trans (hf (i, j))
  let v : MvPolynomial (Fin n × Fin n) k →ₐ[k] k :=
    MvPolynomial.aeval fun p => if p.1 = p.2 then 1 else 0
  let f' : externalTensor U₁ U₂ →ₗ[k] MvPolynomial (Fin n × Fin n) k := w'.1
  let Λ : Matrix (Fin n) (Fin n) k := .of fun i j => v (f' (b (i, j)))
  let M := Λ.map (algebraMap k C)
  let U := Matrix.of u
  have h₁ : U.map (antipode k) * M * U = M := by
    ext i j
    have h := congrArg (Bialgebra.mulBialgHom k C) (antipode_orbitMap_apply (c := hu.coaction) v
      (V := (externalTensor U₁ U₂).toComod) (f := f') w'.2 (b (i, j)))
    rw [Hopf.bialgHom_antipode, hb] at h
    have h' := DFunLike.congr_fun hu.isOpenOrbit.comp_orbitMap (f' (b (i, j)))
    have h'' : antipode k (algebraMap k C (Λ i j)) = algebraMap k C (Λ i j) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, antipode_one]
    refine Eq.trans ?_ (h.symm.trans ((congrArg (antipode k) h').trans h''))
    simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul]
    simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    refine Eq.trans ?_ (Algebra.smul_def _ _).symm
    exact (congrArg (· * u l j) (mul_comm _ _)).trans (mul_assoc _ _ _)
  have h₂ : U * U.map (antipode k) = 1 := by
    ext i j
    simp [U, Matrix.mul_apply, Matrix.one_apply, hu.isComatrix.sum_mul_antipode]
  have h₃ : U * M = M * U := by
    nth_rw 1 [← h₁]
    rw [← mul_assoc, ← mul_assoc, h₂, one_mul]
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_transvectionStruct (M := Λ) fun t => by
    obtain ⟨φ, hφ, -⟩ := hu.existsUnique_map (g := t.toMatrix) ((Matrix.isUnit_iff_isUnit_det _).2
      (t.det ▸ isUnit_one))
    have h := congrArg (Matrix.map · φ) h₃
    have hM : M.map φ = Λ := Matrix.ext fun i j => φ.commutes (Λ i j)
    rwa [Matrix.map_mul, Matrix.map_mul, hφ, hM] at h
  refine ⟨a, hom_ext_of_injective_orbitMap hu.injective_orbitMap (b.ext fun p => ?_)⟩
  refine (congrFun (congrFun ha p.1) p.2).symm.trans ?_
  refine Eq.trans ?_ (congrArg v (congrArg (a • ·) (hf p))).symm
  simp [v, Matrix.diagonal_apply]

/-- The linear functions on matrices are an exterior product of two representations. -/
theorem exists_hom_functionComodule : ∃ (U₁ U₂ : FDComod.{u, u} k C)
    (w : (externalTensor U₁ U₂).toComod ⟶ functionComodule hu.coaction)
    (e : Module.Basis (Fin n × Fin n) k (externalTensor U₁ U₂)),
      (∀ p, w.1 (e p) = MvPolynomial.X p) ∧
        ∀ w' : (externalTensor U₁ U₂).toComod ⟶ functionComodule hu.coaction,
          ∃ a : k, w' = a • w := by
  have hb {c : Fin n → Fin n → C} {U : FDComod.{u, u} k C} {b : Module.Basis (Fin n) k U}
      (h : ∀ j, U.coact (b j) = ∑ i, b i ⊗ₜ c i j) (i j) : coeff U b i j = c i j := by
    rw [coeff, h, map_sum]
    simp [coordTensor_basis_tmul]
  have key {c : Fin n → Fin n → C} (hc : IsComatrix (k := k) c) :
      ∃ (U : FDComod.{u, u} k C) (b : Module.Basis (Fin n) k U), ∀ i j, coeff U b i j = c i j := by
    have h (i) := Pi.basisFun_apply k (Fin n) i
    refine ⟨ofMatrix c hc, Pi.basisFun k (Fin n), hb fun j => ?_⟩
    refine (congrArg _ (h j)).trans ((ofMatrix_coact_single c hc j).trans ?_)
    exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ c i j) (h i).symm
  obtain ⟨U₁, b₁, h₁⟩ := key hu.isComatrix.transpose_antipode
  obtain ⟨U₂, b₂, h₂⟩ := key hu.isComatrix
  obtain ⟨w, hw, h⟩ := hu.exists_hom_functionComodule_of_basis b₁ b₂ h₁ h₂
  exact ⟨U₁, U₂, w, b₁.tensorProduct b₂, fun p =>
    (congrArg w.1 (b₁.tensorProduct_apply' b₂ p)).trans (hw _ _), h⟩

end IsGeneralLinear

end MainEquivalence
