/-
Translates of an open neighbourhood of the unit by the points of a closed subset.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Canon.Lemmas.Hopf.UnipotentPoints
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Translates by points of a closed subset

A closed subset of an affine group over an algebraically closed field is covered by the translates
of any open neighbourhood of the unit by its own points.  This holds for its points with values in
any larger field.

## Main results

* `HopfAlgebra.exists_inv_mul_apply_ne_zero`: a point of the closed subset over the field.
-/

open TensorProduct WithConv

noncomputable section

namespace HopfAlgebra

/-- A combination of functions with coefficients in a larger field that vanishes at the points of a
closed subset vanishes at its points with values in the larger field. -/
theorem lmul_map_eq_zero_of_forall {k H K : Type*} [Field k] [IsAlgClosed k] [CommRing H]
    [Algebra k H] [Algebra.FiniteType k H] [Field K] [Algebra k K] {I : Ideal H} {t : H ⊗[k] K}
    (ht : ∀ δ : H →ₐ[k] k, (∀ a ∈ I, δ a = 0) →
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map ((Algebra.ofId k K).comp δ)
        (.id k K) t) = 0)
    {p : H →ₐ[k] K} (hp : ∀ a ∈ I, p a = 0) :
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map p (.id k K) t) = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  obtain ⟨h, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b (M := H)).symm.surjective t
  have key (ψ : H →ₐ[k] K) : Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map ψ (.id k K)
      ((TensorProduct.equivFinsuppOfBasisRight b (M := H)).symm h)) =
        h.sum fun i a ↦ ψ a * b i := by
    simp [Finsupp.sum]
  rw [key]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  beta_reduce
  suffices h1 : IsNilpotent (Ideal.Quotient.mk I (h i)) by
    obtain ⟨n, hn⟩ := h1
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
    have h2 := hp _ hn
    rw [map_pow] at h2
    rw [eq_zero_of_pow_eq_zero h2, zero_mul]
  have : Algebra.FiniteType k (H ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
  refine HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun φ ↦ ?_
  let δ : H →ₐ[k] k := φ.comp (Ideal.Quotient.mkₐ k I)
  have h1 := ht δ fun a ha ↦ by
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  rw [key] at h1
  have h2 : h.mapRange δ (map_zero δ) = 0 := linearIndependent_iff.1 b.linearIndependent _ <| by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simpa [Algebra.ofId_apply, Algebra.smul_def] using h1
  exact DFunLike.congr_fun h2 i

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H] {K : Type*} [Field K]
  [Algebra k K]

/-- The quotient of two points. -/
theorem toAlgHom_inv_mul_apply (g p : Points k H K) (f : H) :
    (g⁻¹ * p).toAlgHom f = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.toAlgHom
      (.id k K) (Algebra.TensorProduct.map (antipodeAlgHom k H) p.toAlgHom
        (Bialgebra.comulAlgHom k H f))) := by
  have h1 : (g⁻¹).toAlgHom = g.toAlgHom.comp (antipodeAlgHom k H) := by
    conv_lhs => rw [← Points.ofAlgHom_toAlgHom g, Points.ofAlgHom, ← map_inv]
    rfl
  have h2 : (g⁻¹ * p).toAlgHom f = Algebra.TensorProduct.lmul' k
      (Algebra.TensorProduct.map (g⁻¹).toAlgHom p.toAlgHom (Bialgebra.comulAlgHom k H f)) := rfl
  rw [h2, h1]
  exact congr(Algebra.TensorProduct.lmul' k $(AlgHom.congr_fun (Algebra.TensorProduct.map_comp
    g.toAlgHom (antipodeAlgHom k H) (.id k K) p.toAlgHom) _))

/-- **Translates by points of a closed subset** bring every zero of its equations into an open
neighbourhood of the unit. -/
theorem exists_inv_mul_apply_ne_zero [IsAlgClosed k] [Algebra.FiniteType k H] {I : Ideal H}
    {p : Points k H K} (hp : ∀ a ∈ I, p.toAlgHom a = 0) {f : H}
    (hf : Coalgebra.counit (R := k) f ≠ 0) :
    ∃ δ : Points k H k, (∀ a ∈ I, δ.toAlgHom a = 0) ∧
      ((pointsMap k H (Algebra.ofId k K) δ)⁻¹ * p).toAlgHom f ≠ 0 := by
  by_contra! h
  have h1 := lmul_map_eq_zero_of_forall (I := I) (t := Algebra.TensorProduct.map
    (antipodeAlgHom k H) p.toAlgHom (Bialgebra.comulAlgHom k H f)) (fun δ hδ ↦ ?_) hp
  · rw [← toAlgHom_inv_mul_apply, inv_mul_cancel, Points.toAlgHom_one_apply] at h1
    exact hf ((map_eq_zero _).1 h1)
  · have h2 := h (Points.ofAlgHom k H δ) fun a ha ↦ by rw [Points.toAlgHom_ofAlgHom, hδ a ha]
    rwa [toAlgHom_inv_mul_apply, Points.toAlgHom_pointsMap, Points.toAlgHom_ofAlgHom] at h2

end HopfAlgebra
