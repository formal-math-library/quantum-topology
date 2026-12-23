import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Shear
import Canon.Lemmas.MainEquivalence.Reduction.Intertwiner

/-!
# Equivariant maps from functions on a group to functions on a torsor

Over an affine scheme every torsor has, for each finite-dimensional stable space of functions on the
group that contains the constants, an equivariant map from it to the functions on the torsor that
keeps the constants.

## Main results

* `HopfAlgebra.AffineTorsor.exists_linearMap_of_isStable`
-/

noncomputable section

universe u

open Coalgebra RightComodule
open scoped TensorProduct

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]

/-- **Equivariant maps to the functions on a torsor** exist on every finite-dimensional stable space
of functions on the group that contains the constants. -/
theorem exists_linearMap_of_isStable (E : AffineTorsor k H B) {W : Submodule k H}
    [Module.Finite k W] (hW : (RightComodule.self k H).IsStable W) (h1 : (1 : H) ∈ W) :
    ∃ φ : H →ₗ[k] E.A, φ 1 = 1 ∧
      ∀ w ∈ W, E.coaction.coact (φ w) = φ.rTensor H (comul (R := k) w) := by
  classical
  obtain ⟨b, d, hd, hbd⟩ := LanglandsSpectral.exists_basis_comatrix_of_isStable hW
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  replace hp (w : W) : p w = w := LinearMap.congr_fun hp w
  let M : Matrix (Fin (Module.finrank k W)) (Fin 1) k := fun i _ ↦ b.repr ⟨1, h1⟩ i
  have hsum : ∑ i, M i 0 • (b i : H) = 1 := by
    have h := congrArg W.subtype (b.sum_repr ⟨1, h1⟩)
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using h
  have hM : IsIntertwiner d (fun _ _ : Fin 1 ↦ (1 : H)) M := fun i j ↦ by
    have h : ∑ l, M l 0 • comul (R := k) (b l : H) = 1 ⊗ₜ[k] 1 := by
      simp only [← map_smul, ← map_sum, hsum, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    have h' := congrArg (fun z ↦ TensorProduct.lid k H ((b.coord i ∘ₗ p).rTensor H z)) h
    simp only [hbd, map_sum, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      LinearMap.comp_apply, hp, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply] at h'
    rw [Subsingleton.elim j 0]
    simpa [show p 1 = ⟨1, h1⟩ from hp ⟨1, h1⟩] using h'
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin 1) (Fin (Module.finrank k W)) k, D * M = 1 := by
    have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
    obtain ⟨i, hi⟩ : ∃ i, M i 0 ≠ 0 := by
      by_contra! h
      exact one_ne_zero (α := H) (by simp [← hsum, h])
    refine ⟨Matrix.of fun _ l ↦ if l = i then (M i 0)⁻¹ else 0, Matrix.ext fun a c ↦ ?_⟩
    rw [Subsingleton.elim a 0, Subsingleton.elim c 0]
    simp [Matrix.mul_apply, hi]
  have h1c : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ (1 : H) :=
    ⟨fun i j ↦ by simp [Algebra.TensorProduct.one_def], fun i j ↦ by simp [Subsingleton.elim i j]⟩
  obtain ⟨v, hv⟩ := E.surjective_mulRows hd h1c hM hD ⟨fun _ ↦ 1,
    (IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ by
      simp [E.isAlgebraCoaction.coact_one, Algebra.TensorProduct.one_def]⟩
  have hφ (j) : (b.constr k (v : _ → E.A) ∘ₗ p) (b j : H) = (v : _ → E.A) j := by simp [hp]
  refine ⟨b.constr k (v : _ → E.A) ∘ₗ p, ?_, fun w hw ↦ ?_⟩
  · rw [← hsum]
    simp only [map_sum, map_smul, hφ]
    exact congrFun (congrArg Subtype.val hv) 0
  · have h := congrArg W.subtype (b.sum_repr ⟨w, hw⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    rw [← h]
    simp only [map_sum, map_smul, hφ, hbd, LinearMap.rTensor_tmul,
      (IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2]

end HopfAlgebra.AffineTorsor

end
