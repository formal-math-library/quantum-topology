import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Values at two families through a point with a symmetry

Two families meet in a point, and an automorphism of the point exchanges them.  If this automorphism
is conjugate to one that acts trivially, then the sections of both families have the same values at
the point.  If these values are `A ⊗ u` and `u ⊗ A` in `A ⊗ A`, then `A` is spanned by `u`.

## Main results

* `SatakeTheory.MainEquivalence.range_map_eq_of_swap`: the values of the sections agree.
* `SatakeTheory.MainEquivalence.exists_smul_eq_of_range_eq`: consequences for the dimension.
-/

universe v u

open CategoryTheory TensorProduct

namespace SatakeTheory.MainEquivalence

section Swap

variable {R : Type u} [Ring R] {C D : Type*} [Category* C] [Category* D] {ι : C ⥤ D}
  {H : C ⥤ ModuleCat.{v} R} {H' : D ⥤ ModuleCat.{v} R} {W W₁ W₂ : C}

/-- **The swap.**  An automorphism that exchanges two maps to `W`, and is conjugate to one that acts
trivially on the values of `H`, shows that both maps have the same image. -/
theorem range_map_eq_of_swap (φ : ι ⋙ H' ≅ H) {r₁ : W₁ ⟶ W} {r₂ : W₂ ⟶ W}
    (s : ι.obj W₁ ≅ ι.obj W₂) (g : ι.obj W ≅ ι.obj W) {z : W ⟶ W} (hz : H.map z = 𝟙 _)
    (h : s.hom ≫ ι.map r₂ = ι.map r₁ ≫ g.hom ≫ ι.map z ≫ g.inv) :
    LinearMap.range (H.map r₁).hom = LinearMap.range (H.map r₂).hom := by
  have h₁ : H'.map (ι.map z) = 𝟙 _ := by
    rw [← cancel_mono (φ.hom.app W), Category.id_comp]
    exact (φ.hom.naturality z).trans ((congrArg _ hz).trans (Category.comp_id _))
  have h₂ : H'.map s.hom ≫ H'.map (ι.map r₂) = H'.map (ι.map r₁) := by
    rw [← H'.map_comp, h, H'.map_comp, H'.map_comp, H'.map_comp, h₁, Category.id_comp,
      ← H'.map_comp, g.hom_inv_id, H'.map_id, Category.comp_id]
  let e : H.obj W₁ ≅ H.obj W₂ := φ.symm.app W₁ ≪≫ H'.mapIso s ≪≫ φ.app W₂
  have h₃ : H.map r₁ = e.hom ≫ H.map r₂ := by
    rw [← cancel_epi (φ.hom.app W₁)]
    change _ = φ.hom.app W₁ ≫ (φ.inv.app W₁ ≫ H'.map s.hom ≫ φ.hom.app W₂) ≫ H.map r₂
    rw [Category.assoc, Category.assoc, φ.hom_inv_id_app_assoc, ← φ.hom.naturality r₁,
      ← φ.hom.naturality r₂]
    exact (congrArg (· ≫ φ.hom.app W) h₂.symm).trans (Category.assoc _ _ _)
  rw [h₃, ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)

end Swap

/-- If `A ⊗ u` and `u ⊗ A` agree in `A ⊗ A`, then `u` is zero or spans `A`. -/
theorem exists_smul_eq_of_range_eq {K A : Type*} [Field K] [AddCommGroup A] [Module K A] {u : A}
    (hu : u ≠ 0) {a b : A} (h : a ⊗ₜ[K] u = u ⊗ₜ b) : ∃ c : K, c • u = a := by
  obtain ⟨f, hf⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff K u).mp hu)
  refine ⟨(f u)⁻¹ * f b, ?_⟩
  have h₁ := congrArg (TensorProduct.rid K A ∘ f.lTensor A) h
  simp only [Function.comp, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h₁
  rw [mul_smul, ← h₁, inv_smul_smul₀ hf]

end SatakeTheory.MainEquivalence
