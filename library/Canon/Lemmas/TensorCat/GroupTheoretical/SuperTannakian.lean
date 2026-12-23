/-
An object that anticommutes with itself is absent from Tannakian categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A criterion against being Tannakian

* `TensorCat.not_isTannakian_of_braiding_eq_neg`: a category with a non-zero object whose
  braiding with itself is `-𝟙` is not Tannakian outside characteristic two.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u

/-- In the representations of a group a representation whose flip with itself is `-𝟙` is zero,
outside characteristic two. -/
theorem fdRep_id_eq_zero_of_braiding_eq_neg {k : Type w} [Field k] {G : Type w} [Group G]
    (h2 : (2 : k) ≠ 0) (V : FDRep k G) (h : (β_ V V).hom = -𝟙 (V ⊗ V)) : 𝟙 V = 0 := by
  refine Action.Hom.ext (FGModuleCat.hom_ext ?_)
  refine LinearMap.ext fun v => ?_
  have hv : (β_ V V).hom.hom.hom.hom (v ⊗ₜ[k] v) =
      (-𝟙 (V ⊗ V) : V ⊗ V ⟶ V ⊗ V).hom.hom.hom (v ⊗ₜ[k] v) :=
    congrArg (fun f : V ⊗ V ⟶ V ⊗ V => f.hom.hom.hom (v ⊗ₜ[k] v)) h
  have hzero : v ⊗ₜ[k] v = (0 : V.V ⊗[k] V.V) := by
    have h3 : v ⊗ₜ[k] v = -(v ⊗ₜ[k] v) := hv
    have h4 : (2 : k) • (v ⊗ₜ[k] v) = 0 := by
      rw [two_smul]
      nth_rw 1 [h3]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h4).resolve_left h2
  change v = 0
  refine (Module.forall_dual_apply_eq_zero_iff k v).mp fun f => mul_self_eq_zero.mp ?_
  simpa using congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map f f) hzero

/-- A category with a non-zero object whose braiding with itself is `-𝟙` is not Tannakian
outside characteristic two. -/
theorem not_isTannakian_of_braiding_eq_neg {k : Type w} [Field k] (h2 : (2 : k) ≠ 0)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (X : C) (hX : 𝟙 X ≠ 0) (h : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    ¬ IsTannakian k C := by
  rintro ⟨G, _, _, e, hb, _⟩
  have : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have : e.symm.functor.Additive := (inferInstance : e.inverse.Additive)
  have : e.functor.Additive := (inferInstance : e.symm.inverse.Additive)
  have hF : (β_ (e.functor.obj X) (e.functor.obj X)).hom = -𝟙 _ := by
    rw [← cancel_mono (Functor.LaxMonoidal.μ e.functor X X), ← Functor.LaxBraided.braided, h]
    simp
  apply hX
  apply e.functor.map_injective
  rw [e.functor.map_id, e.functor.map_zero]
  exact fdRep_id_eq_zero_of_braiding_eq_neg h2 _ hF

end TensorCat
