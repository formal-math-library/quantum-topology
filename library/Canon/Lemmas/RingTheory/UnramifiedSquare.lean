import Canon.Lemmas.Algebra.Homology.DerivedCategory.FiniteProjective
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.RingTheory.Unramified.Finite

/-!
# Unramified algebras are compact over their square

The tensor square of an unramified algebra of finite type has an element that splits the product,
so the algebra is a direct summand of its square.

## Main results

* `CommAlgCat.isPushout_tensor`: the tensor square is a pushout.
* `Algebra.FormallyUnramified.factorsFiniteSums_square`
-/

universe w u

open CategoryTheory Triangulated.CompactThick
open scoped TensorProduct

noncomputable section

variable (k S : Type u) [CommRing k] [CommRing S] [Algebra k S]

/-- The tensor square of an algebra is a pushout. -/
theorem CommAlgCat.isPushout_tensor : IsPushout (CommAlgCat.ofHom (Algebra.ofId k S))
    (CommAlgCat.ofHom (Algebra.ofId k S))
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] S))
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[k] S ⊗[k] S)) := by
  have h := IsPushout.of_is_coproduct'
    (CommAlgCat.binaryCofanIsColimit (CommAlgCat.of k S) (CommAlgCat.of k S))
    (CommAlgCat.isInitialSelf (R := k))
  exact h

/-- **Unramified algebras are compact over their tensor square.** -/
theorem Algebra.FormallyUnramified.factorsFiniteSums_square [Algebra.EssFiniteType k S]
    [Algebra.FormallyUnramified k S] [HasDerivedCategory.{w} (ModuleCat.{u} (S ⊗[k] S))] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} (S ⊗[k] S)))
      ((DerivedCategory.singleFunctor _ 0).obj ((ModuleCat.restrictScalars
        (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).obj (ModuleCat.of S S))) := by
  let M := (ModuleCat.restrictScalars
    (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).obj (ModuleCat.of S S)
  obtain ⟨t, ht, ht'⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := k) (S := S)).1 inferInstance
  have h : ∀ (d : S ⊗[k] S) (s : S), (Algebra.TensorProduct.lmul' k d * s) ⊗ₜ[k] (1 : S) * t =
      d * (s ⊗ₜ[k] (1 : S) * t) := fun d s => by
    induction d with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, TensorProduct.add_tmul, add_mul, ha, hb, add_mul]
    | tmul a b =>
      have hb : (1 : S) ⊗ₜ[k] b * t = b ⊗ₜ[k] (1 : S) * t := by
        rw [← sub_eq_zero, ← sub_mul, ht]
      have e₁ : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : S)) * ((1 : S) ⊗ₜ[k] b) := by simp
      have e₂ : (a * b * s) ⊗ₜ[k] (1 : S) =
          (a ⊗ₜ[k] (1 : S)) * ((s ⊗ₜ[k] (1 : S)) * (b ⊗ₜ[k] (1 : S))) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          mul_one, mul_comm s b, mul_assoc]
      rw [Algebra.TensorProduct.lmul'_apply_tmul, e₂, e₁]
      linear_combination -(a ⊗ₜ[k] (1 : S)) * (s ⊗ₜ[k] (1 : S)) * hb
  let i : M →ₗ[S ⊗[k] S] S ⊗[k] S :=
    { toFun := fun s => (show S from s) ⊗ₜ[k] (1 : S) * t
      map_add' := fun s s' => by
        rw [← add_mul, ← TensorProduct.add_tmul]
        rfl
      map_smul' := h }
  let r : S ⊗[k] S →ₗ[S ⊗[k] S] M :=
    { toFun := Algebra.TensorProduct.lmul' k
      map_add' := map_add (Algebra.TensorProduct.lmul' k (S := S))
      map_smul' := map_mul (Algebra.TensorProduct.lmul' k (S := S)) }
  have hr : ∀ s : M, r (i s) = s := fun s => by
    refine (map_mul (Algebra.TensorProduct.lmul' k (S := S)) _ t).trans ?_
    rw [ht', mul_one, Algebra.TensorProduct.lmul'_apply_tmul]
    exact mul_one (M := S) s
  exact FurtherTheory.factorsFiniteSums_of_retract (Retract.map
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, ModuleCat.hom_ext (LinearMap.ext hr)⟩
    (DerivedCategory.singleFunctor _ 0)) DerivedCategory.factorsFiniteSums_free

end
