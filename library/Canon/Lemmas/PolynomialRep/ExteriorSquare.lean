/-
The exterior square of a representation inside its tensor square.
-/
import Canon.RepresentationTheory.ExteriorPower
import Canon.Lemmas.PolynomialRep.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The exterior square inside the tensor square

* `FDRep.exists_exteriorSquare_splitting`: where `2 ≠ 0` the exterior square of a representation
  is a direct summand of its tensor square, cut out by half the difference of the identity and
  the flip.
-/

open CategoryTheory MonoidalCategory

universe u

namespace FDRep

open scoped TensorProduct

variable {k : Type u} [Field k] {G : Type u} [Group G]

/-- Where `2 ≠ 0`, the exterior square is the part of the tensor square on which the flip is
`-1`: twice the idempotent that cuts it out is the identity minus the flip. -/
theorem exists_exteriorSquare_splitting (h2 : (2 : k) ≠ 0) (V : FDRep k G) :
    ∃ (i : V.exteriorPower 2 ⟶ V ⊗ V) (p : (V ⊗ V : FDRep k G) ⟶ V.exteriorPower 2),
      i ≫ p = 𝟙 _ ∧ (2 : k) • (p ≫ i) = 𝟙 _ - (β_ V V).hom := by
  let a : V [⋀^Fin 2]→ₗ[k] V ⊗[k] V :=
    { toFun := fun v => (2 : k)⁻¹ • (v 0 ⊗ₜ v 1 - v 1 ⊗ₜ v 0)
      map_update_add' := fun v j x y => by
        fin_cases j <;> simp [TensorProduct.add_tmul, TensorProduct.tmul_add, ← smul_add] <;>
          congr 1 <;> abel
      map_update_smul' := fun v j c x => by
        fin_cases j <;>
          simp [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub, smul_smul, mul_comm]
      map_eq_zero_of_eq' := fun v j l h hne => by
        fin_cases j <;> fin_cases l <;> simp_all }
  have hu₀ : ∀ x w : V, ![x, w] = Function.update ![0, w] 0 x := fun x w => by
    ext j; fin_cases j <;> simp
  have hu₁ : ∀ v x : V, ![v, x] = Function.update ![v, 0] 1 x := fun v x => by
    ext j; fin_cases j <;> simp
  let q : V →ₗ[k] V →ₗ[k] ⋀[k]^2 V :=
    LinearMap.mk₂ k (fun v w => exteriorPower.ιMulti k 2 ![v, w])
      (fun v v' w => by
        rw [hu₀ (v + v'), hu₀ v, hu₀ v']; exact (exteriorPower.ιMulti k 2).map_update_add ..)
      (fun c v w => by
        rw [hu₀ (c • v), hu₀ v]; exact (exteriorPower.ιMulti k 2).map_update_smul ..)
      (fun v w w' => by
        rw [hu₁ v (w + w'), hu₁ v w, hu₁ v w']; exact (exteriorPower.ιMulti k 2).map_update_add ..)
      (fun c v w => by
        rw [hu₁ v (c • w), hu₁ v w]; exact (exteriorPower.ιMulti k 2).map_update_smul ..)
  have hρ : ∀ g (v w : V), (V ⊗ V : FDRep k G).ρ g (v ⊗ₜ[k] w) = V.ρ g v ⊗ₜ[k] V.ρ g w :=
    fun _ _ _ => rfl
  obtain ⟨I, hI⟩ := PolynomialRep.exists_fdRep_hom
    (V := V.exteriorPower 2) (W := (V ⊗ V : FDRep k G)) (exteriorPower.alternatingMapLinearEquiv a)
    fun g x => by
      change (exteriorPower.alternatingMapLinearEquiv a ∘ₗ exteriorPower.map 2 (V.ρ g)) x =
        ((V ⊗ V : FDRep k G).ρ g ∘ₗ exteriorPower.alternatingMapLinearEquiv a) x
      congr 1
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change (2 : k)⁻¹ • (V.ρ g (v 0) ⊗ₜ[k] V.ρ g (v 1) - V.ρ g (v 1) ⊗ₜ[k] V.ρ g (v 0)) =
        (V ⊗ V : FDRep k G).ρ g ((2 : k)⁻¹ • (v 0 ⊗ₜ[k] v 1 - v 1 ⊗ₜ[k] v 0))
      rw [map_smul, map_sub, hρ, hρ]
  obtain ⟨P, hP⟩ := PolynomialRep.exists_fdRep_hom
    (V := (V ⊗ V : FDRep k G)) (W := V.exteriorPower 2) (TensorProduct.lift q) fun g x => by
      change (TensorProduct.lift q ∘ₗ (V ⊗ V : FDRep k G).ρ g) x =
        (exteriorPower.map 2 (V.ρ g) ∘ₗ TensorProduct.lift q) x
      congr 1
      refine TensorProduct.ext' fun v w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ]
      change q (V.ρ g v) (V.ρ g w) = exteriorPower.map 2 (V.ρ g) (q v w)
      simp only [q, LinearMap.mk₂_apply, exteriorPower.map_apply_ιMulti]
      congr 1
      ext j; fin_cases j <;> rfl
  refine ⟨I, P, ?_, ?_⟩
  · refine Action.hom_ext _ _ (InducedCategory.hom_ext (ModuleCat.hom_ext ?_))
    change P.hom.hom.hom ∘ₗ I.hom.hom.hom = LinearMap.id
    rw [hI, hP]
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    change TensorProduct.lift q (exteriorPower.alternatingMapLinearEquiv a
      (exteriorPower.ιMulti k 2 v)) = exteriorPower.ιMulti k 2 v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change TensorProduct.lift q ((2 : k)⁻¹ • (v 0 ⊗ₜ[k] v 1 - v 1 ⊗ₜ[k] v 0)) = _
    have hv : ![v 1, v 0] = v ∘ Equiv.swap 0 1 := by ext j; fin_cases j <;> simp
    have hv' : ![v 0, v 1] = v := by ext j; fin_cases j <;> simp
    rw [map_smul, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    simp only [q, LinearMap.mk₂_apply, hv, hv']
    rw [(exteriorPower.ιMulti k 2).map_swap v (by decide : (0 : Fin 2) ≠ 1), sub_neg_eq_add,
      ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]
  · refine Action.hom_ext _ _ (InducedCategory.hom_ext (ModuleCat.hom_ext ?_))
    change (2 : k) • (I.hom.hom.hom ∘ₗ P.hom.hom.hom) =
      LinearMap.id - (TensorProduct.comm k V V).toLinearMap
    rw [hI, hP]
    refine TensorProduct.ext' fun v w => ?_
    change (2 : k) • exteriorPower.alternatingMapLinearEquiv a (TensorProduct.lift q (v ⊗ₜ w)) =
      v ⊗ₜ w - w ⊗ₜ v
    rw [TensorProduct.lift.tmul]
    simp only [q, LinearMap.mk₂_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (2 : k) • (2 : k)⁻¹ • (v ⊗ₜ[k] w - w ⊗ₜ[k] v) = _
    rw [smul_smul, mul_inv_cancel₀ h2, one_smul]

end FDRep
