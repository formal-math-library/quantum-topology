import Canon.Lemmas.Subfactor.TensorPowerSnoc

/-!
# The tensor square and cube of `ℂ × ℂ` over the scalars

In the tensor square of the algebra `ℂ × ℂ` over the scalars, the pure tensors `e ⊗ 1` and
`1 ⊗ e` of the idempotent `e = (1, 0)` are different, and so are `1 ⊗ e ⊗ 1` and `1 ⊗ 1 ⊗ e` in
the tensor cube. Maps that act at different places of a tensor power are told apart with this.
-/

namespace Subfactor

namespace TensorPowerSucc

/-- In the tensor square of `ℂ × ℂ` over the scalars, `(1, 0) ⊗ 1` and `1 ⊗ (1, 0)` differ: the
linear form `x ⊗ y ↦ x.1 * y.2` takes the values `1` and `0` on them. -/
theorem mkTprod_prod_ne :
    mkTprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 ![((1 : ℂ), (0 : ℂ)), 1] ≠
      mkTprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 1 ![1, ((1 : ℂ), (0 : ℂ))] := by
  intro h
  have hbal : ∀ (m : Fin 2 → ℂ × ℂ) (i : Fin 1) (n : (⊥ : Subalgebra ℂ (ℂ × ℂ))),
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
        ![LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ])
        (Function.update m i.castSucc (m i.castSucc * n)) =
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
        ![LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ])
        (Function.update m i.succ (n * m i.succ)) := by
    intro m i n
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 n.2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [MultilinearMap.compLinearMap_apply, Fin.prod_univ_two, ← hc]
    ring
  have h2 := congrArg (lift _ 1 _ hbal) h
  rw [mkTprod_apply, mkTprod_apply, lift_mk_tprod, lift_mk_tprod] at h2
  simp [Fin.prod_univ_two] at h2

/-- In the tensor cube of `ℂ × ℂ` over the scalars, `1 ⊗ (1, 0) ⊗ 1` and `1 ⊗ 1 ⊗ (1, 0)` differ:
the linear form `x ⊗ y ⊗ z ↦ x.1 * y.1 * z.2` takes the values `1` and `0` on them. -/
theorem mkTprod_prod_three_ne :
    mkTprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![1, ((1 : ℂ), (0 : ℂ)), 1] ≠
      mkTprod (⊥ : Subalgebra ℂ (ℂ × ℂ)) 2 ![1, 1, ((1 : ℂ), (0 : ℂ))] := by
  intro h
  have h3 : ∀ f : Fin 3 → ℂ × ℂ,
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap
        ![LinearMap.fst ℂ ℂ ℂ, LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ]) f =
        (f 0).1 * (f 1).1 * (f 2).2 := by
    intro f
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Fin.prod_univ_three]
    rfl
  have hbal : ∀ (m : Fin 3 → ℂ × ℂ) (i : Fin 2) (n : (⊥ : Subalgebra ℂ (ℂ × ℂ))),
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap
        ![LinearMap.fst ℂ ℂ ℂ, LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ])
        (Function.update m i.castSucc (m i.castSucc * n)) =
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compLinearMap
        ![LinearMap.fst ℂ ℂ ℂ, LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ])
        (Function.update m i.succ (n * m i.succ)) := by
    intro m i n
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 n.2
    have hc1 : (n : ℂ × ℂ).1 = c := by rw [← hc]; rfl
    have hc2 : (n : ℂ × ℂ).2 = c := by rw [← hc]; rfl
    rw [h3, h3]
    fin_cases i
    · show (Function.update m (0 : Fin 3) (m 0 * n) 0).1 *
            (Function.update m (0 : Fin 3) (m 0 * n) 1).1 *
            (Function.update m (0 : Fin 3) (m 0 * n) 2).2 =
          (Function.update m (1 : Fin 3) (n * m 1) 0).1 *
            (Function.update m (1 : Fin 3) (n * m 1) 1).1 *
            (Function.update m (1 : Fin 3) (n * m 1) 2).2
      rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), Prod.fst_mul, Prod.fst_mul, hc1]
      ring
    · show (Function.update m (1 : Fin 3) (m 1 * n) 0).1 *
            (Function.update m (1 : Fin 3) (m 1 * n) 1).1 *
            (Function.update m (1 : Fin 3) (m 1 * n) 2).2 =
          (Function.update m (2 : Fin 3) (n * m 2) 0).1 *
            (Function.update m (2 : Fin 3) (n * m 2) 1).1 *
            (Function.update m (2 : Fin 3) (n * m 2) 2).2
      rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self,
        Prod.fst_mul, Prod.snd_mul, hc1, hc2]
      ring
  have h2 := congrArg (lift _ 2 _ hbal) h
  rw [mkTprod_apply, mkTprod_apply, lift_mk_tprod, lift_mk_tprod, h3, h3] at h2
  simp at h2

end TensorPowerSucc

end Subfactor
