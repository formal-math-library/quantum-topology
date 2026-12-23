/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.TensorPower

/-!
# Linear maps on a tensor power over a subalgebra

The linear maps on `M ⊗_N ⋯ ⊗_N M` are the multilinear maps on the factors for which an element of
`N` may move from one factor to the next.

* `Subfactor.TensorPower.existsUnique_linearMap_iff`
-/

namespace Subfactor.TensorPower

universe u v

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- **The universal property of `M ⊗_N ⋯ ⊗_N M`.**  A function of `k` elements of `M` comes from a
linear map on the tensor power, and then from exactly one, if and only if it is multilinear and an
element of `N` may move from the right of one argument to the left of the next. -/
theorem existsUnique_linearMap_iff (N : Subalgebra ℂ M) (k : ℕ+) {X : Type v} [AddCommGroup X]
    [Module ℂ X] (f : (Fin k → M) → X) :
    (∃! g : TensorPower N k →ₗ[ℂ] X, ∀ m, g (tprod N k m) = f m) ↔
      (∃ F : MultilinearMap ℂ (fun _ : Fin k => M) X, ∀ m, F m = f m) ∧
      ∀ (m : Fin k → M) (i j : Fin k), (i : ℕ) + 1 = j → ∀ n : N,
        f (Function.update m i (m i * n)) = f (Function.update m j (n * m j)) := by
  constructor
  · rintro ⟨g, hg, -⟩
    refine ⟨?_, fun m i j h n => ?_⟩
    · obtain ⟨k, rfl⟩ := exists_eq_succPNat k
      exact ⟨(g ∘ₗ (mk N k.succPNat).restrictScalars ℂ).compMultilinearMap
        (PiTensorProduct.tprod ℂ), hg⟩
    · rw [← hg, ← hg, tprod_update_mul N k m i j h n]
  · rintro ⟨⟨F, hF⟩, h⟩
    obtain rfl : ⇑F = f := funext hF
    obtain ⟨k, rfl⟩ := exists_eq_succPNat k
    have hb := fun (m : Fin (k + 1) → M) (i : Fin k) => h m i.castSucc i.succ rfl
    refine ⟨TensorPowerSucc.lift N k F hb, TensorPowerSucc.lift_mk_tprod N k F hb, fun g hg => ?_⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨t, rfl⟩ := TensorPowerSucc.mk_surjective N k x
    let π : FreePower M k →ₗ[ℂ] TensorPowerSucc N k := (TensorPowerSucc.mk N k).restrictScalars ℂ
    have h' : g ∘ₗ π = TensorPowerSucc.lift N k F hb ∘ₗ π := PiTensorProduct.ext
      (MultilinearMap.ext fun m => (hg m).trans (TensorPowerSucc.lift_mk_tprod N k F hb m).symm)
    exact LinearMap.congr_fun h' t

end Subfactor.TensorPower
