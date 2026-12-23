/-
The coproduct of the double of the quantum Borel algebra on the generators.
-/
import Canon.QuantumGroup.BorelDouble.Coproduct

/-!
# The coproduct of `D_q(𝔟)` on the generators

## Main results

* `QuantumGroup.BorelDouble.eq_comul_iff`: the coproduct is the only algebra map with the values of
  the source at `E i`, `F i`, `K i` and `K' i`.
-/

open TensorProduct

namespace QuantumGroup.BorelDouble

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- **The coproduct of `D_q(𝔟)`** is the only algebra map to the tensor square with
`Δ (E i) = E i ⊗ 1 + K i ⊗ E i`, `Δ (F i) = F i ⊗ K' i + 1 ⊗ F i`, `Δ (K i) = K i ⊗ K i` and
`Δ (K' i) = K' i ⊗ K' i`. -/
theorem eq_comul_iff {f : BorelDouble k q n →ₐ[k] BorelDouble k q n ⊗[k] BorelDouble k q n} :
    f = comul k q n ↔ ∀ i, f (E k q n i) = E k q n i ⊗ₜ 1 + K k q n i ⊗ₜ E k q n i ∧
      f (F k q n i) = F k q n i ⊗ₜ K' k q n i + 1 ⊗ₜ F k q n i ∧
      f (K k q n i) = K k q n i ⊗ₜ K k q n i ∧ f (K' k q n i) = K' k q n i ⊗ₜ K' k q n i := by
  have hgen : ∀ x, comul k q n (mk k q n (FreeAlgebra.ι k x)) = comulGen k q n x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
  refine ⟨fun h i => h ▸ ⟨hgen (.E i), hgen (.F i), hgen (.K i), hgen (.K' i)⟩, fun h => ?_⟩
  -- an algebra map carries inverses to inverses
  have hinv : ∀ x y, Rel k q n (FreeAlgebra.ι k y * FreeAlgebra.ι k x) 1 →
      Rel k q n (FreeAlgebra.ι k x * FreeAlgebra.ι k y) 1 →
      f (mk k q n (FreeAlgebra.ι k x)) = comulGen k q n x →
        f (mk k q n (FreeAlgebra.ι k y)) = comulGen k q n y := fun x y h1 h2 hx => by
    rw [← hgen] at hx ⊢
    have hl := congrArg f (mk_rel k q n h1)
    have hr := congrArg (comul k q n) (mk_rel k q n h2)
    simp only [map_mul, map_one] at hl hr
    exact left_inv_eq_right_inv hl (hx ▸ hr)
  refine RingQuot.ringQuot_ext' k _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  refine Eq.trans ?_ (hgen x).symm
  cases x with
  | E i => exact (h i).1
  | F i => exact (h i).2.1
  | K i => exact (h i).2.2.1
  | K' i => exact (h i).2.2.2
  | Kinv i => exact hinv (.K i) _ (.Kinv_K i) (.K_Kinv i) (h i).2.2.1
  | K'inv i => exact hinv (.K' i) _ (.K'inv_K' i) (.K'_K'inv i) (h i).2.2.2

end QuantumGroup.BorelDouble
