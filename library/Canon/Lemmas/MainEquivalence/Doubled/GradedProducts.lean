import Canon.Lemmas.MainEquivalence.Doubled.Swap

/-!
# Graded products and their constants

Let `A` and `W` be graded vector spaces with products `A i × A j → W (i + j)`, and let `u` be an
element of `A 0`, not zero.  If the products `a u` are sums of products `u b`, then all elements of
`A` are multiples of `u`.

## Main results

* `SatakeTheory.MainEquivalence.exists_smul_eq_of_products`
-/

open TensorProduct

namespace SatakeTheory.MainEquivalence

variable {K : Type*} [Field K]

theorem eq_zero_of_tmul_eq_zero {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {v : V} {w : W} (hw : w ≠ 0) (h : v ⊗ₜ[K] w = 0) : v = 0 := by
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K w).1 hw)
  have h' := congrArg (TensorProduct.rid K V ∘ f.lTensor V) h
  simpa [hf] using h'

/-- **The multiples of one element.**  If the products `a u` are sums of products of constants `C i`
with other elements, and the constants are multiples of `u`, then each `a` is a multiple of `u`. -/
theorem exists_smul_eq_of_products {A W : ℤ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module K (A i)] [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    {τ : ∀ i j m, i + j = m → A i →ₗ[K] A j →ₗ[K] W m} {u : A 0} (hu : u ≠ 0)
    {C : ∀ i, Submodule K (A i)} (hC : C 0 ≤ K ∙ u) (hC' : ∀ i ≠ 0, C i = ⊥)
    (h₀ : Function.Injective (TensorProduct.lift (τ 0 0 0 (add_zero 0))))
    (h : ∀ m ≠ 0, ∀ s t, TensorProduct.lift (τ m 0 m (add_zero m)) s =
      TensorProduct.lift (τ 0 m m (zero_add m)) t → s = 0)
    (hτ : ∀ m a, τ m 0 m (add_zero m) a u ∈
      Submodule.span K {y | ∃ i j h, ∃ a ∈ C i, ∃ b, y = τ i j m h a b}) :
    (∀ a : A 0, ∃ c : K, c • u = a) ∧ ∀ i ≠ 0, ∀ a : A i, a = 0 := by
  have key (m) (a : A m) : ∃ b, TensorProduct.lift (τ m 0 m (add_zero m)) (a ⊗ₜ u) =
      TensorProduct.lift (τ 0 m m (zero_add m)) (u ⊗ₜ b) := by
    suffices Submodule.span K _ ≤ LinearMap.range (τ 0 m m (zero_add m) u) from
      let ⟨b, hb⟩ := this (hτ m a); ⟨b, hb.symm⟩
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, j, e, a, ha, b, rfl⟩
    obtain rfl | hi := eq_or_ne i 0
    · obtain rfl : j = m := by omega
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hC ha)
      exact ⟨c • b, by simp⟩
    · rw [hC' i hi, Submodule.mem_bot] at ha
      exact ⟨0, by simp [ha]⟩
  refine ⟨fun a => ?_, fun i hi a => ?_⟩
  · obtain ⟨b, hb⟩ := key 0 a
    exact exists_smul_eq_of_range_eq hu (h₀ hb)
  · obtain ⟨b, hb⟩ := key i a
    exact eq_zero_of_tmul_eq_zero hu (h i hi _ _ hb)

end SatakeTheory.MainEquivalence
