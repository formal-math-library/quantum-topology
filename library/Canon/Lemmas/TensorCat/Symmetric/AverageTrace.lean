/-
The trace of the average of the powers of an automorphism of finite order.
-/
import Canon.Lemmas.TensorCat.PremodularFamily
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# The traces of the powers of an automorphism of finite order

Let `g` be an automorphism of an object `Z` of a pre-modular category over a field of
characteristic zero, with `g ^ n = 1` for some `n > 0`. The average `(1 / n) ∑ g ^ t` of the
powers of `g` is an idempotent of `Z`. It splits, and the trace of an idempotent is the dimension
of its image. So the traces of `g ^ 0, …, g ^ (n - 1)` add up to `n` times the dimension of an
object (`TensorCat.IsPremodular.exists_sum_ribbonTrace_pow_eq`).
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- **The traces of the powers of an automorphism of finite order.** In a pre-modular category
over an algebraically closed field of characteristic zero, the traces of the powers
`g ^ 0, …, g ^ (n - 1)` of an automorphism `g` with `g ^ n = 1` add up to `n` times the
dimension of an object: the image of the idempotent `(1 / n) ∑ g ^ t`. -/
theorem IsPremodular.exists_sum_ribbonTrace_pow_eq (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hC : IsPremodular k θ) {Z : C}
    (g : Aut Z) {n : ℕ} (hn : 0 < n) (hg : g ^ n = 1) :
    ∃ W : C, ∑ t ∈ Finset.range n, endScalar k (ribbonTrace θ (g ^ t).hom) =
      (n : k) * ribbonScalarDim k θ W := by
  obtain ⟨tr, htr, hcyc, -, -, -⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  have hF := hC.1
  obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have hsplit : CategoryTheory.IsIdempotentComplete C :=
    @CategoryTheory.Idempotents.isIdempotentComplete_of_abelian C _ a
  have hn0 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- the sum of the powers of `g` absorbs every power of `g`
  have hmul : ∀ s t : ℕ, (g ^ s).hom ≫ (g ^ t).hom = (g ^ (t + s)).hom := fun s t => by
    rw [pow_add]
    rfl
  have hshift : g.hom ≫ ∑ t ∈ Finset.range n, (g ^ t).hom = ∑ t ∈ Finset.range n, (g ^ t).hom := by
    have h1 : ∀ t : ℕ, g.hom ≫ (g ^ t).hom = (g ^ (t + 1)).hom := fun t => by
      have := hmul 1 t
      rwa [pow_one] at this
    rw [Preadditive.comp_sum]
    simp only [h1]
    have h2 := Finset.sum_range_succ (fun t => (g ^ t).hom) n
    have h3 := Finset.sum_range_succ' (fun t => (g ^ t).hom) n
    rw [h3, hg, pow_zero] at h2
    exact add_right_cancel h2
  have habs : ∀ s : ℕ, (g ^ s).hom ≫ ∑ t ∈ Finset.range n, (g ^ t).hom =
      ∑ t ∈ Finset.range n, (g ^ t).hom := by
    intro s
    induction s with
    | zero =>
      rw [pow_zero]
      exact Category.id_comp _
    | succ s ih =>
      have h1 : (g ^ (s + 1)).hom = g.hom ≫ (g ^ s).hom := by
        have := hmul 1 s
        rw [pow_one] at this
        exact this.symm
      rw [h1, Category.assoc, ih, hshift]
  have hsq : (∑ t ∈ Finset.range n, (g ^ t).hom) ≫ ∑ t ∈ Finset.range n, (g ^ t).hom =
      (n : k) • ∑ t ∈ Finset.range n, (g ^ t).hom := by
    rw [Preadditive.sum_comp, Finset.sum_congr rfl fun s _ => habs s, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  -- the average of the powers is an idempotent; it splits
  have hidem : ((n : k)⁻¹ • ∑ t ∈ Finset.range n, (g ^ t).hom) ≫
      ((n : k)⁻¹ • ∑ t ∈ Finset.range n, (g ^ t).hom) =
        (n : k)⁻¹ • ∑ t ∈ Finset.range n, (g ^ t).hom := by
    rw [Linear.smul_comp, Linear.comp_smul, hsq, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ hn0, mul_one]
  obtain ⟨W, ι, π, hιπ, hπι⟩ := hsplit.idempotents_split Z _ hidem
  refine ⟨W, ?_⟩
  have h1 : tr Z ((n : k)⁻¹ • ∑ t ∈ Finset.range n, (g ^ t).hom) = ribbonScalarDim k θ W := by
    rw [← hπι, hcyc, hιπ, htr]
    rfl
  rw [map_smul, map_sum, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  exact Finset.sum_congr rfl fun t _ => (htr Z _).symm

end TensorCat
