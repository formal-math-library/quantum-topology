import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Multiplicative forms

Let `X 0, X 1, …` be a sequence in a monoidal category with products `X 1 ⊗ X n ⟶ X (n + 1)`, and
let `κ` be a vector of `X 1`.  Forms `e n` on the `X n` that agree along the products with `κ` are
multiplicative up to one number, if vectors and forms on `X 1 ⊗ X n` pair to numbers that are not
zero.

## Main results

* `MainEquivalence.exists_multiplicative_forms`
* `MainEquivalence.map_comp_whiskerRight_section`: images of products with a vector.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

namespace MainEquivalence

/-- **Forms on a sequence that are multiplicative**, up to a number. -/
theorem exists_multiplicative_forms {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D]
    {X : ℕ → D} {κ : 𝟙_ D ⟶ X 1} [IsSplitMono κ] {m : ∀ n, X 1 ⊗ X n ⟶ X (n + 1)}
    {e : ∀ n, X n ⟶ 𝟙_ D}
    (he : ∀ n, (λ_ _).inv ≫ κ ▷ X n ≫ m n ≫ e (n + 1) = e n)
    (hM : ∀ n (w : 𝟙_ D ⟶ X 1 ⊗ X n) (h : X 1 ⊗ X n ⟶ 𝟙_ D), w ≠ 0 → h ≠ 0 → w ≫ h ≠ 0)
    (hm : ∀ n, Epi (m n)) (hw : ∀ n, ∃ w : 𝟙_ D ⟶ X n, w ≠ 0) (h₀ : ∃ n, e n ≠ 0)
    (hE : ∀ c : 𝟙_ D ⟶ 𝟙_ D, c ≠ 0 → IsIso c) :
    ∃ c : 𝟙_ D ≅ 𝟙_ D, (∀ n, e n ≫ c.hom ≠ 0) ∧
      ∀ n, m n ≫ e (n + 1) ≫ c.hom = ((e 1 ≫ c.hom) ⊗ₘ (e n ≫ c.hom)) ≫ (λ_ _).hom := by
  -- the product with `κ`
  have h₁ {n : ℕ} {w : 𝟙_ D ⟶ X n} (hw : w ≠ 0) : (λ_ (𝟙_ D)).inv ≫ (κ ⊗ₘ w) ≠ 0 := fun h => hw (by
    have h₂ := congr($h ≫ retraction κ ▷ X n ≫ (λ_ _).hom)
    rw [zero_comp, tensorHom_def', Category.assoc, Category.assoc, ← comp_whiskerRight_assoc,
      IsSplitMono.id] at h₂
    simpa using h₂)
  have h₂ {n : ℕ} (w : 𝟙_ D ⟶ X n) :
      ((λ_ (𝟙_ D)).inv ≫ (κ ⊗ₘ w)) ≫ m n ≫ e (n + 1) = w ≫ e n := by
    rw [← he n, tensorHom_def']
    simp
  have h₃ {n : ℕ} {w : 𝟙_ D ⟶ X n} (hw : w ≠ 0) (h : e (n + 1) ≠ 0) : w ≫ e n ≠ 0 := by
    rw [← h₂]
    exact hM n _ _ (h₁ hw) fun h₀ => h ((cancel_epi (m n)).1 (h₀.trans comp_zero.symm))
  have h₄ (n : ℕ) : e n ≠ 0 := by
    obtain ⟨n₀, h₀⟩ := h₀
    obtain h | h := le_total n₀ n
    · induction n, h using Nat.le_induction with
      | base => exact h₀
      | succ n _ ih => exact fun h => ih (by rw [← he, h]; simp)
    · induction h using Nat.decreasingInduction with
      | self => exact h₀
      | of_succ n _ ih =>
        obtain ⟨w, hw⟩ := hw n
        exact fun h => h₃ hw ih (by rw [h, comp_zero])
  have hκ : κ ≠ 0 := fun h => h₄ 0 (by
    have h₅ : 𝟙 (𝟙_ D) = 0 :=
      (IsSplitMono.id κ).symm.trans ((congrArg (· ≫ retraction κ) h).trans zero_comp)
    rw [← Category.comp_id (e 0), h₅, comp_zero])
  have := hE _ (h₃ hκ (h₄ 2))
  obtain ⟨c, hc⟩ : ∃ c : 𝟙_ D ≅ 𝟙_ D, κ ≫ e 1 ≫ c.hom = 𝟙 _ :=
    ⟨(asIso (κ ≫ e 1)).symm, (Category.assoc _ _ _).symm.trans (IsIso.hom_inv_id _)⟩
  refine ⟨c, fun n h => h₄ n ?_, fun n => ?_⟩
  · rwa [← cancel_mono c.hom, zero_comp]
  · obtain ⟨w, hw⟩ := hw n
    by_contra h
    refine hM n _ _ (h₁ hw) (sub_ne_zero.2 h) ?_
    have h₅ := congr($(h₂ w) ≫ c.hom)
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at h₅
    rw [Preadditive.comp_sub, sub_eq_zero, Category.assoc, h₅, Category.assoc,
      tensorHom_comp_tensorHom_assoc, hc]
    simp

/-- The image of the product with a section under a monoidal functor. -/
theorem map_comp_whiskerRight_section {C D : Type*} [Category* C] [MonoidalCategory C]
    [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {A B K : C} (κ : 𝟙_ C ⟶ A)
    (q : A ⊗ B ⟶ K) : F.map ((λ_ B).inv ≫ κ ▷ B ≫ q) =
      (λ_ _).inv ≫ (ε F ≫ F.map κ) ▷ F.obj B ≫ μ F A B ≫ F.map q := by simp

end MainEquivalence
