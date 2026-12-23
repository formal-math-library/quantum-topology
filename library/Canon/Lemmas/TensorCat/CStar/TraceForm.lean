/-
Forms of a trace on a semisimple C*-category.
-/
import Canon.Lemmas.TensorCat.CStar.Trace

/-!
# A trace with positive dimensions on a semisimple C*-category

A linear trace on the endomorphisms of the objects of a semisimple C*-category is determined by
its values at the identities of the simple objects: it is the weighted trace with these weights.
If these values are positive real numbers, the forms `(f, h) ↦ Tr (f ≫ h†)` are Hermitian and
positive definite.

* `TensorCat.eq_wTrace_of_comp_comm`: a trace is the weighted trace of its values on simples.
* `TensorCat.trace_form_hermitian_pos`: the forms of a trace with positive values on simples.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] [Finite (SimpleClass D)]
  (τ : ∀ X : D, (X ⟶ X) →ₗ[ℂ] ℂ)
  (hτ : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), τ X (f ≫ g) = τ Y (g ≫ f))

include hτ in
/-- A linear trace is the weighted trace of its values on the chosen simple objects. -/
theorem eq_wTrace_of_comp_comm {w : SimpleClass D → ℝ}
    (hw : ∀ i, τ i.out (𝟙 i.out) = (w i : ℂ)) (X : D) (e : X ⟶ X) :
    τ X e = wTrace w X e := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  have h : ∑ a, (e ≫ dagger (d.v a)) ≫ d.v a = e := by
    simp only [Category.assoc, ← Preadditive.comp_sum, d.sum_dagger_comp, Category.comp_id]
  rw [wTrace_eq_sum w d]
  conv_lhs => rw [← h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hτ, ← Category.assoc, comp_dagger_eq_daggerInner_smul, map_smul, hw, smul_eq_mul, mul_comm]

include hτ in
/-- The forms of a linear trace which is positive on the identities of the simple objects are
Hermitian and positive definite. -/
theorem trace_form_hermitian_pos
    (hpos : ∀ S : D, Simple S → ∃ r : ℝ, 0 < r ∧ τ S (𝟙 S) = r) (X Y : D) :
    (∀ f h : X ⟶ Y,
      τ X (h ≫ dagger f) = starRingEnd ℂ (τ X (f ≫ dagger h))) ∧
    ∀ f : X ⟶ Y, f ≠ 0 → ∃ r : ℝ, 0 < r ∧ τ X (f ≫ dagger f) = r := by
  choose w hw0 hw using fun i : SimpleClass D => hpos i.out inferInstance
  refine ⟨fun f h => ?_, fun f hf => ?_⟩
  · rw [eq_wTrace_of_comp_comm τ hτ hw, eq_wTrace_of_comp_comm τ hτ hw, ← wTrace_star]
    congr 1
    rw [star_end_eq, dagger_comp, dagger_dagger]
  · rw [eq_wTrace_of_comp_comm τ hτ hw]
    have h0 := wTrace_comp_dagger_nonneg w (fun i => (hw0 i).le) f
    have h1 : wTrace w X (f ≫ dagger f) ≠ 0 := fun e =>
      hf ((wTrace_comp_dagger_eq_zero_iff w (fun i => (hw0 i).le) (fun i _ => hw0 i) f).1 e)
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h0
    refine ⟨_, lt_of_le_of_ne hre fun e => h1 (Complex.ext e.symm him.symm), ?_⟩
    exact Complex.ext (by simp) (by simpa using him.symm)

end TensorCat
