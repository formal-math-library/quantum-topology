/-
Positivity of transported traces.
-/
import Canon.Lemmas.TensorCat.CStar.StrictModel

/-!
# Positivity of a transported trace

* `TensorCat.rightTrace_map_comp_dagger_pos`: in a semisimple C*-category which maps by an
  equivalence to a pivotal fusion category with positive dimensions, the forms of the transported
  trace are positive definite.
-/

universe v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- If a C*-category is equivalent to a pivotal fusion category with positive dimensions, then
the trace of the image of `f ≫ f†` is positive for every non-zero morphism `f`. -/
theorem rightTrace_map_comp_dagger_pos {Q : Type u'} [Category.{v'} Q] [Preadditive Q]
    [Linear ℂ Q] [MonoidalCategory Q] [RightRigidCategory Q] [PivotalCategoryB Q] [IsFusion ℂ Q]
    {U : Type u} [Category.{v} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
    [IsFusion ℂ U] [DaggerCategory U] [IsCStarFusion U] (F : U ⥤ Q) [F.IsEquivalence]
    [F.Additive] [F.Linear ℂ]
    (hdim : ∀ X : Q, 𝟙 X ≠ 0 → ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (𝟙 X) = (r : ℂ) • 𝟙 (𝟙_ Q)) (A B : U) (f : A ⟶ B) (hf : f ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      PivotalCategoryB.rightTrace (F.map (f ≫ DaggerCategory.dagger f)) =
        (r : ℂ) • 𝟙 (𝟙_ Q) := by
  have : Finite (SimpleClass U) := SimpleClass.finite_of_isFiniteAbelian ℂ _
  obtain ⟨τ, hτ, hcyc⟩ := exists_traceMap F
  obtain ⟨r, hr, er⟩ := (trace_form_hermitian_pos τ hcyc (fun X hX => by
    have : Simple X := hX
    have hne : 𝟙 (F.obj X) ≠ 0 := fun h0 => id_nonzero X (F.map_injective (by
      rw [CategoryTheory.Functor.map_id, h0, Functor.map_zero]))
    obtain ⟨r, hr, er⟩ := hdim (F.obj X) hne
    rw [← CategoryTheory.Functor.map_id F, hτ] at er
    have := simple_unit_of_isSemisimple ℂ (C := Q)
    exact ⟨r, hr, smul_id_injective ℂ (id_nonzero _) er⟩) A B).2 f hf
  exact ⟨r, hr, (hτ A _).trans (by rw [er])⟩

end TensorCat
