/-
Injective functions with the same range.
-/
import Mathlib.Logic.Equiv.Set

/-!
# Injective functions with the same range

Two injective functions with the same range differ by a bijection of their domains.
-/

open Set

/-- **Two injective functions with the same range** differ by a bijection of their domains. -/
theorem Function.Injective.exists_equiv_of_range_eq {α β γ : Type*} {f : α → γ} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : range f = range g) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a :=
  ⟨((Equiv.ofInjective f hf).trans (Equiv.setCongr h)).trans (Equiv.ofInjective g hg).symm,
    fun _ => Equiv.apply_ofInjective_symm hg _⟩
