import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Set

/-!
# Families with the same multiset of values
-/

namespace Canon

/-- Two families with the same multiset of values differ by a bijection of their indices. -/
theorem exists_equiv_of_map_univ_eq {ι ι' γ : Type*} [Fintype ι] [Fintype ι'] {f : ι → γ}
    {g : ι' → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : ι ≃ ι', ∀ i, g (e i) = f i := by
  classical
  have hc : ∀ c, Nonempty ({i // f i = c} ≃ {i // g i = c}) := fun c => by
    refine Fintype.card_eq.1 ?_
    have := congrArg (Multiset.count c) h
    simp only [Multiset.count_map, eq_comm (a := c)] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact this
  exact ⟨Equiv.ofFiberEquiv fun c => (hc c).some, fun i => Equiv.ofFiberEquiv_map _ i⟩

end Canon
