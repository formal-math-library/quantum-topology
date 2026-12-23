/-
The representations of the monoid with the two elements `0` and `1` are not equivalent to the
vector spaces.
-/
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.VectEquivalence

/-!
# The representations of `{0, 1}` and the vector spaces

A representation of the monoid `WithZero Unit` is a vector space with an idempotent
endomorphism. The two lines on which `0` acts by the identity and by zero are non-zero, and
there is no non-zero morphism from the first to the second; between two non-zero vector
spaces there is one. So no additive equivalence relates the two categories.

* `PrTensorLemmas.exists_not_isZero_forall_hom_eq_zero_action_withZero_unit`: the two lines.
* `PrTensorLemmas.not_exists_additive_equivalence_action_withZero_unit`: the representations
  are not equivalent to the vector spaces by an additive functor.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

variable (k : Type u) [Field k]

/-- Neither of the two lines is a zero object of the representations of `WithZero Unit`. -/
theorem not_isZero_lineRep (b : Bool) : ¬ IsZero (lineRep k b) := fun h => by
  have h0 := (IsZero.iff_id_eq_zero _).1 h
  have h1 : (𝟙 (ModuleCat.of k k) : ModuleCat.of k k ⟶ ModuleCat.of k k) = 0 :=
    congrArg (fun φ : lineRep k b ⟶ lineRep k b => φ.hom) h0
  have h2 := congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k k => φ.hom (1 : k)) h1
  exact one_ne_zero h2

/-- Every morphism from the line on which `0` acts by the identity to the line on which it
acts by zero is zero. -/
theorem lineRep_hom_eq_zero (f : lineRep k true ⟶ lineRep k false) : f = 0 := by
  have h := f.comm 0
  rw [lineRep_ρ_zero, lineRep_ρ_zero, if_pos rfl, if_neg Bool.false_ne_true] at h
  have h' : f.hom = 0 := (Category.id_comp f.hom).symm.trans (h.trans comp_zero)
  exact Action.Hom.ext h'

/-- Among the representations of the monoid `WithZero Unit` there are two non-zero ones, the
two lines, without non-zero morphisms from the first to the second. -/
theorem exists_not_isZero_forall_hom_eq_zero_action_withZero_unit :
    ∃ x y : Action (ModuleCat.{u} k) (WithZero Unit),
      ¬ IsZero x ∧ ¬ IsZero y ∧ ∀ f : x ⟶ y, f = 0 :=
  ⟨lineRep k true, lineRep k false, not_isZero_lineRep k true, not_isZero_lineRep k false,
    lineRep_hom_eq_zero k⟩

/-- The representations of the monoid `WithZero Unit` over `k` are not equivalent to the
vector spaces over `k` by an additive functor. -/
theorem not_exists_additive_equivalence_action_withZero_unit :
    ¬ ∃ e : ModuleCat.{u} k ≌ Action (ModuleCat.{u} k) (WithZero Unit), e.functor.Additive := by
  rintro ⟨e, he⟩
  obtain ⟨x, y, hx, hy, h⟩ := exists_not_isZero_forall_hom_eq_zero_action_withZero_unit k
  obtain ⟨f, hf⟩ := exists_hom_ne_zero_of_equivalence_moduleCat e x y hx hy
  exact hf (h f)

end PrTensorLemmas
