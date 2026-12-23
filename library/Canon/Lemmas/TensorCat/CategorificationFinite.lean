/-
Semisimple categorifications of finite rank.
-/
import Canon.Lemmas.TensorCat.CategorificationIff
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# Semisimple categorifications of finite rank

Over an algebraically closed field the semisimple categorifications with finitely many classes of
simple objects are the categorifications with a simple unit object.

## Main results

* `TensorCat.isSemisimpleCategorification_and_finite_iff`
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w x v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {R : Type x} [Ring R] {S : Set R} {i : R ≃+* GrothendieckRing C}

/-- **Semisimple categorifications of finite rank** over an algebraically closed field are the
categorifications in which the unit object is simple. -/
theorem isSemisimpleCategorification_and_finite_iff [IsAlgClosed k] :
    IsSemisimpleCategorification k C S i ∧ S.Finite ↔
      IsCategorification k C S i ∧ Simple (𝟙_ C) := by
  constructor
  · rintro ⟨h, hS⟩
    have := h.1
    have := h.2.1
    exact ⟨h.isCategorification hS, simple_unit_of_isSemisimple k⟩
  · rintro ⟨h, hu⟩
    refine ⟨⟨{ h.isMultifusion with unit_end := ?_ }, h.isSemisimple, h.image_eq⟩, h.finite⟩
    have := h.isMultifusion
    obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : (a - b) • 𝟙 (𝟙_ C) = 0)).resolve_right
        (id_nonzero _))
      rw [sub_smul, sub_eq_zero]
      exact hab
    · exact (finrank_eq_one_iff_of_nonzero' _ (id_nonzero (𝟙_ C))).1
        (finrank_endomorphism_simple_eq_one k (𝟙_ C)) f

end TensorCat
