import Canon.CategoryTheory.Linear.LocallyPresentable
import Canon.Lemmas.PrOperad.Multilinear
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Cocontinuous functors of two variables

`PrTensor.IsCocontinuousMultilinear` speaks about functors out of the product of a family of
linear categories, `CategoryTheory.Pr.IsBilinearCocontinuous` about functors of two variables in
curried form. For a family with two members they are the same condition:
`SharedLemmasB.isCocontinuousMultilinear_iff`.
-/

open CategoryTheory PrTensor

universe w v u

namespace SharedLemmasB

variable {k : Type w} [CommRing k]

/-- Two objects, one of each member of a pair of categories, as a family of objects. -/
def pairFamily (C : Fin 2 → Pr.{w, v, u} k) : (C 0).carrier × (C 1).carrier ⥤ ∀ i, (C i).carrier :=
  Functor.pi' fun
    | 0 => CategoryTheory.Prod.fst _ _
    | 1 => CategoryTheory.Prod.snd _ _

variable {C : Fin 2 → Pr.{w, v, u} k} {E : Pr.{w, v, u} k}

/-- A locally presentable category has an object: the colimit of the empty diagram. -/
theorem nonempty_carrier (D : Pr.{w, v, u} k) : Nonempty D.carrier := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} D.carrier
  have : Limits.HasColimitsOfSize.{v, v} D.carrier :=
    IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  exact ⟨Limits.colimit (Functor.empty.{v} D.carrier)⟩

/-- To let the first coordinate of a pair vary is to fix the second one. -/
theorem single_zero_eq (x : ∀ i, (C i).carrier) :
    single x 0 = Prod.sectL _ (x 1) ⋙ pairFamily C :=
  Functor.pi_ext _ _ fun
    | 0 => single_comp_eval_self x 0
    | 1 => single_comp_eval_of_ne x (by decide)

/-- To let the second coordinate of a pair vary is to fix the first one. -/
theorem single_one_eq (x : ∀ i, (C i).carrier) :
    single x 1 = Prod.sectR (x 0) _ ⋙ pairFamily C :=
  Functor.pi_ext _ _ fun
    | 0 => single_comp_eval_of_ne x (by decide)
    | 1 => single_comp_eval_self x 1

/-- **Two variables.** A functor out of the product of two locally presentable linear categories
is cocontinuous and linear in each variable in the sense of functors of several variables exactly
when its curried form is bilinear and cocontinuous in each argument. -/
theorem isCocontinuousMultilinear_iff (F : (∀ i, (C i).carrier) ⥤ E.carrier) :
    IsCocontinuousMultilinear k F ↔
      Pr.IsBilinearCocontinuous k (Functor.curry.obj (pairFamily C ⋙ F)) := by
  have h0 (x : ∀ i, (C i).carrier) : single x 0 ⋙ F =
      (Functor.curry.obj (pairFamily C ⋙ F)).flip.obj (x 1) := by
    rw [single_zero_eq]; rfl
  have h1 (x : ∀ i, (C i).carrier) : single x 1 ⋙ F =
      (Functor.curry.obj (pairFamily C ⋙ F)).obj (x 0) := by
    rw [single_one_eq]; rfl
  constructor
  · refine fun h => ⟨fun a => ?_, fun b => ?_⟩
    · obtain ⟨b⟩ := nonempty_carrier (C 1)
      obtain ⟨h₁, h₂, h₃⟩ := h1 (Fin.cons a (Fin.cons b finZeroElim)) ▸ h 1 _
      exact ⟨h₁, h₂, h₃⟩
    · obtain ⟨a⟩ := nonempty_carrier (C 0)
      obtain ⟨h₁, h₂, h₃⟩ := h0 (Fin.cons a (Fin.cons b finZeroElim)) ▸ h 0 _
      exact ⟨h₁, h₂, h₃⟩
  · rintro ⟨ha, hb⟩ i x
    match i with
    | 0 =>
      rw [h0]
      obtain ⟨h₁, h₂, h₃⟩ := hb (x 1)
      exact ⟨h₁, h₂, h₃⟩
    | 1 =>
      rw [h1]
      obtain ⟨h₁, h₂, h₃⟩ := ha (x 0)
      exact ⟨h₁, h₂, h₃⟩

end SharedLemmasB
