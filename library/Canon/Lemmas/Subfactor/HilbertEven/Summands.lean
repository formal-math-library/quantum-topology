import Canon.Lemmas.CategoryTheory.SumRetract
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Classes of objects closed under direct summands of finite direct sums

In a preadditive category a class of objects is closed under finite products and retracts as soon as
it contains the retracts of finite direct sums of its members. The values of a full, faithful and
additive functor form such a class, if its source has finite direct sums and splits idempotents.

## Main results

* `Subfactor.isClosed_of_isSumRetract`: the closure properties.
* `Subfactor.essImage_of_isSumRetract`: the values of a functor.
-/

open CategoryTheory CategoryTheory.Limits

namespace Subfactor

section Class

variable {C : Type*} [Category* C] [Preadditive C] {P : ObjectProperty C}

/-- A class that contains the retracts of finite direct sums of its members is closed under finite
products and retracts. -/
theorem isClosed_of_isSumRetract
    (h : ∀ X, IsSumRetract (Subtype.val : {A : C // P A} → C) X → P X) :
    P.IsClosedUnderFiniteProducts ∧ P.IsStableUnderRetracts := by
  refine ⟨⟨fun J _ => ⟨?_⟩⟩, ⟨fun {X Y} r hY => h X ⟨Unit, inferInstance, fun _ => ⟨Y, hY⟩,
    fun _ => r.i, fun _ => r.r, by simp⟩⟩⟩
  rintro X ⟨p⟩
  cases nonempty_fintype J
  classical
  have hl := (IsLimit.postcomposeHomEquiv (Discrete.natIsoFunctor (F := p.diag)) _).symm p.isLimit
  have ht := IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit hl)
  exact h X ⟨J, inferInstance, fun j => ⟨p.diag.obj ⟨j⟩, p.prop_diag_obj ⟨j⟩⟩,
    fun j => (Bicone.ofLimitCone hl).π j, fun j => (Bicone.ofLimitCone hl).ι j, ht⟩

/-- A class closed under finite products and retracts contains the retracts of finite direct sums of
its members. -/
theorem prop_of_isSumRetract [HasFiniteBiproducts C] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] {X : C}
    (h : IsSumRetract (Subtype.val : {A : C // P A} → C) X) : P X := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  refine P.prop_of_retract (Y := ⨁ fun t => (σ t).1)
    ⟨biproduct.lift u, biproduct.desc v, by rw [biproduct.lift_desc, huv]⟩ ?_
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) fun t => (σ t).2

/-- A class closed under retracts splits idempotents if the whole category does. -/
instance [IsIdempotentComplete C] [P.IsStableUnderRetracts] :
    IsIdempotentComplete P.FullSubcategory where
  idempotents_split X p hp := by
    obtain ⟨Y, i, e, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split X.obj p.hom
      (congrArg (·.hom) hp)
    exact ⟨⟨Y, P.prop_of_retract ⟨i, e, h₁⟩ X.property⟩, ObjectProperty.homMk i,
      ObjectProperty.homMk e, ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩

end Class

section Functor

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] (F : C ⥤ D)
  [F.Additive] [F.Full] [F.Faithful] [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- The values of a full, faithful and additive functor contain the retracts of finite direct sums
of values, if the source has finite direct sums and splits idempotents. -/
theorem essImage_of_isSumRetract {V : D} (h : IsSumRetract F.obj V) : F.essImage V := by
  obtain ⟨τ, _, σ, u, v, huv⟩ := h
  classical
  let a : V ⟶ F.obj (⨁ σ) := ∑ t, u t ≫ F.map (biproduct.ι σ t)
  let b : F.obj (⨁ σ) ⟶ V := ∑ t, F.map (biproduct.π σ t) ≫ v t
  have hab : a ≫ b = 𝟙 V := by
    rw [← huv, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single t]
    · rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro s _ hs
      rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_ne _ hs.symm, F.map_zero, zero_comp,
        comp_zero]
    · exact fun h => absurd (Finset.mem_univ t) h
  obtain ⟨q, hq⟩ := F.map_surjective (b ≫ a)
  obtain ⟨W, i, r, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split _ q (F.map_injective (by
    rw [F.map_comp, hq, Category.assoc, reassoc_of% hab]))
  refine ⟨W, ⟨F.map i ≫ b, a ≫ F.map r, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc b, ← hq, ← h₂, ← F.map_comp, ← F.map_comp, Category.assoc,
      h₁, Category.comp_id, h₁, F.map_id]
  · rw [Category.assoc, ← F.map_comp_assoc, h₂, hq, Category.assoc, reassoc_of% hab, hab]

end Functor

end Subfactor
