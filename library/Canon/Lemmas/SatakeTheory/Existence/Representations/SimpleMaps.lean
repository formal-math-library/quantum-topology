import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functors on the maps from a simple object

An additive functor on a semisimple category is bijective on the maps from a simple object as soon
as the image of this object is not zero, has only scalar endomorphisms and no maps to the images of
the other simple objects.

## Main results

* `SatakeTheory.bijective_map_of_total`: maps to a finite sum.
* `SatakeTheory.bijective_map_of_simple`: maps from a simple object.
-/

universe w v u v' u'

open CategoryTheory Limits TensorCat

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] (T : C ⥤ D) [T.Additive] {A : C}

/-- **Additive functors** are bijective on the maps to a finite sum when they are on those to the
summands. -/
theorem bijective_map_of_total {B : C} {ι : Type*} [Fintype ι] {V : ι → C} {q : ∀ i, B ⟶ V i}
    {j : ∀ i, V i ⟶ B} (h : ∑ i, q i ≫ j i = 𝟙 B)
    (hV : ∀ i, Function.Bijective (T.map : (A ⟶ V i) → _)) :
    Function.Bijective (T.map : (A ⟶ B) → _) := by
  refine ⟨fun f g hfg => ?_, fun g => ?_⟩
  · have key (f : A ⟶ B) : f = ∑ i, (f ≫ q i) ≫ j i := by
      simp only [Category.assoc, ← Preadditive.comp_sum, h, Category.comp_id]
    rw [key f, key g]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ≫ j i) ((hV i).1 (by simp only [T.map_comp, hfg]))
  · choose f hf using fun i => (hV i).2 (g ≫ T.map (q i))
    have h' : T.map (∑ i, f i ≫ j i) = ∑ i, g ≫ T.map (q i ≫ j i) := by
      simp only [T.map_sum, T.map_comp, hf, Category.assoc]
    exact ⟨_, by rw [h', ← Preadditive.comp_sum, ← T.map_sum, h, T.map_id, Category.comp_id]⟩

/-- There are no maps between simple objects of different classes. -/
theorem subsingleton_hom_of_simple [HasKernels C] {B : C} [Simple A] [Simple B]
    (h : IsEmpty (A ≅ B)) : Subsingleton (A ⟶ B) :=
  subsingleton_of_forall_eq 0 fun f => by
    by_contra hf
    have := isIso_of_hom_simple hf
    exact h.false (asIso f)

/-- **Maps from a simple object.** -/
theorem bijective_map_of_simple (k : Type w) [Field k] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] [HasKernels C] [Simple A] (hA : ∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A)
    (h₀ : ¬ IsZero (T.obj A)) (h₁ : ∀ g : T.obj A ⟶ T.obj A, ∃ c : k, g = T.map (c • 𝟙 A))
    (h₂ : ∀ {V : C} [Simple V], IsEmpty (A ≅ V) → Subsingleton (T.obj A ⟶ T.obj V)) (B : C) :
    Function.Bijective (T.map : (A ⟶ B) → _) := by
  obtain ⟨d⟩ := nonempty_decomposition_out k B
  refine bijective_map_of_total T d.total fun i => ?_
  rcases isEmpty_or_nonempty (A ≅ (d.idx i).out) with h | ⟨⟨e⟩⟩
  · have := h₂ h
    have := subsingleton_hom_of_simple h
    exact ⟨fun f g _ => Subsingleton.elim f g, fun g => ⟨0, Subsingleton.elim _ _⟩⟩
  · have h : Function.Bijective (T.map : (A ⟶ A) → _) := by
      refine ⟨(injective_iff_map_eq_zero (T.mapAddHom (X := A) (Y := A))).2 fun f hf => ?_,
        fun g => (h₁ g).elim fun c hc => ⟨_, hc.symm⟩⟩
      obtain ⟨c, rfl⟩ := hA f
      by_contra hc
      have hc : c ≠ 0 := fun h => hc (by rw [h, zero_smul])
      refine h₀ ((IsZero.iff_id_eq_zero _).2 ?_)
      have : 𝟙 A = (c • 𝟙 A) ≫ (c⁻¹ • 𝟙 A) := by simp [hc]
      rw [← T.map_id, this, T.map_comp, show T.map (c • 𝟙 A) = 0 from hf, zero_comp]
    refine ⟨fun f g hfg => (cancel_mono e.inv).1 (h.1 (by simp only [T.map_comp, hfg])),
      fun g => ?_⟩
    obtain ⟨f, hf⟩ := h.2 (g ≫ T.map e.inv)
    exact ⟨f ≫ e.hom, by rw [T.map_comp, hf, Category.assoc, ← T.map_comp, e.inv_hom_id, T.map_id,
      Category.comp_id]⟩

end SatakeTheory
