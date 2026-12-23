/-
Full and faithful functors that reach every object up to retracts of sums.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.CategoryTheory.SumRetract
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion

/-!
# Equivalences and equivalences after completion

A linear functor becomes an equivalence after completing source and target under finite sums and
splitting of idempotents exactly when it is full, faithful and every object of the target is a
retract of a finite sum of values.  When the source already has finite biproducts and split
idempotents, such a functor is an equivalence.  So in the locally semisimple linear Gray
categories the demand that a weak equivalence induce equivalences of the categories of
1-morphisms is the demand that it do so after that completion.

* `ShortProofs.WeakEquivalence.isEquivalence_iff_sumRetract`: the criterion.
* `ShortProofs.WeakEquivalence.isWeakEquivalence_iff_sumRetract`: weak equivalences out of
  linear Gray categories whose categories of 1-morphisms are semisimple.
-/

universe w u

open CategoryTheory Limits HigherFusion

namespace ShortProofs.WeakEquivalence

section Category

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- A full and faithful additive functor out of a category with finite biproducts and split
idempotents is essentially surjective as soon as every object of the target is a retract of a
finite sum of its values. -/
theorem essSurj_of_sumRetract [IsIdempotentComplete C] [HasFiniteBiproducts C] (F : C ⥤ D)
    [F.Additive] [F.Full] [F.Faithful] (h : ∀ Y : D, IsSumRetract F.obj Y) : F.EssSurj := by
  classical
  refine TensorCat.MoritaCentre.essSurj_of_retract F fun Y => ?_
  obtain ⟨τ, _, σ, u, v, huv⟩ := h Y
  refine ⟨⨁ σ, ∑ t, u t ≫ F.map (biproduct.ι σ t), ∑ t, F.map (biproduct.π σ t) ≫ v t, ?_⟩
  rw [← huv, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
  · intro s _ hs
    rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_ne _ hs.symm, F.map_zero, zero_comp,
      comp_zero]
  · simp

/-- Out of a category with finite biproducts and split idempotents, equivalences are the functors
that are full, faithful and surjective up to retracts of finite sums. -/
theorem isEquivalence_iff_sumRetract [IsIdempotentComplete C] [HasFiniteBiproducts C] (F : C ⥤ D)
    [F.Additive] :
    F.IsEquivalence ↔ F.Full ∧ F.Faithful ∧ ∀ Y : D, IsSumRetract F.obj Y := by
  refine ⟨fun _ => ⟨inferInstance, inferInstance, fun Y => ⟨PUnit, inferInstance,
    fun _ => F.objPreimage Y, fun _ => (F.objObjPreimageIso Y).inv,
    fun _ => (F.objObjPreimageIso Y).hom, by simp⟩⟩, fun ⟨_, _, h⟩ => ?_⟩
  have := essSurj_of_sumRetract F h
  exact { }

end Category

variable {k : Type w} [Field k] {ι : Type} {D E : LinearGrayCat.{w, u} k ι}

/-- Out of a locally semisimple linear Gray category, weak equivalences are the functors that are
fully faithful on 2-morphisms and reach every 1-morphism and every object up to completion. -/
theorem isWeakEquivalence_iff_sumRetract
    (hD : ∀ (i j : ι) (x y : D.hom i j), IsSemisimpleCategory (x ⟶ y))
    (Φ : LinearGrayCat.Functor D E) :
    Φ.IsWeakEquivalence ↔
      (∀ (i j : ι) (x y : D.hom i j), ((Φ.fn i j).map x y).Full ∧ ((Φ.fn i j).map x y).Faithful ∧
        ∀ g, IsSumRetract ((Φ.fn i j).map x y).obj g) ∧
      ∀ i j, (E.hom i j).Generates (Φ.obj i j) := by
  refine ⟨fun h => ⟨fun i j x y => ?_, h.generates⟩, fun h => ⟨fun i j x y => ?_, h.2⟩⟩
  · have := hD i j x y
    have := ((Φ.fn i j).linear x y).1
    exact (isEquivalence_iff_sumRetract _).1 (h.isEquivalence i j x y)
  · have := hD i j x y
    have := ((Φ.fn i j).linear x y).1
    exact (isEquivalence_iff_sumRetract _).2 (h.1 i j x y)

end ShortProofs.WeakEquivalence
