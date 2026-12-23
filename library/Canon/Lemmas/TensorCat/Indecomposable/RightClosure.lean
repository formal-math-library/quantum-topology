/-
Indecomposable bimodule categories that are decomposable for the left action alone.
-/
import Canon.Lemmas.FusionFieldTheory.Converse.UniversalUnit
import Canon.Lemmas.TensorCat.Indecomposable.VectAction
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.TensorCat.StrongFrobenius
import Canon.TensorCat.TC.Indecomposable

/-!
# Closure under the right action matters

* `FusionFieldTheory.isIndecomposable_vectRegular`: a tensor category with simple unit, as a
  bimodule category from `Vect` to itself, is indecomposable.
* `FusionFieldTheory.not_isIndecomposableAction_vectRegular` (in `VectAction`): for the vector
  spaces graded by a group with more than one element it is decomposable for the action of `Vect`
  alone: the objects of degree one and the objects without a basis vector of degree one are two
  summands.
-/

noncomputable section

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

/-- A tensor category with simple unit is indecomposable as a bimodule category from `Vect` to
itself. -/
theorem isIndecomposable_vectRegular {k : Type w} [Field k] (E : FinTensorCat.{w, w, w + 1} k)
    [Simple (𝟙_ E.carrier)] : (vectRegular E).IsIndecomposable := by
  refine ⟨⟨(𝟙_ E.carrier : E.carrier), Simple.not_isZero (𝟙_ E.carrier)⟩, ?_⟩
  intro P Q _ hP' _ hQ' hdec hPQ hQP
  obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨e⟩⟩ : ∃ (p q : E.carrier) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (𝟙_ E.carrier ≅ b.pt) :=
    hdec (𝟙_ E.carrier : E.carrier)
  -- the summand in which the unit lies tensors onto every object
  have key : ∀ (R S : ObjectProperty E.carrier),
      (∀ r d : E.carrier, R r → R (r ⊗ d)) → (∀ r s : E.carrier, R r → S s → ∀ f : r ⟶ s, f = 0) →
      ∀ r : E.carrier, R r → (∃ i : 𝟙_ E.carrier ⟶ r, ∃ j : r ⟶ 𝟙_ E.carrier, i ≫ j = 𝟙 _) →
        ∀ s : E.carrier, S s → IsZero s := by
    intro R S hR hRS r hr ⟨i, j, hij⟩ s hs
    rw [IsZero.iff_id_eq_zero]
    have h0 : j ▷ s ≫ (λ_ s).hom = 0 := hRS _ _ (hR r s hr) hs _
    have h1 : i ▷ s ≫ j ▷ s = 𝟙 _ := by rw [← comp_whiskerRight, hij, id_whiskerRight]
    calc 𝟙 s = (λ_ s).inv ≫ (i ▷ s ≫ j ▷ s) ≫ (λ_ s).hom := by rw [h1]; simp
      _ = 0 := by simp [h0]
  by_cases hpz : IsZero p
  · have hz : b.fst ≫ b.inl = 0 := by rw [hpz.eq_of_tgt b.fst 0, zero_comp]
    have ht : b.snd ≫ b.inr = 𝟙 b.pt := by
      have h := IsBilimit.binary_total hb
      rwa [hz, zero_add] at h
    exact Or.inl (key Q P (fun r d h => hQ' r d h) (fun r s h h' f => hQP s r h' h f) q hq
      ⟨e.hom ≫ b.snd, b.inr ≫ e.inv, by rw [Category.assoc, reassoc_of% ht, e.hom_inv_id]⟩)
  · refine Or.inr (key P Q (fun r d h => hP' r d h) (fun r s h h' f => hPQ r s h h' f) p hp ?_)
    have hm : Mono (b.inl ≫ e.inv) := by
      have : IsSplitMono b.inl := ⟨⟨⟨b.fst, b.inl_fst⟩⟩⟩
      infer_instance
    have hne : b.inl ≫ e.inv ≠ 0 := fun h0 => hpz ((IsZero.iff_id_eq_zero _).2
      ((cancel_mono (b.inl ≫ e.inv)).1 (by simp [h0])))
    have := isIso_of_mono_of_nonzero hne
    exact ⟨inv (b.inl ≫ e.inv), b.inl ≫ e.inv, IsIso.inv_hom_id _⟩

end FusionFieldTheory

end
