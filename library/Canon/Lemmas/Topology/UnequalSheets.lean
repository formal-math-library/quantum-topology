/-
A covering of the circle that is not normal.
-/
import Canon.Lemmas.Topology.CirclePower
import Canon.Topology.Covering.Deck

/-!
# A covering of the circle that is not normal

The map of two circles to the circle that is the identity on the first and squaring on the second
is a covering with three sheets, and no deck transformation carries a point of the first circle
to one of the second: squaring has no continuous section.

## Main results

* `Circle.isCoveringMap_sumElim_sq`
* `Circle.not_exists_deck_sumElim_sq`
-/

open Topology

namespace Circle

/-- The map of two circles to the circle that is the identity on the first and squaring on the
second is a covering map. -/
theorem isCoveringMap_sumElim_sq :
    IsCoveringMap (Sum.elim id fun z : Circle => z ^ 2) := by
  have hpow : IsCoveringMap fun z : Circle => z ^ 2 := by
    simpa only [zpow_natCast] using isCoveringMap_zpow_natCast (n := 2) two_pos
  rw [← isLocalHomeomorph_iff_isCoveringMap]
  refine IsLocalHomeomorph.mk _ ?_
  have key : ∀ (ι : Circle → Circle ⊕ Circle) (g : Circle → Circle),
      IsOpenEmbedding ι → IsLocalHomeomorph g →
      (∀ z, (Sum.elim id fun z : Circle => z ^ 2) (ι z) = g z) →
      ∀ z, ∃ e : OpenPartialHomeomorph (Circle ⊕ Circle) Circle,
        ι z ∈ e.source ∧ Set.EqOn (Sum.elim id fun z : Circle => z ^ 2) e e.source := by
    intro ι g hι hg hg' z
    obtain ⟨e, hz, he⟩ := hg z
    let c := hι.toOpenPartialHomeomorph ι
    have hc : ∀ y, c.symm (ι y) = y := fun y => c.left_inv (by simp [c])
    refine ⟨c.symm.trans e, ⟨by simp [c], by simpa [hc] using hz⟩, ?_⟩
    rintro x ⟨hx, hxe⟩
    obtain ⟨y, rfl⟩ : x ∈ Set.range ι := by simpa [c] using hx
    rw [hg', OpenPartialHomeomorph.coe_trans, Function.comp_apply, hc, ← he]
  rintro (z | z)
  · exact key Sum.inl id IsOpenEmbedding.inl (Homeomorph.refl Circle).isLocalHomeomorph
      (fun _ => rfl) z
  · exact key Sum.inr _ IsOpenEmbedding.inr hpow.isLocalHomeomorph
      (fun _ => rfl) z

/-- No deck transformation of that covering carries the first circle to the second. -/
theorem not_exists_deck_sumElim_sq :
    ¬ ∃ f ∈ deckTransformations (Sum.elim id fun z : Circle => z ^ 2),
      f (Sum.inl 1) = Sum.inr 1 := by
  rintro ⟨f, hf, hf1⟩
  have hpow : IsCoveringMap fun z : Circle => z ^ 2 := by
    simpa only [zpow_natCast] using isCoveringMap_zpow_natCast (n := 2) two_pos
  have hc : ∀ z, ∃ w, f (Sum.inl z) = Sum.inr w := by
    have hS : IsPreconnected (Set.range fun z => f (Sum.inl z)) :=
      isPreconnected_range (by fun_prop)
    have hsub := hS.subset_isClopen (s := Set.range fun z => f (Sum.inl z))
      (isClopen_range_inr (X := Circle) (Y := Circle)) ⟨_, ⟨1, rfl⟩, 1, hf1.symm⟩
    exact fun z => (hsub ⟨z, rfl⟩).imp fun w hw => hw.symm
  choose w hw using hc
  have hwc : Continuous w := by
    have he : Sum.inr ∘ w = fun z => f (Sum.inl z) := funext fun z => (hw z).symm
    rw [(IsEmbedding.inr (X := Circle) (Y := Circle)).continuous_iff, he]
    exact f.continuous.comp continuous_inl
  have hsq : ∀ z, w z ^ 2 = z := fun z => by
    have := congrFun hf (Sum.inl z)
    simpa [hw] using this
  have hg : Continuous fun z : Circle => w (z ^ 2) / z := by fun_prop
  have hconst := hpow.const_of_comp hg fun a a' => by
    simp only [div_pow, hsq, div_self']
  have h1 := hconst 1 (-1)
  simp only [neg_sq, one_pow, div_one] at h1
  have h2 : (w 1 : ℂ) = (w 1 : ℂ) / ((-1 : Circle) : ℂ) := by
    rw [← Circle.coe_div, ← h1]
  rw [Circle.coe_neg, Circle.coe_one, div_neg, div_one] at h2
  exact (Circle.coe_ne_zero (w 1)) (self_eq_neg.1 h2)

end Circle
