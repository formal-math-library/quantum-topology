/-
Cancelling a square out of a pasting.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.Bicategory.TensorSquares

/-!
# Cancelling squares along equivalences

When the first end of a square is an equivalence, 2-morphisms of one leg are carried uniquely to
the other leg, and a commuting pair of a pasting splits at the middle leg.

## Main results

* `FarTopology.Fusion.LegsComm.unique_right`, `FarTopology.Fusion.LegsComm.exists_right`.
* `FarTopology.Fusion.LegsComm.of_pasteNat`: the second square of a pasting.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' c' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
  {y : b ⟶ c} {y' : b' ⟶ c'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {w₁ w₂ : c ⟶ c'}
  {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {r : u ⟶ u₂}

/-- Along an equivalence a 2-morphism of the first leg has at most one partner. -/
theorem LegsComm.unique_right (hx : Bicategory.IsEquivalence x) {s s' : v ⟶ v₂}
    (h : LegsComm n m r s) (h' : LegsComm n m r s') : s = s' :=
  SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hx s s' ((cancel_epi n.hom).1
      (h.symm.trans h'))

/-- Along an equivalence every 2-morphism of the first leg has a partner. -/
theorem LegsComm.exists_right (e : Bicategory.Equivalence a b) (he : e.hom = x) (n : u ≫ x' ≅ x ≫ v)
    (m : u₂ ≫ x' ≅ x ≫ v₂) (r : u ⟶ u₂) : ∃ s : v ⟶ v₂, LegsComm n m r s := by
  subst he
  obtain ⟨s, hs⟩ := (e.precompEquivalence b').functor.map_surjective
    (n.inv ≫ r ▷ x' ≫ m.hom)
  refine ⟨s, ?_⟩
  unfold LegsComm
  rw [show e.hom ◁ s = n.inv ≫ r ▷ x' ≫ m.hom from hs, Iso.hom_inv_id_assoc]

/-- A commuting pair of a pasting whose first square commutes splits at the middle leg. -/
theorem LegsComm.of_pasteNat {n' : v ≫ y' ≅ y ≫ w₁} {m' : v₂ ≫ y' ≅ y ≫ w₂}
    (hx : Bicategory.IsEquivalence x) {s : v ⟶ v₂} {t : w₁ ⟶ w₂}
    (h : LegsComm (Bicategory.pasteNat n n') (Bicategory.pasteNat m m') r t)
    (h₁ : LegsComm n m r s) : LegsComm n' m' s t := by
  unfold LegsComm at h h₁ ⊢
  simp only [Bicategory.pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc] at h
  refine SymBicatGeneral.whiskerLeft_injective_of_isEquivalence hx _ _ ?_
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h₁,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    cancel_epi, cancel_epi, cancel_epi] at h
  rw [← cancel_mono (α_ x y w₂).inv, whiskerLeft_comp x n'.hom, Category.assoc]
  rw [comp_whiskerLeft] at h
  simpa using h

end FarTopology.Fusion

end
