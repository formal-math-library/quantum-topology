import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Coproducts without their initial summands

An object is the coproduct of a family as soon as it is that of a larger family whose other members
are initial.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Stacks Project, Tag 002J; Loregian, Coend calculus, arXiv:1501.02503.

## Main results

* `MainEquivalence.nonempty_isColimit_of_injective`: summands that are initial can be left out.
-/

open CategoryTheory CategoryTheory.Limits

namespace MainEquivalence

/-- **Coproducts do not change when initial objects are left out.** -/
theorem nonempty_isColimit_of_injective {B I L : Type*} [Category* B] {ν : L → I}
    (hν : Function.Injective ν) {F : I → B} {b : B} {a : ∀ i, F i ⟶ b}
    (h : IsColimit (Cofan.mk b a)) (h₀ : ∀ i, i ∉ Set.range ν → Nonempty (IsInitial (F i)))
    {e : L → B} {a' : ∀ x, e x ⟶ b} (w : ∀ x, e x ≅ F (ν x))
    (hw : ∀ x, (w x).hom ≫ a (ν x) = a' x) : Nonempty (IsColimit (Cofan.mk b a')) := by
  have key {Z : B} (s : ∀ x, e x ⟶ Z) : ∃ t : ∀ i, F i ⟶ Z, ∀ x, t (ν x) = (w x).inv ≫ s x := by
    have (i : I) : ∃ t : F i ⟶ Z, ∀ x (hx : ν x = i),
        t = eqToHom (by rw [hx]) ≫ (w x).inv ≫ s x := by
      by_cases hi : i ∈ Set.range ν
      · obtain ⟨x, rfl⟩ := hi
        refine ⟨(w x).inv ≫ s x, fun y hy => ?_⟩
        obtain rfl := hν hy
        simp
      · exact ⟨(h₀ i hi).some.to Z, fun x hx => (hi ⟨x, hx⟩).elim⟩
    choose t ht using this
    exact ⟨t, fun x => by rw [ht _ x rfl]; simp⟩
  choose t ht using @key
  refine ⟨Cofan.IsColimit.mk _ (fun s => Cofan.IsColimit.desc h (t fun x => s.inj x))
    (fun s x => ?_) fun s m hm => ?_⟩
  · refine (congrArg (· ≫ _) (hw x)).symm.trans ?_
    have h' : a (ν x) ≫ Cofan.IsColimit.desc h (t fun x => s.inj x) = t (fun x => s.inj x) (ν x) :=
      Cofan.IsColimit.fac h _ _
    rw [Category.assoc, h', ht, Iso.hom_inv_id_assoc]
  · refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
    by_cases hi : i ∈ Set.range ν
    · obtain ⟨x, rfl⟩ := hi
      rw [Cofan.IsColimit.fac, ht, ← hm x]
      simp [← hw]
    · exact (h₀ i hi).some.hom_ext _ _

end MainEquivalence
