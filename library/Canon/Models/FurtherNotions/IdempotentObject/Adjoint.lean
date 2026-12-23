/-
Adjoints, separable adjunctions and summands of objects with idempotents.
-/
import Canon.Models.FurtherNotions.IdempotentObject.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoints of 1-morphisms that intertwine idempotents

The adjoints of a 1-morphism that intertwines two idempotents do so as well.  An idempotent that
commutes with the composite of a separable adjunction passes to the other object, and those of two
objects pass to their direct sum.

## Main results

* `CategoryTheory.Bicategory.IdempotentObject.intertwines_rightAdjoint`, `intertwines_leftAdjoint`
* `CategoryTheory.Bicategory.IdempotentObject.actLeft_splitEnd`
* `CategoryTheory.Bicategory.IdempotentObject.intertwines_projection`, `intertwines_inclusion`
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.IdempotentObject

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}

/-- An endomorphism of a right adjoint is determined by its composite with the counit. -/
theorem eq_of_whiskerRight_counit (adj : l ⊣ r) {φ ψ : r ⟶ r}
    (h : φ ▷ l ≫ adj.counit = ψ ▷ l ≫ adj.counit) : φ = ψ := by
  have key : ∀ χ : r ⟶ r, adj.homEquiv₂.symm (χ ≫ (λ_ r).inv) = χ ▷ l ≫ adj.counit := fun χ => by
    simp [Adjunction.homEquiv₂_symm_apply]
  have h' := adj.homEquiv₂.symm.injective ((key φ).trans (h.trans (key ψ).symm))
  exact (cancel_mono _).1 h'

/-- An endomorphism of a left adjoint is determined by its composite with the unit. -/
theorem eq_of_unit_whiskerRight (adj : l ⊣ r) {φ ψ : l ⟶ l}
    (h : adj.unit ≫ φ ▷ r = adj.unit ≫ ψ ▷ r) : φ = ψ := by
  have key : ∀ χ : l ⟶ l, adj.homEquiv₂ ((λ_ l).hom ≫ χ) = adj.unit ≫ χ ▷ r := fun χ => by
    simp [Adjunction.homEquiv₂_apply]
  have h' := adj.homEquiv₂.injective ((key φ).trans (h.trans (key ψ).symm))
  exact (cancel_epi _).1 h'

/-- A right adjoint intertwines what the left adjoint does. -/
theorem intertwines_rightAdjoint (adj : l ⊣ r) {e : 𝟙 a ⟶ 𝟙 a} {e' : 𝟙 b ⟶ 𝟙 b}
    (h : actLeft e l = actRight l e') : actLeft e' r = actRight r e := by
  refine eq_of_whiskerRight_counit adj ?_
  rw [← actLeft_comp, actLeft_naturality, actLeft_id, actRight_whiskerRight, h, ← actRight_comp,
    actRight_naturality, actRight_id]

/-- A left adjoint intertwines what the right adjoint does. -/
theorem intertwines_leftAdjoint (adj : l ⊣ r) {e : 𝟙 a ⟶ 𝟙 a} {e' : 𝟙 b ⟶ 𝟙 b}
    (h : actLeft e' r = actRight r e) : actLeft e l = actRight l e' := by
  refine eq_of_unit_whiskerRight adj ?_
  rw [← actLeft_comp, ← actLeft_naturality, actLeft_id, actRight_whiskerRight, h, ← actRight_comp,
    ← actRight_naturality, actRight_id]

section Splitting

variable (adj : l ⊣ r) {s : 𝟙 b ⟶ r ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 b)) {e : 𝟙 a ⟶ 𝟙 a}
  (he : actLeft e (l ≫ r) = actRight (l ≫ r) e)

/-- The endomorphism of `𝟙 b` that a separable adjunction makes from one of `𝟙 a`. -/
def splitEnd (adj : l ⊣ r) (s : 𝟙 b ⟶ r ≫ l) (e : 𝟙 a ⟶ 𝟙 a) : 𝟙 b ⟶ 𝟙 b :=
  s ≫ actRight r e ▷ l ≫ adj.counit

include he in
/-- The endomorphism of the comonad `r ≫ l` is the same on either factor of its square. -/
theorem whiskerRight_eq_whiskerLeft_of_comm :
    (actRight r e ▷ l) ▷ (r ≫ l) = (r ≫ l) ◁ (actRight r e ▷ l) := by
  have h : actLeft e l ▷ r = l ◁ actRight r e := by rw [← actLeft_comp, he, actRight_comp]
  calc
    (actRight r e ▷ l) ▷ (r ≫ l) = (r ◁ actLeft e l) ▷ (r ≫ l) := by rw [actRight_whiskerRight]
    _ = 𝟙 _ ⊗≫ r ◁ (actLeft e l ▷ r) ▷ l ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ r ◁ (l ◁ actRight r e) ▷ l ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by bicategory

include hs he in
/-- The counit carries the endomorphism of the comonad to that of `𝟙 b`. -/
theorem counit_splitEnd :
    adj.counit ≫ splitEnd adj s e = actRight r e ▷ l ≫ adj.counit := by
  have h : adj.counit ≫ s = (λ_ _).inv ≫ s ▷ (r ≫ l) ≫ (r ≫ l) ◁ adj.counit ≫ (ρ_ _).hom := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality, ← leftUnitor_inv_naturality_assoc,
      unitors_inv_equal, Iso.inv_hom_id_assoc]
  have h' := whiskerRight_eq_whiskerLeft_of_comm he
  rw [splitEnd, reassoc_of% h, ← rightUnitor_naturality_assoc, whisker_exchange_assoc, h',
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, ← reassoc_of% h, hs,
    Category.comp_id]

include hs he in
/-- The right adjoint intertwines. -/
theorem actLeft_splitEnd : actLeft (splitEnd adj s e) r = actRight r e := by
  refine eq_of_whiskerRight_counit adj ?_
  rw [← actLeft_comp, actLeft_naturality, actLeft_id, counit_splitEnd adj hs he]

include hs in
/-- An endomorphism of `𝟙 b` is determined by what it does to `r`. -/
theorem eq_of_actLeft_eq {d d' : 𝟙 b ⟶ 𝟙 b} (h : actLeft d r = actLeft d' r) : d = d' := by
  have key : ∀ c : 𝟙 b ⟶ 𝟙 b, c = s ≫ actLeft c r ▷ l ≫ adj.counit := fun c => by
    rw [← actLeft_comp, actLeft_naturality, actLeft_id, reassoc_of% hs]
  rw [key d, key d', h]

include hs he in
theorem splitEnd_comp_self (h : e ≫ e = e) :
    splitEnd adj s e ≫ splitEnd adj s e = splitEnd adj s e :=
  eq_of_actLeft_eq adj hs (by rw [comp_actLeft, actLeft_splitEnd adj hs he, ← actRight_mul, h])

end Splitting

section Summand

variable {x p : B} {ι : x ⟶ p} {π : p ⟶ x}

/-- Composition with a section is faithful on 2-morphisms. -/
theorem eq_of_whiskerRight_section (i : ι ≫ π ≅ 𝟙 x) {c : B} {f g : c ⟶ x} {φ ψ : f ⟶ g}
    (h : φ ▷ ι = ψ ▷ ι) : φ = ψ := by
  have key : ∀ χ : f ⟶ g, χ ≫ (ρ_ g).inv ≫ g ◁ i.inv ≫ (α_ g ι π).inv =
      (ρ_ f).inv ≫ f ◁ i.inv ≫ (α_ f ι π).inv ≫ χ ▷ ι ▷ π := fun χ => by
    rw [← associator_inv_naturality_left, whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]
  have h' := (key φ).trans (Eq.trans (by rw [h]) (key ψ).symm)
  exact (cancel_mono _).1 h'

/-- Composition with a retraction is faithful on 2-morphisms. -/
theorem eq_of_whiskerLeft_retraction (i : ι ≫ π ≅ 𝟙 x) {c : B} {f g : x ⟶ c} {φ ψ : f ⟶ g}
    (h : π ◁ φ = π ◁ ψ) : φ = ψ := by
  have key : ∀ χ : f ⟶ g, χ ≫ (λ_ g).inv ≫ i.inv ▷ g ≫ (α_ ι π g).hom =
      (λ_ f).inv ≫ i.inv ▷ f ≫ (α_ ι π f).hom ≫ ι ◁ π ◁ χ := fun χ => by
    rw [← associator_naturality_right, ← whisker_exchange_assoc,
      leftUnitor_inv_naturality_assoc]
  have h' := (key φ).trans (Eq.trans (by rw [h]) (key ψ).symm)
  exact (cancel_mono _).1 h'

variable (i : ι ≫ π ≅ 𝟙 x) {j : π ≫ ι ⟶ 𝟙 p} [Mono j] {e : 𝟙 x ⟶ 𝟙 x} {d : 𝟙 p ⟶ 𝟙 p}
  (h : j ≫ d = π ◁ actLeft e ι ≫ j)

include i h

/-- The projection to a summand intertwines. -/
theorem intertwines_projection : actLeft d π = actRight π e := by
  refine eq_of_whiskerRight_section i ((cancel_mono j).1 ?_)
  rw [← actLeft_comp, actLeft_naturality, actLeft_id, actRight_whiskerRight, h]

/-- The inclusion of a summand intertwines. -/
theorem intertwines_inclusion : actLeft e ι = actRight ι d := by
  refine eq_of_whiskerLeft_retraction i ((cancel_mono j).1 ?_)
  rw [← actRight_comp, actRight_naturality, actRight_id, h]

end Summand

variable {X Y : IdempotentObject B}

/-- An adjunction between intertwining 1-morphisms. -/
def adjunctionMk {f : X ⟶ Y} {g : Y ⟶ X} (adj : f.1 ⊣ g.1) : f ⊣ g where
  unit := adj.unit
  counit := adj.counit
  left_triangle := adj.left_triangle
  right_triangle := adj.right_triangle

end CategoryTheory.Bicategory.IdempotentObject
