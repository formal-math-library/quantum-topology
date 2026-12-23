/-
The quotient of a linear category by the two-sided ideal that a family of relators generates.
-/
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Quotients of linear categories by relators

A skein category is a linear category of diagrams in which some linear combinations of diagrams,
the relators, are set to zero. This file has the general construction; it does not use ribbon
diagrams.

## Main definitions

* `RibbonGraphB.relatorIdeal`: the morphisms that a family of relators sets to zero, the linear
  combinations of composites of a relator with arbitrary morphisms on its two sides.
* `RibbonGraphB.relatorRel`: two morphisms are identified when their difference is set to zero.

## Main statements

* `RibbonGraphB.relatorRel_congruence`, `RibbonGraphB.relatorRel_add`,
  `RibbonGraphB.relatorRel_smul`: the relation is a congruence, compatible with sums and
  multiples, so that the quotient category is again linear.
* `RibbonGraphB.map_eq_of_relatorRel`: a linear functor that sends the relators to zero takes the
  same value on identified morphisms.
-/

open CategoryTheory

universe w

namespace RibbonGraphB

variable (k : Type w) [CommRing k] {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [Linear k 𝒜]
  {B : Type*} (e : B → 𝒜) (R : Set (Σ X Y : B, (e X ⟶ e Y)))

/-- The morphisms from `P` to `Q`, in the linear category `𝒜`, that a family `R` of relators
sets to zero. A relator is a morphism between two objects of the form `e X`, given with `X` and
with the index of its target; the morphisms set to zero are the linear combinations of the
composites `a ≫ r ≫ b` of a relator `r` with arbitrary morphisms `a` and `b` on its two sides. -/
def relatorIdeal (P Q : 𝒜) : Submodule k (P ⟶ Q) :=
  Submodule.span k {f | ∃ r ∈ R, ∃ (a : P ⟶ e r.1) (b : e r.2.1 ⟶ Q), f = a ≫ r.2.2 ≫ b}

/-- Two morphisms of the linear category `𝒜` are identified by a family `R` of relators when the
relators set their difference to zero, as in `RibbonGraphB.relatorIdeal`. -/
def relatorRel : HomRel 𝒜 :=
  fun P Q f g => f - g ∈ relatorIdeal k e R P Q

/-- A morphism set to zero, composed with any morphism on the left, is set to zero. -/
theorem comp_mem_relatorIdeal {P' P Q : 𝒜} (g : P' ⟶ P) {f : P ⟶ Q}
    (hf : f ∈ relatorIdeal k e R P Q) : g ≫ f ∈ relatorIdeal k e R P' Q := by
  unfold relatorIdeal at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, hr, a, b, rfl⟩ := hf
    exact Submodule.subset_span ⟨r, hr, g ≫ a, b, by rw [Category.assoc]⟩
  | zero =>
    rw [Limits.comp_zero]
    exact Submodule.zero_mem _
  | add f f' _ _ ih ih' =>
    rw [Preadditive.comp_add]
    exact Submodule.add_mem _ ih ih'
  | smul c f _ ih =>
    rw [Linear.comp_smul]
    exact Submodule.smul_mem _ c ih

/-- A morphism set to zero, composed with any morphism on the right, is set to zero. -/
theorem mem_relatorIdeal_comp {P Q Q' : 𝒜} {f : P ⟶ Q} (hf : f ∈ relatorIdeal k e R P Q)
    (g : Q ⟶ Q') : f ≫ g ∈ relatorIdeal k e R P Q' := by
  unfold relatorIdeal at hf ⊢
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, hr, a, b, rfl⟩ := hf
    exact Submodule.subset_span ⟨r, hr, a, b ≫ g, by simp only [Category.assoc]⟩
  | zero =>
    rw [Limits.zero_comp]
    exact Submodule.zero_mem _
  | add f f' _ _ ih ih' =>
    rw [Preadditive.add_comp]
    exact Submodule.add_mem _ ih ih'
  | smul c f _ ih =>
    rw [Linear.smul_comp]
    exact Submodule.smul_mem _ c ih

/-- A relator is set to zero. -/
theorem mem_relatorIdeal {r : Σ X Y : B, (e X ⟶ e Y)} (hr : r ∈ R) :
    r.2.2 ∈ relatorIdeal k e R (e r.1) (e r.2.1) :=
  Submodule.subset_span ⟨r, hr, 𝟙 _, 𝟙 _, by rw [Category.comp_id, Category.id_comp]⟩

/-- The relation `relatorRel k e R` is a congruence on the morphisms of the category. -/
instance relatorRel_congruence : Congruence (relatorRel k e R) where
  equivalence :=
    { refl := fun f => by
        unfold relatorRel
        rw [sub_self]
        exact Submodule.zero_mem _
      symm := fun {f g} h => by
        unfold relatorRel at h ⊢
        rw [← neg_sub]
        exact Submodule.neg_mem _ h
      trans := fun {f g l} h h' => by
        unfold relatorRel at h h' ⊢
        have e' : f - l = (f - g) + (g - l) := by abel
        rw [e']
        exact Submodule.add_mem _ h h' }
  comp_left := by
    intro P Q S f g g' h
    unfold relatorRel at h ⊢
    rw [← Preadditive.comp_sub]
    exact comp_mem_relatorIdeal k e R f h
  comp_right := by
    intro P Q S f f' g h
    unfold relatorRel at h ⊢
    rw [← Preadditive.sub_comp]
    exact mem_relatorIdeal_comp k e R h g

/-- The identification by relators is compatible with sums of morphisms. -/
theorem relatorRel_add {P Q : 𝒜} (f₁ f₂ g₁ g₂ : P ⟶ Q) (h : relatorRel k e R f₁ f₂)
    (h' : relatorRel k e R g₁ g₂) : relatorRel k e R (f₁ + g₁) (f₂ + g₂) := by
  unfold relatorRel at h h' ⊢
  have e' : f₁ + g₁ - (f₂ + g₂) = (f₁ - f₂) + (g₁ - g₂) := by abel
  rw [e']
  exact Submodule.add_mem _ h h'

/-- The identification by relators is compatible with multiples of morphisms. -/
theorem relatorRel_smul (a : k) {P Q : 𝒜} (f₁ f₂ : P ⟶ Q) (h : relatorRel k e R f₁ f₂) :
    relatorRel k e R (a • f₁) (a • f₂) := by
  unfold relatorRel at h ⊢
  rw [← smul_sub]
  exact Submodule.smul_mem _ a h

/-- A linear functor that sends every relator to zero takes the same value on two morphisms that
the relators identify. -/
theorem map_eq_of_relatorRel {𝒟 : Type*} [Category 𝒟] [Preadditive 𝒟] [Linear k 𝒟] (L : 𝒜 ⥤ 𝒟)
    [L.Additive] [L.Linear k] (hR : ∀ r ∈ R, L.map r.2.2 = 0) {P Q : 𝒜} {f g : P ⟶ Q}
    (h : relatorRel k e R f g) : L.map f = L.map g := by
  have key : ∀ {f : P ⟶ Q}, f ∈ relatorIdeal k e R P Q → L.map f = 0 := by
    intro f hf
    unfold relatorIdeal at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨r, hr, a, b, rfl⟩ := hf
      rw [Functor.map_comp, Functor.map_comp, hR r hr, Limits.zero_comp, Limits.comp_zero]
    | zero => exact Functor.map_zero _ _ _
    | add f f' _ _ ih ih' => rw [Functor.map_add, ih, ih', add_zero]
    | smul a f _ ih => rw [Functor.map_smul, ih, smul_zero]
  have e0 := key h
  rw [Functor.map_sub] at e0
  exact sub_eq_zero.1 e0

end RibbonGraphB
