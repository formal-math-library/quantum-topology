/-
Shifts for the generic simple objects of a graded category.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.TwoSided
import Canon.RelativeModular.Grading
import Canon.RelativeModular.SmallSet

/-!
# Shifts in a graded pivotal category

Let a pivotal category be graded by an abelian group, semisimple in the degrees outside a set `X`,
and let `A` be a family of simple objects among which a non-zero map is an isomorphism and into
which the objects of generic degree split.  If for all degrees `h` and all members `V` some member
`V₁` of a degree `g` has `h + g ∉ X` and `V₁ᘁ ⊗ V ≠ 0`, then `A` has shifts
(`ModifiedTrace.hasShifts_of_grading`): `V` is a retract of `V₁ ⊗ (V₁ᘁ ⊗ V)`.
-/

open CategoryTheory MonoidalCategory

universe w₁ w v u

namespace ModifiedTrace

open PivotalCategoryB RelativeModular

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C]

attribute [local instance] leftDualPairing

variable [MonoidalPreadditive C]

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalCategory C] in
/-- A non-zero map from a sum of members to a member splits, when non-zero maps between members
are isomorphisms. -/
theorem exists_section_of_splitsThrough {A : ObjectProperty C}
    (hschur : ∀ {V W : C}, A V → A W → ∀ f : V ⟶ W, f ≠ 0 → IsIso f) {P V : C}
    (hP : SplitsThrough A P) (hV : A V) (p : P ⟶ V) (hp : p ≠ 0) :
    ∃ i : V ⟶ P, i ≫ p = 𝟙 V := by
  obtain ⟨n, T, a, b, hT, hab⟩ := hP
  obtain ⟨j, hj⟩ : ∃ j, b j ≫ p ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    refine hp ?_
    calc p = (∑ j, a j ≫ b j) ≫ p := by rw [hab, Category.id_comp]
      _ = 0 := by simp [Preadditive.sum_comp, hc]
  have := hschur (hT j) hV _ hj
  exact ⟨inv (b j ≫ p) ≫ b j, by simp⟩

/-- If `Uᘁ ⊗ V` is not zero, the evaluation `U ⊗ (Uᘁ ⊗ V) ⟶ V` is not zero. -/
theorem evaluation_whiskerRight_ne_zero {U V : C} (h : 𝟙 ((Uᘁ : C) ⊗ V) ≠ 0) :
    (α_ U (Uᘁ : C) V).inv ≫ ε_ (Uᘁ : C) U ▷ V ≫ (λ_ V).hom ≠ 0 := by
  intro h0
  refine h ?_
  calc 𝟙 ((Uᘁ : C) ⊗ V)
      = 𝟙 _ ⊗≫ (η_ (Uᘁ : C) U ▷ (Uᘁ : C) ⊗≫ (Uᘁ : C) ◁ ε_ (Uᘁ : C) U) ▷ V ⊗≫ 𝟙 _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ η_ (Uᘁ : C) U ▷ ((Uᘁ : C) ⊗ V) ⊗≫
          (Uᘁ : C) ◁ ((α_ U (Uᘁ : C) V).inv ≫ ε_ (Uᘁ : C) U ▷ V ≫ (λ_ V).hom) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 0 := by simp [h0, monoidalComp]

variable {G : Type w₁} [AddCommGroup G]

/-- A family of simples of generic degree in a graded category has shifts. -/
theorem hasShifts_of_grading {A : ObjectProperty C} {𝒞 : G → ObjectProperty C} {X : Set G}
    (hgr : IsGrading 𝒞)
    (hdec : ∀ W : C, ∃ (n : ℕ) (g : Fin n → G) (Q : Fin n → C) (a : ∀ l, W ⟶ Q l)
      (b : ∀ l, Q l ⟶ W), ∑ l, a l ≫ b l = 𝟙 W ∧ ∀ l, 𝒞 (g l) (Q l))
    (hdeg : ∀ {V : C}, A V → ∃ g, g ∉ X ∧ 𝒞 g V)
    (hss : ∀ {g : G} {P : C}, g ∉ X → 𝒞 g P → SplitsThrough A P)
    (hschur : ∀ {V W : C}, A V → A W → ∀ f : V ⟶ W, f ≠ 0 → IsIso f)
    (habund : ∀ (h : G) {V : C}, A V →
      ∃ (g : G) (V₁ : C), h + g ∉ X ∧ 𝒞 g V₁ ∧ A V₁ ∧ 𝟙 ((V₁ᘁ : C) ⊗ V) ≠ 0) :
    HasShifts A := by
  intro W V hV
  obtain ⟨n, δ, Q, a, b, hab, hQ⟩ := hdec W
  refine ⟨n, Q, a, b, hab, fun l => ?_⟩
  obtain ⟨g, V₁, hgen, hg, h₁, hne⟩ := habund (δ l) hV
  obtain ⟨v, hv, hvV⟩ := hdeg hV
  have hmem : 𝒞 v (V₁ ⊗ ((V₁ᘁ : C) ⊗ V)) := by
    have := hgr.tensor_mem hg (hgr.tensor_mem (hgr.rightDual_mem hg) hvV)
    simpa using this
  obtain ⟨i, hi⟩ := exists_section_of_splitsThrough hschur (hss hv hmem) hV _
    (evaluation_whiskerRight_ne_zero hne)
  exact ⟨V₁, _, h₁, hss hgen (hgr.tensor_mem (hQ l) hg), ⟨⟨i, _, hi⟩⟩⟩

end ModifiedTrace
