import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingConjugate

/-!
# 1-morphisms without loops of pastings

A 1-morphism of a presented bicategory has no loops of a class of generators when the identity is
its only pasting of the class to itself. This is kept by pasted isomorphisms and by composing with
pasted equivalences, and 2-morphisms between such 1-morphisms that are conjugate are equal.

## Main definitions

* `SymmetricMonoidalPresentation.Free.HasNoLoops`.

## Main results

* `HasNoLoops.eq_of_isConjugate`, `HasNoLoops.of_iso`, `HasNoLoops.comp_left`.
* `IsConjugate.comp`: composites of conjugates across a 1-morphism without loops.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P} {a b c : Free P}

variable (p) in
/-- The identity is the only pasting of the class from the 1-morphism to itself. -/
def HasNoLoops (f : a ⟶ b) : Prop :=
  ∀ θ : f ⟶ f, IsPastingOf p θ → θ = 𝟙 f

/-- Conjugate 2-morphisms between 1-morphisms without loops are equal. -/
theorem HasNoLoops.eq_of_isConjugate {f g : a ⟶ b} (hf : HasNoLoops p f) (hg : HasNoLoops p g)
    {η η' : f ⟶ g} (h : IsConjugate p η η') : η = η' := by
  obtain ⟨i, j, hi, hj, e⟩ := h
  rwa [hf _ hi.hom, hg _ hj.hom, Category.comp_id, Category.id_comp] at e

/-- A 1-morphism isomorphic by pastings to one without loops has none. -/
theorem HasNoLoops.of_iso {f g : a ⟶ b} (hg : HasNoLoops p g) {i : f ≅ g}
    (hi : IsPastingIso p i) : HasNoLoops p f := fun θ hθ => by
  have h := hg _ (hi.inv.comp (hθ.comp hi.hom))
  rwa [← cancel_epi i.inv, ← cancel_mono i.hom, Category.comp_id, Iso.inv_hom_id, Category.assoc]

/-- A 1-morphism with the class of one without loops has none. -/
theorem HasNoLoops.of_cls {f g : a ⟶ b} (hg : HasNoLoops p g)
    (h : classOf p f = classOf p g) : HasNoLoops p f := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls h
  exact hg.of_iso hi

/-- Composites of conjugates are conjugate when the middle 1-morphism has no loops. -/
theorem IsConjugate.comp {f g k f' g' k' : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ k} {η' : f' ⟶ g'}
    {θ' : g' ⟶ k'} (hg : HasNoLoops p g') (hη : IsConjugate p η η')
    (hθ : IsConjugate p θ θ') : IsConjugate p (η ≫ θ) (η' ≫ θ') := by
  obtain ⟨i, j, hi, hj, e⟩ := hη
  obtain ⟨i', j', hi', hj', e'⟩ := hθ
  have h : i'.hom = j.hom := by
    have := hg _ (hj.inv.comp hi'.hom)
    rw [← cancel_epi j.inv, this, Iso.inv_hom_id]
  refine ⟨i, j', hi, hj', ?_⟩
  rw [Category.assoc, e', h, reassoc_of% e]

/-- Composing on the left with a pasted equivalence keeps the lack of loops. -/
theorem HasNoLoops.comp_left {k : a ⟶ b} {k' : b ⟶ a} (i : k ≫ k' ≅ 𝟙 a)
    {j : k' ≫ k ≅ 𝟙 b} (hj : IsPastingIso p j) {g : b ⟶ c} (hg : HasNoLoops p g) :
    HasNoLoops p (k ≫ g) := fun θ hθ => by
  have h : HasNoLoops p (k' ≫ k ≫ g) :=
    hg.of_iso ((isPastingIso_cohIso (.compAssoc k' k g)).trans
      ((hj.whiskerRight g).trans (isPastingIso_cohIso (.idComp g))))
  exact whiskerLeft_injective_of_iso i
    ((h _ (hθ.whiskerLeft k')).trans (Bicategory.whiskerLeft_id k' (k ≫ g)).symm)

/-- A 1-morphism has no loops if an operation injective on its 2-endomorphisms takes pastings to
loops of one without. -/
theorem HasNoLoops.of_injective {f : a ⟶ b} {a' b' : Free P} {g : a' ⟶ b'} (hg : HasNoLoops p g)
    (F : (f ⟶ f) → (g ⟶ g)) (hF : Function.Injective F) (h₁ : F (𝟙 f) = 𝟙 g)
    (hp : ∀ θ, IsPastingOf p θ → IsPastingOf p (F θ)) : HasNoLoops p f :=
  fun θ hθ => hF ((hg _ (hp θ hθ)).trans h₁.symm)

end Canon.SymmetricMonoidalPresentation.Free
