import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Retract

/-!
# Semisimple abelian categories are split

In an abelian category in which every object is a direct sum of simple objects, every object
is projective. Hence every epimorphism has a section and every short exact sequence splits:
its middle term is the direct sum of its ends. The direct sums are finite; no finiteness
of the set of simple objects and no projective covers are assumed.

The file is in Mathlib's terms only: that an object `X` is a direct sum of simple objects is
written out as the existence of a bilimit bicone over a family of simple objects, indexed by
some `Fin n`, with point isomorphic to `X`, which is what
`TensorCat.IsSemisimpleObject X` unfolds to, and the hypothesis `hC` below is what
`TensorCat.IsSemisimple.isSemisimpleObject` gives.

The route: an epimorphism from a direct sum of simple objects onto a simple object is an
isomorphism on one of the summands by Schur's lemma, so it has a section; pulling an
epimorphism back along a morphism from a simple object then shows that simple objects are
projective; direct sums of projective objects are projective.
-/

namespace CategoryTheory.Semisimple

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A morphism out of the point of a bilimit bicone is zero as soon as its restrictions to all
summands are zero. -/
theorem eq_zero_of_bicone_ι_comp {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit)
    {Y : C} (f : b.pt ⟶ Y) (h : ∀ i, b.ι i ≫ f = 0) : f = 0 :=
  hb.isColimit.hom_ext fun ⟨i⟩ => by simpa using h i

omit [Abelian C] in
/-- A coproduct of a family of projective objects is projective. -/
theorem projective_of_cofan {ι : Type w} {S : ι → C} {c : Cofan S} (hc : IsColimit c)
    (hS : ∀ i, Projective (S i)) : Projective c.pt where
  factors {E Y} f e _ := by
    have hfac : ∀ i, ∃ g : S i ⟶ E, g ≫ e = c.inj i ≫ f := fun i =>
      ⟨@Projective.factorThru _ _ _ _ _ (hS i) (c.inj i ≫ f) e _,
        @Projective.factorThru_comp _ _ _ _ _ (hS i) (c.inj i ≫ f) e _⟩
    choose g hg using hfac
    refine ⟨Cofan.IsColimit.desc hc g, Cofan.IsColimit.hom_ext hc _ _ fun i => ?_⟩
    rw [← Category.assoc, Cofan.IsColimit.fac, hg i]

/-- The point of a bilimit bicone over a finite family of projective objects is projective. -/
theorem projective_of_bicone {n : ℕ} {S : Fin n → C} (b : Bicone S) (hb : b.IsBilimit)
    (hS : ∀ i, Projective (S i)) : Projective b.pt :=
  projective_of_cofan (c := b.toCocone) hb.isColimit hS

/-- An epimorphism from a direct sum of simple objects onto a simple object has a section: by
Schur's lemma it restricts to an isomorphism on one of the simple summands. -/
theorem exists_section_of_epi_simple {X Z : C}
    (hX : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))
    [Simple Z] (p : X ⟶ Z) [Epi p] : ∃ s : Z ⟶ X, s ≫ p = 𝟙 Z := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hX
  have hne : ∃ i, c.ι i ≫ e.inv ≫ p ≠ 0 := by
    by_contra hcon
    have h0 : e.inv ≫ p = 0 :=
      eq_zero_of_bicone_ι_comp c hc _ fun i => not_not.mp fun hi => hcon ⟨i, hi⟩
    have h1 : p = 0 := by
      rw [← cancel_epi e.inv, h0, comp_zero]
    have : Epi (0 : X ⟶ Z) := h1 ▸ ‹Epi p›
    exact Simple.not_isZero Z (IsZero.of_epi_zero X Z)
  obtain ⟨i, hi⟩ := hne
  have := hS i
  have : IsIso (c.ι i ≫ e.inv ≫ p) := isIso_of_hom_simple hi
  exact ⟨inv (c.ι i ≫ e.inv ≫ p) ≫ c.ι i ≫ e.inv, by simp⟩

variable (hC : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
  (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt))

include hC

/-- Every simple object of a semisimple abelian category is projective. -/
theorem projective_of_simple (X : C) [Simple X] : Projective X where
  factors {E Y} f e _ := by
    obtain ⟨s, hs⟩ := exists_section_of_epi_simple (hC (pullback e f)) (pullback.snd e f)
    refine ⟨s ≫ pullback.fst e f, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]

/-- Every object of a semisimple abelian category is projective. -/
theorem projective_of_isSemisimple (X : C) : Projective X := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hC X
  have hP : ∀ i, Projective (S i) := fun i => by
    have := hS i
    exact projective_of_simple hC (S i)
  exact Projective.of_iso e.symm (projective_of_bicone c hc hP)

/-- In a semisimple abelian category every epimorphism has a section. -/
theorem exists_section_of_epi {Y Z : C} (p : Y ⟶ Z) [Epi p] :
    ∃ s : Z ⟶ Y, s ≫ p = 𝟙 Z := by
  have := projective_of_isSemisimple hC Z
  exact ⟨Projective.factorThru (𝟙 Z) p, Projective.factorThru_comp _ _⟩

/-- In a semisimple abelian category every short exact sequence splits. -/
theorem nonempty_splitting_of_shortExact (S : ShortComplex C)
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have := hS.epi_g
  obtain ⟨s, hs⟩ := exists_section_of_epi hC S.g
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩

/-- In a semisimple abelian category the middle term of a short exact sequence is isomorphic
to the direct sum of its two ends. -/
theorem nonempty_iso_biprod_of_shortExact (S : ShortComplex C)
    (hS : S.ShortExact) : Nonempty (S.X₂ ≅ S.X₁ ⊞ S.X₃) := by
  obtain ⟨h⟩ := nonempty_splitting_of_shortExact hC S hS
  exact ⟨h.isoBinaryBiproduct⟩

/-- In a semisimple abelian category, a function on objects that is invariant under
isomorphism and additive on binary direct sums is additive on short exact sequences. -/
theorem map_shortExact_of_map_biprod {M : Type*} [Add M] (φ : C → M)
    (hiso : ∀ X Y : C, Nonempty (X ≅ Y) → φ X = φ Y) (hadd : ∀ X Y : C, φ (X ⊞ Y) = φ X + φ Y)
    (S : ShortComplex C) (hS : S.ShortExact) : φ S.X₂ = φ S.X₁ + φ S.X₃ := by
  rw [hiso _ _ (nonempty_iso_biprod_of_shortExact hC S hS), hadd]

end CategoryTheory.Semisimple
