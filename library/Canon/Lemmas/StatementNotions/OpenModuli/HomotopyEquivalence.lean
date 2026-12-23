/-
Homotopy equivalence of categories with quasi-isomorphisms is an equivalence relation.
-/
import Canon.ChainFactorization.HomotopyEquivalence

/-!
# Composition of homotopy equivalences

Functors that are inverse to each other up to natural quasi-isomorphisms compose, so homotopy
equivalences of categories with quasi-isomorphisms can be joined to zigzags.

## Main results

* `StatementNotions.OpenModuli.IsHomotopyEquivalent.symm`,
  `StatementNotions.OpenModuli.IsHomotopyEquivalent.trans`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace StatementNotions.OpenModuli

open CategoryTheory ChainFactorization

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {E : Type u₃}
  [Category.{v₃} E] {W₁ : MorphismProperty C} {W₂ : MorphismProperty D} {W₃ : MorphismProperty E}

/-- Quasi-isomorphic functors stay so between exact functors. -/
theorem quasiIsomorphic_whisker {F G : D ⥤ D} (h : Functor.QuasiIsomorphic W₂ W₂ F G)
    {H : C ⥤ D} (hH : H.IsHomotopical W₁ W₂) {K : D ⥤ E} (hK : K.IsHomotopical W₂ W₃) :
    Functor.QuasiIsomorphic W₁ W₃ (H ⋙ F ⋙ K) (H ⋙ G ⋙ K) := by
  induction h with
  | rel F G h =>
    obtain ⟨hF, hG, α, hα⟩ := h
    exact .rel _ _ ⟨fun _ _ _ hφ => hK _ (hF _ (hH _ hφ)), fun _ _ _ hφ => hK _ (hG _ (hH _ hφ)),
      H.whiskerLeft (Functor.whiskerRight α K), fun X => hK _ (hα (H.obj X))⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A homotopy equivalence can be reversed. -/
theorem AreHomotopyInverse.symm {F : C ⥤ D} {G : D ⥤ C} (h : AreHomotopyInverse W₁ W₂ F G) :
    AreHomotopyInverse W₂ W₁ G F :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Homotopy equivalences compose. -/
theorem AreHomotopyInverse.comp {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D}
    (h : AreHomotopyInverse W₁ W₂ F G) (h' : AreHomotopyInverse W₂ W₃ F' G') :
    AreHomotopyInverse W₁ W₃ (F ⋙ F') (G' ⋙ G) :=
  ⟨fun _ _ _ hφ => h'.1 _ (h.1 _ hφ), fun _ _ _ hφ => h.2.1 _ (h'.2.1 _ hφ),
    (quasiIsomorphic_whisker h.2.2.1 h'.2.1 h'.1).trans _ _ _ h'.2.2.1,
    (quasiIsomorphic_whisker h'.2.2.2 h.1 h.2.1).trans _ _ _ h.2.2.2⟩

/-- Homotopy equivalence is symmetric. -/
theorem IsHomotopyEquivalent.symm (h : IsHomotopyEquivalent W₁ W₂) : IsHomotopyEquivalent W₂ W₁ :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, AreHomotopyInverse.symm h⟩

/-- Homotopy equivalence is transitive. -/
theorem IsHomotopyEquivalent.trans (h : IsHomotopyEquivalent W₁ W₂)
    (h' : IsHomotopyEquivalent W₂ W₃) : IsHomotopyEquivalent W₁ W₃ :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨_, _, AreHomotopyInverse.comp h h'⟩

end StatementNotions.OpenModuli
