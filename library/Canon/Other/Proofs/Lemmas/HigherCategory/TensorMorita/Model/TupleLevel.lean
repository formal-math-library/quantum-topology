import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleUnit

/-!
# The level diagram of a tupling

A tupling is a level diagram: its spans give the collages, its pairings the products, the pure
cell of the empty tuple the unit, and the comparisons of pure cells determine the constraints.
If the spans at the empty colours are trivial it is one of the Morita 3-category.

## Main results

* `Canon.Tupling.level`: the level diagram;
* `Canon.Tupling.isMoritaLevel_level`: it is a diagram of the Morita 3-category.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

namespace Tupling

variable (M : Tupling B)

/-- The level diagram of a tupling. -/
def level : LevelData k m P where
  collage S := (M.span S).collage
  prod d := M.product d
  one hE := M.point hE
  α d₁ d₂ d₃ d₄ _ _ h := M.α d₁ d₂ d₃ d₄ h
  σ d₁ d₂ _ _ h := M.σ d₁ d₂ h
  υ hE d _ _ h := M.υ hE d h
  α_naturality d₁ d₂ d₃ d₄ _ _ h _ _ f _ _ g _ _ e := M.α_naturality d₁ d₂ d₃ d₄ h f g e
  σ_naturality d₁ d₂ _ _ h _ _ f _ _ g := M.σ_naturality d₁ d₂ h f g
  υ_naturality hE d _ _ h _ _ f := M.υ_naturality hE d h f
  α_comp d₁ d₂ d₃ d₄ _ _ _ h h' := M.α_comp d₁ d₂ d₃ d₄ h h'
  α_unit d₁ d₂ d₃ d₄ i := M.α_unit d₁ d₂ d₃ d₄ i
  σ_comp d₁ d₂ _ _ _ h h' := M.σ_comp d₁ d₂ h h'
  σ_unit d₁ d₂ i := M.σ_unit d₁ d₂ i
  υ_comp hE d _ _ _ h h' := M.υ_comp hE d h h'
  υ_unit hE d i := M.υ_unit hE d i
  α_pentagon a b c d e f g p q r _ _ h := M.α_pentagon a b c d e f g p q r h
  σ_hexagon a b c d e f g p q _ _ h := M.σ_hexagon a b c d e f g p q h
  σ_σ d₁ d₂ _ _ h := M.σ_σ d₁ d₂ h
  α_υ hE a b c _ _ h := M.α_υ hE a b c h

/-- In the trivial span the pure cell has only scalar endomorphisms and generates under sums. -/
theorem isUnitCollage_of_trivial {S : Fin m → Bool} (hS : IsColourEmpty S) (X : CollageSpan B S)
    (hX : X = CollageSpan.trivial B hS) (i j : P) (h : i ≤ j) (x : TupleCell B S i j h) :
    Function.Bijective (fun c : k ↦ c • 𝟙 ((X.pure i j h).obj x)) ∧
      ∀ Y : X.collage.Cell i j h, ∃ (r : ℕ) (ι : Fin r → ((X.pure i j h).obj x ⟶ Y))
        (π : Fin r → (Y ⟶ (X.pure i j h).obj x)), ∑ s, π s ≫ ι s = 𝟙 Y := by
  subst hX
  refine ⟨UnitVect.bijective_smul_id, fun Y ↦ ?_⟩
  obtain ⟨n, f, g, e⟩ := UnitVect.exists_sum_unit Y
  exact ⟨n, g, f, e⟩

/-- A tupling with trivial spans at the empty colours gives a diagram of the Morita 3-category. -/
theorem isMoritaLevel_level
    (hU : ∀ S (hS : IsColourEmpty S), M.span S = CollageSpan.trivial B hS) :
    M.level.IsMoritaLevel where
  isMoritaDiagram S := (M.span S).isMoritaDiagram
  isDeligneProduct d i j h := (M.pairing d).isDeligneProduct i j h
  isUnitCollage {S} hS i j h := isUnitCollage_of_trivial hS _ (hU S hS) i j h _

end Tupling

end Canon

end
