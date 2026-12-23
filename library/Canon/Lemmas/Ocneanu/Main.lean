/-
Ocneanu rigidity: absence of deformations and finiteness.
-/
import Canon.Lemmas.Ocneanu.DeformationGauge
import Canon.Lemmas.Ocneanu.Rigidity
import Canon.Lemmas.Ocneanu.Finiteness
import Canon.Lemmas.Ocneanu.Transport
import Canon.Lemmas.Ocneanu.FusionData

/-!
# Ocneanu rigidity

* `TensorCat.Ocneanu.isEquivalent_trivial`: every formal deformation of a multifusion category
  over an algebraically closed field of characteristic zero is equivalent to the trivial one.
* `TensorCat.Ocneanu.exists_bound`: for a ring `R` with a basis `b` there is a bound `N` such
  that among `N + 1` multifusion categories whose Grothendieck rings are identified with `R`,
  the classes of simple objects going onto `b`, two are tensor equivalent.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u x y

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- **Absence of deformations.**  Every formal deformation of a multifusion category over an
algebraically closed field of characteristic zero is equivalent to the trivial one. -/
theorem isEquivalent_trivial (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [IsMultifusion k C] (D : FormalDeformation C) :
    D.IsEquivalent (FormalDeformation.trivial C) :=
  FormalDeformation.isEquivalent_trivial_of_key
    (fun c hc => exists_gauge_of_isCocycle k c hc) D

/-- **Finiteness.**  For a ring `R` with a basis `b` there is a bound `N` such that among any
`N + 1` multifusion categories, each with an isomorphism of its Grothendieck ring onto `R`
carrying the classes of simple objects onto `b`, two are tensor equivalent. -/
theorem exists_bound {ι : Type y} {R : Type x} [Ring R] (b : Module.Basis ι ℤ R) :
    ∃ N : ℕ, ∀ (D : Fin (N + 1) → Type u) [∀ i, Category.{v} (D i)]
      [∀ i, Preadditive (D i)] [∀ i, Linear k (D i)] [∀ i, MonoidalCategory (D i)]
      [∀ i, IsMultifusion k (D i)],
      (∀ i, ∃ e : GrothendieckRing (D i) ≃+* R,
        e '' GrothendieckRing.simpleClasses (D i) = Set.range b) →
      ∃ i j, i ≠ j ∧ IsTensorEquivalent k (D i) (D j) := by
  classical
  by_cases h : ∃ (C : Type u) (_ : Category.{v} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C) (_ : IsMultifusion k C) (e : GrothendieckRing C ≃+* R),
      e '' GrothendieckRing.simpleClasses C = Set.range b
  · -- a reference category `C`; all others are `C` with other constraints
    obtain ⟨C, _, _, _, _, _, e, he⟩ := h
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    obtain ⟨s, hs⟩ := exists_finset_constraint k C
    refine ⟨s.card, fun D _ _ _ _ _ hD => ?_⟩
    have key : ∀ i, ∃ y : s, IsTensorEquivalent k (D i) (Twisted (y : Constraint C)) := by
      intro i
      obtain ⟨e', he'⟩ := hD i
      obtain ⟨σ, hσ, hunit⟩ :=
        GrothendieckRing.exists_simpleClass_equiv_of_basis (k := k) b e he e' he'
      obtain ⟨x, hx⟩ := exists_constraint_of_simpleClass_equiv k σ hσ hunit
      obtain ⟨y, hy, hxy⟩ := hs x hx.isMultifusion
      exact ⟨⟨y, hy⟩, hx.trans hxy⟩
    choose g hg using key
    obtain ⟨i, j, hij, hgij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    exact ⟨i, j, hij, (hg i).trans (hgij ▸ (hg j).symm)⟩
  · -- no multifusion category has this Grothendieck ring with this basis
    refine ⟨0, fun D _ _ _ _ _ hD => ?_⟩
    obtain ⟨e, he⟩ := hD 0
    exact absurd ⟨D 0, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      e, he⟩ h

end TensorCat.Ocneanu
