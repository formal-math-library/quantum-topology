import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.ShortShapes
import Canon.Lemmas.Supplements.PresentableMorita.Duals.EndsTransfer
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyRealisations
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RestrictedBimodules

/-!
# Restriction of composite algebras

A composite algebra whose shape is an arrow in the last direction is a bimodule. It can be
restricted along maps of the two algebras at its ends.

## Main results

* `Supplements.exists_cartesian_lift_isComposite`
* `Supplements.PointedMorita.isCartesianFibration_ends`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

namespace Supplements

variable {n : ℕ}

/-- The two ends of the shapes `([1], …, [1], [k])` are convex. -/
theorem ordConnected_range_lastShape_map {b : SimplexCategory} (f : ⦋0⦌ ⟶ b) (i : Fin n) :
    (Set.range ((lastShape n).map f i)).OrdConnected := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) : (Set.range (G.map f)).OrdConnected := by
    obtain rfl | rfl := hG
    · refine ⟨?_⟩
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
      obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
      exact ⟨x, le_antisymm hz.1 hz.2⟩
    · convert Set.ordConnected_univ
      exact Set.range_eq_univ.2 fun x => ⟨x, rfl⟩
  exact key _ (lastShape_comp_eval i)

/-- The shape `([1], …, [1])` has nothing to compose. -/
theorem len_lastShape_obj_one_le (i : Fin n) : ((lastShape n).obj ⦋1⦌ i).len ≤ 1 := by
  have key (G : SimplexCategory ⥤ SimplexCategory)
      (hG : G = 𝟭 _ ∨ G = (Functor.const _).obj ⦋1⦌) : (G.obj ⦋1⦌).len ≤ 1 := by
    obtain rfl | rfl := hG <;> exact le_rfl
  exact key _ (lastShape_comp_eval i)

/-- The two ends of the shape `([1], …, [1])` are disjoint in the last direction. -/
theorem exists_lastShape_map_δ_ne (hn : 1 ≤ n) : ∃ i : Fin n, ∀ x y,
    (lastShape n).map (SimplexCategory.δ (1 : Fin 2)) i x ≠
      (lastShape n).map (SimplexCategory.δ (0 : Fin 2)) i y := by
  have h₀ : lastShape n ⋙ Pi.eval (fun _ => SimplexCategory) ⟨n - 1, by omega⟩ = 𝟭 _ := by
    rw [lastShape, Functor.pi'_eval]
    exact if_neg (by simp; omega)
  have key (G : SimplexCategory ⥤ SimplexCategory) (hG : G = 𝟭 _) (x y) :
      G.map (SimplexCategory.δ (1 : Fin 2)) x ≠ G.map (SimplexCategory.δ (0 : Fin 2)) y := by
    subst hG
    have h (x y : Fin 1) : SimplexCategory.δ (1 : Fin 2) x ≠ SimplexCategory.δ (0 : Fin 2) y := by
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
      decide
    exact h x y
  exact ⟨_, key _ h₀⟩

section Ends

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} (h : PredStable p (DeltaAlg.IsComposite p))
  (hp : IsDeltaMonoidal n p)
  (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r) (hn : 1 ≤ n)

include hp hgood hn

/-- **Maps into the ends of a bimodule lift** to a Cartesian map that is invertible at the letters
over neither end. -/
theorem exists_cartesian_lift_isComposite
    (y : (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) _⦋0⦌)
    (e : ((predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋0⦌) : SSet.{u}) ⊗
      (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋0⦌) : SSet.{u})) _⦋1⦌)
    (he : ((predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋0⦌) : SSet.{u}) ⊗
      (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋0⦌) : SSet.{u})).δ 0 e =
        (CartesianMonoidalCategory.lift
          (restrAlg h ((lastShape n).map (SimplexCategory.δ (1 : Fin 2))))
          (restrAlg h ((lastShape n).map (SimplexCategory.δ (0 : Fin 2))))).app _ y) :
    ∃ e' : (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}) _⦋1⦌,
      (predAlg p (DeltaAlg.IsComposite p) ((lastShape n).obj ⦋1⦌) : SSet.{u}).δ 0 e' = y ∧
      (CartesianMonoidalCategory.lift
        (restrAlg h ((lastShape n).map (SimplexCategory.δ (1 : Fin 2))))
        (restrAlg h ((lastShape n).map (SimplexCategory.δ (0 : Fin 2))))).app _ e' = e ∧
      SSet.IsCartesianEdge (CartesianMonoidalCategory.lift
        (restrAlg h ((lastShape n).map (SimplexCategory.δ (1 : Fin 2))))
        (restrAlg h ((lastShape n).map (SimplexCategory.δ (0 : Fin 2))))) e' ∧
      ∀ c : DeltaN.corolla.{u} n ⟶ DeltaN.of ((lastShape n).obj ⦋1⦌),
        (∀ (i : Fin 2) (c' : DeltaN.corolla.{u} n ⟶ DeltaN.of ((lastShape n).obj ⦋0⦌)),
          c' ≫ (DeltaN.lift.{u} n).map ((lastShape n).map (SimplexCategory.δ i)) ≠ c) →
        C.IsInvertibleEdge ((evalVertex C (nerveEquiv.symm (op (Over.mk c)))).app _ e'.1) := by
  obtain ⟨k, hk⟩ := exists_lastShape_map_δ_ne hn
  obtain ⟨e', hy, hee, hc, hi⟩ := exists_cartesian_lift_restrAlg (mono_lastShape_map _)
    (mono_lastShape_map _) (ordConnected_range_lastShape_map _) (ordConnected_range_lastShape_map _)
    (fun _ _ h => h.2.2.1) h hp (fun _ hM =>
      (Checks.MoritaMapping.isComposite_iff_of_le_one hp hgood len_lastShape_obj_one_le).2 hM) hk
    y e he
  refine ⟨e', hy, hee, hc, fun c hc => hi c ?_⟩
  rintro (⟨l, hl⟩ | ⟨l, hl⟩)
  exacts [hc 1 l hl, hc 0 l hl]

/-- Composite algebras are a Cartesian fibration over the pairs of algebras at their ends. -/
theorem isCartesianFibration_ends_restrAlgFunctor :
    IsCartesianFibration (segalFamilyEnds ((lastShape n).op ⋙ restrAlgFunctor h)) := by
  obtain ⟨k, hk⟩ := exists_lastShape_map_δ_ne hn
  exact isCartesianFibration_lift_restrAlg (mono_lastShape_map _) (mono_lastShape_map _)
    (ordConnected_range_lastShape_map _) (ordConnected_range_lastShape_map _)
    (fun _ _ h => h.2.2.1) h hp (fun _ hM =>
      (Checks.MoritaMapping.isComposite_iff_of_le_one hp hgood len_lastShape_obj_one_le).2 hM) hk

end Ends

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V}

/-- **Restriction along maps of algebras**: the map from composite algebras of the shapes
`([1], …, [1], [1])` to their two ends is a Cartesian fibration. -/
theorem PointedMorita.isCartesianFibration_ends (P : PointedMorita q w n) (h : IsPointing q w)
    (hn : 1 ≤ n) : IsCartesianFibration (segalFamilyEnds (lastFamily (P.plain.obj (1 : ℕ)))) :=
  have ⟨_, β, _⟩ := P.exists_family_iso h hn (1 : ℕ)
  have ⟨hp, hgood⟩ := hasGoodRelativeTensorProducts_deltaPower h.isSymmetricMonoidal
    h.hasGoodRelativeTensorProducts n
  isCartesianFibration_ends_of_iso β (isCartesianFibration_ends_restrAlgFunctor _ hp hgood hn)

end Supplements

end
