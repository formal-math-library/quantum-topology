import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearMaps

/-!
# The groups of maps on the linear stack of a braid word

## Main results

* `WebsterWilliamson.exists_linearStack_equiv`: the groups are modules of polynomials.
* `WebsterWilliamson.map_regularFrobenius_eq_smul`: the Frobenius automorphism acts on the groups of
  each degree by a scalar.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime]
  [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The groups of the linear stack of a braid word: the maps from the functions on the zeros of the
coordinates in `J` to the constant sheaf on the zeros of those in `I`. -/
theorem exists_linearStack_equiv :
    ∃ e : ∀ (J : Finset (Coordinate w)) (I : Finset (Fin w.length)) (a : ℤ),
        Maps ℤ_[ℓ] K
          ((regularFunctor F ℓ (linearStack.coordinate (coordinateExponent (w := w)) ∅ k)).obj J)
          ((constantFunctor F ℓ (fun i ↦ linearStack.coordinate (coordinateExponent (w := w)) ∅ k
            (.inr i)) 0 ⋙ singleFunctor _ 0).obj I) a ≃ₗ[K]
        evenPolynomials (Fin (w.length + 1) × Fin n) K (a - 2 * (J \ I.map .inr).card),
      (∀ {J J' : Finset (Coordinate w)} (h : J ≤ J') I a x,
        (e J I a (Maps.map ((regularFunctor F ℓ (linearStack.coordinate coordinateExponent ∅ k)).map
          (homOfLE h)) (𝟙 _) a x)).1 =
            (∏ j ∈ (J' \ J) \ I.map .inr, coordinateCharacter K j) * (e J' I a x).1) ∧
      ∀ J {I I' : Finset (Fin w.length)} (h : I ≤ I') a x,
        (e J I' a (Maps.map (𝟙 _) ((constantFunctor F ℓ (fun i ↦
          linearStack.coordinate coordinateExponent ∅ k (.inr i)) 0 ⋙ singleFunctor _ 0).map
            (homOfLE h)) a x)).1 =
          (∏ i ∈ I' \ I with .inr i ∈ J, character K i) * (e J I a x).1 := by
  have h : (fun j : Coordinate w ↦ linearForm K (coordinateExponent j)) = coordinateCharacter K :=
    funext fun j ↦ (coordinateCharacter_eq_sum K j).symm
  obtain ⟨e, h₁, h₂⟩ := linearStack.exists_maps_equiv (ι := Coordinate w) (F := F) (ℓ := ℓ) K
    (f := .inr) (d := fun i ↦ linearStack.coordinate coordinateExponent ∅ k (.inr i)) rfl 0
  refine ⟨e, fun {J J'} hJ I a x ↦ (h₁ hJ I a x).trans ?_, fun J I I' hI a x ↦
    (h₂ J hI a x).trans ?_⟩
  · rw [h]
  · have (i : Fin w.length) : linearForm K (coordinateExponent (.inr i)) = character K i :=
      congrFun h (.inr i)
    simp_rw [← this]
    rfl

/-- The Frobenius automorphism acts on the groups of each degree by a scalar. -/
theorem map_regularFrobenius_eq_smul (J I a) (x : Maps ℤ_[ℓ] K
    ((regularFunctor F ℓ (linearStack.coordinate (coordinateExponent (w := w)) ∅ k)).obj J)
      ((constantFunctor F ℓ (fun i ↦ linearStack.coordinate (coordinateExponent (w := w)) ∅ k
        (.inr i)) 0 ⋙ singleFunctor _ 0).obj I) a) :
    Maps.map ((regularFrobenius F ℓ (linearStack.coordinate coordinateExponent ∅ k)).app J) (𝟙 _) a
      x = degreeScalar K (Nat.card k) a • x :=
  linearStack.map_regularFrobenius_eq_smul (ι := Coordinate w) K (f := .inr) rfl J I a x

end WebsterWilliamson
