import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Retract

/-!
# The complex that corepresents a complex of functors

Let `F p` be additive functors with differentials `d : F p ⟶ F (p + 1)`, written as groups
depending on an object, and let `P p` corepresent `F p`.  By Yoneda the `P p` form a chain complex
the maps out of which are the complex `F`.  A natural retract of a corepresented functor is
corepresented by a retract.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.exists_equiv_of_retract`: retracts of corepresented functors.
* `SatakeTheory.CoarseFunctor.Spencer.yonedaComplex`: the chain complex.
* `SatakeTheory.CoarseFunctor.Spencer.equiv_yonedaComplex_d`: maps out of it.
-/

universe w v u

open CategoryTheory Category

namespace SatakeTheory.CoarseFunctor.Spencer

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **A natural retract of a corepresented functor is corepresented by a retract.** -/
theorem exists_equiv_of_retract [IsIdempotentComplete C] {F : C → Type w}
    [∀ K, AddCommGroup (F K)] {P : C} (i : ∀ K, F K →+ (P ⟶ K)) (π : ∀ K, (P ⟶ K) →+ F K)
    (hπ : ∀ K x, π K (i K x) = x)
    (hi : ∀ {K K' : C} (f : P ⟶ K) (g : K ⟶ K'), i K' (π K' (f ≫ g)) = i K (π K f) ≫ g) :
    ∃ (Q : C) (r : Retract Q P) (e : ∀ K, (Q ⟶ K) ≃+ F K), ∀ K f, e K f = π K (r.r ≫ f) := by
  have h (K : C) (f : P ⟶ K) : i K (π K f) = i P (π P (𝟙 P)) ≫ f := by
    rw [← hi, id_comp]
  obtain ⟨Q, j, q, hjq, hqj⟩ := IsIdempotentComplete.idempotents_split P (i P (π P (𝟙 P)))
    (by rw [← h, hπ])
  refine ⟨Q, ⟨j, q, hjq⟩, fun K =>
    { toFun := fun f => π K (q ≫ f)
      invFun := fun x => j ≫ i K x
      left_inv := fun f => by
        change j ≫ i K (π K (q ≫ f)) = f
        rw [h, ← hqj, assoc, reassoc_of% hjq, reassoc_of% hjq]
      right_inv := fun x => by
        change π K (q ≫ j ≫ i K x) = x
        rw [reassoc_of% hqj, ← h, hπ, hπ]
      map_add' := fun f g => by rw [Preadditive.comp_add, map_add] }, fun K f => rfl⟩

variable {F : ℕ → C → Type w} [∀ p K, AddCommGroup (F p K)] (d : ∀ p K, F p K →+ F (p + 1) K)
  (hdd : ∀ p K x, d (p + 1) K (d p K x) = 0) {P : ℕ → C} (e : ∀ p K, (P p ⟶ K) ≃+ F p K)
  (hd : ∀ p {K K' : C} (f : P p ⟶ K) (g : K ⟶ K'),
    (e (p + 1) K').symm (d p K' (e p K' (f ≫ g))) = (e (p + 1) K).symm (d p K (e p K f)) ≫ g)

/-- The chain complex of corepresenting objects. -/
def yonedaComplex : ChainComplex C ℕ :=
  ChainComplex.of P (fun p => (e (p + 1) (P p)).symm (d p _ (e p _ (𝟙 _)))) fun p => by
    rw [← hd (p + 1), id_comp, AddEquiv.apply_symm_apply, hdd, map_zero]

/-- Composition with the differential of the complex is the differential of the functors. -/
theorem equiv_yonedaComplex_d (p : ℕ) {K : C} (f : P p ⟶ K) :
    e (p + 1) K ((yonedaComplex d hdd e hd).d (p + 1) p ≫ f) = d p K (e p K f) := by
  rw [← AddEquiv.eq_symm_apply]
  have h := hd p (𝟙 _) f
  rw [id_comp] at h
  rw [h]
  exact congrArg (· ≫ f)
    (ChainComplex.of_d P (fun p => (e (p + 1) (P p)).symm (d p _ (e p _ (𝟙 _)))) p)

end SatakeTheory.CoarseFunctor.Spencer
