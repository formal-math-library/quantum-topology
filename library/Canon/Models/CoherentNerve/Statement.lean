import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory Simplicial

/-- The statement of HTT Proposition 1.1.5.10, in universes `v, u`: the simplicial nerve of a
simplicial category whose mapping spaces are Kan complexes is a quasi-category. -/
def CordierPorter : Prop :=
  ∀ (C : Type u) [Category.{v} C] [SimplicialCategory C],
    (∀ X Y : C, SSet.KanComplex (sHom X Y)) → (SimplicialNerve C).Quasicategory

/-- The inner-horn form of HTT 1.1.5.10 for one horn `Λ[n, i]`: every map from an inner horn to
the simplicial nerve extends to `Δ[n]`. -/
def CordierPorterHorn (n : ℕ) (i : Fin (n + 1)) : Prop :=
  ∀ (C : Type u) [Category.{v} C] [SimplicialCategory C],
    (∀ X Y : C, SSet.KanComplex (sHom X Y)) → 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{max u v}) ⟶ SimplicialNerve C,
        ∃ σ : Δ[n] ⟶ SimplicialNerve C, σ₀ = Λ[n, i].ι ≫ σ

/-- The full statement follows from its inner-horn form in every dimension. -/
theorem cordierPorter_of_horn (h : ∀ n i, CordierPorterHorn.{v, u} n i) :
    CordierPorter.{v, u} := by
  intro C _ _ hC
  refine ⟨fun {n} {i} σ₀ h0 hn => ?_⟩
  exact h (n + 2) i C hC h0 hn σ₀
end Canon.Models.CoherentNerve
