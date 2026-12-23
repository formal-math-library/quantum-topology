import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorCalculus

/-!
# Pointwise tensor products with a unit

The pointwise tensor product of a unit and a functor to a symmetric monoidal infinity-category is
equivalent to the functor.

## Main results

* `SatakeTheory.IsPointwiseTensorOf.areNaturallyEquivalent_of_unit_left`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace SatakeTheory

variable {K E : SSet.{u}} {q : E ⟶ NFin.{u}} {a : Fin 2 → (K ⟶ (underlying q : SSet.{u}))}
  {x : K ⟶ E} {r : Fin 2 → (K ⊗ Δ[1] ⟶ E)} {b : K ⟶ (underlying q : SSet.{u})} {t : K ⊗ Δ[1] ⟶ E}

/-- **The pointwise tensor product with a unit** on the left is the other factor. -/
theorem IsPointwiseTensorOf.areNaturallyEquivalent_of_unit_left
    (h : IsPointwiseTensorOf q a x r b t) (hq : IsSymmetricMonoidal q)
    {z : (underlying q : SSet.{u}) _⦋0⦌} (hz : IsUnitVertex q z.1)
    (ha : AreNaturallyEquivalent (a 0) (SSet.const z)) : AreNaturallyEquivalent b (a 1) := by
  have hp := hq.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨y, rfl, hy⟩ := exists_isTransport_of_isTupleOf h.1
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (NFin.fold.{u} 2)
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (NFin.rho.{u} 2 i)
  have key : ∀ {f : SSet.Edge (NFin.pt.{u} 2) (NFin.pt.{u} 1)}
      {H : (fibre q (NFin.pt 2) : SSet.{u}) ⟶ fibre q (NFin.pt 1)} (_ : IsAssociatedFunctor q f H)
      {c : K ⟶ (underlying q : SSet.{u})} {s : K ⊗ Δ[1] ⟶ E} (_ : IsTransport q f y c s),
      AreNaturallyEquivalent (y ≫ H) c := fun {f H} hH {c s} hs => by
    obtain ⟨t, ht, t₀, t₁⟩ := hH
    refine IsTransport.areNaturallyEquivalent hp (h := y ▷ Δ[1] ≫ t)
      ⟨isCoCartesianTransformation_comp_left ht y, ?_, ?_⟩ hs
    · rw [ι₀_comp_assoc, t₀]
    · rw [ι₁_comp_assoc, t₁, Category.assoc]
  exact (key hF ⟨h.2.2, h.2.1.ι₀_eq, h.2.1.ι₁_eq⟩).symm.trans
    (hq.areNaturallyEquivalent_fold_unit_left hF (hG 0) (hG 1) hz ((key (hG 0) (hy 0)).trans ha)
      (key (hG 1) (hy 1)))

end SatakeTheory
