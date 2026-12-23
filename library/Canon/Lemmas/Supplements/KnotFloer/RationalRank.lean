/-
Grid homology with integral coefficients has the rank of that with rational coefficients.
-/
import Canon.Lemmas.Grid.RationalCoefficients
import Canon.Lemmas.GridConcordance.Mirror.SignedTildeDual
import Canon.Lemmas.Homology.EulerPoincare
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The rank of grid homology with integral coefficients

For the signs of a sign assignment, every group of grid homology with integral coefficients has
the rank of the group with rational coefficients.  Both are the number of generators of the
bidegree minus the ranks of the two differentials next to it, and an integral matrix has the same
rank over `ℤ` and over `ℚ`.

## Main results

* `Supplements.KnotFloer.finrank_map_supported_int`: the rank of a block of an integral matrix.
* `Supplements.KnotFloer.finrank_gridHomology_int`: the rank of grid homology.
-/

namespace Supplements.KnotFloer

open Finset Grid GridConcordance Module

/-- The image of the span of the basis vectors in `X`, when it lies in the span of those in `Y`,
has for rank the rational rank of the block `X × Y` of the integral matrix of the map. -/
theorem finrank_map_supported_int {ι κ : Type*} (T : (ι →₀ ℤ) →ₗ[ℤ] (κ →₀ ℤ)) (X : Set ι)
    (Y : Set κ) [Fintype X] [Fintype Y]
    (h : (Finsupp.supported ℤ ℤ X).map T ≤ Finsupp.supported ℤ ℤ Y) :
    finrank ℤ ((Finsupp.supported ℤ ℤ X).map T) =
      (Matrix.of fun (x : X) (y : Y) => ((T (Finsupp.single x.1 1) y.1 : ℤ) : ℚ)).rank := by
  let L : (κ →₀ ℤ) →ₗ[ℤ] (Y → ℚ) :=
    LinearMap.pi fun y : Y => (Algebra.linearMap ℤ ℚ).comp (Finsupp.lapply y.1)
  have hL : Function.Injective (L.domRestrict ((Finsupp.supported ℤ ℤ X).map T)) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    refine Subtype.ext (Finsupp.ext fun y => ?_)
    by_cases hy : y ∈ Y
    · exact Int.cast_injective (α := ℚ) (congrFun huv ⟨y, hy⟩)
    · rw [(Finsupp.mem_supported' _ _).1 (h hu) y hy, (Finsupp.mem_supported' _ _).1 (h hv) y hy]
  have himg : LinearMap.range (L.domRestrict ((Finsupp.supported ℤ ℤ X).map T)) =
      Submodule.span ℤ (Set.range (Matrix.of fun (x : X) (y : Y) =>
        ((T (Finsupp.single x.1 1) y.1 : ℤ) : ℚ)).row) := by
    rw [LinearMap.range_domRestrict, Finsupp.supported_eq_span_single, Submodule.map_span,
      Submodule.map_span, Set.image_image, Set.image_image, Set.image_eq_range]
    rfl
  have := Module.Finite.span_of_finite ℤ (Set.finite_range (Matrix.of fun (x : X) (y : Y) =>
    ((T (Finsupp.single x.1 1) y.1 : ℤ) : ℚ)).row)
  rw [← LinearMap.finrank_range_of_inj hL, Matrix.rank_eq_finrank_span_row, himg,
    Submodule.finrank_span_eq_finrank_span ℤ ℚ]

/-- **Grid homology with integral coefficients has the rank of that with rational ones**, in every
bidegree, for the signs of a sign assignment and any set of variables set to zero. -/
theorem finrank_gridHomology_int {n : ℕ} (G : Diagram n) (S : SignAssignment n)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    finrank ℤ (G.gridHomology ℤ S.sign Z d s) = finrank ℚ (G.gridHomology ℚ S.sign Z d s) := by
  classical
  let X : ℤ → Set (Equiv.Perm (Fin n) × (Fin n → ℕ)) := fun d =>
    {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)}
  have hX : ∀ d, Finite (X d) := fun d =>
    ((G.finite_setOf_generatorDegree_eq d s).subset fun g hg => hg.2).to_subtype
  have : ∀ d, Fintype (X d) := fun d => Fintype.ofFinite _
  have key : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R],
      (finrank R (G.gridHomology R S.sign Z d s) : ℤ) = finrank R (G.gradedPiece R Z d s) -
        finrank R ((G.gradedPiece R Z d s).map (G.blockedBoundary R S.sign Z)) -
        finrank R ((G.gradedPiece R Z (d + 1) s).map (G.blockedBoundary R S.sign Z)) := by
    intro R _ _ _
    have : Module.Finite R (G.gradedPiece R Z d s) :=
      Module.Finite.equiv (Finsupp.supportedEquivFinsupp (X d)).symm
    rw [G.gridHomology_eq R S.sign Z (S.isSignFunction R)]
    exact EulerPoincare.finrank_subquotient (G.blockedBoundary R S.sign Z)
      (G.gradedPiece R Z d s) (G.gradedPiece R Z (d + 1) s)
      (fun x _ => LinearMap.congr_fun
        (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction R (S.isSignFunction R) Z) x)
      fun x hx => G.blockedBoundary_mem_gradedPiece R S.sign Z hx
  have hpiece : ∀ (R : Type) [CommRing R] [Nontrivial R],
      finrank R (G.gradedPiece R Z d s) = Fintype.card (X d) := fun R _ _ => by
    rw [(show G.gradedPiece R Z d s ≃ₗ[R] (X d →₀ R) from
      Finsupp.supportedEquivFinsupp (X d)).finrank_eq, finrank_finsupp_self]
  have hmap : ∀ e, finrank ℤ ((G.gradedPiece ℤ Z e s).map (G.blockedBoundary ℤ S.sign Z)) =
      finrank ℚ ((G.gradedPiece ℚ Z e s).map (G.blockedBoundary ℚ S.sign Z)) := fun e => by
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    have h₁ := finrank_map_supported_int (G.blockedBoundary ℤ S.sign Z) (X (e + 1)) (X e)
      (Submodule.map_le_iff_le_comap.2 fun v hv => G.blockedBoundary_mem_gradedPiece ℤ S.sign Z hv)
    have h₂ := finrank_map_supported_eq_rank (G.blockedBoundary ℚ S.sign Z) (X (e + 1)) (X e)
      (Submodule.map_le_iff_le_comap.2 fun v hv => G.blockedBoundary_mem_gradedPiece ℚ S.sign Z hv)
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    congr 1
    ext x y
    have h := DFunLike.congr_fun (G.mapRange_gridBoundary_intCast S Z (Finsupp.single x.1 1)) y.1
    rw [Diagram.gridBoundary, Diagram.gridBoundary, if_pos (S.isSignFunction ℤ),
      if_pos (S.isSignFunction ℚ), Finsupp.mapRange_single, Int.cast_one] at h
    exact h
  refine Nat.cast_injective (R := ℤ) ((key ℤ).trans (Eq.trans ?_ (key ℚ).symm))
  rw [hpiece ℤ, hpiece ℚ, hmap, hmap]

end Supplements.KnotFloer
