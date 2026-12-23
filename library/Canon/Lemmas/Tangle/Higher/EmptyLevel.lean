import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.HigherCat.Contractible

/-!
# The levels of the space of framed tangles with only empty tangles

Sending a framed tangle to its intervals is a map of multi-simplicial spaces from the framed
tangles to the families of intervals, and the inclusion of the empty tangles is a section of it.
At a level with a single interval in one of the delooping directions every tangle is empty, so
that the two maps are inverse isomorphisms of simplicial sets there, and the space of framed
tangles of such a level is weakly contractible, as the space of families of intervals is.

## Main definitions

* `HigherTangle.Tang.intervals r e n`: the projection of the framed tangles to their intervals.

## Main results

* `HigherTangle.Tang.empty_comp_intervals`: the empty tangles are a section of the projection.
* `HigherTangle.Tang.isIso_empty_app`, `HigherTangle.Tang.isWeakEquivalence_toUnit_of_len_eq_zero`:
  at a level with a single interval in a delooping direction the inclusion of the empty tangles
  is an isomorphism, and the level is weakly contractible.
-/

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory

namespace HigherTangle

open HigherBord

variable {r e n : ℕ}

/-- The projection of the space of framed tangles to the space of families of intervals: the map
of multi-simplicial spaces that sends a tangle to its intervals. -/
noncomputable def Tang.intervals (r e n : ℕ) : Tang r e n ⟶ IntN (e + n) where
  app _ :=
    { app := fun _ => TypeCat.ofHom fun σ => σ.I
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The inclusion of the empty tangles is a section of the projection to the intervals. -/
theorem Tang.empty_comp_intervals (r e n : ℕ) :
    Tang.empty r e n ≫ Tang.intervals r e n = 𝟙 (IntN (e + n)) :=
  rfl

/-- The inclusion of the empty tangles is a monomorphism at every level. -/
theorem Tang.mono_empty_app (r e n : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    Mono ((Tang.empty r e n).app K) :=
  mono_of_mono_fac (congrArg (fun φ => φ.app K) (Tang.empty_comp_intervals r e n))

/-- At a level with a single interval in one of the first `e` directions, projecting a tangle to
its intervals and taking the empty tangle over them gives the tangle back. -/
theorem Tang.intervals_app_comp_empty_app (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) :
    (Tang.intervals r e n).app K ≫ (Tang.empty r e n).app K = 𝟙 ((Tang r e n).obj K) := by
  ext L : 3
  funext σ
  exact (TangSimplex.eq_empty_of_M_eq_empty σ (TangSimplex.M_eq_empty σ i hi hK)).symm

/-- At a level with a single interval in one of the first `e` directions the inclusion of the
empty tangles is an isomorphism of simplicial sets. -/
theorem Tang.isIso_empty_app (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n))
    (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) : IsIso ((Tang.empty r e n).app K) :=
  ⟨⟨(Tang.intervals r e n).app K,
    congrArg (fun φ => φ.app K) (Tang.empty_comp_intervals r e n),
    Tang.intervals_app_comp_empty_app K i hi hK⟩⟩

/-- A level of the space of framed tangles with a single interval in one of the first `e`
directions is weakly contractible. -/
theorem Tang.isWeakEquivalence_toUnit_of_len_eq_zero (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) :
    HigherCat.IsWeakEquivalence (toUnit ((Tang r e n).obj K)) :=
  HigherCat.isWeakEquivalence_toUnit_of_retract ((Tang.intervals r e n).app K)
    ((Tang.empty r e n).app K) (Tang.intervals_app_comp_empty_app K i hi hK)
    (IntN.isWeakEquivalence_toUnit (e + n) K)

end HigherTangle
