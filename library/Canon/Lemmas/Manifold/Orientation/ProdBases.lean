import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Manifold.Orientation.Prod

/-!
# Positive bases of the tangent spaces of a product

The product orientation of `M × N` is determined by bases of the tangent spaces of `M` and `N`: a
basis for `M` followed by a basis for `N` is positive if and only if both are positive or both are
negative.

## Main results

* `Manifold.Orientation.eq_prod_iff`
-/

open scoped Manifold
open Module

namespace Orientation

variable {R E F : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [FiniteDimensional R E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- A basis of `E` followed by a basis of `F` is positive for the product orientation if and only if
both are positive or both are negative. -/
theorem basis_prod_orientation_eq_iff (oE : Orientation R E (Fin (finrank R E)))
    (oF : Orientation R F (Fin (finrank R F))) (b : Basis (Fin (finrank R E)) R E)
    (c : Basis (Fin (finrank R F)) R F) :
    ((b.prod c).reindex (finSumFinrankEquiv R E F)).orientation = Orientation.prod oE oF ↔
      (b.orientation = oE ↔ c.orientation = oF) := by
  have hb := Module.Ray.ne_neg_self b.orientation
  have hc := Module.Ray.ne_neg_self c.orientation
  have h := Module.Ray.ne_neg_self ((b.prod c).reindex (finSumFinrankEquiv R E F)).orientation
  rcases b.orientation_eq_or_eq_neg oE with rfl | rfl <;>
    rcases c.orientation_eq_or_eq_neg oF with rfl | rfl <;>
    simp [prod_neg_left, prod_neg_right, prod_basis_orientation, neg_neg_eq, hb, hc, h]

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- **The product orientation**, by bases of the tangent spaces: it is the orientation of `M × N`
for which a basis at `x` followed by a basis at `y` is positive if and only if both are positive or
both are negative. -/
theorem Orientation.eq_prod_iff {O : Orientation (I.prod J) (M × N)} {o : Orientation I M}
    {o' : Orientation J N} :
    O = o.prod o' ↔ ∀ (x : M) (y : N) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x))
      (c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J y)),
      (((b : Basis _ ℝ E).prod (c : Basis _ ℝ F)).reindex
          (_root_.Orientation.finSumFinrankEquiv ℝ E F)).orientation = O.toFun (x, y) ↔
        (b.orientation = o.toFun x ↔ c.orientation = o'.toFun y) := by
  have key (x : M) (y : N) := _root_.Orientation.basis_prod_orientation_eq_iff
    (R := ℝ) (E := E) (F := F)
    (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o.toFun x)
    (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o'.toFun y)
  refine ⟨?_, fun h => Orientation.ext fun p => ?_⟩
  · rintro rfl x y b c
    exact key x y b c
  · have h' := (h p.1 p.2 (finBasis ℝ E) (finBasis ℝ F)).trans
      (key p.1 p.2 (finBasis ℝ E) (finBasis ℝ F)).symm
    have H {x y : _root_.Orientation ℝ (E × F) (Fin (finrank ℝ (E × F)))}
        (B : Basis (Fin (finrank ℝ (E × F))) ℝ (E × F))
        (h : B.orientation = x ↔ B.orientation = y) : x = y := by
      by_cases hx : B.orientation = x
      · exact hx.symm.trans (h.1 hx)
      · exact ((B.orientation_ne_iff_eq_neg x).1 (Ne.symm hx)).trans
          ((B.orientation_ne_iff_eq_neg y).1 (Ne.symm (mt h.2 hx))).symm
    exact H _ h'

end Manifold
