/-
The chains of the universal covering of a triangulated space as rows over the rational group ring.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.RationalRows
import Canon.Lemmas.Triangulation.UniversalChains.CoverLabels
import Canon.Lemmas.Triangulation.UniversalChains.Lifts
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Rows over the rational group ring

The boundaries over the integral group ring act on columns.  As rows over the rational group ring
they still square to zero and the first still has augmentation zero.  In a simply connected
covering two lifts of a vertex are joined by a path, so for every class `g` of loops `g - 1` at a
vertex is a boundary.

* `TriangulationB.lift_sum_rows_universalBoundary`: the augmentation.
* `TriangulationB.exists_vecMul_rows_eq_single`: connectedness.
-/

open Finsupp SingularSubdivision
open VirtualFibring (rowMap rows)
open scoped Matrix

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- The boundaries acting on rows square to zero. -/
theorem rows_universalBoundary_mul (n : ℕ) :
    rows (T.universalBoundary γ (n + 1)) * rows (T.universalBoundary γ n) = 0 := by
  rw [← VirtualFibring.rows_mul, T.universalBoundary_mul γ n]
  exact Matrix.ext fun q p => map_zero rowMap

/-- The rows of the first boundary have augmentation zero. -/
theorem lift_sum_rows_universalBoundary (p : T.Simplex 1) :
    MonoidAlgebra.lift ℚ ℚ (FundamentalGroup X x₀) 1
      (∑ v, rows (T.universalBoundary γ 0) p v) = 0 := by
  simp only [map_sum, VirtualFibring.rows_apply, VirtualFibring.lift_rowMap]
  exact_mod_cast T.augmentation_universalBoundary γ p

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]

/-- Two lifts of a vertex differ by a boundary. -/
theorem exists_mulVec_eq_single_sub (f : C(E, X)) (hp : IsCoveringMap f) {e₀ : E} (he₀ : f e₀ = x₀)
    [DecidableEq (T.Simplex 0)] (v : T.Simplex 0) (g : FundamentalGroup X x₀) :
    ∃ w, T.universalBoundary γ 0 *ᵥ w = Pi.single v (MonoidAlgebra.single g (1 : ℤ) - 1) := by
  obtain ⟨L, hrange, hface, hzero⟩ := T.exists_coverLifts hp (ContinuousMap.id X)
    (ContinuousMap.id X) (fun _ => rfl) e₀ he₀ γ he₀
  let P := PathConnectedSpace.somePath (L 0 v 1 (stdSimplex.vertex 0))
    (L 0 v g (stdSimplex.vertex 0))
  let σ : C(Splx 1, E) :=
    ⟨fun t => P (stdSimplexHomeomorphUnitInterval t),
      P.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩
  have hend : ∀ (k : Fin 2) (h : FundamentalGroup X x₀),
      σ (stdSimplex.vertex k) = L 0 v h (stdSimplex.vertex 0) →
      σ.comp (face 0 (if k = 1 then 0 else 1)) = L 0 v h := fun k h e => ContinuousMap.ext fun t => by
    obtain rfl : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
    rw [ContinuousMap.comp_apply, ← e]
    congr 1
    fin_cases k <;> simp [face, Fin.succAbove]
  have h1 : σ.comp (face 0 0) = L 0 v g := hend 1 g (by
    show P (stdSimplexHomeomorphUnitInterval _) = _
    erw [stdSimplexHomeomorphUnitInterval_one, Path.target])
  have h0 : σ.comp (face 0 1) = L 0 v 1 := hend 0 1 (by
    show P (stdSimplexHomeomorphUnitInterval _) = _
    erw [stdSimplexHomeomorphUnitInterval_zero, Path.source])
  obtain ⟨y, hy, -⟩ := T.exists_mulVec_eq_of_sbdry_eq f e₀ he₀ γ hrange hface hzero
    (Pi.single v (MonoidAlgebra.single g (1 : ℤ) - 1)) (Finsupp.single σ 1) (by
      rw [sbdry_single, MonoidAlgebra.one_def, Pi.single_sub, map_sub, liftSingular_single,
        liftSingular_single, one_smul, one_smul, Fin.sum_univ_two, h0, h1]
      simp [sub_eq_add_neg])
  exact ⟨y, hy⟩

/-- **Connectedness**: at every vertex every `g - 1` is a boundary. -/
theorem exists_vecMul_rows_eq_single (f : C(E, X)) (hp : IsCoveringMap f) {e₀ : E}
    (he₀ : f e₀ = x₀) [DecidableEq (T.Simplex 0)] (g : FundamentalGroup X x₀) (v : T.Simplex 0) :
    ∃ a, a ᵥ* rows (T.universalBoundary γ 0) =
      Pi.single v (MonoidAlgebra.of ℚ (FundamentalGroup X x₀) g - 1) := by
  obtain ⟨w, hw⟩ := T.exists_mulVec_eq_single_sub γ f hp he₀ v g⁻¹
  refine ⟨rowMap ∘ w, ?_⟩
  rw [VirtualFibring.comp_vecMul_rows, hw]
  funext u
  rcases eq_or_ne u v with rfl | hu
  · simp [VirtualFibring.rowMap_one]
  · simp [hu]

end TriangulationB
