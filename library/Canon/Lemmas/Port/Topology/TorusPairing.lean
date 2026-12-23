import Canon.Lemmas.Port.Topology.SingularHomology.Chains
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Detecting tori by two nowhere zero functions

Two nowhere zero functions `a, b` on a space give two integral one-cocycles, the increments of
their logarithms. Their cup product vanishes on boundaries, so it detects homology classes of
degree two, in particular those of singular tori.
-/

noncomputable section

open scoped unitInterval

namespace Port

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A chosen logarithm of a nowhere zero function on a singular simplex. -/
def simplexLog (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n) :
    C(stdSimplex ℝ (Fin (n + 1)), ℂ) :=
  (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts (a.comp τ) (simplexVertex 0)
    (Complex.log (a (τ (simplexVertex 0))))
    (Subtype.ext (Complex.exp_log (a (τ (simplexVertex 0))).2))).exists.choose

theorem exp_simplexLog (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n)
    (p : stdSimplex ℝ (Fin (n + 1))) : Complex.exp (simplexLog a τ p) = a (τ p) :=
  congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (a.comp τ) (simplexVertex 0) (Complex.log (a (τ (simplexVertex 0))))
    (Subtype.ext (Complex.exp_log (a (τ (simplexVertex 0))).2))).exists.choose_spec.2 p)

/-- The increase of a logarithm of `a` between two vertices of a singular simplex. -/
def logIncrement (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n) (i j : Fin (n + 1)) : ℂ :=
  simplexLog a τ (simplexVertex j) - simplexLog a τ (simplexVertex i)

theorem logIncrement_eq (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X n)
    (L : C(stdSimplex ℝ (Fin (n + 1)), ℂ)) (hL : ∀ p, Complex.exp (L p) = a (τ p))
    (i j : Fin (n + 1)) :
    logIncrement a τ i j = L (simplexVertex j) - L (simplexVertex i) := by
  let c := simplexLog a τ (simplexVertex i) - L (simplexVertex i)
  have hc : Complex.exp c = 1 := by
    rw [Complex.exp_sub, exp_simplexLog, hL, div_self (a _).2]
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq (simplexLog a τ).continuous
    (L.continuous.add continuous_const : Continuous fun p => L p + c)
    (funext fun p => Subtype.ext (by
      show Complex.exp (simplexLog a τ p) = Complex.exp (L p + c)
      rw [Complex.exp_add, hc, mul_one, exp_simplexLog, hL]))
    (simplexVertex i) (by simp [c])
  rw [logIncrement, congr_fun key (simplexVertex j)]
  simp only [Pi.add_apply, c]
  ring

theorem logIncrement_face (a : C(X, {z : ℂ // z ≠ 0})) (τ : SingularSimplex X (n + 1))
    (k : Fin (n + 2)) (i j : Fin (n + 1)) :
    logIncrement a (τ.face k) i j = logIncrement a τ (k.succAbove i) (k.succAbove j) := by
  rw [logIncrement_eq a (τ.face k)
    ((simplexLog a τ).comp ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩)
    fun p => exp_simplexLog a τ _]
  simp [logIncrement, simplexVertex, stdSimplex.map_vertex]

/-- The cup product of the cocycles of two nowhere zero functions, as a map on two-chains. -/
def cupPairing (a b : C(X, {z : ℂ // z ≠ 0})) : singularChains X 2 →+ ℂ :=
  evalChain fun τ => logIncrement a τ 0 1 * logIncrement b τ 1 2

/-! ### Tori -/

/-- The lower triangle of the unit square. -/
def lowerTriangle : C(stdSimplex ℝ (Fin 3), I × I) :=
  ⟨fun p => (⟨p 1 + p 2, add_nonneg (stdSimplex.zero_le p 1) (stdSimplex.zero_le p 2), by
      have h := stdSimplex.sum_eq_one p
      simp only [Fin.sum_univ_three] at h
      linarith [stdSimplex.zero_le p 0]⟩, ⟨p 2, stdSimplex.zero_le p 2, stdSimplex.le_one p 2⟩),
    Continuous.prodMk
      (Continuous.subtype_mk (((continuous_apply (1 : Fin 3)).comp continuous_subtype_val).add
        ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val)) _)
      (Continuous.subtype_mk ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val) _)⟩

/-- The upper triangle of the unit square. -/
def upperTriangle : C(stdSimplex ℝ (Fin 3), I × I) :=
  ContinuousMap.prodSwap.comp lowerTriangle

/-- The chain of a map of the square: the lower triangle minus the upper one. -/
def squareChain (T : C(I × I, X)) : singularChains X 2 :=
  SingularSimplex.toChain (T.comp lowerTriangle) - SingularSimplex.toChain (T.comp upperTriangle)

end Port

end
