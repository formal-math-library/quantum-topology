/-
The real fundamental class of a closed oriented manifold.
-/
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Manifold.TopHomologyNonzero
import Canon.Lemmas.SingularHomology.CharZeroRank
import Canon.AlgebraicTopology.SingularCohomology.Kronecker

/-!
# The real fundamental class of a closed oriented manifold

An integral singular chain, a finite integer combination of singular simplices, has a real
chain in Mathlib's singular chain complex with real coefficients.  The real chain of a
fundamental cycle of a closed oriented manifold of positive dimension is a cycle and not a
boundary, so its class, the real fundamental class, is not zero.

## Main definitions

* `AlgebraicTopology.singularChainToReal X n`: the real singular chain of an integral chain.

## Main results

* `AlgebraicTopology.singularChainToReal_boundary`: the real chain of the boundary is the
  boundary of the real chain.
* `AlgebraicTopology.singularChainEval_singularChainToReal`: a real cochain takes on the real
  chain of `μ` the value `∑ μ(σ) φ(σ)`.
* `Manifold.IsFundamentalCycle.singularChainToReal_ne_boundary`,
  `Manifold.IsFundamentalCycle.cycleClass_singularChainToReal_ne_zero`: the real chain of a
  fundamental cycle is not a boundary of a real chain, and its homology class is not zero.
-/

universe u

open CategoryTheory Simplicial Opposite Module

noncomputable section

namespace AlgebraicTopology

variable (X : Type u) [TopologicalSpace X] (n : ℕ)

/-- The real singular chain of an integral singular chain: the chain of Mathlib's singular
chain complex with real coefficients in which every singular simplex has the coefficient that
it has in the integral chain. -/
def singularChainToReal : singularChain X n →+ (singularChainComplexB ℝ X).X n :=
  (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X n).comp
    (singularChainLinearEquivFinsupp ℤ X n).symm.toAddEquiv.toAddMonoidHom

variable {X n}

/-- The real chain of an integral chain `μ` corresponds to the finitely supported real function
with the values of `μ`. -/
theorem singularChainLinearEquivFinsupp_singularChainToReal (μ : singularChain X n) :
    singularChainLinearEquivFinsupp ℝ X n (singularChainToReal X n μ) =
      Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero μ := by
  change singularChainLinearEquivFinsupp ℝ X n ((singularChainLinearEquivFinsupp ℝ X n).symm
    (Finsupp.mapRange (Int.castRingHom ℝ) (map_zero _)
      (singularChainLinearEquivFinsupp ℤ X n ((singularChainLinearEquivFinsupp ℤ X n).symm μ)))) =
    _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The boundary of the real chain of an integral chain is the real chain of its boundary. -/
theorem singularChainToReal_boundary (μ : singularChain X (n + 1)) :
    ((singularChainComplexB ℝ X).d (n + 1) n).hom (singularChainToReal X (n + 1) μ) =
      singularChainToReal X n (singularChainBoundary X (n + 1) μ) := by
  have h1 := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
    ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm μ)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
  change ((singularChainComplexB ℝ X).d (n + 1) n).hom
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X (n + 1)
        ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm μ)) =
    singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X n
      ((singularChainLinearEquivFinsupp ℤ X n).symm (singularChainBoundary X (n + 1) μ))
  rw [← singularChainComplexB.changeCoeff_d, h1, LinearEquiv.symm_apply_apply]

/-- The linear extension of a real function `φ` on a type takes on the real function with the
values of an integral finitely supported function `μ` the value `∑ μ(σ) φ(σ)`. -/
theorem llift_mapRange_intCast {ι : Type*} (φ : ι → ℝ) (μ : ι →₀ ℤ) :
    Finsupp.llift ℝ ℝ ℝ ι φ (Finsupp.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero μ) =
      Finsupp.linearCombination ℤ φ μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapRange_add (fun a b => Int.cast_add a b), map_add, map_add, hf, hg]
  | single σ m =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single]
    simp

/-- A real singular cochain `φ` takes on the real chain of an integral chain `μ` the value
`∑ μ(σ) φ(σ)`. -/
theorem singularChainEval_singularChainToReal (φ : singularCochain X ℝ n)
    (μ : singularChain X n) :
    singularChainEval ℝ n φ (singularChainToReal X n μ) = Finsupp.linearCombination ℤ φ μ := by
  have h : singularChainEval ℝ n φ (singularChainToReal X n μ) =
      Finsupp.llift ℝ ℝ ℝ ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) φ
        (singularChainLinearEquivFinsupp ℝ X n (singularChainToReal X n μ)) := by
    simp [singularChainEval]
  rw [h, singularChainLinearEquivFinsupp_singularChainToReal, llift_mapRange_intCast]

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology
open scoped Manifold Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **The real chain of a fundamental cycle of a closed oriented manifold of positive dimension
is not a boundary**: no real singular chain has it as its boundary. -/
theorem IsFundamentalCycle.singularChainToReal_ne_boundary [T2Space M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [Nonempty M] {o : Orientation I M} {d : ℕ}
    {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z)
    (c : (singularChainComplexB ℝ M).X (d + 1 + 1)) :
    ((singularChainComplexB ℝ M).d (d + 1 + 1) (d + 1)).hom c ≠
      singularChainToReal M (d + 1) z := by
  intro hc
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ →ₗ[ℚ] ℚ, φ 1 = 1 := by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
      (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
    exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩
  have hz' : singularChainToReal M (d + 1) z =
      (1 : ℝ) • singularChainComplexB.changeCoeff (algebraMap ℚ ℝ) M (d + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℚ) M (d + 1)
          ((singularChainLinearEquivFinsupp ℤ M (d + 1)).symm z)) := by
    rw [one_smul]
    change (singularChainLinearEquivFinsupp ℝ M (d + 1)).symm
        (Finsupp.mapRange (Int.castRingHom ℝ) (map_zero _)
          (singularChainLinearEquivFinsupp ℤ M (d + 1)
            ((singularChainLinearEquivFinsupp ℤ M (d + 1)).symm z))) =
      (singularChainLinearEquivFinsupp ℝ M (d + 1)).symm
        (Finsupp.mapRange (algebraMap ℚ ℝ) (map_zero _)
          (singularChainLinearEquivFinsupp ℚ M (d + 1)
            ((singularChainLinearEquivFinsupp ℚ M (d + 1)).symm
              (Finsupp.mapRange (Int.castRingHom ℚ) (map_zero _)
                (singularChainLinearEquivFinsupp ℤ M (d + 1)
                  ((singularChainLinearEquivFinsupp ℤ M (d + 1)).symm z))))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    congr 1
    ext σ
    simp
  have h1 := congrArg (singularChainComplexB.coeffMap φ M (d + 1)) hc
  rw [singularChainComplexB.coeffMap_d, hz', singularChainComplexB.coeffMap_smul_changeCoeff, hφ,
    one_smul] at h1
  obtain ⟨m, hm, x, hx⟩ := singularChainComplexB.exists_changeCoeff_eq_zsmul
    (singularChainComplexB.coeffMap φ M (d + 1 + 1) c)
  have h2 : singularChainComplexB.changeCoeff (Int.castRingHom ℚ) M (d + 1)
        (((singularChainComplexB ℤ M).d (d + 1 + 1) (d + 1)).hom x) =
      singularChainComplexB.changeCoeff (Int.castRingHom ℚ) M (d + 1)
        (m • (singularChainLinearEquivFinsupp ℤ M (d + 1)).symm z) := by
    rw [singularChainComplexB.changeCoeff_d, hx, map_zsmul, h1, map_zsmul]
  have h3 := singularChainComplexB.changeCoeff_injective (Int.castRingHom ℚ)
    Int.cast_injective h2
  have h4 := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M) (d + 1)) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h4
  rw [h3, map_zsmul, LinearEquiv.apply_symm_apply] at h4
  exact hz.zsmul_ne_boundary hm _ h4

/-- The real chain of a fundamental cycle of a manifold without boundary is a cycle. -/
theorem IsFundamentalCycle.isCycle_singularChainToReal [BoundarylessManifold I M]
    {o : Orientation I M} {d : ℕ} {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z) :
    IsCycle ℝ (singularChainComplexB ℝ M) (d + 1) (singularChainToReal M (d + 1) z) := by
  have h0 : singularChainBoundary M (d + 1) z = 0 := by
    obtain ⟨c, hc⟩ := hz.2.1
    have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of (I.boundary M))) _⦋d + 1 - 1⦌) := by
      refine ⟨fun s => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.1 ModelWithCorners.Boundaryless.boundary_eq_empty _
        (SingularSimplex.toMap s (stdSimplex.vertex 0)).2
    rw [← hc, Subsingleton.elim c 0, map_zero]
  rw [isCycle_succ_iff, singularChainToReal_boundary, h0, map_zero]

/-- **The real fundamental class of a closed oriented manifold of positive dimension is not
zero**: the homology class of the real chain of a fundamental cycle does not vanish. -/
theorem IsFundamentalCycle.cycleClass_singularChainToReal_ne_zero [T2Space M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] [Nonempty M] {o : Orientation I M} {d : ℕ}
    {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z) :
    cycleClass ℝ (singularChainComplexB ℝ M) (d + 1) (singularChainToReal M (d + 1) z) ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℝ (d + 1) _
    hz.isCycle_singularChainToReal h
  exact hz.singularChainToReal_ne_boundary y hy

end Manifold
