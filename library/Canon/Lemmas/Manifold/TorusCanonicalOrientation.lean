/-
The canonical homology orientation of the three-torus exists.
-/
import Canon.Manifold.CanonicalHomologyOrientation
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.HomologyOrientation.Degreewise
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Lemmas.Manifold.TorusRealHomology
import Canon.Lemmas.Manifold3.SphereRealHomology

/-!
# The canonical homology orientation of the three-torus

The point, the coordinate circles, the coordinate tori and the fundamental class form a basis of
the real homology of `ℝ³ / ℤ³` with Poincaré dual halves, and a second such basis differs from it
by changes of determinant one in the pairs of dual degrees.

## Main results

* `Manifold.FlatTorus.isSelfDualBasis_of_apply_eq`: the coordinate basis has dual halves.
* `Manifold.FlatTorus.exists_canonicalHomologyOrientation`: the orientation exists.
-/

namespace Manifold.FlatTorus

open AlgebraicTopology CategoryTheory Module IsCanonicalHomologyOrientation
open scoped Manifold

/-- A graded basis made of a point, the coordinate circles, the coordinate tori and the cube has
Poincaré dual halves for the standard orientation of the three-torus. -/
theorem isSelfDualBasis_of_apply_eq {x₀ : FlatTorus 3}
    {h : ∀ n, Basis (Fin (bettiThree n)) ℝ ((singularChainComplexB ℝ (FlatTorus 3)).homology n)}
    (h0 : ∀ j, h 0 j = pointClass ℝ x₀) (h1 : ∀ j, h 1 j = coordCircleClass j)
    (h2 : ∀ j, h 2 j = coordTorusClass j)
    (h3 : ∀ j, h 3 j = cycleClass ℝ (singularChainComplexB ℝ (FlatTorus 3)) 3
      (singularChainToReal (FlatTorus 3) 3 (cubeCycle 3))) :
    IsSelfDualBasis (orientation 3) h := by
  obtain ⟨μ, β, hμ, hc, hk⟩ := exists_dual_zero_of_apply_eq (d := 2)
    (isFundamentalCycle_cubeCycle 2) x₀ (a := 1) (b := 1) (m := bettiThree 0) rfl
    (x := h 0) (y := h 3) (fun j => by rw [h0, one_smul])
    fun j => (h3 j).trans (one_smul ℝ _).symm
  have hzero : IsDualFamily (orientation 3) (p := 3) (q := 0) (h 0) (h 3) :=
    ⟨μ, β, hμ, hc, fun i j => (hk i j).trans (by rw [mul_one])⟩
  have hone : IsDualFamily (orientation 3) (p := 2) (q := 1) (h 1) (h 2) :=
    ⟨cubeCycle 3, windingCocycle, isFundamentalCycle_cubeCycle 2,
      fun j => by
        rw [show h 2 j = coordTorusClass j from h2 j]
        exact exists_cycles_eval_eq_cup_coordTorusClass j,
      fun i j => by
        rw [show h 1 i = coordCircleClass i from h1 i]
        exact kronecker_windingCocycle_coordCircleClass i j⟩
  exact ⟨rfl, rfl, hzero, hone⟩

/-- The three-torus with its standard orientation has a canonical homology orientation. -/
theorem exists_canonicalHomologyOrientation :
    ∃ ω : HomologyOrientation (FlatTorus 3),
      IsCanonicalHomologyOrientation (orientation 3) ω := by
  have := isPathConnected_torus 3
  let x₀ : FlatTorus 3 := 0
  obtain ⟨h, h0, h1, h2, h3⟩ := exists_gradedBasis_three x₀
  obtain ⟨ω, hω⟩ := HomologyOrientation.exists_isPositive h ((Set.finite_lt_nat 4).subset
    fun i hi => show i < 4 from not_le.1 fun h4 => hi (Nat.choose_eq_zero_of_lt h4))
  -- the halves of the coordinate basis are dual
  have hsd := isSelfDualBasis_of_apply_eq h0 h1 h2 h3
  refine ⟨ω, inferInstance, inferInstance, inferInstance, ⟨bettiThree, h, hsd⟩,
    fun k' h' hh' => ?_⟩
  obtain rfl : k' = bettiThree := HomologyOrientation.card_eq_of_bases h' h
  obtain ⟨_, _, ⟨μ, β, hμ, hy, hδ⟩, ⟨ν, γ, hν, hz, hε⟩⟩ := hsd
  obtain ⟨_, _, ⟨μ', β', hμ', hy', hδ'⟩, ⟨ν', γ', hν', hz', hε'⟩⟩ := hh'
  refine hω.of_det_four (fun _ hi => Nat.choose_eq_zero_of_lt hi) ?_
  have e₀ : (h 0).det (h' 0) * (h 3).det (h' 3) = 1 :=
    det_mul_det_eq_one_of_dual (p := 2) (h 0) (h' 0) (h 3) (h' 3)
      (hμ.exists_boundary_eq_sub hμ') hμ.boundary_eq_zero hδ hδ' hy hy'
  have e₁ : (h 1).det (h' 1) * (h 2).det (h' 2) = 1 :=
    det_mul_det_eq_one_of_dual (p := 1) (h 1) (h' 1) (h 2) (h' 2)
      (hν.exists_boundary_eq_sub hν') hν.boundary_eq_zero hε hε' hz hz'
  have : (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3) = 1 := by
    linear_combination ((h 1).det (h' 1) * (h 2).det (h' 2)) * e₀ + e₁
  exact one_pos.trans_eq this.symm

end Manifold.FlatTorus
