/-
The zero surgery on a slice knot has an acyclic solution.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.SliceConcordance
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.ConcordanceRelation
import Canon.Lemmas.Knot.Solvable.Concordance
import Canon.Lemmas.Knot.Solvable.Unknot

/-!
# Acyclic solutions of slice knots

A slice knot is concordant to the unknot, whose zero surgery bounds `S¹ × D³`. Glued to the
homology product of the concordance this gives a manifold without second homology which is a
solution of every level for the zero surgery on the slice knot.

## Main results

* `FarTopology.Rank.exists_acyclic_solution`: the solution of a slice knot.
-/

open CategoryTheory AlgebraicTopology Function Set Topology TopManifold
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

/-- **An acyclic solution of a slice knot.** The zero surgery on a slice knot bounds a manifold
without second homology which is a solution of every level. -/
theorem exists_acyclic_solution
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : Knot.IsSlice K)
    {T : Knot.Tube K} (hT : T.IsZeroFramed) :
    ∃ (W : Type) (_ : TopologicalSpace W) (i : C(T.ZeroSurgerySpace, W)), (∀ k, IsSolution k i) ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) := by
  have hc := (concordant_unknot_of_isSlice hK).symm
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere] at hc
  obtain ⟨T', M₁, _, hT', hM₁, V, _, j₀, j₁, hV, _, _, h₀, h₁, hd, hb, hH₀, hH₁⟩ :=
    hc.exists_homologyCobordism ((Knot.SphereTube.tube_isZeroFramed_iff 0).2 rfl)
      Surgery.Unknot.isDehnSurgery_tube_zero
  obtain ⟨hC, -⟩ := exists_homotopyEquiv_circle_prod_closedBall
  have h2 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Circle × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
    have := SingularHomology.subsingleton_singularHomology_circle (n := 2) le_rfl
    (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
      hC).toEquiv.subsingleton
  obtain ⟨W, tW, i, f, hi, -, hf⟩ :=
    isH1Bordism_circle_prod_closedBall.exists_of_cobordism hV h₀ h₁ hd hb hH₀ hH₁
  have hW2 := hf.surjective.subsingleton
  obtain ⟨e⟩ := Knot.Tube.nonempty_homeomorph_of_isZeroFramed hT hT'
    T.isDehnSurgery_zeroSurgerySpace hM₁
  exact ⟨W, tW, i.comp (e : C(T.ZeroSurgerySpace, M₁)), (hi.comp_homeomorph e).isSolution, hW2⟩

end FarTopology.Rank

end
