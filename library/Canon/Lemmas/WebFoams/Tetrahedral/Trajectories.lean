/-
Trajectories over the link of a tetrahedral point.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.RoundTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PositiveTerm
import Canon.Lemmas.WebFoams.Tetrahedral.Link

/-!
# Trajectories over the link of a tetrahedral point

The link is a quotient of the round 3-sphere, so the curvature term of the cylinder over it is
positive on self-dual forms.  Over slices with such a term all trajectories of the Chern-Simons
function are regular.

## Main results

* `WebFoams.Tetrahedral.hasPositiveTerm_link`: the curvature term.
* `FurtherProofs.Orbifold.SliceDatum.isRegularTo_of_hasPositiveTerm`: all trajectories are regular.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Metric Module Manifold InstantonWeb FurtherProofs FurtherProofs.Orbifold

noncomputable section

/-- **Trajectories of the Chern-Simons function are regular** if the curvature term of the cylinder
is not negative on self-dual forms. -/
theorem FurtherProofs.Orbifold.SliceDatum.isRegularTo_of_hasPositiveTerm {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
    {N : SliceDatum J} [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3) {c : ℝ}
    (hT : N.frame.cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c) (h0 : N.term = 0)
    (hN : N.term.IsRegular) (k : ℤ)
    (x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) :
    ((N.family Unit).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} k := by
  refine SliceDatum.isRegularTo hE hN (fun {X Y a} ht hA hb {C} hC _ => ?_) x
  have h1 := SliceTerm.IsTrajectory.surjective_sliceDeriv (h0 ▸ ht) hT hc hE (h0 ▸ hN) hA hb hC
  rw [← h0] at h1
  exact h1

namespace WebFoams.Tetrahedral

/-- A turned frame is orthonormal. -/
private theorem inner_sum_quatMul {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (y : sphere (0 : Coord 4) 1) (i j : Fin 3) :
    ⟪∑ l, S i l • quatMul y (EuclideanSpace.single l 1),
      ∑ l, S j l • quatMul y (EuclideanSpace.single l 1)⟫ = if i = j then 1 else 0 := by
  rw [← Matrix.one_apply, ← (Matrix.mem_orthogonalGroup_iff _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hS).1, Matrix.mul_apply]
  simp [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_quatMul_quatMul,
    EuclideanSpace.inner_single_left, mul_comm]

/-- The frames of the link are orthonormal. -/
private theorem inner_frameDeriv_link (y : sphere (0 : Coord 4) 1) (i j : Fin 3) :
    ⟪frameDeriv (IsFiniteQuotient.coverFrame isIsometry_link).frame i
        (Subtype.val : _ → Coord 4) y,
      frameDeriv (IsFiniteQuotient.coverFrame isIsometry_link).frame j
        (Subtype.val : _ → Coord 4) y⟫ = if i = j then 1 else 0 := by
  have h1 (i : Fin 3) : frameDeriv (IsFiniteQuotient.coverFrame isIsometry_link).frame i
      (Subtype.val : _ → Coord 4) y =
        ∑ l, IsFiniteQuotient.spin isIsometry_link (isFiniteQuotient_link.base y) y i l •
          quatMul y (EuclideanSpace.single l 1) := by
    refine (map_sum (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : Coord 4) 1 → Coord 4) y)
      (fun l => IsFiniteQuotient.spin isIsometry_link (isFiniteQuotient_link.base y) y i l •
        quatFrame y (EuclideanSpace.single l 1)) Finset.univ).trans
          (Finset.sum_congr rfl fun l _ => ?_)
    rw [map_smul, mvfderiv_coe_quatFrame]
  rw [h1, h1]
  exact inner_sum_quatMul (IsFiniteQuotient.spin_mem _ _ y) y i j

/-- **The curvature term** of the cylinder over the link is positive on self-dual forms. -/
theorem hasPositiveTerm_link : linkFrame.cylinder.cover.HasPositiveTerm 4 := by
  have : Fact (finrank ℝ (Coord 4) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : (IsFiniteQuotient.coverFrame isIsometry_link).cylinder.HasPositiveTerm 4 :=
    GaugeAnalysis.EmptyWebValue.hasPositiveTerm_of_riemann fun k y hy i j m l =>
      GaugeAnalysis.EmptyWebValue.riemann_of_sphere (f := (Subtype.val : _ → Coord 4))
        finrank_euclideanSpace_fin
        ⟨(IsFiniteQuotient.coverFrame isIsometry_link).isOpen_source k, subset_rfl,
          (contMDiff_coe_sphere (n := 3)).contMDiffOn, fun {z} _ => norm_eq_of_mem_sphere z,
          fun {z} i j _ => GaugeAnalysis.EmptyWebValue.inner_frameDeriv_gauge
            (inner_frameDeriv_link z) k i j⟩ hy i j m l
  exact h

end WebFoams.Tetrahedral
