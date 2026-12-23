/-
Every characteristic class is the first Chern class of a spin-c structure, from integrality.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.TorsionParity
import Canon.Manifold.Diagonalisation.Proofs.SpincExistence

/-!
# Spin-c structures with a prescribed characteristic class

If on every closed oriented four-manifold the squares of the first Chern classes of spin-c
structures differ by multiples of eight, every characteristic class of the intersection form of a
closed oriented four-manifold `M` has the square of the first Chern class of a spin-c structure
for every metric on `M`, if `M` is not empty.

## Main results

* `BordismB.ClosedOrientedManifold.exists_isChernSquare_of_integrality`: the existence.
-/

open AlgebraicTopology Bundle Set Metric Module CechDeRham
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

open Manifold.SpincStructureFour in
/-- **Every characteristic class has the square of a first Chern class**, if Chern squares of
spin-c structures differ by multiples of eight on every closed four-manifold. -/
theorem exists_isChernSquare_of_integrality {M : ClosedOrientedManifold (2 + 2)} [Nonempty M.carrier]
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M.carrier => TangentSpace (𝓡 4) x))
    (hidx : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y]
      [IsManifold (𝓡 4) ∞ Y] (g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun y : Y => TangentSpace (𝓡 4) y)) (o' : Manifold.Orientation (𝓡 4) Y)
      (S S' : Manifold.SpincStructureFour g' o') (A : DeterminantConnection S)
      (A' : DeterminantConnection S') (q q' : ℝ),
      A.lineConnection.IsChernSquare o' q → A'.lineConnection.IsChernSquare o' q' →
        ∃ k : ℤ, q' - q = 8 * k)
    {Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))}
    (hQ : M.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)))
    {w : singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)}
    (hw : ∀ x, Even (Q w x + Q x x)) :
    ∃ (S : Manifold.SpincStructureFour g M.orientation) (A : DeterminantConnection S),
      A.lineConnection.IsChernSquare M.orientation ((Q w w : ℤ) : ℝ) := by
  obtain ⟨R⟩ := Retract.nonempty (n := 4) (M := M.carrier)
  obtain ⟨W, sgn, hW, hcoc, hlift⟩ := Existence.exists_frameLifts g M.orientation
  obtain ⟨δ₁, hδ₁, hball⟩ := R.exists_ball_subset hW
  refine exists_isChernSquare_of_parity R hW hcoc hlift (fun δ hδ x hx hm => ?_)
    (hidx M.carrier g M.orientation) hQ hw
  obtain ⟨m, hm, y, hy⟩ := hm
  have hle : min δ δ₁ ≤ δ := min_le_left _ _
  have hpos : 0 < min δ δ₁ := lt_min hδ hδ₁
  obtain ⟨η, hη, hzero⟩ := Existence.exists_cupTwo_sign_eq_zero hidx R hpos hlift
    (fun p => (hball p).imp fun z hz => (preimage_mono (ball_subset_ball (min_le_right _ _))).trans hz)
    (fun v hv => by
      obtain ⟨z, hz⟩ := hball (v 0)
      have hmem : ∀ i, v i ∈ W z := fun i => hz (ball_subset_ball (min_le_right _ _) (hv i 0))
      rw [show v = ![v 0, v 1, v 2, v 3] by funext i; fin_cases i <;> rfl,
        CechDeRham.coboundary_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination hcoc z (v 0) (v 1) (v 2) (v 3) (hmem 0) (hmem 1) (hmem 2) (hmem 3))
    (fun v hv => hx v (hv.mono hle)) hm (fun v hv => hy v (hv.mono hle))
  exact ⟨min η δ, lt_min hη hδ, min_le_right _ _, fun z hz hsmall =>
    hzero z hz fun τ hτ => (hsmall τ hτ).mono (min_le_left _ _)⟩

end BordismB.ClosedOrientedManifold
