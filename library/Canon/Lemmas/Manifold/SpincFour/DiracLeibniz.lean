/-
The Dirac operator of a product with a function.
-/
import Canon.Lemmas.Manifold.SpincFour.DiracExistence
import Canon.Lemmas.SeibergWitten.Four.Gauge.Invariance

/-!
# The rule of Leibniz for the Dirac operator

For a smooth complex function `u` and a positive spinor `ψ` the Dirac operator satisfies
`D (u ψ) = u D ψ + γ(du) ψ`.

## Main result

* `Manifold.SpincStructureFour.DeterminantConnection.minusCoord_diracPlus_smul`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **Leibniz**: `D (u ψ) = u D ψ + ∑ du(f k) γ(f k) ψ` in every frame and orthonormal family. -/
theorem minusCoord_diracPlus_smul {u : M → ℂ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ u)
    (ψ φ : S.plusSections) (hφ : ∀ x, φ.1 x = u x • ψ.1 x) {i : S.Index} {x : M}
    (hx : x ∈ S.baseSet i) {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ k l, g.inner x (f k) (f l) = if k = l then 1 else 0) :
    S.minusCoord i (A.diracPlus φ).1 x = u x • S.minusCoord i (A.diracPlus ψ).1 x +
      ∑ k, (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) u x (f k)) •
        (S.clifford i x (f k) *ᵥ S.plusCoord i ψ.1 x) := by
  have hψd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) (S.plusCoord i ψ.1) x :=
    ((ψ.2 i).contMDiffAt ((S.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
  have hcoord : S.plusCoord i φ.1 = fun y => u y • S.plusCoord i ψ.1 y :=
    funext fun y => by simp [plusCoord, hφ y, mulVec_smul]
  rw [A.minusCoord_diracPlus φ hx hf, A.minusCoord_diracPlus ψ hx hf, hcoord, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (c d : ℂ) (v w : Fin 2 → ℂ),
      A *ᵥ (c • v + d • w + B *ᵥ (c • w)) = c • (A *ᵥ (v + B *ᵥ w)) + d • (A *ᵥ w) := by
    intro A B c d v w
    simp only [mulVec_add, mulVec_smul, smul_add]
    abel
  rw [mfderiv_smul_apply_complex (hu.mdifferentiableAt (by simp)) hψd]
  exact key _ _ _ _ _ _

end Manifold.SpincStructureFour.DeterminantConnection
