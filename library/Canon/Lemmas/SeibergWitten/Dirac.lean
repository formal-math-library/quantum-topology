/-
Linearity of the Dirac operator in the spinor.
-/
import Canon.SeibergWitten.Dirac
import Canon.Lemmas.SeibergWitten.Spinor

/-!
# Linearity of the Dirac operator

For a fixed gauge field the pointwise Dirac operator `SeibergWitten.dirac` is real linear in the
first-order jet of the spinor.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

theorem dirac_add (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (ψ ψ' : ℍ[ℝ]) (dψ dψ' : Fin 3 → ℍ[ℝ]) :
    dirac he u x a (ψ + ψ') (dψ + dψ') = dirac he u x a ψ dψ + dirac he u x a ψ' dψ' := by
  simp only [dirac, ← Finset.sum_add_distrib, ← clifford_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [spinorDeriv, Pi.add_apply, mul_add, add_mul, smul_add]
  abel

theorem dirac_smul (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (x : M)
    (a : Fin 3 → ℝ) (c : ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u x a (c • ψ) (c • dψ) = c • dirac he u x a ψ dψ := by
  simp only [dirac, Finset.smul_sum, ← clifford_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [spinorDeriv, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add,
    smul_comm c]

end SeibergWitten
