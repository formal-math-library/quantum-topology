/-
A frame in its own coordinates.
-/
import Canon.Lemmas.SeibergWitten.FrameTransport.Pointwise

/-!
# A frame in its own coordinates

The matrix of a frame in itself is the identity, and jets are read unchanged.
-/

open Manifold Quaternion Set
open scoped ContDiff

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The matrix of a frame in itself. -/
theorem frameMatrix_self (he : IsLocalFrameOn I E ∞ e univ) (x : M) : frameMatrix he e x = 1 := by
  ext i j
  change he.coeff j x (e i x) = _
  rw [he.coeff_self (mem_univ x), Matrix.one_apply]

/-- The transport to the same frame changes nothing. -/
theorem transportJet_self (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) : transportJet he e x J = J := by
  have hd : ∀ i j l, frameDeriv e i (fun y => frameMatrix he e y j l) x = 0 := fun i j l => by
    rw [show (fun y => frameMatrix he e y j l) = fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) j l from
      funext fun y => by rw [frameMatrix_self]]
    simp [frameDeriv]
    rfl
  simp only [transportJet, hd]
  simp [frameMatrix_self, Matrix.one_apply, Finset.sum_ite_eq, ite_mul, ite_smul]

end SeibergWitten
