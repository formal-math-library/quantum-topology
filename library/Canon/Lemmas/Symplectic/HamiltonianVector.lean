/-
Symplectic submanifolds are those on which functions have Hamiltonian vectors.
-/
import Canon.Lemmas.Symplectic.HamiltonianField

/-!
# Hamiltonian vectors

A submanifold of a Hermitian space is symplectic exactly when every smooth function on it has one
Hamiltonian vector at each point.

## Main results

* `EmbeddedKahler.isSymplecticSubmanifold_iff_existsUnique`.
-/

open Set
open scoped ContDiff

namespace EmbeddedKahler

/-- **Symplectic submanifolds.**  A submanifold `Y` is symplectic exactly when every smooth function
`f` on it has at each point exactly one Hamiltonian vector `v`, tangent to `Y` with
`ω(v, ·) = df`. -/
theorem isSymplecticSubmanifold_iff_existsUnique {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ} {Y : Set E}
    (hY : HigherBord.IsSubmanifold d Y) : IsSymplecticSubmanifold Y ↔
      ∀ f : E → ℝ, ContDiffOn ℝ ∞ f Y → ∀ y ∈ Y, ∃! v, v ∈ tangent Y y ∧
        ∀ w ∈ tangent Y y, symplecticForm v w = fderivWithin ℝ f Y y w := by
  refine ⟨fun h f hf y hy => ?_, fun h => ⟨inferInstance, ⟨d, hY⟩, fun y hy v hv hv0 => ?_⟩⟩
  · obtain ⟨-, X, -, -, -, hX⟩ := exists_hamiltonianField (H := fun _ => f) h
      (hf.comp contDiff_snd.contDiffOn fun p hp => hp.2)
    refine ⟨X (0, y), hX 0 y hy, fun v hv => sub_eq_zero.1 ?_⟩
    refine h.nondegenerate y hy _ (sub_mem hv.1 (hX 0 y hy).1) fun w hw => ?_
    have h1 := (hv.2 w hw).trans ((hX 0 y hy).2 w hw).symm
    simpa [symplecticForm, inner_sub_left, sub_eq_zero] using h1
  · exact (h 0 contDiffOn_const y hy).unique ⟨hv, fun w hw => by simp [hv0 w hw]⟩
      ⟨zero_mem _, fun w _ => by simp [symplecticForm]⟩

end EmbeddedKahler
