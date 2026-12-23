/-
The decay of the derivatives along the boundary in a gauge fixed window.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.TangentialDecay
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.TangentialMass
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.WindowSystem

/-!
# Regularity along the boundary

In a gauge fixed window all derivatives along the boundary of the fields less the pole are
`O(y^σ)` for some `σ > -1`: they have finite mass of a weight above `-1`, by the gain of the
differences of the constrained system.

## Main results

* `KapustinWitten.StatementNotions.IsFixedWindow.exists_isTangentialUpTo`: the decay.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Submonoid 𝔸} {t : Fin 3 → 𝔸} {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}
  {cl : Fin 3 → V →ₗ[ℝ] V} {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ}
  {A Φ : Coord → Fin 4 → 𝔸}

/-- **Regularity along the boundary.** -/
theorem IsFixedWindow.exists_isTangentialUpTo (h : IsFixedWindow G t ε Ω e A Φ)
    (hm : IsPoleModel G t inc proj cl) :
    ∃ σ > (-1 : ℝ), IsTangentialUpTo 0 σ Ω (windowBlocks t e proj A Φ) := by
  have hε : 0 < min ε 1 := lt_min h.window.exponent one_pos
  exact ⟨min ε 1 / 4 - 1, by linarith, isTangentialUpTo_of_weightMass
    (lam := min ε 1 / 2 - 1) h.window.isOpen (h.isScaled_windowBlocks proj)
    (fun w hw j K hK hKΩ =>
      (h.isConstrainedSystem hm).weightMass_dirIter_ne_top hw j hK hKΩ) (by linarith)⟩

end KapustinWitten.StatementNotions

end
