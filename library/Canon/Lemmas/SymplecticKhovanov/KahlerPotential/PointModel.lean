/-
The point with a Kähler potential.
-/
import Canon.Lemmas.Symplectic.PointModel
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FinitePoints

/-!
# The point with a Kähler potential

The origin of the complex line is a compact exact Lagrangian submanifold of itself for every
potential, and the constant isotopy is Hamiltonian.

## Main results

* `KahlerPotential.isCompactExactLagrangian_point`, `KahlerPotential.isCompactExactLagrangian_empty`
* `KahlerPotential.isHamiltonianFlow_id`
-/

open EmbeddedKahler Set SymplecticKhovanov.Models
open scoped ContDiff

namespace KahlerPotential

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y : Set E}

/-- The isotopy that moves nothing is Hamiltonian. -/
theorem isHamiltonianFlow_id (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    KahlerPotential.IsHamiltonianFlow Φ Y (fun _ _ => 0) fun _ y => y :=
  ⟨⟨hY, contDiffOn_const, fun _ _ => rfl, fun _ _ => bijOn_id Y, fun y _ s _ =>
    ⟨0, zero_mem _, hasDerivWithinAt_const s _ y, fun w _ => by
      simp [kahlerForm_zero_left]⟩⟩, ∅, empty_subset _, isCompact_empty, fun _ _ _ _ _ => rfl⟩

/-- The empty set is a compact exact Lagrangian submanifold. -/
theorem isCompactExactLagrangian_empty (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    KahlerPotential.IsCompactExactLagrangian Φ Y ∅ :=
  ⟨hY, empty_subset _, isCompact_empty, ⟨0, fun _ h => h.elim, fun _ h => h.elim⟩,
    fun _ h => h.elim, 0, contDiff_const, fun _ h => h.elim⟩

end General

variable {Φ : ℂ → ℝ}

theorem isSymplecticSubmanifold_point (hΦ : ContDiff ℝ ∞ Φ) :
    KahlerPotential.IsSymplecticSubmanifold Φ ({0} : Set ℂ) :=
  (isSymplecticSubmanifold_iff_of_finite (finite_singleton _) hΦ).2 inferInstance

/-- The point is a compact exact Lagrangian submanifold of itself. -/
theorem isCompactExactLagrangian_point (hΦ : ContDiff ℝ ∞ Φ) :
    KahlerPotential.IsCompactExactLagrangian Φ ({0} : Set ℂ) {0} := by
  have ht := tangent_finite (finite_singleton (0 : ℂ))
  refine ⟨isSymplecticSubmanifold_point hΦ, Subset.rfl, isCompact_singleton,
    ⟨0, (Models.isGradedLagrangian_singleton (fun _ => 0) ⟨0, by simp⟩).2.1, fun y _ => by simp [ht]⟩,
    fun y _ v hv => ?_, 0, contDiff_const, fun y _ v hv => ?_⟩
  all_goals
    rw [ht, Submodule.mem_bot] at hv
    simp [hv, kahlerForm_zero_left, liouvilleForm_zero]

end KahlerPotential
