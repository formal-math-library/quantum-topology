/-
Ricci flows on closed manifolds for a short time, and on empty manifolds.
-/
import Canon.Lemmas.RicciFlow.DeTurck.Existence
import Canon.Lemmas.RicciFlow.Gluing

/-!
# Simple Ricci flows

* `Published5.exists_isRicciFlowOn_Icc`: on a closed manifold every metric starts a Ricci flow.
* `Published5.isRicciFlowOn_of_isEmpty`: the Ricci flows on an empty manifold.
-/

open scoped Manifold ContDiff
open Bundle Riemannian Set

namespace Published5

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Every Riemannian metric on a closed manifold starts a Ricci flow at any time. -/
theorem exists_isRicciFlowOn_Icc [T2Space M] [CompactSpace M]
    (g₀ : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (a : ℝ) :
    ∃ b > a, ∃ g, IsRicciFlowOn g (Icc a b) ∧ g a = g₀ := by
  obtain ⟨T, hT, h⟩ := exists_uniform_time_isRicciFlowOn (isBoundedFamily_singleton g₀)
  obtain ⟨g, hg, hg0⟩ := h g₀ rfl
  have hab : a < a + T / 2 := by linarith
  refine ⟨a + T / 2, hab, _, (hg.comp_sub a).mono (fun t ht => ?_) ordConnected_Icc
    ⟨a, left_mem_Icc.2 hab.le, _, right_mem_Icc.2 hab.le, hab.ne⟩, ?_⟩
  · constructor <;> linarith [ht.1, ht.2]
  · rw [sub_self, hg0]

/-- On an empty manifold every family of metrics is a Ricci flow. -/
theorem isRicciFlowOn_of_isEmpty [IsEmpty M] (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) {I : Set ℝ}
    (hI : I.OrdConnected) (hI' : I.Nontrivial) : IsRicciFlowOn g I where
  ordConnected := hI
  nontrivial := hI'
  contDiffOn_chartMetric e _ p _ := isEmptyElim (e.symm p.2)
  derivWithin_inner _ _ x := isEmptyElim x

end Published5
