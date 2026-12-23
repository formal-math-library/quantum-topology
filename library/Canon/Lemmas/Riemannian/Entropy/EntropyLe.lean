/-
Entropies of a flow dominate entropies of its initial metric.
-/
import Canon.Lemmas.Riemannian.Entropy.Monotone
import Canon.Lemmas.RicciFlow.Setting
import Canon.Lemmas.Riemannian.Global.ConjugateHeat

/-!
# Entropies at later times dominate entropies at time zero

* `Riemannian.Global.exists_entropy_le`: for a positive density `φ` of total mass one at the
  time `t₀` of a Ricci flow there is one at time zero whose entropy at the scale `τ + t₀` is at
  most that of `φ` at the scale `τ`.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set MeasureTheory

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- **Entropies at later times dominate entropies of the initial metric.** -/
theorem exists_entropy_le {I : Set ℝ} (hG : IsRicciFlowOn G I) {t₀ : ℝ} (hsub : Icc 0 t₀ ⊆ I)
    (ht₀ : 0 ≤ t₀) {τ : ℝ} (hτ : 0 < τ) {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ x, 0 < φ x) (hmass : ∫ x, φ x ∂(Riemannian.volumeMeasure (G t₀)) = 1) :
    ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, 0 < u x) ∧
      ∫ x, u x ∂(Riemannian.volumeMeasure (G 0)) = 1 ∧
      entropy (G 0) (τ + t₀) u ≤ entropy (G t₀) τ φ := by
  obtain h0 | h0 := ht₀.eq_or_lt
  · exact ⟨φ, hφ, hpos, by rwa [h0], by rw [← h0, add_zero]⟩
  obtain ⟨w, hw₀, hwpos, hw, heq⟩ := exists_conjugateHeat hG hsub ht₀ hφ hpos
  have hI : IsRicciFlowOn G (Icc 0 t₀) := hG.mono hsub ordConnected_Icc
    ⟨0, left_mem_Icc.2 h0.le, t₀, right_mem_Icc.2 h0.le, h0.ne⟩
  obtain ⟨hm, he⟩ := entropy_le_of_conjugateHeat (a := τ + t₀) h0.le hI hw hwpos (by linarith) heq
  rw [hw₀] at hm he
  rw [add_sub_cancel_right] at he
  exact ⟨w 0, contMDiff_of_jointly hw (left_mem_Icc.2 h0.le), hwpos 0 (left_mem_Icc.2 h0.le),
    hm.trans hmass, he⟩

end Riemannian.Global
