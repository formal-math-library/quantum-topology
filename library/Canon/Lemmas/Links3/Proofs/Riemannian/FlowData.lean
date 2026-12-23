import Canon.Lemmas.Links3.Proofs.Riemannian.CoordinateFlow
import Canon.Lemmas.RicciFlow.Derivative
import Canon.Lemmas.Riemannian.Tensor.FlowBridge
import Canon.Published3.RicciFlow.CoordinateFlow

/-!
# Ricci flows in coordinates as one structure

The tensor calculus of the proofs about the Ricci flow bundles a flow in coordinates with its times
and its positions.  The bundles are the official flows in coordinates; only the values at other
times and positions, which do not matter, are restricted in the bundles.

## Main results

* `Published3.Links.FlowData.isCoordinateFlowOn_iff`
-/

open Riemannian Riemannian.Coord Topology
open scoped ContDiff

namespace Published3.Links.FlowData

variable {n : ℕ}

/-- The Ricci tensor at a point depends only on the metric near the point. -/
theorem ricci_congr {g g' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {y : Space n}
    (h : g =ᶠ[𝓝 y] g') (v w : Space n) : ricci g y v w = ricci g' y v w := by
  have h1 : christoffel g =ᶠ[𝓝 y] christoffel g' := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    funext u v
    rw [christoffel, christoffel, christoffelLower, christoffelLower, hz.fderiv_eq, hz.eq_of_nhds]
  have h2 : ∀ u v, (fun z => christoffel g z u v) =ᶠ[𝓝 y] fun z => christoffel g' z u v :=
    fun u v => h1.mono fun z hz => congrFun (congrFun hz u) v
  simp only [ricci, curvature, h1.eq_of_nhds, (h2 _ _).fderiv_eq]

/-- **Ricci flows in coordinates** are the official ones. -/
theorem isCoordinateFlowOn_iff {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    {U : Set (Space n)} : RicciFlow.IsCoordinateFlowOn g I U ↔
      ∃ α : FlowData n, α.I = I ∧ α.U = U ∧ ∀ t ∈ I, ∀ y ∈ U, α.G t y = g t y := by
  classical
  constructor
  · intro h
    obtain ⟨t₀, ht₀⟩ := h.nontrivial.nonempty
    let s : ℝ → ℝ := fun t => if t ∈ I then t else t₀
    have hs : ∀ t, s t ∈ I := fun t => by
      by_cases ht : t ∈ I <;> simp [s, ht, ht₀]
    let G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ := fun t y => if y ∈ U then g (s t) y else 0
    have hG : ∀ t, ∀ y ∈ U, G t y = g (s t) y := fun t y hy => if_pos hy
    have hG' : ∀ t ∈ I, ∀ y ∈ U, G t y = g t y := fun t ht y hy => by
      rw [hG t y hy, show s t = t from if_pos ht]
    refine ⟨⟨G, I, U, h.ordConnected, h.nontrivial, fun t => ⟨h.isOpen, ?_, fun z u v => ?_,
      fun z hz u hu => ?_⟩, h.contDiffOn.congr fun p hp => hG' _ hp.1 _ hp.2,
      fun t ht y hy i j => ?_⟩, rfl, rfl, hG'⟩
    · exact (h.contDiffOn.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨hs t, hz⟩).congr (hG t)
    · by_cases hz : z ∈ U
      · rw [hG t z hz]
        exact h.symm _ (hs t) z hz u v
      · simp [G, hz]
    · rw [hG t z hz]
      exact h.pos _ (hs t) z hz u hu
    · have hd : DifferentiableWithinAt ℝ (fun s => g s y) I t :=
        ((h.contDiffOn.comp (contDiffOn_id.prodMk contDiffOn_const)
          fun s hs => ⟨hs, hy⟩).differentiableOn (by simp)) t ht
      have hd' : DifferentiableWithinAt ℝ (fun s => g s y (vec i) (vec j)) I t :=
        (hd.clm_apply (differentiableWithinAt_const _)).clm_apply (differentiableWithinAt_const _)
      refine (hd'.hasDerivWithinAt.congr_deriv ?_).congr
        (fun s hs => congrArg (fun L => L (vec i) (vec j)) (hG' s hs y hy))
        (congrArg (fun L => L (vec i) (vec j)) (hG' t ht y hy))
      rw [h.derivWithin_eq t ht y hy, ricci_congr (g' := G t)]
      · rfl
      · filter_upwards [h.isOpen.mem_nhds hy] with z hz using (hG' t ht z hz).symm
  · rintro ⟨⟨G, I, U, hI, hn, hG⟩, rfl, rfl, h⟩
    have hU := (hG.isMetricOn 0).isOpen
    refine ⟨⟨hI, hn, hU, hG.contDiffOn.congr fun p hp => (h _ hp.1 _ hp.2).symm,
      fun t ht y hy v w => ?_, fun t ht y hy v hv => ?_⟩, fun t ht y hy v w => ?_⟩
    · rw [← h t ht y hy]
      exact (hG.isMetricOn t).symm y v w
    · rw [← h t ht y hy]
      exact (hG.isMetricOn t).pos y hy v hv
    · rw [derivWithin_congr (f := fun s => G s y v w)
        (fun s hs => congrArg (fun L => L v w) (h s hs y hy).symm)
        (congrArg (fun L => L v w) (h t ht y hy).symm),
        (CoordinateFlow.hasDerivWithinAt_apply hG ht hy v w).derivWithin
          (uniqueDiffWithinAt_of_ordConnected hI hn ht), ricci_congr (g' := g t)]
      filter_upwards [hU.mem_nhds hy] with z hz using h t ht z hz

end Published3.Links.FlowData
