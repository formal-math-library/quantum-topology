import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic

/-!
# The box of a finger

The box of a finger is compact, and a disc at a point of it runs along its ray to the core.

## Main results

* `Canon.Sutured.isCompact_fingerBox`
* `Canon.Sutured.Frame.IsFingerChart.exists_core_eq_zero`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N}

/-- The box of a finger is compact. -/
theorem isCompact_fingerBox : IsCompact fingerBox := by
  have : fingerBox = Metric.closedBall (0 : ℂ) 4 ×ˢ Icc (-1 : ℝ) 1 :=
    ext fun p => by simp [fingerBox, abs_le]
  rw [this]
  exact (isCompact_closedBall _ _).prod isCompact_Icc

namespace Frame.IsFingerChart

variable {F : Frame O P} {φ : N → ℂ} {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A disc at a point of the box above the edge runs along its ray to the core. -/
theorem exists_core_eq_zero (he : F.IsFingerChart φ i M Lv e) {p : ℂ × ℝ} (hp : p ∈ fingerBox)
    (hd : e p ∈ discSet P F.core F.disc) :
    ∃ z ∈ connectedComponentIn (discSet P F.core F.disc) (e p), F.core i z = 0 := by
  have hsrc := he.box_subset hp
  have h0 : 0 ≤ p.2 := hd.1.1.lt_or_eq.elim
    (fun h => ((he.isLevelChart.pos_iff p hsrc).1 h).le)
    fun h => ((he.isLevelChart.eq_zero_iff p hsrc).1 h.symm).ge
  obtain ⟨h1, hM⟩ := (he.disc_iff p hp h0).1 hd
  set d : ℂ := p.1 / (‖p.1‖ : ℂ)
  have hd1 : ‖d‖ = 1 := he.norm_ray _ hM
  let γ : ℝ → ℂ × ℝ := fun r => ((r : ℂ) * d, p.2)
  have hn : ∀ r ∈ Icc (1 : ℝ) ‖p.1‖, ‖(γ r).1‖ = r := fun r hr => by
    simp [γ, hd1, abs_of_nonneg (zero_le_one.trans hr.1)]
  have hbox : MapsTo γ (Icc 1 ‖p.1‖) fingerBox := fun r hr =>
    ⟨(hn r hr).trans_le (hr.2.trans hp.1), hp.2⟩
  have hdisc : ∀ r ∈ Icc (1 : ℝ) ‖p.1‖, e (γ r) ∈ discSet P F.core F.disc := fun r hr => by
    refine (he.disc_iff _ (hbox hr) h0).2 ⟨(hn r hr).symm ▸ hr.1, ?_⟩
    rw [hn r hr, show (γ r).1 = (r : ℂ) * d from rfl,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith [hr.1]))]
    exact hM
  have hpre : IsPreconnected (e ∘ γ '' Icc 1 ‖p.1‖) := isPreconnected_Icc.image _
    (e.continuousOn.comp (by fun_prop) fun r hr => he.box_subset (hbox hr))
  have hend : e (γ ‖p.1‖) = e p := congrArg e <| Prod.ext
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))) rfl
  exact ⟨e (γ 1), hpre.subset_connectedComponentIn (hend ▸ mem_image_of_mem _ (right_mem_Icc.2 h1))
    (image_subset_iff.2 hdisc) (mem_image_of_mem _ (left_mem_Icc.2 h1)),
    (he.core_iff _ (hbox (left_mem_Icc.2 h1)) h0).2.2 (hn 1 (left_mem_Icc.2 h1))⟩

end Frame.IsFingerChart

end Canon.Sutured

end
