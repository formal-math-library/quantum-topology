/-
The caps of the band of a saddle on a level below the saddle.
-/
import Canon.Lemmas.Sutured.Slides.Realise.SaddleBand

/-!
# The caps of a saddle on a lower level

The orbits through the two small discs across the contracting axis of a saddle go down to a
level below it without meeting another zero, when there is none in between.  Their crossing
points cap off the two sides of the band of the saddle: this is the surgery of the level at the
circle of the saddle.

## Main results

* `Sutured.IsSaddleChart.exists_time_cap`: the orbits of the discs reach the lower level.
* `Sutured.IsSaddleChart.exists_leftInverse_cap`: the caps are immersed.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.IsSaddleChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {p : M} {k : Fin 3}
  {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {ρ η σ c : ℝ} {u : ℂ}
  (hΦ : IsSaddleChart v p k Φ) (h : IsHeightFlow v g Θ) (H : IsSaddleBand Φ g Θ k ρ η)
include hΦ h H

/-- An orbit of a small disc goes down to a level with no zero between it and the saddle. -/
theorem exists_time_cap (hz : ∀ q, g q ∈ Ico c (g p) → v q ≠ 0) (hσ : |σ| = ρ) (hu : ‖u‖ ≤ η)
    (hc : c ≤ g (Φ.symm (saddlePoint k σ u))) :
    v (Φ.symm (saddlePoint k σ u)) ≠ 0 ∧
      ∃ t, g (Θ t (Φ.symm (saddlePoint k σ u))) = c := by
  have hρ := H.radius_pos
  have hm := H.mem_target σ u (by linarith) (hu.trans (by linarith [H.le]))
  have hne := hΦ.field_saddlePoint_ne_zero hm
    (Or.inl (show σ ≠ 0 from fun h0 => hρ.ne' (by rw [← hσ, h0, abs_zero])))
  refine ⟨hne, ?_⟩
  have hlt : g (Φ.symm (saddlePoint k σ u)) < g p := by
    rw [← hΦ.symm_zero]
    exact H.height_lt σ u hσ hu
  have hempty : {q | v q = 0 ∧ g q ∈ Icc c (g (Φ.symm (saddlePoint k σ u)))} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun q hq => hz q ⟨hq.2.1, hq.2.2.trans_lt hlt⟩ hq.1
  rcases h.exists_time_or_tendsto_atBot hne hc (hempty ▸ finite_empty) with ht | ⟨q, hq, hqc, -⟩
  · exact ht
  · exact absurd hq (hz q ⟨hqc.1, hqc.2.trans_lt hlt⟩)

/-- A cap is smooth, and near each of its points a smooth map of the manifold reads the disc back
from it. -/
theorem exists_leftInverse_cap (hσ : |σ| = ρ) (hu : ‖u‖ < η)
    (hex : ∃ t, g (Θ t (Φ.symm (saddlePoint k σ u))) = c) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞
        (fun x => levelPoint g Θ c (Φ.symm (saddlePoint k σ x))) u ∧
      ∃ R : M → ℂ,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ R (levelPoint g Θ c (Φ.symm (saddlePoint k σ u))) ∧
          ∀ᶠ x in 𝓝 u, R (levelPoint g Θ c (Φ.symm (saddlePoint k σ x))) = x := by
  have hρ := H.radius_pos
  have hσ0 : σ ≠ 0 := fun h0 => hρ.ne' (by rw [← hσ, h0, abs_zero])
  have hu2 : ‖u‖ < 2 * ρ := hu.trans_le (by linarith [H.le])
  set X : ℂ → M := fun x => Φ.symm (saddlePoint k σ x)
  have hm : saddlePoint k σ u ∈ Φ.target := H.mem_target σ u (by linarith) hu2.le
  have hXi : X u ∈ (𝓡∂ 3).interior M := hΦ.subset_interior (Φ.map_target hm)
  have hXv : v (X u) ≠ 0 := hΦ.field_saddlePoint_ne_zero hm (Or.inl hσ0)
  have hXs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ X u :=
    (hΦ.smooth_symm.contMDiffAt (Φ.open_target.mem_nhds hm)).comp u
      (f := fun x : ℂ => saddlePoint k σ x)
      ((contDiff_saddlePoint k).comp (contDiff_const.prodMk contDiff_id)).contMDiff.contMDiffAt
  refine ⟨(h.contMDiffAt_flow_levelTime hXi hXv hex).comp u hXs, ?_⟩
  set τ₀ := levelTime g Θ c (X u)
  set ξ : M → EuclideanSpace ℝ (Fin 3) := fun y => Φ (Θ (-τ₀) y)
  set R : M → ℂ := fun y => (ξ y k / σ) • planeProjection k (ξ y)
  have hback : Θ (-τ₀) (levelPoint g Θ c (X u)) = X u := h.flow_neg_flow _ _
  refine ⟨R, ?_, ?_⟩
  · have hξ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ξ (levelPoint g Θ c (X u)) :=
      (hΦ.smooth.contMDiffAt (hback.symm ▸ Φ.open_source.mem_nhds (Φ.map_target hm))).comp _
        (h.contMDiffAt_time _ ((h.mem_interior_iff _ _).2 hXi))
    refine ContMDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin 3) =>
      (x k / σ) • planeProjection k x) (levelPoint g Θ c (X u)) (ContDiff.contMDiff ?_).contMDiffAt
      hξ
    exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.div_const σ).smul
      (planeProjection k).contDiff
  · have hδ : ContinuousAt (fun x => -τ₀ + levelTime g Θ c (X x)) u :=
      continuousAt_const.add ((h.continuousAt_levelTime hXv hex).comp hXs.continuousAt)
    have hn : ContinuousAt (fun x : ℂ => ‖x‖) u := continuous_norm.continuousAt
    have hsmall : ∀ᶠ x in 𝓝 u, ‖x‖ < 2 * ρ ∧
        Real.exp (-(-τ₀ + levelTime g Θ c (X x))) * ρ < 2 * ρ ∧
        Real.exp (-τ₀ + levelTime g Θ c (X x)) * ‖x‖ < 2 * ρ := by
      refine (hn.eventually (eventually_lt_nhds hu2)).and
        (((hδ.neg.rexp.mul continuousAt_const).eventually (eventually_lt_nhds ?_)).and
          ((hδ.rexp.mul hn).eventually (eventually_lt_nhds ?_)))
      · simp [τ₀]; linarith
      · simpa [τ₀] using hu2
    filter_upwards [hsmall] with x ⟨hx1, hx2, hx3⟩
    set δ := -τ₀ + levelTime g Θ c (X x)
    have hξ : ξ (levelPoint g Θ c (X x)) =
        saddlePoint k (Real.exp (-δ) * σ) (Real.exp δ • x) := by
      have hq : Θ (-τ₀) (levelPoint g Θ c (X x)) =
          Φ.symm (saddlePoint k (Real.exp (-δ) * σ) (Real.exp δ • x)) := by
        rw [show Θ (-τ₀) (levelPoint g Θ c (X x)) = Θ δ (X x) from (h.map_add _ _ _).symm]
        exact hΦ.flow_symm_saddlePoint h H.mem_target (by linarith) hx1.le
          (by rw [hσ]; exact hx2.le) hx3.le
      show Φ (Θ (-τ₀) _) = _
      rw [hq, Φ.right_inv (H.mem_target _ _ ?_ ?_)]
      · rw [abs_mul, Real.abs_exp, hσ]; exact hx2.le
      · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]; exact hx3.le
    show (ξ _ k / σ) • planeProjection k (ξ _) = x
    rw [hξ, saddlePoint_apply_self, planeProjection_saddlePoint, smul_smul,
      mul_div_assoc, div_self hσ0, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul]

end Sutured.IsSaddleChart

end
