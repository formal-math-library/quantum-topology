/-
Lines with a region that have one solution.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.Competitors
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxCondition
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionLine

/-!
# Lines with a region that have one solution

For moving one-forms with a region we know a rigid solution between two monopoles with the same
label. If all other solutions of bounded energy between these monopoles are gauge transforms of it,
it is the only one in the region.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionLine.isOnlyIn`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
  {R E₀ h₀ a ε E C v α v' S φ : ℝ} {ξ : ℝ → D.Slice → Fin 3 → ℝ}

/-- **The only solution in the region**: a rigid solution from a label to the same label, if all
solutions of bounded energy between its ends are gauge transforms of it. -/
theorem IsRegionLine.isOnlyIn (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ)
    {b : Fin 0 → ℝ → ℝ} {η : Fin 0 → D.Slice → Fin 3 → ℝ} {x y : MonopoleFloer.Field D.Slice}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : D.IsRigidLine (fun t => exactForm D.isLocalFrameOn (ξ t)) (S + 22) b η x y z)
    (hx : D.IsOnlyPair lab l (ξ (-S)) x) (hy : D.IsOnlyPair lab l (ξ S) y) {K : ℝ}
    (hK : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ K)
    (hφ : |D.velocityFlux ξ z - φ| ≤ R) (hE : 12 * K + 2 * R < E)
    (honly : ∀ x' y' w, IsMovingLine D.isLocalFrameOn D.field
        (fun t => exactForm D.isLocalFrameOn (ξ t)) x' y' w →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 w t) ^ 2 ≤ E) →
      (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x' = x) →
      (∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y' = y) →
        ∃ g ∈ gaugeGroup D.Slice, ∀ t, gaugeField D.isLocalFrameOn D.field g (w t) = z t)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : TameFamily D.isLocalFrameOn D.field H) :
    hz.IsOnlyIn Q fun w => (D.velocityFlux ξ w - φ) ^ 2 - R ^ 2 := by
  have he := D.isLocalFrameOn
  have hu0 := D.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he D.field D.contMDiff_field hu0
  have hS := h.nonneg
  have hR : 0 ≤ R := (abs_nonneg _).trans hφ
  have hK0 : 0 ≤ K := by simpa using hK 0 0 le_rfl
  obtain ⟨b₁, b₂, h₁, h₂, -⟩ := h.exists_isLevelEnd
  have hα := h.isSmooth.deriv
  have hα0 (t : ℝ) (ht : S + 22 ≤ |t|) : (fun y => deriv (fun t => ξ t y) t) = 0 := by
    rcases le_abs.1 ht with ht | ht
    · have h1 : ξ =ᶠ[𝓝 t] fun _ => ξ S :=
        (eventually_gt_nhds (show S < t by linarith)).mono fun s hs => h.eq_right hs.le
      exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
    · have h1 : ξ =ᶠ[𝓝 t] fun _ => ξ (-S) :=
        (eventually_lt_nhds (show t < -S by linarith)).mono fun s hs => h.eq_left hs.le
      exact funext fun y => (h1.fun_comp (· y)).deriv_eq.trans (deriv_const t _)
  have hB : D.IsPathCondition (D.velocityFlux ξ) := isPathCondition_curvatureFlux hα hα0
  intro w hw _ hBw hd hnear
  have hwφ : |D.velocityFlux ξ w - φ| ≤ R := abs_le_of_sq_le_sq (by linarith) hR
  have h3 : D.velocityFlux ξ w - D.velocityFlux ξ z ≤ 2 * R := by
    have h4 := abs_le.1 hwφ
    have h5 := abs_le.1 hφ
    linarith
  obtain ⟨hE1, hE2⟩ := hz.integral_sq_le_of_drop_le (by linarith) hw hα hα0 (fun t y k =>
    (SeibergWitten.LargeField.deriv_frameCurl h.isSmooth k t y).trans (congrArg
      (fun f => frameCurl D.isLocalFrameOn f k y) (funext₂ fun i y =>
        (hasDerivAt_pi.1 (h.isSmooth.differentiableAt y t).hasDerivAt i).deriv))) hK h3 hd
  have hgE {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) (a b : ℝ) (hab : a ≤ b) :
      ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1
        (fun t => gaugeField D.isLocalFrameOn D.field g (w t)) t) ^ 2 ≤ E := by
    simp only [timeDeriv_gaugeField he _ hw.1, fieldNorm_zero_turnField hu0 hg]
    exact (hE1 a b hab).trans (by linarith)
  have hl : ξ (-(S + 22)) = ξ (-S) := h.eq_left (by linarith)
  have hr : ξ (S + 22) = ξ S := h.eq_right (by linarith)
  obtain ⟨γ, hγ, -, -, x', y', h4, h5, h6⟩ := hz.exists_isMovingLine_of_forall_eq hw
    h₁.isClusterLabelling.isLabelling
    (fun g hg m x hx hxs k l hk hl => h₁.isClusterLabelling.gaugeField_mem hg hx hxs hk hl)
    (E := E) (by
      rintro t (rfl | rfl)
      · simp only [hl]
        exact h₁.isClusterLabelling.keepsLabels (t := 0) (by simp) _ _
      · simp only [hr]
        exact h₂.isClusterLabelling.keepsLabels (t := 0) (by simp) _ _)
    (by linarith) ⟨_, hE1⟩ (l := fun _ => l) hx.mem hy.mem
    (fun m p hp hm hps => hx.exists_eq (y := p) (hl ▸ hps) hp hm)
    (fun m p hp hm hps => hy.exists_eq (y := p) (hr ▸ hps) hp hm)
    (fun g hg m hm hmw => by
      obtain ⟨m', hm', h4⟩ := h.exists_le (hw.gaugeField D.contMDiff_field hu0 hg fun t _ x hx =>
        apply_gaugeField_of_isTame (hz.isTame t) hu0 hdir hg hx) (hgE hg)
        (by rwa [hB.apply_gaugeField hw.1 hg]) hm hmw
      exact ⟨m', h4, fun h5 => ⟨hm.antisymm (h5.trans hm'), (hm'.trans hm).antisymm h5⟩⟩) hnear
  obtain ⟨g, hg, h7⟩ := honly x' y' _ h4 (hgE hγ) h5 h6
  refine ⟨_, mul_mem_gaugeGroup hγ hg, fun t => ?_⟩
  rw [← h7 t, gaugeField_gaugeField hu0 hg hγ]

end FurtherProofs.MonopoleKnot.SliceDatum
