/-
The ends of trajectories with given labels, read backwards.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.LabelledFlow
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine
import Canon.Lemmas.SeibergWitten.VortexSurface.LimitEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# The ends of reversed trajectories

A rigid trajectory for an exact one-form is a solution `s` that is read backwards. If its ends are
the only monopoles with their labels, all trajectories with these labels have the same ends as `s`,
up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRigidLine.exists_isMovingLine_reverseField`
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- **Trajectories with given labels**, read backwards, have the ends of `s`. -/
theorem IsRigidLine.exists_isMovingLine_reverseField {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    {ξ : D.Slice → Fin 3 → ℝ} {S : ℝ} {n : ℕ} {b : Fin n → ℝ → ℝ}
    {η : Fin n → D.Slice → Fin 3 → ℝ} {left right x₁ x₂ : MonopoleFloer.Field D.Slice}
    {s : ℝ → MonopoleFloer.Field D.Slice}
    (h : D.IsRigidLine (fun _ => exactForm D.isLocalFrameOn ξ) S b η left right (reverseField s))
    (hs : IsMovingLine he u (fun _ => exactForm D.isLocalFrameOn ξ) x₁ x₂ s)
    {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {β : ℝ → ℝ} {a δ E : ℝ}
    (hlab : D.IsClusterLabelling lab w κ β a δ E) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hw : w t = exactForm D.isLocalFrameOn ξ) {l m l' m' : GradedLabel A}
    (hl : D.IsOnlyPair lab l ξ left) (hm : D.IsOnlyPair lab m ξ right) (hl' : l'.label = l.label)
    (hm' : m'.label = m.label) {v : ℝ → MonopoleFloer.Field D.Slice}
    (hv : D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l' m' v) :
    ∃ y, IsMovingLine he u (fun _ => exactForm D.isLocalFrameOn ξ) y x₂ (reverseField v) ∧
      ∃ γ ∈ gaugeGroup D.Slice, gaugeField he u γ y = x₁ := by
  have hu0 := D.field_ne_zero
  have hu0' (y : D.Slice) : u y ≠ 0 := fun h0 => hu0 y (by simp [ho.field, h0])
  have hrev : reverseField (reverseField s) = s := funext fun t => by simp [reverseField]
  -- the monopoles with these labels are not degenerate
  have hn {l₀ k : GradedLabel A} {x p : MonopoleFloer.Field D.Slice} {t : ℝ}
      (hx : D.IsOnlyPair lab l₀ ξ x) (hxn : (D.perturb (h.isTame t)).IsNondegenerate x)
      (hp : p ∈ lab k) (hk : k.label = l₀.label) (hps : IsStationary D.isLocalFrameOn D.field
        (exactPerturbation D.isLocalFrameOn ξ) p) :
      (D.perturb (h.isTame t)).IsNondegenerate p := by
    obtain ⟨g, hg, rfl⟩ := hx.exists_eq hps hp hk
    have h1 := SliceDatum.IsNondegenerate.gaugeField (D := D.perturb (h.isTame t)) hxn
      (inv_mem_gaugeGroup hg)
    exact gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hg p ▸ h1
  obtain ⟨x', hx', y', hy', hxn, hyn, h1, h2⟩ := h.exists_isMovingLine_of_label hv.isFlowOn
    hlab.isLabelling (fun g hg m x hx hxs => by
      obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs)
      obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) (isSmoothField_gaugeField
        (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field hu0) hg hxs))
      exact ⟨⟨m.label, m.degree + j - i⟩, rfl, hlab.gaugeField_mem hg hx hxs hi hj⟩)
    (fun _ _ => hw ▸ hlab.keepsLabels ht (fun _ => 1) 0) ⟨E, hv.integral_le⟩
    (fun k p hp => ⟨fun hk => hn (t := -S) hl h.isNondegenerate_left hp (hk.trans hl'),
      fun hk => hn (t := S) hm h.isNondegenerate_right hp (hk.trans hm')⟩) hv.eventually_atBot
    hv.eventually_atTop
  obtain ⟨g, hg, h3⟩ := hl.exists_eq hxn.1.toIsStationary hx' hl'
  obtain ⟨g', hg', h4⟩ := hm.exists_eq hyn.1.toIsStationary hy' hm'
  obtain ⟨γ, hγ, h5⟩ := hs.exists_tendsto_atTop
  -- the ends of `s`
  have h6 := tendsToField_reverseField ho.symm tendsto_neg_atTop_atBot h.isMovingLine.tendsto_atBot
  have h7 := tendsToField_reverseField ho.symm tendsto_neg_atBot_atTop h.tendsto_atTop
  rw [hrev] at h6 h7
  have h8 := TendsToField.eq h6 h5
  have h9 := TendsToField.eq h7 hs.tendsto_atBot
  have h10 := isFlowOn_reverseField (he' := he) ho.symm hv.isFlowOn
  refine ⟨oppositeField y', ⟨h10.1, fun t => h10.2 t trivial,
    tendsToField_reverseField ho.symm tendsto_neg_atBot_atTop h2, fun y => γ y * (g y)⁻¹,
    mul_mem_gaugeGroup hγ (inv_mem_gaugeGroup hg), ?_⟩, g', hg', ?_⟩
  · have h11 := tendsToField_reverseField ho.symm tendsto_neg_atTop_atBot h1.tendsto_atBot
    rwa [← gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 hg x', h3,
      ← ho.symm.gaugeField D.isLocalFrameOn he, h8,
      gaugeField_gaugeField hu0' (inv_mem_gaugeGroup hg) hγ] at h11
  · rw [ho.symm.gaugeField D.isLocalFrameOn he, h4, h9]

end FurtherProofs.MonopoleKnot.SliceDatum
