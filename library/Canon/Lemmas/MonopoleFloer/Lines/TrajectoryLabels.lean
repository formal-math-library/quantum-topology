/-
The labels of trajectories of monopole Floer theory for perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterActions
import Canon.Lemmas.MonopoleFloer.Lines.LabelledFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits

/-!
# The labels of trajectories

The stationary pairs of a one-form may lie in clusters with labels that do not rise along
trajectories.  Then each trajectory of a near regular datum leads from one label to another one,
which is not above the first.  So the labels fall along chains of trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_labels`
-/

open Filter MonopoleFloer Relation Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {Λ : Type*} {A : Λ → ℝ}

/-- The labels at the ends of a trajectory, and their degrees. -/
private theorem LabelledDatum.exists_isLabelledFlow {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a κ b ρ E : ℝ}
    {X : D.LabelledDatum lab a} (hlab : IsLabelling D.isLocalFrameOn D.field lab)
    (hk : KeepsLabels D.isLocalFrameOn D.field lab (fun _ : Unit => X.perturbation) (fun _ => 1) 0 ρ
      E) (hρ : 0 ≤ ρ) (hκ : 0 < κ) (h : X.toChange.datum.IsLevelled lab κ b a 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {g g' : X.toChange.datum.CriticalClass} {k : ℤ}
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : X.toChange.datum.IsTrajectoryOfIndex g g' k z)
    (hg : A (X.label g) ≤ a) : ∃ l m, D.IsLabelledFlow lab X.perturbation E l m z ∧ m ≤ l ∧
      l.label = X.label g ∧ m.label = X.label g' ∧
      l.degree + X.degree g = m.degree + X.degree g' + k := by
  obtain ⟨x, y, hx, hy, hz, rfl⟩ := hz
  have hxs := hx.isMonopole.smooth
  have hys := hy.isMonopole.smooth
  obtain ⟨l, hl⟩ := X.hasClusters.exists_mem_of_isRepresentedBy hlab hg hx
  obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hxs)
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hys)
  have h1 := HasDegree.sub_eq_flow hi hj hxs hys
  have h2 := X.isRegular.flow_nonneg hx.isGenerator hy.isGenerator hz
  obtain ⟨h3, h4⟩ := X.hasClusters.eq_of_mem hx hi hl
  have h5 := h.value_sub_le hκ h (by simp) le_rfl hx.isMonopole.toIsStationary hi hl (h3 ▸ hg)
    hy.isMonopole.toIsStationary hj (by omega)
  have h6 := X.toChange.datum.functional_le_of_isFlowLine hxs hys hz
  have hE' (s t : ℝ) (hst : s ≤ t) :
      ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 z τ) ^ 2 ≤ E := by
    refine (Change.integral_timeDeriv_le (c := X.toChange) hxs hys hz hst).trans ?_
    simp only [value] at h5
    linarith
  obtain ⟨m, hm, hym⟩ := hk.exists_le_of_tendsToField hlab hz.smooth
    (isBlend_apply le_rfl (fun _ => zero_le_one) hρ ()) hz.flow hE' hxs hz.tendsto_atBot
    hz.tendsto_atTop (i := ()) hy.isMonopole.toIsStationary hl
  obtain ⟨h7, h8⟩ := X.hasClusters.eq_of_mem hy hj hym
  exact ⟨l, m, ⟨⟨hz.smooth, fun t _ => hz.flow t⟩, hE', hlab.eventually_mem hz.smooth hxs
    hz.tendsto_atBot hl, hlab.eventually_mem hz.smooth hys hz.tendsto_atTop hym⟩, hm, h3.symm,
    h7.symm, by omega⟩

variable {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E : ℝ}

/-- **The labels of trajectories** of near data, and those of chains of trajectories. -/
theorem IsClusterLabelling.eventually_exists_labels (h : D.IsClusterLabelling lab w κ b a η E)
    {c : D.Slice → Fin 3 → ℝ} (hc : D.perturbation = fun _ => (c, 0)) (hκ : 0 < κ) (hη : 2 * η ≤ 1)
    (hE : 5 * ((a + 4) / κ) + 2 ≤ E) {t : ℝ} (ht : t ∈ Icc 0 1) {q} (hq : D.TendsToForm q (w t)) :
    ∀ᶠ n in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q n →
      (∀ {g g' k z}, X.toChange.datum.IsTrajectoryOfIndex g g' k z → A (X.label g) ≤ a →
        ∃ l m, D.IsLabelledFlow lab (q n) E l m z ∧ m ≤ l ∧ l.label = X.label g ∧
          m.label = X.label g' ∧ l.degree + X.degree g = m.degree + X.degree g' + k) ∧
      ∀ {p p'}, ReflTransGen X.toChange.datum.IsLower p p' → A (X.label p.1) ≤ a →
        X.label p'.1 = X.label p.1 ∧ X.degree p.1 - p.2 = X.degree p'.1 - p'.2 ∨
          A (X.label p'.1) < A (X.label p.1) ∧ X.degree p.1 - p.2 < X.degree p'.1 - p'.2 := by
  obtain ⟨ρ, hρ, h1⟩ := hq.exists_keepsLabels h.isLabelling (h.isTame t)
    (h.keepsLabels ht (fun _ => 1) 0)
  filter_upwards [h1, h.eventually_isLevelled hc ht hq (ε := 1) (by linarith) one_pos]
    with n h1 h2 X hX
  rw [← hX] at h1 h2 ⊢
  have h3 : X.toChange.datum.IsLevelled lab κ (b t) a 1 := by
    have h3 := h2 X.isTame
    exact ⟨h3.neg_two_le, h3.exists_mem, h3.abs_sub_le⟩
  have key {g g' k z} (hz : X.toChange.datum.IsTrajectoryOfIndex g g' k z)
      (hg : A (X.label g) ≤ a) := X.exists_isLabelledFlow h.isLabelling h1 hρ.le hκ h3 hE hz hg
  refine ⟨key, fun {p p'} hp hpa => ?_⟩
  induction hp with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @tail p' p'' _ hp' ih =>
    obtain ⟨x, y, z, hx, hy, hz, hk⟩ := hp'
    have h4 : A (X.label p'.1) ≤ a := by
      obtain h4 | h4 := ih
      exacts [h4.1 ▸ hpa, h4.1.le.trans hpa]
    obtain ⟨l, m, -, hm, h5, h6, h7⟩ := key ⟨x, y, hx, hy, hz, hk⟩ h4
    rw [← h5] at ih
    rw [← h6]
    obtain rfl | ⟨h8, h9⟩ := hm
    · exact ih.imp (.imp_right fun h => by omega) (.imp_right fun h => by omega)
    · refine .inr ?_
      obtain ⟨h10, h11⟩ | ⟨h10, h11⟩ := ih
      exacts [⟨h10 ▸ h8, by omega⟩, ⟨h8.trans h10, by omega⟩]

end FurtherProofs.MonopoleKnot.SliceDatum
