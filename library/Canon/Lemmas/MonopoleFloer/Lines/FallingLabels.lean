/-
The labels at the ends of trajectories of labelled data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.MonopoleFloer.Limits.Energy
import Canon.Lemmas.MonopoleFloer.Lines.ClusterLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Limits

/-!
# Labels fall along trajectories

Clusters of stationary pairs have labels which do not rise along trajectories.  So the classes of
regular data get labels which fall along trajectories between their monopoles, and the degrees in
the clusters change by the flow.

## Main results

* `FurtherProofs.MonopoleKnot.KeepsLabels.mem_of_tendsToField`: limits of pairs with a label.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.exists_gaugeField_of_isFlowLine`: the
  labels at the ends of a trajectory.
* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.exists_le_of_isLower`: the labels at the
  ends of a chain of trajectories.
-/

open Filter MonopoleFloer Relation Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)}

/-- **The limit of pairs with a label** has this label, if it is stationary. -/
theorem KeepsLabels.mem_of_tendsToField {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {B : ℕ → ℝ} {n : ℕ} {ρ E : ℝ} (hk : KeepsLabels he u lab (fun _ : Unit => q) B n ρ E)
    (hlab : IsLabelling he u lab) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {y : MonopoleFloer.Field Y} (hy : IsStationary he u q y) (hzy : TendsToField e atTop z y)
    {m : Λ} (hm : ∀ᶠ t in atTop, z t ∈ lab m) : y ∈ lab m := by
  have hs := isSmoothField_slice hz
  obtain ⟨m', hm'⟩ := hk.exists_mem (w := fun _ => 1) (x := y) (fun _ => zero_le_one) (by simp)
    (by simpa using hy) fun k r hr => by
      obtain ⟨t, ht, ht'⟩ := (hm.and (((tendsToField_iff he hs hy.smooth).1
        hzy k).eventually_lt_const hr)).exists
      exact ⟨m, z t, ht, hs t, ht'⟩
  obtain ⟨t, ht, ht'⟩ := (hm.and (hlab.eventually_mem hz hy.smooth hzy hm')).exists
  exact hlab.eq_of_mem ht ht' ▸ hm'

end

namespace SliceDatum.LabelledDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X : D.LabelledDatum lab a}

/-- The label of a class is that of its representatives. -/
theorem label_eq {g : X.toChange.datum.CriticalClass} {m : GradedLabel A}
    (hg : ∃ y ∈ lab m, g.IsRepresentedBy y) : X.label g = m.label := by
  obtain ⟨y, hym, hy⟩ := hg
  obtain ⟨k, hk⟩ :=
    exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hy.isMonopole.smooth)
  exact (X.hasClusters.eq_of_mem hy hk hym).1

variable {l : GradedLabel A} {B : ℕ → ℝ} {n : ℕ} {κ b ε E β E' : ℝ}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) (ha : A l.label ≤ a) (hκ : 0 < κ)
  (hX : X.toChange.datum.IsLevelled lab κ b a ε) (hε : ε ≤ 1) (hE : 4 * ((a + 4) / κ) ≤ E)
  (hk : KeepsLabels D.isLocalFrameOn D.field lab (fun _ : Unit => X.perturbation) B n β E')
  (hF : ∀ {z : ℝ → MonopoleFloer.Field D.Slice} {m},
    IsFlowOn D.isLocalFrameOn D.field (fun _ => X.perturbation) univ z →
    (∀ s t, s ≤ t → ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 z τ) ^ 2 ≤ E) → m ≤ l →
      (∀ᶠ t in atBot, z t ∈ lab m) → ∃ m' ≤ m, ∀ᶠ t in atTop, z t ∈ lab m')
  {m : GradedLabel A} (hm : m ≤ l) {g g' : X.toChange.datum.CriticalClass}
include hlab ha hκ hX hε hE hk hF hm

/-- A trajectory from a pair with a label has bounded energy, and its end has a label. -/
private theorem exists_le_of_isFlowLine {y z : MonopoleFloer.Field D.Slice}
    {w : ℝ → MonopoleFloer.Field D.Slice} (hy : g.IsRepresentedBy y) (hz : g'.IsRepresentedBy z)
    (hw : IsFlowLine D.isLocalFrameOn D.field X.perturbation y z w) (hym : y ∈ lab m) :
    (∀ s t, s ≤ t → ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 w τ) ^ 2 ≤ E) ∧
      ∃ m' ≤ m, z ∈ lab m' := by
  have hys := hy.isMonopole.smooth
  have hzs := hz.isMonopole.smooth
  obtain ⟨k, hyk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hys)
  obtain ⟨k', hzk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hzs)
  have h0 : 0 ≤ k - k' := by
    rw [HasDegree.sub_eq_flow hyk hzk hys hzs]
    exact X.isRegular.flow_nonneg hy.isGenerator hz.isGenerator hw
  have h1 : X.toChange.datum.functional y - X.toChange.datum.functional z ≤ (a + 4) / κ := by
    have h1 := (abs_le.1 (hX.abs_sub_le hy.isMonopole.toIsStationary hyk hym)).2
    have h2 := hX.neg_two_le hz.isMonopole.toIsStationary hzk
    have h3 : A m.label ≤ A l.label := by
      obtain rfl | h := hm
      exacts [le_rfl, h.1.le]
    have h4 : 0 ≤ κ * (2 * Real.pi ^ 2 * (k - k')) := by
      have : (0 : ℝ) ≤ k - k' := by exact_mod_cast h0
      positivity
    rw [le_div_iff₀ hκ]
    simp only [value] at h1 h2
    linarith
  have hE' (s t : ℝ) (hst : s ≤ t) :
      ∫ τ in s..t, fieldNorm D.frame 0 (timeDeriv 1 w τ) ^ 2 ≤ E := by
    have h2 (τ : ℝ) : fieldNorm D.frame 0 (timeDeriv 1 w τ) =
        fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field X.perturbation (w τ)) := by
      rw [hw.flow]
      simp [fieldNorm, derivNormSq]
    simp only [h2]
    refine (integral_gradient_le (D := X.toChange.datum) hys hzs hw hst).trans ?_
    linarith
  obtain ⟨m', hm', h2⟩ := hF ⟨hw.smooth, fun t _ => hw.flow t⟩ hE' hm
    (hlab.eventually_mem hw.smooth hys hw.tendsto_atBot hym)
  exact ⟨hE', m', hm', hk.mem_of_tendsToField hlab hw.smooth hz.isMonopole.toIsStationary
    hw.tendsto_atTop h2⟩

/-- **The labels at the ends** of a trajectory, up to gauge transformations. -/
theorem exists_gaugeField_of_isFlowLine {y z : MonopoleFloer.Field D.Slice}
    {w : ℝ → MonopoleFloer.Field D.Slice} (hg : ∃ y ∈ lab m, g.IsRepresentedBy y)
    (hy : g.IsRepresentedBy y) (hz : g'.IsRepresentedBy z)
    (hw : IsFlowLine D.isLocalFrameOn D.field X.perturbation y z w) :
    ∃ γ ∈ gaugeGroup D.Slice, ∃ m' ≤ m, gaugeField D.isLocalFrameOn D.field γ y ∈ lab m ∧
      gaugeField D.isLocalFrameOn D.field γ z ∈ lab m' ∧
      (∀ s t, s ≤ t → ∫ τ in s..t, fieldNorm D.frame 0
        (timeDeriv 1 (fun t => gaugeField D.isLocalFrameOn D.field γ (w t)) τ) ^ 2 ≤ E) ∧
      X.label g' = m'.label ∧
      X.degree g' + m'.degree = X.degree g + m.degree - X.toChange.datum.flow y z := by
  obtain ⟨y₀, hy₀m, hy₀⟩ := hg
  obtain ⟨γ, hγ, rfl⟩ := hy.iff.1 hy₀
  have hys := hy.isMonopole.smooth
  have hzs := hz.isMonopole.smooth
  have hz₀ := hz.gaugeField hγ
  have hy₀s := hy₀.isMonopole.smooth
  have hz₀s := hz₀.isMonopole.smooth
  obtain ⟨h1, m', hm', hz₀m⟩ := exists_le_of_isFlowLine hlab ha hκ hX hε hE hk hF hm hy₀ hz₀
    (hw.gaugeField D.contMDiff_field D.field_ne_zero X.isTame hys hzs hγ) hy₀m
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hy₀s)
  obtain ⟨k', hk'⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := X.toChange.datum) hz₀s)
  have h2 := HasDegree.sub_eq_flow hk hk' hy₀s hz₀s
  rw [flow_gaugeField_gaugeField hγ hys hzs] at h2
  have h3 := X.hasClusters.eq_of_mem hy₀ hk hy₀m
  have h4 := X.hasClusters.eq_of_mem hz₀ hk' hz₀m
  exact ⟨γ, hγ, m', hm', hy₀m, hz₀m, h1, h4.1, by omega⟩

/-- **The labels fall along chains of trajectories.** -/
theorem exists_le_of_isLower {k k' : ℤ} (hg : ∃ y ∈ lab m, g.IsRepresentedBy y)
    (h : ReflTransGen X.counted.IsLower (g, k) (g', k')) :
    ∃ m' ≤ m, (∃ z ∈ lab m', g'.IsRepresentedBy z) ∧
      X.degree g' + m'.degree = X.degree g + m.degree - (k - k') := by
  have H (p : X.toChange.datum.CriticalClass × ℤ) (h : ReflTransGen X.counted.IsLower (g, k) p) :
      ∃ m' ≤ m, (∃ z ∈ lab m', p.1.IsRepresentedBy z) ∧
        X.degree p.1 + m'.degree = X.degree g + m.degree - (k - p.2) := by
    induction h with
    | refl => exact ⟨m, le_rfl, hg, by simp⟩
    | @tail q p _ hq ih =>
      obtain ⟨m', hm', hg', h1⟩ := ih
      obtain ⟨x, y, w, hx, hy, hw, h2⟩ := hq
      obtain ⟨γ, hγ, m'', hm'', -, h3, -, -, h4⟩ := exists_gaugeField_of_isFlowLine hlab ha hκ hX
        hε hE hk hF (hm'.trans hm) hg' hx hy hw
      refine ⟨m'', hm''.trans hm', ⟨_, h3, hy.gaugeField hγ⟩, ?_⟩
      have h5 : X.toChange.datum.flow x y = q.2 - p.2 := h2
      omega
  exact H (g', k') h

end SliceDatum.LabelledDatum

end FurtherProofs.MonopoleKnot
