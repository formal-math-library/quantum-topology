/-
The stationary pairs of perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.MonopoleFloer.Stable.SmallChanges

/-!
# Stationary pairs of near perturbations

The stationary pairs of perturbations which tend to a one-form subconverge to those of the one-form,
up to gauge transformations. So each of them is near one for the one-form, with the same labels, and
the extended Hessians and the values of the functional are near each other.

## Main results

* `FurtherProofs.MonopoleKnot.IsLabelling.eventually_mem_iff`: limits have the same labels.
* `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm.eventually_exists_isStationary`: the
  stationary pairs of near perturbations.
-/

open Filter Manifold MonopoleFloer SeibergWitten Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Pairs which tend to a pair have its labels in the end, if limits of pairs with labels have
labels. -/
theorem IsLabelling.eventually_mem_iff {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
    {lab : Λ → Set (MonopoleFloer.Field Y)} (h : IsLabelling he u lab) {y : MonopoleFloer.Field Y}
    (hy : IsSmoothField y)
    (hm : (∀ k, ∀ r > 0, ∃ m, ∃ x ∈ lab m, IsSmoothField x ∧ fieldNorm e k (x - y) < r) →
      ∃ m, y ∈ lab m) {z : ℕ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothField (z n))
    (hzy : ∀ k, Tendsto (fun n => fieldNorm e k (z n - y)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ m, z n ∈ lab m ↔ y ∈ lab m := by
  by_cases hm' : ∃ m, y ∈ lab m
  · obtain ⟨m, hm⟩ := hm'
    obtain ⟨k, r, hr, h1⟩ := h.exists_forall_mem hm hy
    filter_upwards [(hzy k).eventually_lt_const hr] with n hn m'
    have h2 := h1 _ (hz n) hn
    exact ⟨fun h3 => h.eq_of_mem h2 h3 ▸ hm, fun h3 => h.eq_of_mem hm h3 ▸ h2⟩
  · have h1 := mt hm hm'
    push Not at h1
    obtain ⟨k, r, hr, h1⟩ := h1
    filter_upwards [(hzy k).eventually_lt_const hr] with n hn m
    exact iff_of_false (fun h2 => (h1 m _ h2 (hz n)).not_gt hn) fun h2 => hm' ⟨m, h2⟩

namespace SliceDatum

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}

/-- **The stationary pairs** of perturbations near a one-form are near those for the one-form and
have the same labels. -/
theorem TendsToForm.eventually_exists_isStationary
    (hlab : IsLabelling D.isLocalFrameOn D.field lab) {w : D.Slice → Fin 3 → ℝ}
    (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0))
    (hmem : ∀ x, IsStationary D.isLocalFrameOn D.field (fun _ => (w, 0)) x →
      (∀ k, ∀ r > 0, ∃ m, ∃ y ∈ lab m, IsSmoothField y ∧ fieldNorm D.frame k (y - x) < r) →
        ∃ m, x ∈ lab m) {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (h : D.TendsToForm q w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (hq : IsTame D.isLocalFrameOn D.field (q n)) x,
      IsStationary D.isLocalFrameOn D.field (q n) x → ∃ x₀,
        IsStationary D.isLocalFrameOn D.field (fun _ => (w, 0)) x₀ ∧
        ‖(D.perturb hq).zeroPart x - (D.perturb hw).zeroPart x₀‖ ≤ ε ∧
        |(D.perturb hq).value x 0 - (D.perturb hw).value x₀ 0| ≤ ε ∧
        (∀ m, x ∈ lab m ↔ x₀ ∈ lab m) ∧ (x.2 = 0 → x₀.2 = 0) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu hu0
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [not_forall, exists_prop] at h1
  choose hq x hx h1 using h1
  obtain ⟨F, _, _, _, Q, s, hs, hqQ⟩ := h
  obtain rfl : q = fun i => (fun _ => (w, 0)) + Q.map (s i) := funext₂ hqQ
  -- up to gauge transformations they tend to a stationary pair of the one-form
  let D₀ := D.perturb hw
  have hsφ := hs.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, g, hg, y, hy, hy0, hlim⟩ := (isTameFamily_change (D := D₀) (Q := Q)
    hsφ).exists_subseq_gradient_eq_zero hu hu0 hw (fun _ => tendsto_perturbation_change
      (D := D₀) (Q := Q) hsφ) (fun n => (hx n).smooth) fun n => (hx n).gradient_eq_zero
  have hy' : IsStationary he D.field (fun _ => (w, 0)) y := ⟨hy, hy0⟩
  have hz (n : ℕ) := (hx (ψ n)).gaugeField (hq _) hu0 hn (hg n)
  -- the levels are near each other
  obtain ⟨R, hR⟩ : ∃ R, fieldNorm D.frame 0 y + 2 * √((frameVolume D.frame).real univ) +
    fieldNorm D.frame 0 (w, 0) + 1 ≤ R := ⟨_, le_rfl⟩
  have hlin (S : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), S * δ ≤ r :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds |>.eventually_le_const hr
  obtain ⟨δ, ⟨h2, h3⟩, hδ, hδ1⟩ := (((hlin (3 + ‖imQCLM‖) hε).and
    (hlin (4 * R ^ 2) hε)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨K, hK, h4⟩ := exists_norm_le_fieldNorm he
  have h5 : Tendsto (fun n => K * fieldNorm D.frame 2
      (gaugeField he D.field (g n) (x (ψ n)) - y)) atTop (𝓝 0) := by
    simpa using (hlim 2).const_mul K
  have hzy {n : ℕ} {r : ℝ} (h6 : K * fieldNorm D.frame 2
      (gaugeField he D.field (g n) (x (ψ n)) - y) ≤ r) (p : D.Slice) :
      ‖(gaugeField he D.field (g n) (x (ψ n)) - y).1 p‖ ≤ r ∧
        ‖(gaugeField he D.field (g n) (x (ψ n)) - y).2 p‖ ≤ r :=
    have h8 := h4 _ ⟨(hz n).smooth.1.sub hy.1, (hz n).smooth.2.sub hy.2⟩ p
    ⟨h8.1.trans h6, h8.2.trans h6⟩
  -- limits of reducible pairs are reducible
  have h8 : ∀ᶠ n in atTop, (gaugeField he D.field (g n) (x (ψ n))).2 = 0 → y.2 = 0 := by
    by_cases hy2 : y.2 = 0
    · exact .of_forall fun _ _ => hy2
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 hy2
      filter_upwards [h5.eventually_le_const (half_pos (norm_pos_iff.2 hp))] with n hn h9
      have h10 := (hzy hn p).2
      rw [Prod.snd_sub, h9, zero_sub, Pi.neg_apply, norm_neg] at h10
      exact (half_lt_self (norm_pos_iff.2 hp)).not_ge h10 |>.elim
  obtain ⟨n, ⟨h5, h8⟩, h6, h7⟩ := (((h5.eventually_le_const hδ).and h8).and
    (((hφ.comp hψ).tendsto_atTop.eventually (IsSmallChange.eventually (D := D₀) (Q := Q) hs
      hw (isSmallChange_perturbation hδ))).and
        (hlab.eventually_mem_iff hy (hmem y hy') (fun n => (hz n).smooth) hlim))).exists
  have hg' := inv_mem_gaugeGroup (hg n)
  have hx₀ := hy'.gaugeField hw hu0 hn hg'
  have hxz := gaugeField_inv_gaugeField (he := he) hu0 (hg n) (x (ψ n))
  have hyx : gaugeField he D.field (g n) (gaugeField he D.field (fun p => (g n p)⁻¹) y) = y := by
    simpa only [inv_inv] using gaugeField_inv_gaugeField (he := he) hu0 hg' y
  refine h1 (ψ n) ⟨_, hx₀, ?_, ?_, ?_, fun h9 => ?_⟩
  · refine (IsSmallChange.norm_zeroPart_sub_le (D := D₀) (hq := hq _) h6 rfl (hx _) hx₀.smooth hδ.le
      fun p => ?_).trans h2
    have h9 := norm_gaugeField_sub (he := he) hu0 hg' (gaugeField he D.field (g n) (x (ψ n))) y p
    rw [hxz] at h9
    exact ⟨h9.1.trans_le (hzy h5 p).1, h9.2.trans_le (hzy h5 p).2⟩
  · have h9 := IsSmallChange.abs_value_sub_le (D := D₀) (hq := hq _) h6 rfl (hz n) hy' hδ.le hδ1
      (hzy h5) hR 0
    have h10 := functional_perturb_gaugeField_sub (hq (ψ n)) hx₀.smooth (hx (ψ n)).smooth (hg n)
    have h11 := functional_perturb_gaugeField_sub hw hx₀.smooth hx₀.smooth (hg n)
    rw [hyx] at h10 h11
    refine (congrArg abs ?_).trans_le (h9.trans h3)
    simp only [value]
    linarith
  · have key {a b : MonopoleFloer.Field D.Slice} (ha : IsSmoothField a) (hb : IsSmoothField b)
        (h9 : ∀ m, gaugeField he D.field (g n) a ∈ lab m → gaugeField he D.field (g n) b ∈ lab m)
        (m : GradedLabel A) (hm : a ∈ lab m) : b ∈ lab m := by
      obtain ⟨σ, -, hσ⟩ := hlab.exists_gaugeField_mem (hg n)
      obtain ⟨τ, -, hτ⟩ := hlab.exists_gaugeField_mem hg'
      have h10 := hσ _ _ hm ha
      have h11 := hτ _ _ h10 (isSmoothField_gaugeField hn (hg n) ha)
      have h12 := hτ _ _ (h9 _ h10) (isSmoothField_gaugeField hn (hg n) hb)
      rw [gaugeField_inv_gaugeField hu0 (hg n)] at h11 h12
      exact hlab.eq_of_mem h11 hm ▸ h12
    exact fun m => ⟨key (hx _).smooth hx₀.smooth (fun m => hyx.symm ▸ (h7 m).1) m,
      key hx₀.smooth (hx _).smooth (fun m => hyx.symm ▸ (h7 m).2) m⟩
  · have h10 := h8 (funext fun p => by simp [gaugeField, h9, spinorSMul])
    exact funext fun p => by simp [gaugeField, h10, spinorSMul]

end SliceDatum

end FurtherProofs.MonopoleKnot
