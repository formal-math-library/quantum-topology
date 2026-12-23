/-
A single monopole with a label for perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.NearStationary
import Canon.Lemmas.MonopoleFloer.Stable.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.NearTrajectories
import Canon.Lemmas.SeibergWitten.VortexSurface.OneMonopole

/-!
# One monopole with a label

Let the monopoles for a one-form lie in clusters.  If a cluster consists of one nondegenerate
monopole, up to gauge transformations, then this also holds for near perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_tendsto`: the monopole moves.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_exists_forall_eq`: it is
  the only generator with its label.
-/

open Filter Manifold MonopoleFloer SeibergWitten Set Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ}
  {κ a η E : ℝ} {b : ℝ → ℝ} {t : ℝ} {m : GradedLabel A} {x : MonopoleFloer.Field D.Slice}

/-- The stationary pairs of near perturbations with the label of a nondegenerate monopole are gauge
equivalent, if there is only one monopole with this label. -/
private theorem IsClusterLabelling.eventually_gaugeField_eq
    (h : D.IsClusterLabelling lab w κ b a η E) (ht : t ∈ Icc 0 1)
    (hx : (D.perturb (h.isTame t)).IsNondegenerate x)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Q : TameFamily D.isLocalFrameOn D.field F) {ε : ℕ → F} (hε : Tendsto ε atTop (𝓝 0))
    {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hx' : ∀ᶠ i in atTop, IsStationary D.isLocalFrameOn D.field
      ((fun _ => (w t, 0)) + Q.map (ε i)) (x' i))
    (hlim : Tendsto (fun i => fieldNorm D.frame 0 (x' i - x)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ y, IsStationary D.isLocalFrameOn D.field
      ((fun _ => (w t, 0)) + Q.map (ε i)) y → ∀ l, y ∈ lab l → l.label = m.label →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g (x' i) = y := by
  have he := D.isLocalFrameOn
  have hu' := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu' hu0
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually hx')
  simp only [not_forall, exists_prop] at h1
  choose h1 hx' using h1
  choose y hy l hl hlm h1 using h1
  have hεφ := hε.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, g, hg, z, hz, hz0, hz1⟩ := (isTameFamily_change (D := D.perturb (h.isTame t))
    (Q := Q) hεφ).exists_subseq_gradient_eq_zero hu' hu0 (h.isTame t) (fun _ =>
      tendsto_perturbation_change (D := D.perturb (h.isTame t)) (Q := Q) hεφ)
        (fun n => (hy n).smooth) fun n => (hy n).gradient_eq_zero
  have hys (n : ℕ) := isSmoothField_gaugeField hn (hg n) (hy (ψ n)).smooth
  -- the limit has the label
  obtain ⟨n, h2⟩ := (h.isLabelling.eventually_mem_iff hz (fun h3 =>
    (h.keepsLabels ht (fun _ => 0) 0).exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
      (by simpa using ⟨hz, hz0⟩) h3) hys hz1).exists
  obtain ⟨i, hi⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) (hy (ψ n)).smooth)
  obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) (hys n))
  obtain ⟨k, hk, rfl⟩ := hu z ⟨hz, hz0⟩ _ ((h2 _).1 (h.gaugeField_mem (hg n) (hl (ψ n))
    (hy (ψ n)).smooth hi hj)) (hlm (ψ n))
  -- so the pairs are near the monopole
  have hk' := inv_mem_gaugeGroup hk
  have h3 := hx.eventually_gaugeField_eq_of_isNearPair (D := D.perturb (h.isTame t)) Q
    (hεφ.comp hψ.tendsto_atTop) (x' := ![fun n => x' (φ (ψ n)), fun n => y (ψ n)])
    (Fin.forall_fin_two.2 ⟨fun n => hx' (ψ n), fun n => hy (ψ n)⟩)
    (Fin.forall_fin_two.2 ⟨fun r hr => ?_, fun r hr => ?_⟩)
  · obtain ⟨n, k, hk, h4⟩ := h3.exists
    exact h1 (ψ n) ⟨k, hk, h4⟩
  · filter_upwards [(hlim.comp (hφ.comp hψ).tendsto_atTop).eventually_le_const hr] with n hn
    exact ⟨_, const_mem_gaugeGroup norm_one, by simpa [gaugeField_one] using hn⟩
  · filter_upwards [(hz1 0).eventually_le_const hr] with n hn
    refine ⟨_, mul_mem_gaugeGroup (hg n) hk', ?_⟩
    rw [← fieldNorm_gaugeField_sub hk', gaugeField_inv_gaugeField hu0 hk,
      gaugeField_gaugeField hu0 hk' (hg n)] at hn
    exact hn

/-- **A monopole that is alone with its label** stays alone for near perturbations. It moves a
little, and keeps its label and its degree. -/
theorem IsClusterLabelling.exists_tendsto (h : D.IsClusterLabelling lab w κ b a η E)
    (ht : t ∈ Icc 0 1) {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (w t)) (hx : (D.perturb (h.isTame t)).IsNondegenerate x) (hxm : x ∈ lab m)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y) :
    ∃ x' : ℕ → MonopoleFloer.Field D.Slice,
      Tendsto (fun i => fieldNorm D.frame 0 (x' i - x)) atTop (𝓝 0) ∧ ∀ᶠ i in atTop, x' i ∈ lab m ∧
        IsMonopole D.isLocalFrameOn D.field (q i) (x' i) ∧
        (∀ hqi : IsTame D.isLocalFrameOn D.field (q i), ∀ k,
          (D.perturb (h.isTame t)).HasDegree x k → (D.perturb hqi).HasDegree (x' i) k) ∧
        ∀ y, IsStationary D.isLocalFrameOn D.field (q i) y → ∀ l, y ∈ lab l → l.label = m.label →
          ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g (x' i) = y := by
  obtain ⟨F, _, _, _, Q, ε, hε, hqQ⟩ := hq
  obtain rfl : q = fun i => (fun _ => (w t, 0)) + Q.map (ε i) := funext₂ hqQ
  obtain ⟨x', hx's, hx'x, hx'N, -⟩ :=
    IsNondegenerate.exists_tendsto (D := D.perturb (h.isTame t)) (Q := Q) hε hx
  obtain ⟨k, r, hr, h1⟩ := h.isLabelling.exists_forall_mem hxm hx.1.smooth
  refine ⟨x', hx'x 0, ?_⟩
  filter_upwards [h.eventually_gaugeField_eq ht hx hu Q hε (hx'N.mono fun i hi =>
      hi.1.toIsStationary) (hx'x 0), hx'N, IsNondegenerate.eventually_hasDegree
      (D := D.perturb (h.isTame t)) (Q := Q) hε hx hx's hx'x, (hx'x k).eventually_lt_const hr]
    with i h2 h3 h4 h5 using ⟨h1 _ (hx's i) h5, h3.1, fun _ => h4, h2⟩

/-- One critical class has the label of a monopole that is alone with it. -/
theorem HasClusters.exists_forall_eq {l : D.CriticalClass → Λ} {deg : D.CriticalClass → ℤ}
    (h : D.HasClusters lab a l deg) (hx : D.IsGenerator x) (hxm : x ∈ lab m) (ha : A m.label ≤ a)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y) :
    ∃ c, c.IsRepresentedBy x ∧ l c = m.label ∧ ∀ c', l c' = m.label → c' = c := by
  have h1 {c : D.CriticalClass} {y : MonopoleFloer.Field D.Slice} (hc : c.IsRepresentedBy y)
      {m : GradedLabel A} (hy : y ∈ lab m) : l c = m.label :=
    let ⟨_, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hc.isMonopole.smooth)
    (h.eq_of_mem hc hk hy).1
  obtain ⟨c, hc⟩ := hx.exists_isRepresentedBy
  refine ⟨c, hc, h1 hc hxm, fun c' hc' => ?_⟩
  obtain ⟨y, hy, m', hm'⟩ := h.exists_mem (hc' ▸ ha)
  obtain ⟨g, hg, rfl⟩ := hu y hy.isMonopole.toIsStationary m' hm' ((h1 hy hm').symm.trans hc')
  exact hy.eq (hc.gaugeField hg)

/-- **One monopole with a label** stays one monopole for near perturbations. -/
theorem IsClusterLabelling.eventually_exists_forall_eq {c : D.Slice → Fin 3 → ℝ}
    (h : D.IsClusterLabelling lab w κ b a η E) (hc : D.perturbation = fun _ => (c, 0))
    (ht : t ∈ Icc 0 1) {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)) (hqw : D.TendsToForm q (w t))
    (hx : (D.perturb (h.isTame t)).IsNondegenerate x) (hxm : x ∈ lab m)
    (hk : D.HasDegree x m.degree)
    (hu : ∀ y, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) y → ∀ l, y ∈ lab l →
      l.label = m.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x = y)
    {a' : ℝ} (ha : A m.label ≤ a') {n : ℤ} (hn : m.degree ≤ n) :
    ∀ᶠ i in atTop, ∀ l deg, ((D.perturb (hq i)).upTo n).HasClusters lab a' l deg →
      ∃ y, l y = m.label ∧ deg y = 0 ∧ ∀ z, l z = m.label → z = y := by
  obtain ⟨x', -, h1⟩ := h.exists_tendsto ht hqw hx hxm hu
  filter_upwards [h1] with i ⟨h2, h3, h4, h5⟩ l deg hcl
  have h6 := h4 (hq i) _ ((hasDegree_iff_of_const hc (h.isTame t) hx.1.smooth).2 hk)
  have h7 : ((D.perturb (hq i)).upTo n).IsGenerator (x' i) :=
    ⟨h3, _, const_mem_gaugeGroup norm_one, m.degree, hn, by rwa [gaugeField_one]⟩
  obtain ⟨y, hy, h8, h9⟩ := hcl.exists_forall_eq h7 h2 ha h5
  exact ⟨y, h8, (hcl.eq_of_mem hy h6 h2).2.trans (sub_self _), h9⟩

end FurtherProofs.MonopoleKnot.SliceDatum
