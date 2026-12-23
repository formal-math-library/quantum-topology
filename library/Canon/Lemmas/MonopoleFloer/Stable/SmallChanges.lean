/-
Perturbations near that of a datum stay near under small changes.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ZeroLimits
import Canon.Lemmas.MonopoleFloer.Levels.Datum
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem

/-!
# Small changes survive

A perturbation is near that of a datum if their difference is small in square mean, and if at its
stationary pairs, which are near those of the datum, the difference has a small derivative.  Tame
perturbations with this property are an open set in each family: the stationary pairs of nearby
perturbations subconverge to stationary pairs, up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsSmallChange.eventually`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MonopoleFloer Set MeasureTheory
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E}

/-- **Small changes survive** small changes. -/
theorem IsSmallChange.eventually (hε : Tendsto ε atTop (𝓝 0))
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) {δ : ℝ} (h : D.IsSmallChange δ q) :
    ∀ᶠ n in atTop, D.IsSmallChange δ (q + Q.map (ε n)) := by
  have he := D.isLocalFrameOn
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction he D.field hu hu0
  -- the values
  obtain ⟨c, hc, h1⟩ := h.exists_fieldNorm_sub_le
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h2 : ∀ᶠ n in atTop, C * ‖ε n‖ ≤ (δ - c) / 2 := by
    have h3 := hε.norm.const_mul C
    rw [norm_zero, mul_zero] at h3
    exact h3.eventually_le_const (by linarith)
  -- the stationary pairs
  have h3 : ∀ᶠ n in atTop, ∀ x, IsStationary he D.field (q + Q.map (ε n)) x →
      (∃ x₀, IsStationary he D.field D.perturbation x₀ ∧ ∃ g ∈ gaugeGroup D.Slice,
        ∀ y, ‖(gaugeField he D.field g x - x₀).1 y‖ < δ ∧
          ‖(gaugeField he D.field g x - x₀).2 y‖ < δ) ∧
      ∃ c < δ, ∀ v, IsSmoothField v →
        fieldNorm D.frame 0 (fieldDerivative (q + Q.map (ε n) - D.perturbation) ![v] x) ≤
          c * fieldNorm D.frame 0 v := by
    by_contra hcon
    obtain ⟨φ, hφ, h3⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    simp only [not_forall] at h3
    choose x hx h3 using h3
    have hεφ := hε.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, g, hg, w, hw, hw0, hlim⟩ := (isTameFamily_change (D := D.perturb hq) (Q := Q)
      hεφ).exists_subseq_gradient_eq_zero hu hu0 hq (fun _ => tendsto_perturbation_change
        (D := D.perturb hq) (Q := Q) hεφ) (fun n => (hx n).smooth) fun n => (hx n).gradient_eq_zero
    have hs (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hg n) (hx (ψ n)).smooth
    obtain ⟨x₀, hx₀, k, hk, h4⟩ := h.exists_isStationary ⟨hw, hw0⟩
    obtain ⟨c, hc, h5⟩ := h.exists_fieldDerivative_le ⟨hw, hw0⟩
    -- the distance of the limit is smaller by a constant
    have hkw := isSmoothField_gaugeField (he := he) hn hk hw
    obtain ⟨r, hr, h6⟩ : ∃ r < δ, ∀ y, ‖((gaugeField he D.field k w - x₀).1 y,
        (gaugeField he D.field k w - x₀).2 y)‖ ≤ r := by
      obtain ⟨y₀, -, h6⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
        (((hkw.1.sub hx₀.smooth.1).continuous.prodMk
          (hkw.2.sub hx₀.smooth.2).continuous).norm.continuousOn (s := univ))
      exact ⟨_, max_lt (h4 y₀).1 (h4 y₀).2, fun y => h6 (mem_univ y)⟩
    obtain ⟨K, hK, h7⟩ := exists_norm_le_fieldNorm he
    have h8 : Tendsto (fun n => K * fieldNorm D.frame 2
        (gaugeField he D.field (g n) (x (ψ n)) - w)) atTop (𝓝 0) := by
      simpa using (hlim 2).const_mul K
    have hq' : IsTame he D.field (q - D.perturbation) := by
      have h9 := isTame_add hu hu0 hq (D.isTame.smul (-1))
      rwa [neg_one_smul, ← sub_eq_add_neg] at h9
    obtain ⟨n, h9, h10⟩ := ((Q.eventually_fieldNorm_fieldDerivative_sub_le hs hw (hlim 2)
      (hεφ.comp hψ.tendsto_atTop) (half_pos (sub_pos.2 hc)) hq').and
        (h8.eventually_lt_const (sub_pos.2 hr))).exists
    have hp := isTame_add hu hu0 hq' (Q.isTame (ε (φ (ψ n))))
    refine h3 (ψ n) ⟨⟨x₀, hx₀, _, mul_mem_gaugeGroup (hg n) hk, fun y => ?_⟩, (c + δ) / 2,
      by linarith, fun v hv => ?_⟩
    · rw [← gaugeField_gaugeField hu0 hk (hg n)]
      have h11 := norm_gaugeField_sub (he := he) hu0 hk (gaugeField he D.field (g n) (x (ψ n))) w y
      have h12 := h7 (gaugeField he D.field (g n) (x (ψ n)) - w)
        ⟨(hs n).1.sub hw.1, (hs n).2.sub hw.2⟩ y
      have h13 := lt_sub_iff_add_lt.1 h10
      have h14 := (norm_add_le _ _).trans_lt ((add_le_add (h11.1.trans_le h12.1)
        ((norm_fst_le _).trans (h6 y))).trans_lt h13)
      have h15 := (norm_add_le _ _).trans_lt ((add_le_add (h11.2.trans_le h12.2)
        ((norm_snd_le _).trans (h6 y))).trans_lt h13)
      constructor
      · simpa using h14
      · simpa using h15
    · refine fieldNorm_fieldDerivative_le_of_gaugeField (he := he) ?_ hu hu0 (hg n)
        (hx (ψ n)).smooth (fun v hv => ?_) hv
      · rw [add_sub_right_comm]
        exact hp
      · have h11 := isSmoothField_fieldDerivative hp.smooth (hs n) hv
        have h12 := isSmoothField_fieldDerivative hq'.smooth hw hv
        have h13 := fieldNorm_add_le he 0 (x := fieldDerivative (q - D.perturbation +
          Q.map (ε (φ (ψ n)))) ![v] (gaugeField he D.field (g n) (x (ψ n))) -
            fieldDerivative (q - D.perturbation) ![v] w)
              ⟨h11.1.sub h12.1, h11.2.sub h12.2⟩ h12
        rw [sub_add_cancel] at h13
        rw [add_sub_right_comm]
        exact h13.trans ((add_le_add (h9 v hv) (h5 v hv)).trans_eq (by ring))
  filter_upwards [h2, h3] with n h2 h3
  refine ⟨⟨(c + δ) / 2, by linarith, fun x hx => ?_⟩, fun hx => (h3 _ hx).1, fun hx => (h3 _ hx).2⟩
  have h4 := isSmoothField_apply hq.smooth hx
  have h5 := isSmoothField_apply D.isTame.smooth hx
  rw [Pi.add_apply, add_sub_right_comm]
  refine (fieldNorm_add_le he 0 ⟨h4.1.sub h5.1, h4.2.sub h5.2⟩ (Q.isSmoothField (ε n) hx)).trans
    ((add_le_add (h1 x hx) ((hC (ε n) x hx).trans (mul_le_mul_of_nonneg_right h2
      (by positivity)))).trans_eq (by ring))

end FurtherProofs.MonopoleKnot.SliceDatum
