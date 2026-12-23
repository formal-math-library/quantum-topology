/-
Uniform square and fourth power bounds of monopoles of one field below a level.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy

/-!
# Bounds of monopoles of one field with one rate along the ends

Let monopoles of one field below a level tend to the reference at one rate along the ends and
have one-forms at a bounded distance from that of the reference in the square mean.  On a compact
set the fourth powers of their spinors have bounded integrals and beyond it they are near the
reference, so their distances from the reference, and from each other, are bounded in the square
mean, those of the spinors also in the fourth, with tails which tend to zero uniformly.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_bound_sub_of_rate`: the bounds.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- A norm is at most the sum of those on a set and on its complement. -/
private theorem eLpNorm_le_add_compl {W : Type*} [NormedAddCommGroup W] {g : P.carrier → W}
    (hg : Continuous g) {p : ℝ≥0∞} (hp : 1 ≤ p) {V : Set P.carrier} (hV : MeasurableSet V) :
    eLpNorm g p (frameVolume d.frame) ≤ eLpNorm g p ((frameVolume d.frame).restrict V) +
      eLpNorm g p ((frameVolume d.frame).restrict Vᶜ) := by
  conv_lhs => rw [← V.indicator_self_add_compl g]
  refine (eLpNorm_add_le (hg.aestronglyMeasurable.indicator hV)
    (hg.aestronglyMeasurable.indicator hV.compl) hp).trans (le_of_eq ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hV, eLpNorm_indicator_eq_eLpNorm_restrict hV.compl]

/-- Below a level the spinors are bounded in `L⁴` on compact sets. -/
private theorem exists_eLpNorm_spinor_le (hE : P.numEnds ≠ 0) (c : ℝ) {K : Set P.carrier}
    (hK : IsCompact K) :
    ∃ B : ℝ≥0, ∀ u f, IsEndField d.isFrame d.endField u →
      IsEndMonopole d.isFrame u (d.form u) d.reference f →
      ∑ j, d.periods j * d.degree u j ≤ c →
      eLpNorm (fun x => (f x).1) 4 ((frameVolume d.frame).restrict K) ≤ B := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨𝓛, B₀, -, hd⟩ := d.exists_isControlled
  obtain ⟨E, hE'⟩ := PreData.exists_setIntegral_le_level (b := b) hE d.strength B₀ c
  set B := E + 32 * d.strength ^ 2 * (frameVolume d.frame).real K
  have hB := hE' 𝓛 d.toPreData hd K hK
  refine ⟨(B ^ (1 / (4 : ℝ))).toNNReal, fun u f hu hf hc => ?_⟩
  have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hψ : Continuous fun x => (f x).1 := continuous_fst.comp hf.contMDiff.continuous
  have : Fact (frameVolume d.frame K < ⊤) := ⟨hK.measure_lt_top⟩
  have hmem : MemLp (fun x => (f x).1) 4 ((frameVolume d.frame).restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image hψ.norm).bddAbove
    exact MemLp.of_bound hψ.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx => hM (mem_image_of_mem _ hx))
  have hsum : IntegrableOn (fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4) K (frameVolume d.frame) :=
    ((continuous_finsetSum _ fun i _ =>
      (continuous_spinorDeriv_of_contMDiff hdir hf.contMDiff i).norm.pow 2).add
        (hψ.norm.pow 4)).continuousOn.integrableOn_compact hK
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) rfl
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [one_div]
  refine Real.rpow_le_rpow (integral_nonneg fun x => by positivity) ?_ (by norm_num)
  exact (setIntegral_mono_on ((hψ.norm.pow 4).continuousOn.integrableOn_compact hK) hsum
    hK.measurableSet fun x _ => le_add_of_nonneg_left
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hB u f hu hf hc)

/-- Where the norm is at most one, the fourth power is at most the square. -/
private theorem eLpNorm_four_le_one {W W' : Type*} [NormedAddCommGroup W] [NormedAddCommGroup W']
    {μ : Measure P.carrier} {g : P.carrier → W} {h : P.carrier → W'}
    (hgh : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖h x‖ ∧ ‖h x‖ ≤ 1) (hh : eLpNorm h 2 μ ≤ 1) :
    eLpNorm g 4 μ ≤ 1 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hh ⊢
  refine ENNReal.rpow_le_one (le_trans
    (lintegral_mono_ae (g := fun x => ‖h x‖ₑ ^ (2 : ℝ≥0∞).toReal) ?_) ?_) (by norm_num)
  · filter_upwards [hgh] with x ⟨h1, h2⟩
    calc ‖g x‖ₑ ^ (4 : ℝ≥0∞).toReal ≤ ‖h x‖ₑ ^ (4 : ℝ≥0∞).toReal :=
          ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.2 h1) (by norm_num)
      _ ≤ ‖h x‖ₑ ^ (2 : ℝ≥0∞).toReal := ENNReal.rpow_le_rpow_of_exponent_ge
          (by rwa [← ofReal_norm, ENNReal.ofReal_le_one]) (by norm_num)
  · exact not_lt.1 fun h' => (ENNReal.one_lt_rpow h' (by norm_num)).not_ge hh

/-- **The bounds**: differences of the monopoles are bounded in the square mean, their spinors
also in the fourth, with uniformly small tails. -/
theorem exists_bound_sub_of_rate (hE : P.numEnds ≠ 0) {c : ℝ} {v : P.Field}
    {w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} {T : ℝ} {tail : ℕ → ℝ≥0∞} {t : ℕ → ℝ} {C : ℝ≥0}
    (hv : IsEndField d.isFrame d.endField v) (hlev : ∑ j, d.periods j * d.degree v j ≤ c)
    (htail : Tendsto tail atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hw : ∀ k, IsEndMonopole d.isFrame v (d.form v) d.reference (w k) ∧
      eLpNorm (fun x => (w k x).2 - (d.reference x).2) 2 (frameVolume d.frame) ≤ C ∧
      ∀ m : ℕ,
        eLpNorm (fun x => w k x - d.reference x) 2
          ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
        (∀ i, eLpNorm (fun x => frameDeriv d.frame i (w k) x -
            frameDeriv d.frame i d.reference x)
          2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
        ∀ x, T + m < d.exhaustion x → ‖w k x - d.reference x‖ ≤ t m) :
    ∃ (B : ℝ≥0) (r : ℕ → ℝ≥0∞), Tendsto r atTop (𝓝 0) ∧ ∀ i j,
      eLpNorm (fun x => w i x - w j x) 2 (frameVolume d.frame) ≤ B ∧
      eLpNorm (fun x => (w i x).1 - (w j x).1) 4 (frameVolume d.frame) ≤ B ∧
      ∀ m : ℕ, eLpNorm (fun x => w i x - w j x) 2
        ((frameVolume d.frame).restrict {x | (m : ℝ) < d.exhaustion x - max T 0}) ≤ r m := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨m₁, hm₁⟩ :=
    ((htail.eventually (gt_mem_nhds one_pos)).and (ht.eventually (gt_mem_nhds one_pos))).exists
  set μ := frameVolume d.frame
  set V := {x | T + m₁ < d.exhaustion x}
  have hV : MeasurableSet V :=
    (isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).measurableSet
  have hK : IsCompact Vᶜ := by
    rw [show Vᶜ = {x | d.exhaustion x ≤ T + m₁} from ext fun x => by simp [V, not_lt]]
    exact d.isCompact_le _
  obtain ⟨B₁, hB₁⟩ := d.exists_eLpNorm_spinor_le hE c hK
  have : Fact (μ Vᶜ < ⊤) := ⟨hK.measure_lt_top⟩
  set R := d.reference
  have hR : Continuous fun x => (R x).1 :=
    continuous_fst.comp d.contMDiff_reference.continuous
  have hRmem : MemLp (fun x => (R x).1) 4 (μ.restrict Vᶜ) := by
    obtain ⟨M, hM⟩ := (hK.image hR.norm).bddAbove
    exact MemLp.of_bound hR.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx => hM (mem_image_of_mem _ hx))
  set A : ℝ≥0 := 1 + (B₁ + (eLpNorm (fun x => (R x).1) 4 (μ.restrict Vᶜ)).toNNReal)
  set Q : ℝ≥0∞ := μ.restrict Vᶜ univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal)
  have hQ : Q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hb : ∀ k, eLpNorm (fun x => w k x - R x) 2 μ ≤ 1 + (A * Q + C) ∧
      eLpNorm (fun x => (w k x).1 - (R x).1) 4 μ ≤ A := fun k => by
    obtain ⟨hf, hC, hrate⟩ := hw k
    obtain ⟨h2, -, hpt⟩ := hrate m₁
    have hwc : Continuous fun x => w k x - R x :=
      hf.contMDiff.continuous.sub d.contMDiff_reference.continuous
    have hψ : Continuous fun x => (w k x).1 := continuous_fst.comp hf.contMDiff.continuous
    have hK4 : eLpNorm (fun x => (w k x).1 - (R x).1) 4 (μ.restrict Vᶜ) ≤
        B₁ + (eLpNorm (fun x => (R x).1) 4 (μ.restrict Vᶜ)).toNNReal := by
      refine (eLpNorm_sub_le hψ.aestronglyMeasurable hR.aestronglyMeasurable (by norm_num)).trans
        (add_le_add (hB₁ v _ hv hf hlev) ?_)
      rw [ENNReal.coe_toNNReal hRmem.eLpNorm_ne_top]
    have hV4 : eLpNorm (fun x => (w k x).1 - (R x).1) 4 (μ.restrict V) ≤ 1 := by
      refine eLpNorm_four_le_one (h := fun x => w k x - R x) ?_ (h2.trans hm₁.1.le)
      exact ae_restrict_of_forall_mem hV fun x hx =>
        ⟨(congrArg norm (Prod.fst_sub _ _)).symm.trans_le (norm_fst_le _),
          (hpt x hx).trans hm₁.2.le⟩
    have h4 : eLpNorm (fun x => (w k x).1 - (R x).1) 4 μ ≤ A := by
      refine (d.eLpNorm_le_add_compl (hψ.sub hR) (by norm_num) hV).trans ?_
      simp only [A, ENNReal.coe_add, ENNReal.coe_one]
      exact add_le_add hV4 hK4
    refine ⟨?_, h4⟩
    refine (d.eLpNorm_le_add_compl hwc one_le_two hV).trans
      (add_le_add (h2.trans hm₁.1.le) ?_)
    have hsplit : (fun x => w k x - R x) = (fun x => (((w k x).1 - (R x).1), (0 : Fin 3 → ℝ))) +
        fun x => ((0 : ℍ[ℝ]), (w k x).2 - (R x).2) := by
      funext x
      simp [Prod.ext_iff]
    rw [hsplit]
    refine (eLpNorm_add_le ((hψ.sub hR).prodMk continuous_const).aestronglyMeasurable
      (continuous_const.prodMk ((continuous_snd.comp hf.contMDiff.continuous).sub
        (continuous_snd.comp d.contMDiff_reference.continuous))).aestronglyMeasurable
      one_le_two).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_congr_norm_ae (g := fun x => (w k x).1 - (R x).1)
        (ae_of_all _ fun x => by simp [Prod.norm_mk])]
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := (4 : ℝ≥0∞)) (by norm_num)
        (hψ.sub hR).aestronglyMeasurable).trans ?_
      gcongr
      exact (eLpNorm_restrict_le _ _ _ _).trans h4
    · rw [eLpNorm_congr_norm_ae (g := fun x => (w k x).2 - (R x).2)
        (ae_of_all _ fun x => by simp [Prod.norm_mk, R])]
      exact (eLpNorm_restrict_le _ _ _ _).trans hC
  have htop : 1 + (A * Q + C) ≠ (⊤ : ℝ≥0∞) := by finiteness
  refine ⟨2 * ((1 + (A * Q + C)).toNNReal + A), fun m => tail m + tail m,
    by simpa using htail.add htail, fun i j => ?_⟩
  have hci : ∀ k, Continuous fun x => w k x - R x := fun k =>
    (hw k).1.contMDiff.continuous.sub d.contMDiff_reference.continuous
  have h1 : (fun x => w i x - w j x) =
      (fun x => w i x - R x) - fun x => w j x - R x := by
    funext x
    simp
  have h1' : (fun x => (w i x).1 - (w j x).1) =
      (fun x => (w i x).1 - (R x).1) - fun x => (w j x).1 - (R x).1 := by
    funext x
    simp
  have hB : (1 + (A * Q + C)) + (1 + (A * Q + C)) ≤
      ((2 * ((1 + (A * Q + C)).toNNReal + A) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rw [ENNReal.coe_toNNReal htop, two_mul]
    exact add_le_add (le_add_right le_rfl) (le_add_right le_rfl)
  have hB' : (A : ℝ≥0∞) + A ≤ ((2 * ((1 + (A * Q + C)).toNNReal + A) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rw [two_mul]
    exact add_le_add (le_add_left le_rfl) (le_add_left le_rfl)
  refine ⟨?_, ?_, fun m => ?_⟩
  · rw [h1]
    exact ((eLpNorm_sub_le (hci i).aestronglyMeasurable (hci j).aestronglyMeasurable
      one_le_two).trans (add_le_add (hb i).1 (hb j).1)).trans hB
  · rw [h1']
    exact ((eLpNorm_sub_le (((continuous_fst.comp (hw i).1.contMDiff.continuous).sub
      hR).aestronglyMeasurable) (((continuous_fst.comp (hw j).1.contMDiff.continuous).sub
      hR).aestronglyMeasurable) (by norm_num)).trans (add_le_add (hb i).2 (hb j).2)).trans hB'
  · rw [h1]
    refine (eLpNorm_sub_le (hci i).aestronglyMeasurable (hci j).aestronglyMeasurable
      one_le_two).trans (add_le_add ?_ ?_) <;>
    · refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl))
        ((hw _).2.2 m).1
      show T + m < d.exhaustion x
      linarith [le_max_left T 0, show (m : ℝ) < d.exhaustion x - max T 0 from hx]

end SeibergWitten.TorsionSide.TorusManifold.Data
