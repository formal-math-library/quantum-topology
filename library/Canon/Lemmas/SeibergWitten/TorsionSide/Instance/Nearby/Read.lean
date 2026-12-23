/-
Configurations of nearby data read in the frame of the datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftTransfer
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Residual

/-!
# Configurations of nearby data read in the frame of the datum

As the data move to nearby classes, a configuration near the reference in the moved frame is so
when it is read in the frame of the datum, with square means on every set bounded by three times
those in the moved frame up to an error tending to zero; conversely a configuration of the datum
read in the moved frames tends to itself in square mean.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_read_le`: from the moved frames.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.eventually_read_back_le`: to the moved frames.
-/

open scoped Manifold ContDiff Quaternion Matrix ENNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  {α : Type*} {l : Filter α} {S : α → d.Shift}

private theorem reference_two_eq_zero {x : P.carrier}
    (hx : x ∉ {x : P.carrier | d.exhaustion x ≤ 0}) : (d.reference x).2 = 0 :=
  congrArg Prod.snd (d.reference_eq (not_le.1 hx))

/-- The reference on the compact part, in square mean. -/
private theorem eLpNorm_reference_ne_top :
    eLpNorm ({x | d.exhaustion x ≤ 0}.indicator d.reference) 2 (frameVolume d.frame) ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hK : IsCompact {x | d.exhaustion x ≤ 0} := d.isCompact_le 0
  obtain ⟨c, hc⟩ := (hK.image d.contMDiff_reference.continuous.norm).bddAbove
  have : Fact (frameVolume d.frame {x | d.exhaustion x ≤ 0} < ⊤) := ⟨hK.measure_lt_top⟩
  have h : MemLp d.reference 2
      ((frameVolume d.frame).restrict {x | d.exhaustion x ≤ 0}) :=
    MemLp.of_bound d.contMDiff_reference.continuous.aestronglyMeasurable c
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
        hc (mem_image_of_mem (fun y => ‖d.reference y‖) hx))
  exact MemLp.eLpNorm_ne_top ((memLp_indicator_iff_restrict hK.measurableSet).2 h)

/-- Both matrices of a moved frame near the identity, with bounded derivatives. -/
private theorem eventually_bounds
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in l,
      (frameVolume d.frame ≤ ENNReal.ofReal 2 • frameVolume (S s).frame ∧
        frameVolume (S s).frame ≤ ENNReal.ofReal 2 • frameVolume d.frame) ∧
      (∀ x i k, |frameMatrix d.isFrame (S s).frame x i k| ≤ 2 ∧
        |frameMatrix d.isFrame (S s).frame x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ ∧
        |frameMatrix (S s).isFrame d.frame x i k| ≤ 2 ∧
        |frameMatrix (S s).isFrame d.frame x i k - (1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ δ) ∧
      ∀ x i j k,
        |frameDeriv (S s).frame i (fun y => frameMatrix d.isFrame (S s).frame y j k) x| ≤ 1 ∧
        |frameDeriv d.frame i (fun y => frameMatrix (S s).isFrame d.frame y j k) x| ≤ 216 := by
  filter_upwards [hw (min (1 / 12) (δ / 2)) (lt_min (by norm_num) (half_pos hδ)),
    d.eventually_abs_frameMatrix_sub_le hw δ hδ,
    d.eventually_abs_frameDeriv_frameMatrix_le hw 1 one_pos] with s hs hA hdA
  have h12 := fun x => shiftFrame_bounds (S s).isFrame (x := x) fun m =>
    (hs x m).1.trans (min_le_left _ _)
  refine ⟨⟨frameVolume_le_smul_of_frameRatio_le (S s).isFrame d.isFrame fun x => (h12 x).2.2.2,
      frameVolume_le_smul_of_frameRatio_le d.isFrame (S s).isFrame fun x => (h12 x).2.1⟩,
    fun x i k => ⟨(h12 x).1 i k, hA x i k, (h12 x).2.2.1 i k, ?_⟩, fun x i j k => ⟨hdA x i j k, ?_⟩⟩
  · have hd := abs_le.1 (abs_dotProduct_shift_le (he := d.isFrame) (v := d.endField) fun m =>
      (hs x m).1.trans (min_le_left _ _))
    have hpos : 0 < 1 + direction d.isFrame d.endField x ⬝ᵥ (S s).weight x := by linarith
    rw [show frameMatrix (S s).isFrame d.frame x = _ from
        frameMatrix_shiftFrame_symm (S s).isFrame hpos, shiftMatrix_apply, add_sub_cancel_left,
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos hpos]
    refine (mul_le_of_le_one_right (by positivity)
      ((norm_le_pi_norm _ k).trans (norm_direction_le_one d.isFrame d.endField x))).trans ?_
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [(hs x i).1, min_le_right (1 / 12 : ℝ) (δ / 2)]
  · exact (abs_frameDeriv_frameMatrix_symm_le d.isFrame (S s).isFrame
      (fun i k => (h12 x).2.2.1 i k) (hdA x) i j k).trans (mul_one _).le

/-- **From the moved frames**: configurations near the reference stay so, and their square means
on every set are at most three times those in the moved frame, up to an error tending to zero. -/
theorem eventually_read_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ f', ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f' →
      MemLp (fun x => f' x - d.reference x) 2 (frameVolume (S s).frame) →
      (∀ i, MemLp (fun x => frameDeriv (S s).frame i f' x -
        frameDeriv (S s).frame i d.reference x) 2 (frameVolume (S s).frame)) →
      let f := fun y => ((f' y).1, frameMatrix (S s).isFrame d.frame y *ᵥ (f' y).2)
      (MemLp (fun x => f x - d.reference x) 2 (frameVolume d.frame) ∧
        ∀ i, MemLp (fun x => frameDeriv d.frame i f x - frameDeriv d.frame i d.reference x) 2
          (frameVolume d.frame)) ∧
      ∀ A, eLpNorm (fun x => f x - d.reference x) 2 ((frameVolume d.frame).restrict A) ≤
        3 * eLpNorm (fun x => f' x - d.reference x) 2 ((frameVolume (S s).frame).restrict A) +
          ENNReal.ofReal ε := by
  intro ε hε
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set c := eLpNorm ({x | d.exhaustion x ≤ 0}.indicator d.reference) 2 (frameVolume d.frame)
  set δ := min (1 / 6) (ε / (3 * (c.toReal + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [d.eventually_bounds hw hδ] with s ⟨⟨hν, _⟩, hN, hdN⟩ f' hf h hd f
  have hoff : ∀ x ∉ {x : P.carrier | d.exhaustion x ≤ 0}, ∀ i,
      frameDeriv d.frame i d.reference x = 0 ∧ frameDeriv (S s).frame i d.reference x = 0 :=
    fun x hx i => ⟨d.frameDeriv_reference (not_le.1 hx) _ i,
      d.frameDeriv_reference (not_le.1 hx) _ i⟩
  refine ⟨memLp_read d.isFrame (S s).isFrame hν (fun x i k => (hN x i k).2.2.1)
    (fun x i j k => (hdN x i j k).2) d.contMDiff_reference (d.isCompact_le 0)
    (fun x hx => d.reference_two_eq_zero hx) hoff hf h hd, fun A => ?_⟩
  have h1 := eLpNorm_read_sub_le (S s).isFrame (e := d.frame) hν (fun x i k => (hN x i k).2.2.2)
    d.contMDiff_reference.continuous (d.isCompact_le 0) (fun x hx => d.reference_two_eq_zero hx)
    hf.continuous A
  set X := eLpNorm (fun x => f' x - d.reference x) 2 ((frameVolume (S s).frame).restrict A)
  have e : (fun x => f x - d.reference x) =
      (fun x => f x - f' x) + fun x => f' x - d.reference x := funext fun x => by simp
  rw [e]
  refine (eLpNorm_add_le
    ((contMDiff_read d.isFrame (S s).isFrame hf).continuous.sub hf.continuous).aestronglyMeasurable
    (hf.continuous.sub d.contMDiff_reference.continuous).aestronglyMeasurable one_le_two).trans
    ((add_le_add h1 (eLpNorm_le_two_mul
      ((Measure.restrict_mono subset_rfl hν).trans_eq (Measure.restrict_smul _ _ _))
      (fun x => f' x - d.reference x))).trans ?_)
  rw [mul_add, ← mul_assoc, add_right_comm, ← add_mul]
  refine add_le_add (mul_le_mul' ?_ le_rfl) ?_
  · calc ENNReal.ofReal (3 * δ) * 2 + 2 = ENNReal.ofReal (3 * δ * 2 + 2) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_two, ENNReal.ofReal_mul' zero_le_two,
            ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal
          (by linarith [min_le_left (1 / 6) (ε / (3 * (c.toReal + 1)))])
      _ = 3 := ENNReal.ofReal_ofNat 3
  · rw [← ENNReal.ofReal_toReal d.eLpNorm_reference_ne_top, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (le_div_iff₀ (by positivity)).1
      (min_le_right (1 / 6) (ε / (3 * (c.toReal + 1))))
    nlinarith [ENNReal.toReal_nonneg (a := c)]

/-- **To the moved frames**: a configuration of the datum near the reference stays so and tends to
itself in square mean. -/
theorem eventually_read_back_le
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε) :
    ∀ ε > 0, ∀ᶠ s in l, ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f →
      MemLp (fun x => f x - d.reference x) 2 (frameVolume d.frame) →
      (∀ i, MemLp (fun x => frameDeriv d.frame i f x - frameDeriv d.frame i d.reference x) 2
        (frameVolume d.frame)) →
      let f' := fun y => ((f y).1, frameMatrix d.isFrame (S s).frame y *ᵥ (f y).2)
      (MemLp (fun x => f' x - d.reference x) 2 (frameVolume (S s).frame) ∧
        ∀ i, MemLp (fun x => frameDeriv (S s).frame i f' x -
          frameDeriv (S s).frame i d.reference x) 2 (frameVolume (S s).frame)) ∧
      eLpNorm (fun x => f' x - f x) 2 (frameVolume (S s).frame) ≤
        ENNReal.ofReal ε *
          (1 + eLpNorm (fun x => f x - d.reference x) 2 (frameVolume d.frame)) := by
  intro ε hε
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set c := eLpNorm ({x | d.exhaustion x ≤ 0}.indicator d.reference) 2 (frameVolume d.frame)
  set δ := ε / (6 * (c.toReal + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [d.eventually_bounds hw hδ] with s ⟨⟨hν', hν⟩, hN, hdN⟩ f hf h hd f'
  refine ⟨memLp_read (S s).isFrame d.isFrame hν (fun x i k => (hN x i k).1)
    (fun x i j k => (hdN x i j k).1) d.contMDiff_reference (d.isCompact_le 0)
    (fun x hx => d.reference_two_eq_zero hx) (fun x hx i =>
      ⟨d.frameDeriv_reference (not_le.1 hx) _ i, d.frameDeriv_reference (not_le.1 hx) _ i⟩)
    hf h hd, ?_⟩
  have h1 := eLpNorm_read_sub_le d.isFrame (e := (S s).frame) hν (fun x i k => (hN x i k).2.1)
    d.contMDiff_reference.continuous (d.isCompact_le 0) (fun x hx => d.reference_two_eq_zero hx)
    hf.continuous univ
  simp only [Measure.restrict_univ] at h1
  refine h1.trans ((mul_le_mul' le_rfl (add_le_add le_rfl (eLpNorm_le_two_mul hν _))).trans ?_)
  rw [← mul_add, ← mul_assoc, mul_add, mul_add (ENNReal.ofReal ε), mul_one, add_comm]
  refine add_le_add ?_ (mul_le_mul' ?_ le_rfl)
  · refine (le_of_eq (b := ENNReal.ofReal (3 * δ * 2 * c.toReal)) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_mul' zero_le_two,
        ENNReal.ofReal_toReal d.eLpNorm_reference_ne_top, ENNReal.ofReal_ofNat]
    · have : δ * (6 * (c.toReal + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      linarith
  · refine (le_of_eq (b := ENNReal.ofReal (3 * δ * 2)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [ENNReal.ofReal_mul' zero_le_two, ENNReal.ofReal_ofNat]
    have : δ * (6 * (c.toReal + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hδ.le (ENNReal.toReal_nonneg (a := c))]

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
