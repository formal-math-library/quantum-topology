/-
The energy of the monopoles of a datum below a level.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control

/-!
# Monopoles below a level have bounded energy

For a datum of a piece with ends the energy of a monopole is bounded by the degree of its
field against the class.  So below each level the energy of the monopoles on the ends, and the
`L²` norms on compact sets of their covariant derivatives, of the squares of their spinors and of
their curvatures, are bounded, the fields having one perturbation.  The bounds of the energy and on
compact sets are common to all data with common bounds.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_energy_le_level`: the energy on the ends.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_setIntegral_le_level`: compact sets.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_eLpNorm_curvature_le_level`: curvatures.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

private theorem sq_direction_eq_one {u : P.Field} (hu : ∀ x, u x ≠ 0) (x : P.carrier) :
    direction d.isFrame u x 0 ^ 2 + direction d.isFrame u x 1 ^ 2 +
      direction d.isFrame u x 2 ^ 2 = 1 := by
  simpa [Fin.sum_univ_three] using sum_direction_sq d.isFrame u (hu x)

/-- The perturbations are continuous in the frame. -/
private theorem continuous_form_frame (u : P.Field) (k : Fin 3) :
    Continuous fun x => d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x] :=
  (IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form u)
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 1))
    (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (k + 2))).continuous

/-- A density which dominates the monopoles below a level and has a bounded integral. -/
private theorem exists_density (hE : P.numEnds ≠ 0) (r B c : ℝ) :
    ∃ E : ℝ, ∀ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (d : P.PreData b),
      d.IsControlled r 𝓛 B → ∀ u f,
    IsEndField d.isFrame d.endField u → IsEndMonopole d.isFrame u (d.form u) d.reference f →
    ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c →
    ∃ h : P.carrier → ℝ, Integrable h (frameVolume d.frame) ∧
      ∫ x, h x ∂frameVolume d.frame ≤ E ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x, ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4 ≤
        16 * h x + 32 * d.strength ^ 2) ∧
      ∀ x, 0 < d.exhaustion x →
        let G := ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1
        G ≤ 2 * h x + 16 * d.strength ^ 2 ∧
          (direction d.isFrame u x = direction d.isFrame d.endField x → G ≤ 2 * h x) := by
  refine ⟨8 * Real.pi * r * c + ((8 * (3 * B + 14 * B ^ 2) ^ 2 + 9 * B ^ 2) * B * (1 + r ^ 2)
    + 9 * B ^ 2 * B), fun 𝓛 d hd => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain rfl := hd.strength_eq
  intro u f hu hf hlev
  set r := d.strength
  have hr := d.strength_pos
  set U := {x | 0 < d.exhaustion x}
  have hUc : Uᶜ = {x | d.exhaustion x ≤ 0} := by
    ext x; simp [U, not_lt]
  have hUm := d.isRotatedFlatRegion.isOpen.measurableSet
  obtain ⟨h1, h2, h3⟩ := d.energy_le hE hd.nonneg hd.norm_spinorRemainder_le hd.abs_classForm_le
    u f hu hf
  have hV : (frameVolume d.frame).real {x | d.exhaustion x ≤ 0} ≤ B :=
    (measureReal_mono (fun x (hx : d.exhaustion x ≤ 0) =>
        show d.exhaustion x ≤ 1 from hx.trans zero_le_one)
      (d.isCompact_le 1).measure_lt_top.ne).trans hd.volume_le
  have hη : ∫ x in {x | d.exhaustion x ≤ 0},
      ∑ k, d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2 ∂frameVolume d.frame ≤
        3 * B ^ 2 * B := by
    refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
      (d.isCompact_le 0).measure_lt_top fun x hx => ?_).trans
        (mul_le_mul_of_nonneg_left hV (by positivity)))
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
    refine (Finset.sum_le_sum (g := fun _ => B ^ 2) fun k _ => ?_).trans (le_of_eq (by simp))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd.abs_form_le x hx k) 2
  have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV
    (by positivity : (0 : ℝ) ≤ 8 * (3 * B + 14 * B ^ 2) ^ 2 + 9 * B ^ 2))
    (by positivity : (0 : ℝ) ≤ 1 + r ^ 2)
  set θ := d.classForm
  have hθU : ∀ x, 0 < d.exhaustion x → θ x = direction d.isFrame d.endField x := fun x hx =>
    d.classForm_eq_direction hx
  set E₁ : P.carrier → ℝ := fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + (‖(f x).1‖ ^ 2 - 4 * r) ^ 2 / 8
    + r * (‖(f x).1‖ ^ 2 + ∑ k, θ x k *
      cliffordCLM k (f x).1 ((f x).1 * imQ (direction d.isFrame u x))) with hE₁
  set E₂ : P.carrier → ℝ := fun x => (1 / 2) * ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4 / 16 with hE₂
  have hlast : ∀ x, 0 < d.exhaustion x → 0 ≤ ‖(f x).1‖ ^ 2 + ∑ k, θ x k *
      cliffordCLM k (f x).1 ((f x).1 * imQ (direction d.isFrame u x)) := fun x hx => by
    have := abs_sum_mul_cliffordCLM_le (d.sq_direction_eq_one hu.ne_zero x)
      (d.sq_direction_eq_one d.isEndField.ne_zero x) (f x).1
    rw [hθU x hx]
    linarith [(abs_le.1 this).1]
  have hE₁0 : ∀ x, 0 < d.exhaustion x → 0 ≤ E₁ x := fun x hx => by
    have := mul_nonneg hr.le (hlast x hx)
    positivity
  refine ⟨U.piecewise E₁ E₂, ?_, ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · exact Integrable.piecewise hUm h1 (hUc ▸ h2)
  · rw [integral_piecewise hUm h1 (hUc ▸ h2), hUc]
    refine h3.trans ?_
    have : 8 * Real.pi * r * ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ 8 * Real.pi * r * c := by
      gcongr
    linarith
  · by_cases hx : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hx]; exact hE₁0 x hx
    · rw [piecewise_eq_of_notMem _ _ _ hx]; positivity
  · by_cases hx : x ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hx]
      simp only [hE₁]
      nlinarith [sq_nonneg (‖(f x).1‖ ^ 2 - 8 * r), mul_nonneg hr.le (hlast x hx),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg
          ‖spinorDeriv d.isFrame u x (f x).2 (f x).1 (fun j => (frameDeriv d.frame j f x).1) i‖]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      simp only [hE₂]
      nlinarith [sq_nonneg (‖(f x).1‖ ^ 2), sq_nonneg r,
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg
          ‖spinorDeriv d.isFrame u x (f x).2 (f x).1 (fun j => (frameDeriv d.frame j f x).1) i‖]
  · intro G
    rw [piecewise_eq_of_mem _ _ _ (show x ∈ U from hx)]
    have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg
      ‖spinorDeriv d.isFrame u x (f x).2 (f x).1 (fun j => (frameDeriv d.frame j f x).1) i‖
    have hl := mul_nonneg hr.le (hlast x hx)
    refine ⟨?_, fun heq => ?_⟩
    · have := mul_le_mul_of_nonneg_left
        (normalBetaSq_le (direction d.isFrame u x) (f x).1) (mul_nonneg zero_le_two hr.le)
      simp only [G, hE₁]
      nlinarith [sq_nonneg (‖(f x).1‖ ^ 2 - 4 * r - 8 * r)]
    · have h5 := sum_direction_mul_cliffordCLM (d.sq_direction_eq_one hu.ne_zero x) (f x).1
      simp only [G, hE₁, hθU x hx, ← heq, h5]
      have := mul_nonneg hr.le (normalBetaSq_nonneg (d.sq_direction_eq_one hu.ne_zero x) (f x).1)
      nlinarith

/-- **The energy on the ends below a level**, of monopoles of fields which have the direction of
the field of the ends on the outer parts of the ends. -/
theorem exists_energy_le_level (hE : P.numEnds ≠ 0) (r B c : ℝ) :
    ∃ E : ℝ, ∀ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (d : P.PreData b),
      d.IsControlled r 𝓛 B → ∀ u f,
    IsEndField d.isFrame d.endField u → IsEndMonopole d.isFrame u (d.form u) d.reference f →
    (∀ x, 1 < d.exhaustion x →
      direction d.isFrame u x = direction d.isFrame d.endField x) →
    ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c →
    IntegrableOn (fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
        + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
        + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
      {x | 0 < d.exhaustion x} (frameVolume d.frame) ∧
    ∫ x in {x | 0 < d.exhaustion x}, (∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
        + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
        + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
      ∂frameVolume d.frame ≤ E := by
  obtain ⟨E, hE'⟩ := exists_density (b := b) hE r B c
  refine ⟨2 * E + 16 * r ^ 2 * B, fun 𝓛 d hd => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain rfl := hd.strength_eq
  intro u f hu hf hout hlev
  set r := d.strength
  set L := {x | d.exhaustion x ≤ 1}
  have hLm : MeasurableSet L := (d.isCompact_le 1).measurableSet
  obtain ⟨h, hh, hhB, hh0, -, hG⟩ := hE' 𝓛 d hd u f hu hf hlev
  have hLB := mul_le_mul_of_nonneg_left hd.volume_le (by positivity : (0 : ℝ) ≤ 16 * r ^ 2)
  set G : P.carrier → ℝ := fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
        + (‖(f x).1‖ ^ 2 - 4 * r) ^ 2 / 8
        + 2 * r * normalBetaSq (direction d.isFrame u x) (f x).1
  set g : P.carrier → ℝ := fun x => 2 * h x + L.indicator (fun _ => 16 * r ^ 2) x
  have hLg : Integrable (L.indicator fun _ => 16 * r ^ 2) (frameVolume d.frame) :=
    (integrableOn_const (d.isCompact_le 1).measure_lt_top.ne).integrable_indicator hLm
  have hg : Integrable g (frameVolume d.frame) := (hh.const_mul 2).add hLg
  have hle : ∀ x ∈ {x | 0 < d.exhaustion x}, G x ≤ g x := fun x hx => by
    by_cases hL : x ∈ L
    · simpa [g, indicator_of_mem hL] using (hG x hx).1
    · simpa [g, indicator_of_notMem hL] using (hG x hx).2 (hout x (not_le.1 hL))
  have hG0 : ∀ x, 0 ≤ G x := fun x => by
    have := normalBetaSq_nonneg (d.sq_direction_eq_one hu.ne_zero x) (f x).1
    have := d.strength_pos
    positivity
  have hUm := d.isRotatedFlatRegion.isOpen.measurableSet
  have hGi : IntegrableOn G {x | 0 < d.exhaustion x} (frameVolume d.frame) := by
    refine hg.integrableOn.mono' (Continuous.aestronglyMeasurable ?_) ?_
    · have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
      have hψ : Continuous fun x => (f x).1 := continuous_fst.comp hf.contMDiff.continuous
      have hn := hdir.continuous
      refine ((continuous_finsetSum _ fun i _ =>
        (continuous_spinorDeriv_of_contMDiff hdir hf.contMDiff i).norm.pow 2).add
          ((((hψ.norm.pow 2).sub continuous_const).pow 2).div_const 8)).add
            (continuous_const.mul ?_)
      have h1 := Quaternion.continuous_imI.comp hψ
      have h2 := Quaternion.continuous_imJ.comp hψ
      have h3 := Quaternion.continuous_imK.comp hψ
      simp only [Function.comp_def] at h1 h2 h3
      simp only [normalBetaSq]
      fun_prop
    · exact ae_restrict_of_forall_mem hUm fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]; exact hle x hx
  refine ⟨hGi, (setIntegral_mono_on hGi hg.integrableOn hUm hle).trans
    ((setIntegral_le_integral hg (ae_of_all _ fun x => ?_)).trans ?_)⟩
  · exact add_nonneg (mul_nonneg zero_le_two (hh0 x))
      (indicator_nonneg (fun _ _ => by positivity) x)
  · rw [integral_add (hh.const_mul 2) hLg, integral_const_mul, integral_indicator_const _ hLm,
      smul_eq_mul]
    linarith

/-- **The derivatives and the spinors on compact sets below a level.** -/
theorem exists_setIntegral_le_level (hE : P.numEnds ≠ 0) (r B c : ℝ) :
    ∃ E : ℝ, ∀ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (d : P.PreData b),
      d.IsControlled r 𝓛 B → ∀ K : Set P.carrier, IsCompact K →
      ∀ u f, IsEndField d.isFrame d.endField u →
      IsEndMonopole d.isFrame u (d.form u) d.reference f →
      ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c →
      ∫ x in K, (∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4)
        ∂frameVolume d.frame ≤ E + 32 * r ^ 2 * (frameVolume d.frame).real K := by
  obtain ⟨E, hE'⟩ := exists_density (b := b) hE r B c
  refine ⟨16 * E, fun 𝓛 d hd K hK => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain rfl := hd.strength_eq
  intro u f hu hf hlev
  set m := (frameVolume d.frame).real K
  obtain ⟨h, hh, hhB, hh0, hloc, -⟩ := hE' 𝓛 d hd u f hu hf hlev
  have hc : IntegrableOn (fun _ => 32 * d.strength ^ 2) K (frameVolume d.frame) :=
    integrableOn_const hK.measure_lt_top.ne
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    ((hh.const_mul 16).integrableOn.add hc) (ae_of_all _ hloc)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hh.const_mul 16).integrableOn hc, integral_const_mul, setIntegral_const,
    smul_eq_mul]
  have := setIntegral_le_integral (s := K) hh (ae_of_all _ hh0)
  linarith

/-- **The curvatures on compact sets below a level.** -/
theorem exists_eLpNorm_curvature_le_level (hE : P.numEnds ≠ 0) (c : ℝ) {K : Set P.carrier}
    (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ u f, IsEndField d.isFrame d.endField u →
      IsEndMonopole d.isFrame u (d.form u) d.reference f →
      ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c →
      eLpNorm (fun x (l : Fin 3) => curvature d.isFrame u x (f x).2
          (fun i => (frameDeriv d.frame i f x).2) (l + 1) (l + 2)) 2
        ((frameVolume d.frame).restrict K) ≤ C := by
  classical
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨𝓛, B₀, -, hd⟩ := d.exists_isControlled
  obtain ⟨E, hE'⟩ := exists_setIntegral_le_level (b := b) hE d.strength B₀ c
  set B := E + 32 * d.strength ^ 2 * (frameVolume d.frame).real K
  have hB := hE' 𝓛 d hd K hK
  set D := ∫ x in K, ∑ k : Fin 3,
    d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2 ∂frameVolume d.frame
  refine ⟨((2 * D + B) ^ (1 / (2 : ℝ))).toNNReal, fun u f hu hf hlev => ?_⟩
  have hB' := hB u f hu hf hlev
  have hdir := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  set v : P.carrier → Fin 3 → ℝ := fun x l => curvature d.isFrame u x (f x).2
    (fun i => (frameDeriv d.frame i f x).2) (l + 1) (l + 2)
  have hval : ∀ x l, v x l = -d.form u x ![d.frame (l + 1) x, d.frame (l + 2) x]
      - (1 / 4) * cliffordCLM l (f x).1 ((f x).1 * imQ (direction d.isFrame u x)) := fun x l =>
    curvature_eq_of_seibergWittenAt (hf.equation x) l
  have hη := d.continuous_form_frame u
  have hψ : Continuous fun x => (f x).1 := continuous_fst.comp hf.contMDiff.continuous
  have hv : Continuous v := continuous_pi fun l => by
    simp only [hval]
    exact (hη l).neg.sub (continuous_const.mul (((cliffordCLM l).continuous.comp hψ).clm_apply
      (hψ.mul (continuous_imQ.comp hdir.continuous))))
  have : Fact (frameVolume d.frame K < ⊤) := ⟨hK.measure_lt_top⟩
  have hmem : MemLp v 2 ((frameVolume d.frame).restrict K) := by
    obtain ⟨M, hM⟩ := (hK.image hv.norm).bddAbove
    exact MemLp.of_bound hv.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx => hM (mem_image_of_mem _ hx))
  have hpt : ∀ x, ‖v x‖ ^ 2 ≤ 2 * ∑ k : Fin 3,
      d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2
        + (∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
          (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4) := fun x => by
    have hb := sum_cliffordCLM_sq (d.sq_direction_eq_one hu.ne_zero x) (f x).1
    have h1 : ‖v x‖ ^ 2 ≤ ∑ k, v x k ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, ‖v x‖ = |v x k| := by
        obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          fun k => ‖v x k‖₊
        exact ⟨k, by rw [← Real.norm_eq_abs, ← coe_nnnorm, ← coe_nnnorm, Pi.nnnorm_def, hk]⟩
      rw [hk, sq_abs]
      exact Finset.single_le_sum (f := fun k => v x k ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    refine h1.trans ?_
    simp only [hval]
    simp only [Fin.sum_univ_three] at hb ⊢
    nlinarith [sq_nonneg ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
        (fun j => (frameDeriv d.frame j f x).1) 0‖, sq_nonneg ‖spinorDeriv d.isFrame u x (f x).2
        (f x).1 (fun j => (frameDeriv d.frame j f x).1) 1‖, sq_nonneg ‖spinorDeriv d.isFrame u x
        (f x).2 (f x).1 (fun j => (frameDeriv d.frame j f x).1) 2‖,
      sq_nonneg (d.form u x ![d.frame (0 + 1) x, d.frame (0 + 2) x] - (1 / 4) *
        cliffordCLM 0 (f x).1 ((f x).1 * imQ (direction d.isFrame u x))),
      sq_nonneg (d.form u x ![d.frame (1 + 1) x, d.frame (1 + 2) x] - (1 / 4) *
        cliffordCLM 1 (f x).1 ((f x).1 * imQ (direction d.isFrame u x))),
      sq_nonneg (d.form u x ![d.frame (2 + 1) x, d.frame (2 + 2) x] - (1 / 4) *
        cliffordCLM 2 (f x).1 ((f x).1 * imQ (direction d.isFrame u x)))]
  have i1 : IntegrableOn (fun x => 2 * ∑ k : Fin 3,
      d.form u x ![d.frame (k + 1) x, d.frame (k + 2) x] ^ 2) K (frameVolume d.frame) :=
    (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (hη k).pow 2)).continuousOn.integrableOn_compact hK
  have i2 : IntegrableOn (fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2 + ‖(f x).1‖ ^ 4) K (frameVolume d.frame) :=
    ((continuous_finsetSum _ fun i _ =>
      (continuous_spinorDeriv_of_contMDiff hdir hf.contMDiff i).norm.pow 2).add
        (hψ.norm.pow 4)).continuousOn.integrableOn_compact hK
  have hint : ∫ x in K, ‖v x‖ ^ 2 ∂frameVolume d.frame ≤ 2 * D + B := by
    refine (setIntegral_mono_on ((hv.norm.pow 2).continuousOn.integrableOn_compact hK) (i1.add i2)
      hK.measurableSet fun x _ => hpt x).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_const_mul]
    simp only [d.form_eq hE u]
    linarith
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  refine le_of_le_of_eq (ENNReal.ofReal_le_ofReal ?_) rfl
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [one_div]
  exact Real.rpow_le_rpow (integral_nonneg fun x => by positivity) hint (by norm_num)

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
