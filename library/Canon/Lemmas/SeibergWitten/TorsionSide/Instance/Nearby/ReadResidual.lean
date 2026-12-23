/-
A monopole of the datum read in nearby data almost solves their equations.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Control
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Read

/-!
# A monopole of the datum in the equations of nearby data

As the data move to nearby classes let fields of the moved frames have the direction of the field
of a monopole of the datum which has the direction of the field of the ends there.  Read in the
moved frames the monopole has residuals in their equations tending to zero in square mean: with
the two frames in each other's place the residual is bounded pointwise by the shift times the
energy of the monopole, which is integrable.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.tendsto_residual_read`: the residual.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal Matrix
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)
  {α : Type*} {l : Filter α} {S : α → d.Shift}

/-- The connection defect of the two frames in each other's place. -/
private theorem norm_spinCoeff_symm_le (T : d.Shift) {t : ℝ} (x : P.carrier)
    (hw : ∀ i, |T.weight x i| ≤ 1 / 12)
    (h : ∀ i, ‖spinCoeff T.isFrame i x -
      ∑ k, frameMatrix d.isFrame T.frame x i k • spinCoeff d.isFrame k x‖ ≤ t) (i : Fin 3) :
    ‖spinCoeff d.isFrame i x -
      ∑ k, frameMatrix T.isFrame d.frame x i k • spinCoeff T.isFrame k x‖ ≤ 6 * t := by
  set A := frameMatrix d.isFrame T.frame x
  set N := frameMatrix T.isFrame d.frame x
  have hid : ∑ k, N i k • ∑ m, A k m • spinCoeff d.isFrame m x = spinCoeff d.isFrame i x := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, A, N, frameMatrix_mul_frameMatrix d.isFrame T.isFrame]
    simp
  have e : spinCoeff d.isFrame i x - ∑ k, N i k • spinCoeff T.isFrame k x =
      -∑ k, N i k • (spinCoeff T.isFrame k x - ∑ m, A k m • spinCoeff d.isFrame m x) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hid]
    abel
  rw [e, norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (le_of_eq (by simp; ring : ∑ _k : Fin 3, 2 * t = 6 * t)))
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((shiftFrame_bounds T.isFrame hw).2.2.1 i k) (h k) (norm_nonneg _) zero_le_two

/-- The square of the residual at a point. -/
private theorem norm_sq_residual_read_le (hE : P.numEnds ≠ 0) {T : d.Shift} {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hdir : direction T.isFrame u' = direction d.isFrame u) {R : ℝ}
    (hout : ∀ x, R < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {f : P.carrier → C₇} (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    {t : ℝ} (ht : t ≤ 1 / 48) (x : P.carrier)
    (hsmall : ∀ i, |T.weight x i| ≤ t ∧ ‖spinCoeff T.isFrame i x -
      ∑ k, frameMatrix d.isFrame T.frame x i k • spinCoeff d.isFrame k x‖ ≤ t)
    (hform : ∀ k : Fin 3, |T.form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
      d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ t)
    (h12 : ∀ y i, |T.weight y i| ≤ 1 / 12) :
    let h := fun y => ((f y).1, frameMatrix d.isFrame T.frame y *ᵥ (f y).2)
    let D := fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
      (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
    ‖seibergWittenAt T.isFrame u' T.form x (h x, fun i => frameDeriv T.frame i h x)‖ ^ 2 ≤
      10000 * t ^ 2 * ({x | 0 < d.exhaustion x}.indicator (fun x => D x +
            (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
            + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1) x +
          {x | d.exhaustion x ≤ 0}.indicator (fun x => D x + ‖(f x).1‖ ^ 4 + 1) x +
          {x | d.exhaustion x ≤ R}.indicator (fun _ => d.strength ^ 2) x) := by
  intro h D
  set r := d.strength
  set U := {x | 0 < d.exhaustion x}
  set K := {x | d.exhaustion x ≤ 0}
  set L := {x | d.exhaustion x ≤ R}
  set res := seibergWittenAt T.isFrame u' T.form x (h x, fun i => frameDeriv T.frame i h x)
  show ‖res‖ ^ 2 ≤ _
  set m := direction d.isFrame d.endField x
  have hn : direction d.isFrame u x 0 ^ 2 + direction d.isFrame u x 1 ^ 2 +
      direction d.isFrame u x 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using sum_direction_sq d.isFrame u (hu.ne_zero x)
  have hD0 : 0 ≤ D x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ := transportJet_frameDeriv T.isFrame d.isFrame hf.contMDiff x
  have heq : seibergWittenAt d.isFrame u (d.form u) x
      (transportJet T.isFrame d.frame x (h x, fun i => frameDeriv T.frame i h x)) = 0 := by
    rw [hJ]
    exact hf.equation x
  have hd := abs_le.1 (abs_dotProduct_shift_le (he := d.isFrame) (v := d.endField) (x := x)
    fun i => (hsmall i).1)
  have hA : frameMatrix T.isFrame d.frame x =
      shiftMatrix m ((-(1 + m ⬝ᵥ T.weight x)⁻¹) • T.weight x) :=
    frameMatrix_shiftFrame_symm T.isFrame (T.pos x)
  have hw' : ∀ i, |((-(1 + m ⬝ᵥ T.weight x)⁻¹) • T.weight x) i| ≤ 2 * t := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_inv, abs_of_pos (T.pos x),
      inv_mul_le_iff₀ (T.pos x)]
    nlinarith [(hsmall i).1, abs_nonneg (T.weight x i)]
  have hm : ∀ i, |m i| ≤ 1 := fun i =>
    (norm_le_pi_norm m i).trans (norm_direction_le_one d.isFrame d.endField x)
  have hall : ∀ κ c, (∀ i, ‖spinCoeff d.isFrame i x -
      ∑ k, frameMatrix T.isFrame d.frame x i k • spinCoeff T.isFrame k x‖ ≤ κ) →
      ‖res‖ ^ 2 ≤ 96 * (2 * t) ^ 2 * D x + 8 * κ ^ 2 * ‖(f x).1‖ ^ 2 +
        72 * (2 * t) ^ 2 * (∑ k, (cliffordCLM k (f x).1 ((f x).1 * imQ (direction d.isFrame u x))
          + c * m k) ^ 2) +
        2 * ∑ k : Fin 3, (d.form u x ![T.frame (k + 1) x, T.frame (k + 2) x] -
          T.form x ![T.frame (k + 1) x, T.frame (k + 2) x]) ^ 2 := fun κ c hκ => by
    have h1 := norm_sq_seibergWittenAt_shift_le (he := T.isFrame) (he' := d.isFrame)
      (η := T.form) hdir.symm hA hm (by linarith) hw' hκ heq c
    rw [hJ, hdir] at h1
    exact h1
  have hformu : d.form u = d.form d.endField := d.form_eq hE u
  have hLr : 0 ≤ L.indicator (fun _ => r ^ 2) x := indicator_nonneg (fun _ _ => sq_nonneg r) x
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  by_cases hx : x ∈ U
  · have hxK : x ∉ K := fun h => not_lt.2 (show d.exhaustion x ≤ 0 from h) hx
    have hzero : ∀ i, ‖spinCoeff d.isFrame i x -
        ∑ k, frameMatrix T.isFrame d.frame x i k • spinCoeff T.isFrame k x‖ ≤ 0 := fun i => by
      rw [T.isRotatedFlatRegion.spinCoeff_eq_sum d.isRotatedFlatRegion T.direction_eq.symm hx,
        sub_self, norm_zero]
    have hη0 : ∑ k : Fin 3, (d.form u x ![T.frame (k + 1) x, T.frame (k + 2) x] -
          T.form x ![T.frame (k + 1) x, T.frame (k + 2) x]) ^ 2 = 0 := by
      simp [hformu, T.form_eq x hx]
    have hb := normalBetaSq_nonneg hn (f x).1
    have hrb := mul_nonneg d.strength_pos.le hb
    simp only [indicator_of_mem hx, indicator_of_notMem hxK, add_zero]
    by_cases hL : x ∈ L
    · have h := hall 0 0 hzero
      simp only [hη0, zero_mul, add_zero, sum_cliffordCLM_sq hn] at h
      simp only [indicator_of_mem hL]
      refine h.trans ?_
      nlinarith [mul_nonneg ht2 (sq_nonneg (‖(f x).1‖ ^ 2 - 8 * r)),
        mul_nonneg ht2 hD0, mul_nonneg ht2 hrb, mul_nonneg ht2 (sq_nonneg r),
        mul_nonneg ht2 (sq_nonneg (‖(f x).1‖ ^ 2 - 4 * r))]
    · have h := hall 0 (4 * r) hzero
      simp only [m] at h
      rw [← hout x (not_le.1 hL), sum_cliffordCLM_add_sq hn, hη0] at h
      simp only [indicator_of_notMem hL, add_zero]
      refine h.trans ?_
      nlinarith [mul_nonneg ht2 hD0, mul_nonneg ht2 hrb,
        mul_nonneg ht2 (sq_nonneg (‖(f x).1‖ ^ 2 - 4 * r))]
  · have hxK : x ∈ K := show d.exhaustion x ≤ 0 from not_lt.1 hx
    have h := hall (6 * t) 0 (d.norm_spinCoeff_symm_le T x (h12 x) fun i => (hsmall i).2)
    simp only [zero_mul, add_zero, sum_cliffordCLM_sq hn] at h
    have h6 : ∑ k : Fin 3, (d.form u x ![T.frame (k + 1) x, T.frame (k + 2) x] -
          T.form x ![T.frame (k + 1) x, T.frame (k + 2) x]) ^ 2 ≤
        ∑ _k : Fin 3, (36 * t) ^ 2 := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hformu, ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa using T.abs_apply_frame_le h12 (d.form d.endField x - T.form x) (fun j => by
        simpa [abs_sub_comm] using hform j) k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    simp only [indicator_of_notMem hx, indicator_of_mem hxK, zero_add]
    refine h.trans ?_
    push_cast at h6
    nlinarith [mul_nonneg ht2 (sq_nonneg (‖(f x).1‖ ^ 2 - 1)), mul_nonneg ht2 hD0,
      mul_nonneg ht2 hLr, mul_nonneg ht2 (sq_nonneg (‖(f x).1‖ ^ 2))]

/-- **The residual of a monopole of the datum** read in nearby data tends to zero in square
mean. -/
theorem tendsto_residual_read (hE : P.numEnds ≠ 0)
    (hw : ∀ ε > 0, ∀ᶠ s in l, ∀ x i, |(S s).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S s).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ s in l, ∀ x (k : Fin 3),
      |(S s).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hdu : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    {u' : α → P.Field} (hdir : ∀ s, direction (S s).isFrame (u' s) = direction d.isFrame u) :
    let h := fun s y => ((f y).1, frameMatrix d.isFrame (S s).frame y *ᵥ (f y).2)
    Tendsto (fun s => eLpNorm (fun x => seibergWittenAt (S s).isFrame (u' s) (S s).form x
      (h s x, fun i => frameDeriv (S s).frame i (h s) x)) 2 (frameVolume (S s).frame)) l (𝓝 0) := by
  intro h
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨𝓛, B, -, hd⟩ := d.exists_isControlled
  obtain ⟨E, hEn⟩ := exists_energy_le_level (b := b) hE d.strength B
    (∑ j, d.periods j * IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u)
  obtain ⟨hi, -⟩ := hEn 𝓛 d hd u f hu hf hdu le_rfl
  set ν := frameVolume d.frame
  set D := fun x => ∑ i, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
    (fun j => (frameDeriv d.frame j f x).1) i‖ ^ 2
  set G := fun x => {x | 0 < d.exhaustion x}.indicator (fun x => D x +
      (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
      + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1) x +
    {x | d.exhaustion x ≤ 0}.indicator (fun x => D x + ‖(f x).1‖ ^ 4 + 1) x +
    {x | d.exhaustion x ≤ 1}.indicator (fun _ => d.strength ^ 2) x
  have hK := d.isCompact_le 0
  have hc : Continuous fun x => D x + ‖(f x).1‖ ^ 4 + 1 :=
    (((continuous_finsetSum _ fun i _ => (continuous_spinorDeriv_of_contMDiff
      (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero) hf.contMDiff i).norm.pow 2).add
      ((continuous_fst.comp hf.contMDiff.continuous).norm.pow 4)).add continuous_const)
  have hG : Integrable G ν :=
    ((hi.integrable_indicator d.isRotatedFlatRegion.isOpen.measurableSet).add
      ((hc.continuousOn.integrableOn_compact hK).integrable_indicator hK.measurableSet)).add
      ((integrableOn_const (d.isCompact_le 1).measure_lt_top.ne).integrable_indicator
        (d.isCompact_le 1).measurableSet)
  have hm : MemLp (fun x => √|G x|) 2 ν := by
    refine (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable
        hG.1))).2 ?_
    exact hG.abs.congr (ae_of_all _ fun x => (Real.sq_sqrt (abs_nonneg _)).symm)
  set N := eLpNorm (fun x => √|G x|) 2 ν
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * (ENNReal.ofReal (100 * δ) * N) ≤ ε := by
    have h0 : Tendsto (fun δ : ℝ => 2 * (ENNReal.ofReal (100 * δ) * N)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal (100 * δ)) (𝓝[>] 0) (𝓝 0) :=
        ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const h1 (Or.inr hm.2.ne))
        (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ⊤))
    obtain ⟨δ, hδ, hδ0⟩ :=
      ((h0.eventually (ge_mem_nhds hε)).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ0, hδ⟩
  set t := min (1 / 48) δ
  have ht : 0 < t := lt_min (by norm_num) hδ
  filter_upwards [d.eventually_shift_small hw t ht, hη t ht, hw (1 / 12) (by norm_num)]
    with s hsmall hform hw12
  have hν : frameVolume (S s).frame ≤ ENNReal.ofReal 2 • ν :=
    frameVolume_le_smul_of_frameRatio_le d.isFrame (S s).isFrame fun x =>
      (shiftFrame_bounds (S s).isFrame fun i => (hw12 x i).1).2.1
  refine (eLpNorm_le_two_mul hν _).trans ((mul_le_mul' le_rfl ?_).trans hδε)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  refine (d.norm_sq_residual_read_le hE hu (hdir s) hdu hf (min_le_left _ _) x (hsmall x)
    (hform x) fun y i => (hw12 y i).1).trans ?_
  calc 10000 * t ^ 2 * G x ≤ 10000 * t ^ 2 * |G x| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ (100 * δ) ^ 2 * |G x| := mul_le_mul_of_nonneg_right (by
        nlinarith [pow_le_pow_left₀ ht.le (min_le_right (1 / 48) δ) 2]) (abs_nonneg _)

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
