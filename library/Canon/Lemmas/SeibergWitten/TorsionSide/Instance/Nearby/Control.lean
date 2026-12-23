/-
The bounds common to the data moved to nearby classes.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameTransport
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ShiftConvergence
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Control
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Weight

/-!
# Control of the moves to nearby classes

The data moved from a datum by weights at most a twelfth, with classes, perturbations and
remainders of the Weitzenböck formula bounded in common, are controlled in common: their periods
are those of the datum sheared by a bounded amount in the first coordinate, which keeps slice
nets, and their other bounds differ by bounded factors.  So the energy, the decay, the tails and
the representatives in the unitary gauge of their monopoles have common constants.

## Main results

* `SeibergWitten.TorsionSide.hasSliceNets_shear`: sheared periods.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_shift_isControlled`: the moves to
  nearby classes with their bounds.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The determinant of the shear. -/
theorem det_shearEquiv (a : Fin 3 → ℝ) (h : 1 + a 0 ≠ 0) :
    ((shearEquiv a h : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)).det = 1 + a 0 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, shearEquiv_apply, ← Pi.single_apply]

/-- **Periods sheared by a bounded amount have slice nets.** -/
theorem hasSliceNets_shear {L : Set (Fin 3 → ℝ)} (hL : ∀ l ∈ L, l 2 = 0) {R : ℝ}
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R)
    (hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' L)) :
    HasSliceNets {L' | ∃ (a : Fin 3 → ℝ) (h : 1 + a 0 ≠ 0), (∀ k, |a k| ≤ 1 / 4) ∧ a 2 = 0 ∧
      L' = (shearEquiv a h).symm '' L} := by
  have hsymm : ∀ (a : Fin 3 → ℝ) (h : 1 + a 0 ≠ 0), (∀ k, |a k| ≤ 1 / 4) → a 2 = 0 →
      ∀ v, |(shearEquiv a h).symm v 0| ≤ 2 * |v 0| + |v 1| := fun a h ha ha2 v => by
    have e : v 0 = (shearEquiv a h).symm v 0 * (1 + a 0) + a 1 * v 1 := by
      conv_lhs => rw [← (shearEquiv a h).apply_symm_apply v]
      rw [shearEquiv_apply]
      simp [dotProduct, Fin.sum_univ_three, ha2, shearEquiv_symm_apply_of_ne]
      ring
    set s := (shearEquiv a h).symm v 0
    have h0 : |s| * (3 / 4) ≤ |v 0| + 1 / 4 * |v 1| := by
      refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)).trans
        ((abs_mul s (1 + a 0)).symm.trans_le ?_)
      · linarith [le_abs_self (1 + a 0), (abs_le.1 (ha 0)).1]
      · rw [show s * (1 + a 0) = v 0 - a 1 * v 1 by linarith]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha 1) (abs_nonneg _)
    linarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg s]
  obtain ⟨l₀, -, hR0, -⟩ := hbox 0
  have hR : 0 ≤ R := (abs_nonneg _).trans hR0
  refine ⟨3 * R, ?_, fun ρ hρ => ?_⟩
  · rintro _ ⟨a, h, ha, ha2, rfl⟩ x
    obtain ⟨l, hl, h0, h1⟩ := hbox (shearEquiv a h x)
    have e : x + (shearEquiv a h).symm l =
        (shearEquiv a h).symm (shearEquiv a h x + l) := by simp
    refine ⟨_, ⟨l, hl, rfl⟩, ?_, ?_, ?_⟩
    · rw [e]
      linarith [hsymm a h ha ha2 (shearEquiv a h x + l)]
    · rw [e, shearEquiv_symm_apply_of_ne _ (by decide)]
      linarith
    · rw [shearEquiv_symm_apply_of_ne _ (by decide), hL l hl]
  · obtain ⟨M, hM⟩ := exists_slice_net hL hdense (3 * R) hρ
    refine ⟨2 * M + ρ + 3 * R, ?_⟩
    rintro _ ⟨a, h, ha, ha2, rfl⟩ t ht
    obtain ⟨l, hl, h0, h1, h2⟩ := hM t ht
    refine ⟨_, ⟨l, hl, rfl⟩, ?_, ?_, ?_⟩
    · have := abs_sub_le_iff.1 (abs_abs_sub_abs_le_abs_sub (l 1) (-t))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith [hsymm a h ha ha2 l]
    · rwa [shearEquiv_symm_apply_of_ne _ (by decide)]
    · rwa [shearEquiv_symm_apply_of_ne _ (by decide)]

namespace TorusManifold.PreData

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

namespace Shift

variable {d} (S : d.Shift)

/-- A weight at most a twelfth gives coefficients at most a quarter on the ends. -/
theorem abs_coeff_le (hw : ∀ x i, |S.weight x i| ≤ 1 / 12) (i : Fin P.numEnds) (k : Fin 3) :
    |S.coeff i k| ≤ 1 / 4 := by
  have hy : 0 < (Pi.single 2 1 : Fin 3 → ℝ) 2 := by simp
  rw [← congrFun (S.mulVec_weight i _ hy) k]
  show |∑ m : Fin 3, _ * _| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 / 12 : ℝ))
    fun m _ => ?_).trans (by norm_num))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.abs_axisTurn_le _ k m)).trans (hw _ m)

/-- The coordinates of the moved datum from depth one on are those of the datum after the
shear. -/
theorem endChart_preData (hE : P.numEnds ≠ 0) (i : Fin P.numEnds) (y : Fin 3 → ℝ) :
    (S.preData hE).endChart i y =
      d.endChart i (shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i) y) := by
  show P.endMap i (S.endCoord i) (y + Pi.single 2 1) = _
  rw [S.endMap_endCoord, map_add, shearEquiv_single, S.coeff_two, zero_smul, add_zero]
  rfl

end Shift

namespace Shift

variable {d} (S : d.Shift) (hw : ∀ x i, |S.weight x i| ≤ 1 / 12)
include hw

/-- The injectivity on the sheared coordinates. -/
private theorem eq_of_endChart_preData_eq (hE : P.numEnds ≠ 0) {B₀ : ℝ} (hB0 : 0 ≤ B₀)
    {i : Fin P.numEnds} (hd : ∀ y z : Fin 3 → ℝ, d.endChart i y = d.endChart i z →
      |(z - y) 0| * B₀ ≤ 1 → |(z - y) 1| * B₀ ≤ 1 → z = y) {y z : Fin 3 → ℝ}
    (hyz : (S.preData hE).endChart i y = (S.preData hE).endChart i z)
    (hv0 : |(z - y) 0| * B₀ ≤ 1 / 2) (hv1 : |(z - y) 1| * B₀ ≤ 1 / 2) : z = y := by
  rw [S.endChart_preData hE, S.endChart_preData hE] at hyz
  set e := shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i)
  refine e.injective (hd _ _ hyz ?_ ?_)
  · rw [← map_sub, shearEquiv_apply]
    set v := z - y
    have hs : |(v + (S.coeff i ⬝ᵥ v) • Pi.single 0 1 : Fin 3 → ℝ) 0| ≤
        5 / 4 * |v 0| + 1 / 4 * |v 1| := by
      have c0 := mul_le_mul_of_nonneg_right (S.abs_coeff_le hw i 0) (abs_nonneg (v 0))
      have c1 := mul_le_mul_of_nonneg_right (S.abs_coeff_le hw i 1) (abs_nonneg (v 1))
      rw [← abs_mul] at c0 c1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        dotProduct, Fin.sum_univ_three, S.coeff_two, zero_mul, add_zero]
      linarith [abs_add_le (v 0) (S.coeff i 0 * v 0 + S.coeff i 1 * v 1),
        abs_add_le (S.coeff i 0 * v 0) (S.coeff i 1 * v 1)]
    nlinarith [mul_le_mul_of_nonneg_right hs hB0]
  · rw [← map_sub, shearEquiv_apply_of_ne _ (by decide)]
    linarith

/-- The coordinates of the moved ends stretch volumes at most twice as much. -/
private theorem abs_det_preData_le (hE : P.numEnds ≠ 0) (i : Fin P.numEnds) :
    |(((S.preData hE).endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det| ≤
      2 * |((d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det| := by
  set e := shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i)
  have hdet : (((S.preData hE).endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det =
      (e.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det *
        ((d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det :=
    LinearMap.det_comp (e.symm.toLinearEquiv : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
      ((d.endCoord i).symm.toLinearEquiv : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ)
  have he : (e.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det * (1 + S.coeff i 0) = 1 := by
    rw [← det_shearEquiv _ (S.one_add_coeff_ne_zero i)]
    exact LinearEquiv.det_symm_mul_det e.toLinearEquiv
  have habs : |(e.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det| ≤ 2 := by
    have h := congrArg abs he
    rw [abs_mul, abs_one, abs_of_pos (by linarith [(abs_le.1 (S.abs_coeff_le hw i 0)).1] :
      0 < 1 + S.coeff i 0)] at h
    nlinarith [(abs_le.1 (S.abs_coeff_le hw i 0)).1,
      abs_nonneg (e.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det]
  rw [hdet, abs_mul]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

/-- The derivatives of the direction in the moved frame. -/
private theorem norm_frameDeriv_direction_preData_le {B₀ : ℝ}
    (hd : ∀ x k, ‖frameDeriv d.frame k (direction d.isFrame d.endField) x‖ ≤ B₀)
    (x : P.carrier) (k : Fin 3) :
    ‖frameDeriv S.frame k (direction S.isFrame d.endField) x‖ ≤ 2 * B₀ := by
  rw [S.direction_eq, show S.frame = shiftFrame d.isFrame d.endField S.weight from rfl,
    frameDeriv_shiftFrame]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have hs : ‖∑ j, direction d.isFrame d.endField x j •
      frameDeriv d.frame j (direction d.isFrame d.endField) x‖ ≤ 3 * B₀ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => B₀) fun j _ => ?_).trans
      (le_of_eq (by simp)))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm _ j).trans
      (norm_direction_le_one d.isFrame d.endField x))).trans
        (hd x j)
  linarith [hd x k, mul_le_mul (hw x k) hs (norm_nonneg _) (by norm_num),
    (norm_nonneg _).trans (hd x k)]

/-- The form of the new class on the moved frame. -/
private theorem abs_angularForm_frame_le {Θ : ℝ} {x : P.carrier} {j : Fin n}
    (hΘ : ∀ m, |angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame m x)| ≤ Θ) (k : Fin 3) :
    |angularForm (𝓡 3) (d.circleMap j) x (fun _ => S.frame k x)| ≤ 2 * Θ := by
  set l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (d.circleMap j x)) ∘L
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (d.circleMap j) x)))
  show |l (shiftFrame d.isFrame d.endField S.weight k x)| ≤ _
  rw [show l (shiftFrame d.isFrame d.endField S.weight k x) = _ from
    apply_shiftFrame (he := d.isFrame) (l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) k]
  have hl : ∀ m, |l (d.frame m x)| ≤ Θ := hΘ
  have hs : |∑ m, direction d.isFrame d.endField x m • l (d.frame m x)| ≤ 3 * Θ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => Θ)
      fun m _ => ?_).trans (le_of_eq (by simp)))
    rw [smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((norm_le_pi_norm _ m).trans
      (norm_direction_le_one d.isFrame d.endField x))).trans (hl m)
  refine (abs_add_le _ _).trans ?_
  rw [smul_eq_mul, abs_mul]
  refine (add_le_add (hl k) (mul_le_mul (hw x k) hs (abs_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 1 / 12))).trans ?_
  linarith [(abs_nonneg _).trans (hl 0)]

/-- A two-form on the moved frame, from its values on the frame of the datum. -/
theorem abs_apply_frame_le {x : P.carrier} (η : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) {K : ℝ}
    (hK : ∀ k : Fin 3, |η ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ K) (k : Fin 3) :
    |η ![S.frame (k + 1) x, S.frame (k + 2) x]| ≤ 36 * K := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hbd := shiftFrame_bounds S.isFrame (x := x) (hw x)
  rw [← sum_frameMatrix_smul d.isFrame S.frame (k + 1) x,
    ← sum_frameMatrix_smul d.isFrame S.frame (k + 2) x, apply_sum_smul_sum_smul]
  have hpair : ∀ l m : Fin 3, |η ![d.frame l x, d.frame m x]| ≤ K := fun l m => by
    have hswap : ∀ p q : Fin 3,
        η ![d.frame p x, d.frame q x] = -η ![d.frame q x, d.frame p x] :=
      fun p q => by
        refine Eq.trans (congrArg η (funext fun r => by fin_cases r <;> rfl))
          (η.toAlternatingMap.map_swap ![d.frame q x, d.frame p x] (i := 0) (j := 1)
            (by decide))
    have hc := hK
    have hz : ∀ p, η ![d.frame p x, d.frame p x] = 0 := fun p => by
      linarith [hswap p p]
    fin_cases l <;> fin_cases m
    exacts [by rw [hz, abs_zero]; exact hK0, hc 2, by rw [hswap, abs_neg]; exact hc 1,
      by rw [hswap, abs_neg]; exact hc 2, by rw [hz, abs_zero]; exact hK0, hc 0,
      hc 1, by rw [hswap, abs_neg]; exact hc 0, by rw [hz, abs_zero]; exact hK0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 12 * K)
    fun l _ => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 4 * K) fun m _ => ?_).trans (le_of_eq (by simp; ring)))).trans ?_)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (le_of_le_of_eq (mul_le_mul (hbd.1 _ l) (hbd.1 _ m) (abs_nonneg _)
      zero_le_two) (by norm_num)) (hpair l m) (abs_nonneg _) (by norm_num)
  · simp
    linarith

end Shift

/-- **The data moved by small weights are controlled in common**, given common bounds of their
classes, perturbations and remainders. -/
theorem exists_isControlled_preData (hE : P.numEnds ≠ 0) (K : ℝ) :
    ∃ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (B : ℝ), (∀ i, HasSliceNets (𝓛 i)) ∧
      ∀ S : d.Shift, (∀ x i, |S.weight x i| ≤ 1 / 12) → ‖S.periods‖ ≤ K →
        (∀ x, d.exhaustion x ≤ 0 → ∀ k, ‖spinorRemainder S.isFrame d.endField k x‖ ≤ K) →
        (∀ x, d.exhaustion x ≤ 0 → ∀ k : Fin 3,
          |S.form x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ K) →
        (S.preData hE).IsControlled d.strength 𝓛 B := by
  obtain ⟨𝓛₀, B₀, -, hd⟩ := d.exists_isControlled
  obtain ⟨Θ, hΘ⟩ := d.exists_bound_angularForm
  have hB0 := hd.nonneg
  have hT : 0 ≤ (n : ℝ) * (|K| * (2 * |Θ|)) := by positivity
  have hK : 0 ≤ |K| := abs_nonneg K
  refine ⟨fun i => {L' | ∃ (a : Fin 3 → ℝ) (h : 1 + a 0 ≠ 0), (∀ k, |a k| ≤ 1 / 4) ∧ a 2 = 0 ∧
      L' = (shearEquiv a h).symm '' d.endPeriods i},
    2 * B₀ + 36 * |K| + n * (|K| * (2 * |Θ|)), fun i => ?_, fun S hw hx hrem hη => ?_⟩
  · obtain ⟨R, hR⟩ := d.exists_box_endPeriods i
    exact hasSliceNets_shear (fun l => d.endPeriods_two i) hR (d.dense_endPeriods i)
  have hbd := fun x => shiftFrame_bounds S.isFrame (x := x) (hw x)
  refine ⟨rfl, fun i => ⟨S.coeff i, S.one_add_coeff_ne_zero i, S.abs_coeff_le hw i,
      S.coeff_two i,
      image_comp (shearEquiv (S.coeff i) (S.one_add_coeff_ne_zero i)).symm (d.endCoord i).symm
        torusPeriods⟩, fun i y z hyz h0 h1 => ?_, fun i => ?_,
    fun x k => ?_, fun x hx0 k => ?_, fun x hx0 k => ?_, fun x hx0 k => ?_, ?_⟩
  · have hv : ∀ v : ℝ, |v| * (2 * B₀ + 36 * |K| + n * (|K| * (2 * |Θ|))) ≤ 1 →
        |v| * B₀ ≤ 1 / 2 := fun v hv => by
      nlinarith [mul_nonneg (abs_nonneg v) hK, mul_nonneg (abs_nonneg v) hT]
    exact S.eq_of_endChart_preData_eq hw hE hB0 (hd.eq_of_endChart_eq i) hyz (hv _ h0) (hv _ h1)
  · exact ((S.abs_det_preData_le hw hE i).trans
      (mul_le_mul_of_nonneg_left (hd.abs_det_le i) zero_le_two)).trans (by linarith)
  · exact (S.norm_frameDeriv_direction_preData_le hw hd.norm_frameDeriv_direction_le x k).trans
      (by linarith)
  · exact ((hrem x hx0 k).trans (le_abs_self K)).trans (by linarith)
  · show |∑ j, S.periods j * angularForm (𝓡 3) (d.circleMap j) x (fun _ => S.frame k x)| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => |K| * (2 * |Θ|)) fun j _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul ((norm_le_pi_norm S.periods j).trans (hx.trans (le_abs_self K)))
        (S.abs_angularForm_frame_le hw (fun m => (hΘ x j m).1.trans (le_abs_self Θ)) k)
        (abs_nonneg _) hK
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  · exact (S.abs_apply_frame_le hw (S.form x) (fun m => (hη x hx0 m).trans (le_abs_self K)) k).trans
      (by linarith)
  · have := isLocallyFiniteMeasure_frameVolume d.isFrame
    have hle := frameVolume_le_smul_of_frameRatio_le d.isFrame S.isFrame (R := 2)
      fun x => (hbd x).2.1
    have hfin : (ENNReal.ofReal 2 • frameVolume d.frame) {x | d.exhaustion x ≤ 1} ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (d.isCompact_le 1).measure_lt_top.ne
    show (frameVolume S.frame).real {x | d.exhaustion x ≤ 1} ≤ _
    refine (ENNReal.toReal_mono hfin (hle _)).trans ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two]
    refine (mul_le_mul_of_nonneg_left hd.volume_le zero_le_two).trans ?_
    linarith

/-- **The moves to nearby classes are controlled in common**: for classes near that of the datum
and closed perturbations which are that of the datum on the ends and bounded on the compact part
there are moves with small weights whose data have common slice nets and bounds. -/
theorem exists_shift_isControlled (hE : P.numEnds ≠ 0) (F : ℝ) :
    ∃ (𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))) (B C : ℝ), (∀ i, HasSliceNets (𝓛 i)) ∧ 0 ≤ C ∧
      ∀ᶠ x in 𝓝 d.periods, ∀ η : P.TwoForm, IsSmoothForm (𝓡 3) η →
        (∀ w : P.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
          ∫ y, ∑ i : Fin 3, frameDeriv d.frame i w y *
            η y ![d.frame (i + 1) y, d.frame (i + 2) y] ∂frameVolume d.frame = 0) →
        (∀ y, 0 < d.exhaustion y → η y = d.form d.endField y) →
        (∀ y, d.exhaustion y ≤ 0 → ∀ k : Fin 3,
          |η y ![d.frame (k + 1) y, d.frame (k + 2) y]| ≤ F) →
        ∃ S : d.Shift, S.periods = x ∧ S.form = η ∧
          (∀ y i, |S.weight y i| ≤ C * ‖x - d.periods‖ ∧
            ∀ k, |frameDeriv d.frame k (fun z => S.weight z i) y| ≤ C * ‖x - d.periods‖) ∧
          (S.preData hE).IsControlled d.strength 𝓛 B := by
  obtain ⟨C, K, hC, hshift⟩ := d.exists_shift
  obtain ⟨𝓛, B, h𝓛, hctrl⟩ :=
    d.exists_isControlled_preData hE (max (max K F) (‖d.periods‖ + 1))
  refine ⟨𝓛, B, C, h𝓛, hC, ?_⟩
  have ht := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 d.periods))
  have hw0 : Tendsto (fun x => C * ‖x - d.periods‖) (𝓝 d.periods) (𝓝 0) := by
    simpa using ht.const_mul C
  filter_upwards [hshift, hw0.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
    ht.eventually (eventually_le_nhds zero_lt_one)] with x hx hx12 hx1 η hη hclosed hend hF
  obtain ⟨S, hSx, hSη, hSw, hSK⟩ := hx η hη hclosed hend
  refine ⟨S, hSx, hSη, hSw, hctrl S (fun y i => (hSw y i).1.trans hx12) ?_
    (fun y hy k => (hSK y hy k).trans ((le_max_left _ _).trans (le_max_left _ _)))
    fun y hy k => hSη ▸ (hF y hy k).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  rw [hSx]
  linarith [norm_le_norm_add_norm_sub' x d.periods,
    le_max_right (max K F) (‖d.periods‖ + 1), show ‖x - d.periods‖ ≤ 1 from hx1]

end TorusManifold.PreData

end SeibergWitten.TorsionSide

end
