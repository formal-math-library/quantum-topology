/-
Pointwise decay of functions with all tangential derivatives in a weighted space.
-/
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.CutoffProduct
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.MixedDerivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pointwise decay at a pole

On a half space of coordinates, a function with all tangential derivatives of finite weighted norm
is, with all of them, `O(y ^ lam')` on compact sets for every `lam' < lam`: its value is bounded by
the integral of a mixed derivative of its product with `y ^ (-lam')` and a cut-off.

## Main results

* `NahmPole.IsTangentiallyIntegrable.exists_norm_le`: the decay.
-/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

noncomputable section

namespace NahmPole

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A power above `-1` of one coordinate is integrable on the bounded parts of its half space. -/
theorem integrableOn_rpow_coordinate (k : κ) {r : ℝ} (hr : -1 < r) {K : Set (κ → ℝ)}
    (hK : IsCompact K) : IntegrableOn (fun x => x k ^ r) (K ∩ {x | 0 < x k}) volume := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  set f : κ → ℝ → ℝ := fun j =>
    if j = k then (Ioc 0 B).indicator fun s => s ^ r else (Icc (-B) B).indicator fun _ => 1
  have hf : ∀ j, Integrable (f j) := fun j => by
    by_cases hj : j = k
    · simp only [f, if_pos hj]
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioc
      rcases le_or_gt B 0 with hB0 | hB0
      · simp [Ioc_eq_empty_of_le hB0]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hB0.le).1
          (intervalIntegral.intervalIntegrable_rpow' hr)
    · simp only [f, if_neg hj]
      exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hm : MeasurableSet (K ∩ {x : κ → ℝ | 0 < x k}) :=
    hK.measurableSet.inter (isOpen_lt continuous_const (continuous_apply k)).measurableSet
  refine (Integrable.fintype_prod hf).integrableOn.congr_fun (fun x hx => ?_) hm
  have hb : ∀ j, |x j| ≤ B := fun j => (norm_le_pi_norm x j).trans (hB x hx.1)
  simp only []
  rw [Finset.prod_eq_single k]
  · simp only [f, if_pos]
    exact indicator_of_mem (show x k ∈ Ioc 0 B from ⟨hx.2, (le_abs_self _).trans (hb k)⟩) _
  · intro j _ hj
    simp only [f, if_neg hj]
    exact indicator_of_mem (show x j ∈ Icc (-B) B from abs_le.1 (hb j)) _
  · simp

omit [Fintype κ] [DecidableEq κ] in
/-- The iterated derivative along coordinate vectors, by the list of coordinates. -/
theorem tangentialDeriv_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (σ : ι → κ) (v : κ → E) (l : List ι)
    (g : E → F) : tangentialDeriv v (l.map σ) g = tangentialDeriv (fun i => v (σ i)) l g := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.map_cons, tangentialDeriv, ih]

/-- A power of the normal coordinate passes through tangential derivatives. -/
theorem tangentialDeriv_rpow_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {v : ι → E} (t : E →L[ℝ] ℝ)
    (ht : ∀ i, t (v i) = 0) (p : ℝ) {f : E → F} (hf : ∀ x, 0 < t x → ContDiffAt ℝ ∞ f x)
    (l : List ι) :
    EqOn (tangentialDeriv v l fun x => t x ^ p • f x)
      (fun x => t x ^ p • tangentialDeriv v l f x) {x | 0 < t x} := by
  induction l with
  | nil => exact fun x _ => rfl
  | cons j l ih =>
    intro x hx
    have hd := (hasFDerivAt_weight t p hx).smul
      ((contDiffAt_tangentialDeriv (v := v) (hf x hx) l).differentiableAt
        (by simp)).hasFDerivAt
    simp only [tangentialDeriv, (ih.eventuallyEq_of_mem
      ((isOpen_lt continuous_const t.continuous).mem_nhds hx)).fderiv_eq]
    rw [show fderiv ℝ (fun y => t y ^ p • tangentialDeriv v l f y) x = _ from hd.fderiv]
    simp [ht]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ι : Type*}

/-- **Pointwise decay.**  On a compact subset of `W`, a function with all tangential derivatives
of finite weighted norm is bounded by a multiple of `y ^ lam'` for `lam' < lam`. -/
theorem IsTangentiallyIntegrable.exists_norm_le {k : κ} {σ : ι → κ} {l : List ι}
    (hl : (l.map σ).Nodup) (hall : ∀ j, j ∈ l.map σ ↔ j ≠ k) (hσ : ∀ i, σ i ≠ k)
    {lam : ℝ} {W : Set (κ → ℝ)} (hW : IsOpen W) {w : (κ → ℝ) → F}
    (hw : IsTangentiallyIntegrable volume (ContinuousLinearMap.proj (R := ℝ) k) (Pi.single k 1)
      (fun i => Pi.single (σ i) 1) lam W w) {lam' : ℝ} (hlam : lam' < lam) {K : Set (κ → ℝ)}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ C : ℝ, ∀ x ∈ K, 0 < x k → ‖w x‖ ≤ C * x k ^ lam' := by
  set t : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  set v : ι → κ → ℝ := fun i => Pi.single (σ i) 1
  set S := {x : κ → ℝ | 0 < x k}
  have hS : IsOpen S := isOpen_lt continuous_const (continuous_apply k)
  obtain ⟨χ, hχ, hχc, hχW, -, N₀, -, hKN, hχ1⟩ := DiracSystem.exists_cutoff hK hW hKW
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn hχc continuousOn_id
  set w₁ : (κ → ℝ) → F := fun x => χ x • w x
  have hw₁ : ∀ x, 0 < t x → ContDiffAt ℝ ∞ w₁ x := fun x hx =>
    contDiffAt_smul hw.smooth hχ hχW hx
  set g : (κ → ℝ) → F := fun x => t x ^ (-lam') • w₁ x
  have hg : ∀ x, 0 < x k → ContDiffAt ℝ ∞ g x := fun x hx =>
    ((Real.contDiffAt_rpow_const_of_ne (show t x ≠ 0 from hx.ne')).comp x
      t.contDiff.contDiffAt).smul (hw₁ x hx)
  have hz : ∀ x ∉ tsupport χ, w₁ x = 0 := fun x hx => by
    simp [w₁, image_eq_zero_of_notMem_tsupport hx]
  have hg0 : ∀ x, 0 < x k → (∃ j, M < x j) → g x = 0 := fun x _ ⟨j, hj⟩ => by
    rw [show g x = t x ^ (-lam') • w₁ x from rfl, hz x fun h =>
      (((le_abs_self _).trans (norm_le_pi_norm x j)).trans (hM x h)).not_gt hj, smul_zero]
  set D := tangentialDeriv v l w₁
  have hD : ∀ x, 0 < x k → tangentialDeriv (fun j => Pi.single j (1 : ℝ)) (k :: l.map σ) g x =
      (-lam' * x k ^ (-lam' - 1)) • D x + x k ^ (-lam') • fderiv ℝ D x (Pi.single k 1) := by
    intro x hx
    have heq : EqOn (tangentialDeriv (fun j => Pi.single j (1 : ℝ)) (l.map σ) g)
        (fun y => t y ^ (-lam') • D y) S := by
      rw [tangentialDeriv_map]
      exact tangentialDeriv_rpow_smul t (fun i => by simp [t, (hσ i).symm]) _
        hw₁ l
    have hd := (hasFDerivAt_weight t (-lam') (show 0 < t x from hx)).smul
      ((contDiffAt_tangentialDeriv (v := v) (hw₁ x hx) l).differentiableAt
        (by simp)).hasFDerivAt
    simp only [tangentialDeriv, (heq.eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
    rw [show fderiv ℝ (fun y => t y ^ (-lam') • D y) x = _ from hd.fderiv]
    simp [t, add_comm, D, mul_comm]
  set Ω := tsupport χ ∩ S
  have hΩ : MeasurableSet Ω :=
    (isClosed_tsupport χ).measurableSet.inter hS.measurableSet
  set bnd : (κ → ℝ) → ℝ := Ω.indicator fun x =>
    (|lam'| + 1) * (x k ^ (2 * (lam - lam') - 1) + weightedDensity t (Pi.single k 1) lam D x)
  have hbi : IntegrableOn bnd S volume := by
    refine (IntegrableOn.integrable_indicator ?_ hΩ).integrableOn
    exact ((integrableOn_rpow_coordinate k (by linarith) hχc).add
      ((hw.integrableOn_smul hχ hχc hχW l).mono_set inter_subset_right)).const_mul _
  have hle : ∀ x ∈ S, ‖tangentialDeriv (fun j => Pi.single j (1 : ℝ)) (k :: l.map σ) g x‖ ≤
      bnd x := by
    intro x hx
    by_cases hxs : x ∈ tsupport χ
    · simp only [bnd, indicator_of_mem (show x ∈ Ω from ⟨hxs, hx⟩)]
      rw [hD x hx]
      set y := x k
      have hy : (0 : ℝ) < y := hx
      set a := ‖D x‖
      set b := ‖fderiv ℝ D x (Pi.single k 1)‖
      have key : ∀ (q z : ℝ), 0 ≤ z → y ^ q * z ≤
          y ^ (2 * (lam - lam') - 1) + y ^ (2 * q - (2 * (lam - lam') - 1)) * z ^ 2 := by
        intro q z hz'
        set P := y ^ ((2 * (lam - lam') - 1) / 2)
        set Q := y ^ (q - (2 * (lam - lam') - 1) / 2)
        have h1 : P * P = y ^ (2 * (lam - lam') - 1) := by
          rw [← Real.rpow_add hy]; ring_nf
        have h2 : P * Q = y ^ q := by rw [← Real.rpow_add hy]; ring_nf
        have h3 : Q * Q = y ^ (2 * q - (2 * (lam - lam') - 1)) := by
          rw [← Real.rpow_add hy]; ring_nf
        rw [← h1, ← h2, ← h3]
        nlinarith [sq_nonneg (P - Q * z), mul_nonneg (mul_nonneg
          (Real.rpow_nonneg hy.le ((2 * (lam - lam') - 1) / 2))
          (Real.rpow_nonneg hy.le (q - (2 * (lam - lam') - 1) / 2))) hz']
      have k1 := key (-lam' - 1) a (norm_nonneg _)
      have k2 := key (-lam') b (norm_nonneg _)
      rw [show 2 * (-lam' - 1) - (2 * (lam - lam') - 1) = -2 * lam - 1 by ring] at k1
      rw [show 2 * -lam' - (2 * (lam - lam') - 1) = -2 * lam + 1 by ring] at k2
      have hA : 0 ≤ y ^ (-lam' - 1) * a :=
        mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg hy.le _), abs_of_nonneg (Real.rpow_nonneg hy.le _)]
      have h0 : 0 ≤ y ^ (-2 * lam + 1) * b ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hy.le _) (sq_nonneg _)
      have h0' : 0 ≤ y ^ (-2 * lam - 1) * a ^ 2 :=
        mul_nonneg (Real.rpow_nonneg hy.le _) (sq_nonneg _)
      simp only [weightedDensity, t, ContinuousLinearMap.proj_apply]
      nlinarith [mul_le_mul_of_nonneg_left k1 (abs_nonneg lam'), mul_nonneg (abs_nonneg lam') h0,
        mul_nonneg (abs_nonneg lam') h0', Real.rpow_nonneg hy.le (2 * (lam - lam') - 1),
        mul_nonneg (abs_nonneg lam') (Real.rpow_nonneg hy.le (2 * (lam - lam') - 1))]
    · have h0 : D =ᶠ[𝓝 x] fun _ => (0 : F) := by
        have hO : IsOpen ((tsupport χ)ᶜ) := (isClosed_tsupport χ).isOpen_compl
        filter_upwards [hO.mem_nhds hxs] with y hy
        rw [show D y = tangentialDeriv v l (fun _ => (0 : F)) y from
          tangentialDeriv_congr hO (fun z hz' => hz z hz') l hy, tangentialDeriv_zero]
      simp [bnd, indicator_of_notMem (show x ∉ Ω from fun h => hxs h.1), hD x hx, h0.eq_of_nhds,
        h0.fderiv_eq]
  refine ⟨∫ x in S, bnd x, fun x hx hxk => ?_⟩
  have hl' : (k :: l.map σ).Nodup := List.nodup_cons.2 ⟨fun h => (hall k).1 h rfl, hl⟩
  have huniv : (k :: l.map σ).toFinset = Finset.univ := by
    ext j; simpa [← hall j] using eq_or_ne j k
  have hb0 : 0 ≤ᵐ[volume.restrict S] bnd :=
    (ae_restrict_mem hS.measurableSet).mono fun y hy => (norm_nonneg _).trans (hle y hy)
  have key : ‖g x‖ₑ ≤ ENNReal.ofReal (∫ y in S, bnd y) := by
    refine (enorm_le_lintegral_mixed hg hg0 hl' huniv hxk).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hbi hb0]
    refine setLIntegral_mono_ae' hS.measurableSet (ae_of_all _ fun y hy => ?_)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hle y hy)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hb0)] at key
  have hgx : ‖g x‖ = x k ^ (-lam') * ‖w x‖ := by
    simp [g, w₁, t, hχ1 x (hKN hx), norm_smul, Real.abs_rpow_of_nonneg hxk.le, abs_of_pos hxk]
  rw [hgx, Real.rpow_neg hxk.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hxk _)] at key
  exact key.trans_eq (mul_comm _ _)

end NahmPole
