/-
Derivatives along the frame of the twisted solid torus and a maximum principle.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAnalysis
import Canon.Lemmas.SeibergWitten.SolidTorus.Frame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives along the frame of the twisted solid torus

## Main results

* `SeibergWitten.SolidTorus.fderiv_deriv_frameField`: second derivatives along the frame.
* `SeibergWitten.SolidTorus.deriv_frameField_comm`: the commutators.
* `SeibergWitten.SolidTorus.fderiv_scaleDeriv_frameField`: the derivatives of the spin connection.
* `SeibergWitten.SolidTorus.le_of_periodic_disc`: the maximum principle.
-/

open scoped ContDiff
open Set Filter Topology

noncomputable section

namespace SeibergWitten.SolidTorus

variable {q : ℝ → ℝ} {s ℓ : ℝ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function along the `k`-th field. -/
def frameD (q : ℝ → ℝ) (s : ℝ) (k : Fin 3) (f : (Fin 3 → ℝ) → V) (y : Fin 3 → ℝ) : V :=
  fderiv ℝ f y (frameField q s k y)

variable (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)

include hqs hq

theorem hasFDerivAt_frameField (k : Fin 3) (y : Fin 3 → ℝ) :
    HasFDerivAt (frameField q s k) (fderiv ℝ (frameField q s k) y) y :=
  ((contDiff_frameField hqs hq k).differentiable (by simp) y).hasFDerivAt

theorem differentiable_frameD {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 2 f) (k : Fin 3) :
    Differentiable ℝ (frameD q s k f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)).clm_apply
    ((contDiff_frameField hqs hq k).differentiable (by simp))

/-- A second derivative along the frame. -/
theorem fderiv_deriv_frameField {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 2 f) (l k : Fin 3)
    (y : Fin 3 → ℝ) :
    frameD q s l (frameD q s k f) y =
      fderiv ℝ (fderiv ℝ f) y (frameField q s l y) (frameField q s k y) +
        fderiv ℝ f y (fderiv ℝ (frameField q s k) y (frameField q s l y)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
  show fderiv ℝ (fun z => fderiv ℝ f z (frameField q s k z)) y (frameField q s l y) = _
  rw [fderiv_clm_apply hD ((contDiff_frameField hqs hq k).differentiable (by simp) y)]
  simp [add_comm]

/-- The commutators: `[e 0, e 1] = s e 2`, `[e 2, e 0] = s e 1`, `[e 1, e 2] = g₁ e 2 - g₂ e 1`. -/
theorem deriv_frameField_comm {f : (Fin 3 → ℝ) → V} (hf : ContDiff ℝ 2 f) (y : Fin 3 → ℝ) :
    frameD q s 0 (frameD q s 1 f) y = frameD q s 1 (frameD q s 0 f) y + s • frameD q s 2 f y ∧
    frameD q s 2 (frameD q s 0 f) y = frameD q s 0 (frameD q s 2 f) y + s • frameD q s 1 f y ∧
    frameD q s 1 (frameD q s 2 f) y = frameD q s 2 (frameD q s 1 f) y +
      scaleDeriv q 1 y • frameD q s 2 f y - scaleDeriv q 2 y • frameD q s 1 f y := by
  have hsym := fun u v => (hf.contDiffAt.isSymmSndFDerivAt (x := y) (by simp)).eq u v
  have h : ∀ (l k : Fin 3), frameD q s l (frameD q s k f) y - frameD q s k (frameD q s l f) y =
      fderiv ℝ f y (fderiv ℝ (frameField q s k) y (frameField q s l y) -
        fderiv ℝ (frameField q s l) y (frameField q s k y)) := fun l k => by
    rw [fderiv_deriv_frameField hqs hq hf, fderiv_deriv_frameField hqs hq hf, hsym, map_sub]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_eq_iff_eq_add', h 0 1, frameD, ← map_smul]
    congr 1
    funext j
    simp only [fderiv_frameField hqs hq]
    fin_cases j <;> simp [frameField, scaleDeriv]
    ring
  · rw [← sub_eq_iff_eq_add', h 2 0, frameD, ← map_smul]
    congr 1
    funext j
    simp only [fderiv_frameField hqs hq]
    fin_cases j <;> simp [frameField, scaleDeriv]
    ring
  · rw [add_sub_assoc, ← sub_eq_iff_eq_add', h 1 2, frameD, frameD, ← map_smul, ← map_smul,
      ← map_sub]
    congr 1
    funext j
    simp only [fderiv_frameField hqs hq]
    fin_cases j <;> simp [frameField, scaleDeriv]

/-- The derivatives of `g₁`, `g₂` along the frame: the rotation, and the curvature. -/
theorem fderiv_scaleDeriv_frameField (y : Fin 3 → ℝ) :
    frameD q s 0 (scaleDeriv q 1) y = s * scaleDeriv q 2 y ∧
    frameD q s 0 (scaleDeriv q 2) y = -(s * scaleDeriv q 1 y) ∧
    frameD q s 1 (scaleDeriv q 1) y + frameD q s 2 (scaleDeriv q 2) y -
      (scaleDeriv q 1 y ^ 2 + scaleDeriv q 2 y ^ 2) = gaussCurvature q (coreDistSq y) := by
  have hd : DifferentiableAt ℝ (deriv (radialScale q)) (coreDistSq y) :=
    (((contDiffAt_radialScale hqs hq (coreDistSq_nonneg y)).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have h : ∀ i : Fin 3, i ≠ 0 → ∀ v, fderiv ℝ (scaleDeriv q i) y v =
      2 * v i * deriv (radialScale q) (coreDistSq y) +
        4 * y i * (y 1 * v 1 + y 2 * v 2) * deriv (deriv (radialScale q)) (coreDistSq y) :=
      fun i hi v => by
    have h1 : HasFDerivAt (scaleDeriv q i) _ y :=
      (((hasFDerivAt_apply i y).const_mul 2).mul
        (hd.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_coreDistSq y))).congr_of_eventuallyEq
        (.of_forall fun z => by simp [scaleDeriv, hi])
    rw [h1.fderiv]
    simp
    ring
  simp only [frameD]
  refine ⟨?_, ?_, ?_⟩
  · rw [h 1 (by decide)]
    simp [frameField, scaleDeriv]
    ring
  · rw [h 2 (by decide)]
    simp [frameField, scaleDeriv]
    ring
  · rw [h 1 (by decide), h 2 (by decide)]
    simp [frameField, scaleDeriv, gaussCurvature, scale, coreDistSq]
    ring

omit hqs hq in
/-- A continuous function periodic along the core, smaller than some value far out, has a
maximum. -/
theorem exists_isMax_of_periodic_disc (hℓ : 0 < ℓ) {u : (Fin 3 → ℝ) → ℝ} (hu : Continuous u)
    (hper : ∀ y, u (y + Pi.single 0 ℓ) = u y) {c : ℝ} (hend : ∃ T, ∀ y, T ≤ coreDistSq y → u y ≤ c)
    {x : Fin 3 → ℝ} (hx : c < u x) : ∃ m, ∀ y, u y ≤ u m := by
  obtain ⟨T, hT⟩ := hend
  set R := max T 0 + 1
  set lo : Fin 3 → ℝ := ![0, -R, -R]
  set hi : Fin 3 → ℝ := ![ℓ, R, R]
  have hz : ∀ (n : ℤ) y, u (y + Pi.single 0 ((n : ℝ) * ℓ)) = u y := fun n y => by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, Pi.single_add, ← add_assoc, hper, ih]
    | pred n ih =>
      rw [← hper, add_assoc, ← Pi.single_add]
      convert ih y using 3
      push_cast
      ring
  have hin : ∀ y, c < u y → ∃ z ∈ Icc lo hi, u z = u y := fun y hy => by
    refine ⟨y + Pi.single 0 (((-⌊y 0 / ℓ⌋ : ℤ) : ℝ) * ℓ), ?_, hz _ _⟩
    have hb : y 1 ^ 2 + y 2 ^ 2 ≤ R := by
      have := not_le.1 fun h => hy.not_ge (hT y h)
      unfold coreDistSq at this
      linarith [le_max_left T 0]
    have h1 : 1 ≤ R := by linarith [le_max_right T 0]
    simp only [mem_Icc, Pi.le_def, lo, hi]
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp
    all_goals
      first
      | nlinarith [Int.floor_le (y 0 / ℓ), div_mul_cancel₀ (y 0) hℓ.ne']
      | nlinarith [Int.lt_floor_add_one (y 0 / ℓ), div_mul_cancel₀ (y 0) hℓ.ne']
      | nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
  obtain ⟨z, hz', hzx⟩ := hin x hx
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨z, hz'⟩ hu.continuousOn
  refine ⟨m, fun y => not_lt.1 fun hy => ?_⟩
  have hxm : u x ≤ u m := hzx ▸ hm hz'
  obtain ⟨w, hw, hwy⟩ := hin y (by linarith)
  exact hy.not_ge (hwy ▸ hm hw)

/-- At a local maximum the derivatives along the frame vanish and the second ones are at most
zero in sum. -/
theorem sum_frameD_frameD_nonpos_of_isLocalMax {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {m : Fin 3 → ℝ} (hm : IsLocalMax u m) :
    (∀ k, frameD q s k u m = 0) ∧ ∑ k, frameD q s k (frameD q s k u) m ≤ 0 := by
  have h0 : fderiv ℝ u m = 0 := hm.fderiv_eq_zero
  refine ⟨fun k => by simp [frameD, h0], Finset.sum_nonpos fun k _ => ?_⟩
  rw [fderiv_deriv_frameField hqs hq hu, h0, zero_apply, add_zero]
  set v := frameField q s k m
  by_contra hv
  push Not at hv
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => m + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add m
  refine Cylinder.not_isLocalMax_of_pos (h := fun t : ℝ => u (m + t • v))
    (h' := fun t => fderiv ℝ u (m + t • v) v) (c := fderiv ℝ (fderiv ℝ u) m v v)
    (fun t => (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline t)) ?_ hv
    (IsLocalMax.comp_continuous (g := fun t : ℝ => m + t • v) (by simpa using hm)
      (hline 0).continuousAt)
  have h2 := ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    (m + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)
  have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h2
  simpa [Function.comp_def] using this

/-- **Maximum principle**: a periodic function tending to at most `c` far out, whose sum of
second derivatives along the frame is positive at the critical points where it exceeds `c`, is
at most `c`. -/
theorem le_of_periodic_disc (hℓ : 0 < ℓ) {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    (hper : ∀ y, u (y + Pi.single 0 ℓ) = u y) {c : ℝ}
    (hend : ∀ ε > 0, ∃ T, ∀ y, T ≤ coreDistSq y → u y ≤ c + ε)
    (hcrit : ∀ m, c < u m → (∀ k, frameD q s k u m = 0) →
      0 < ∑ k, frameD q s k (frameD q s k u) m) (x : Fin 3 → ℝ) : u x ≤ c := by
  by_contra hx
  push Not at hx
  obtain ⟨m, hm⟩ := exists_isMax_of_periodic_disc hℓ hu.continuous hper
    (hend ((u x - c) / 2) (by linarith)) (x := x) (by linarith)
  obtain ⟨h0, h2⟩ := sum_frameD_frameD_nonpos_of_isLocalMax (s := s) hqs hq hu
    (m := m) (Eventually.of_forall hm)
  exact (hcrit m (hx.trans_le (hm x)) h0).not_ge h2

end SeibergWitten.SolidTorus

end
