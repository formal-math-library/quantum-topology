/-
Limits of conjugations on a ball of a chart.
-/
import Canon.Lemmas.Manifold.ChartPrimitive
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationLimit.Curl
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Limits of conjugations on a ball

Maps to the unit quaternions conjugating one direction to another differ by phases, so their
one-forms differ by closed forms.  If the one-forms converge in square mean on a ball of a chart
to a smooth form, the inequalities of Poincaré show that, up to one constant phase for each, the
maps converge in square mean to a smooth conjugation with that form.

## Main results

* `SeibergWitten.Cylinder.frameDeriv_phaseCoords`: the derivative of a phase.
* `SeibergWitten.Cylinder.exists_phaseConstants`: the phases and the limit.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

section Algebra

/-- The derivative of a combination of `1` and a unit vector against itself. -/
theorem imVec_derivCoords_dotProduct {n m : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hm : n ⬝ᵥ m = 0)
    (z w dz dw : ℝ) :
    imVec (((dz : ℍ[ℝ]) + (dw • imQ n + w • imQ m)) * star ((z : ℍ[ℝ]) + w • imQ n)) ⬝ᵥ n =
      z * dw - w * dz := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hm
  simp [imVec, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination (z * dw - w * dz) * hn + (w * z) * hm

/-- A combination of `1` and a unit vector times a unit quaternion. -/
theorem norm_coords_mul_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (a b : ℝ) {p q : ℍ[ℝ]}
    (hp : normSq p = 1) (hq : normSq q = 1) :
    ‖p * ((a : ℍ[ℝ]) + b • imQ n) * q‖ ≤ |a| + |b| := by
  have h1 : ∀ r : ℍ[ℝ], normSq r = 1 → ‖r‖ = 1 := fun r hr => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg r) two_ne_zero, sq, ← normSq_eq_norm_mul_self, hr]
  have h2 : ‖imQ n‖ = 1 := h1 _ (by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    simp [normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination hn)
  rw [norm_mul, norm_mul, h1 p hp, h1 q hq, one_mul, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [Quaternion.norm_coe, norm_smul, h2, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Multiplying out a phase. -/
theorem phaseQuat_mul_coords {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ a b : ℝ) :
    phaseQuat n φ * ((a : ℍ[ℝ]) + b • imQ n) =
      ((Real.cos φ * a - Real.sin φ * b : ℝ) : ℍ[ℝ]) +
        (Real.sin φ * a + Real.cos φ * b) • imQ n := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  ext <;> simp [phaseQuat, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · linear_combination (-(Real.sin φ * b)) * hn
  all_goals ring

/-- The real part of a quaternion, linear. -/
def reCoordCLM : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      ℍ[ℝ] →ₗ[ℝ] ℝ)

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative depends on the germ only. -/
theorem frameDeriv_congr_germ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin 3)
    {f f' : M → V} {x : M} (h : f =ᶠ[𝓝 x] f') : frameDeriv e i f x = frameDeriv e i f' x := by
  unfold frameDeriv
  rw [h.mfderiv_eq]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **The derivative of a phase**: a unit quaternion `f` which fixes the direction `n` is
`z + w n`, and `(z, w)` turns by half the one-form of `f`. -/
theorem frameDeriv_phaseCoords {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {x : M} (hev : ∀ᶠ y in 𝓝 x, normSq (f y) = 1 ∧
      imQ (direction he u y) * f y = f y * imQ (direction he u y)) (i : Fin 3) :
    frameDeriv e i (fun y => (f y).re) x =
        -(imVec (f x) ⬝ᵥ direction he u x * (conjugationForm he u f x i / 2)) ∧
      frameDeriv e i (fun y => imVec (f y) ⬝ᵥ direction he u y) x =
        (f x).re * (conjugationForm he u f x i / 2) := by
  set z : M → ℝ := fun y => (f y).re
  set w : M → ℝ := fun y => imVec (f y) ⬝ᵥ direction he u y with hwdef
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := reCoordCLM.contMDiff.comp hf
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := by
    have h : w = fun y => ∑ j : Fin 3, imVecCLM (f y) j * direction he u y j := rfl
    rw [h]
    exact ContMDiff.sum fun j _ => ((contMDiff_pi_space.1 (imVecCLM.contMDiff.comp hf)) j).mul
      ((contMDiff_pi_space.1 hdir) j)
  have hN : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (direction he u y) :=
    imQCLM.contMDiff.comp hdir
  have heq : f =ᶠ[𝓝 x] fun y => (z y : ℍ[ℝ]) + w y • imQ (direction he u y) := by
    filter_upwards [hev] with y hy using (eq_re_add_smul_imQ_of_commute (hn y) hy.2).1
  have hone : (fun y => z y * z y + w y * w y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hev] with y hy
    rw [← hy.1, (eq_re_add_smul_imQ_of_commute (hn y) hy.2).2]
    ring
  have hzd := hz.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hwd := hw.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : 2 * (z x * frameDeriv e i z x + w x * frameDeriv e i w x) = 0 := by
    have h := frameDeriv_congr_germ (e := e) i hone
    rw [frameDeriv_fun_const, frameDeriv_fun_add e i (f := fun y => z y * z y) (g := fun y => w y * w y) (hzd.mul hzd)
      (hwd.mul hwd),
      frameDeriv_fun_mul e i hzd hzd, frameDeriv_fun_mul e i hwd hwd] at h
    rw [← h]
    ring
  set L : ℝ →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])
  have hL : ∀ r : ℝ, L r = (r : ℍ[ℝ]) := fun r => by
    simp [L, ← Quaternion.coe_mul_eq_smul]
  have hzq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (z y : ℍ[ℝ])) x := by
    simp only [← hL]
    exact (L.contMDiff.comp hz).mdifferentiableAt (by simp)
  have hd : frameDeriv e i f x = ((frameDeriv e i z x : ℝ) : ℍ[ℝ]) +
      (frameDeriv e i w x • imQ (direction he u x) +
        w x • imQ (frameDeriv e i (direction he u) x)) := by
    have hzL : frameDeriv e i (fun y => (z y : ℍ[ℝ])) x = ((frameDeriv e i z x : ℝ) : ℍ[ℝ]) := by
      simp only [← hL]
      exact frameDeriv_clm_apply e i L hzd
    have hNd : frameDeriv e i (fun y => imQ (direction he u y)) x =
        imQ (frameDeriv e i (direction he u) x) :=
      frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
    rw [frameDeriv_congr_germ (e := e) i heq,
      frameDeriv_fun_add e i (g := fun y => w y • imQ (direction he u y)) hzq
        (hwd.smul (hN.mdifferentiableAt (by simp))), hzL,
      frameDeriv_fun_smul e i hwd (hN.mdifferentiableAt (by simp)), hNd]
    abel
  have ht : conjugationForm he u f x i / 2 =
      z x * frameDeriv e i w x - w x * frameDeriv e i z x := by
    simp only [conjugationForm, mulFrameVec, hd, heq.eq_of_nhds,
      imVec_derivCoords_dotProduct (hn x) (direction_dotProduct_frameDeriv_of_unit hdir hn i x)]
    ring
  have hu1 : z x * z x + w x * w x = 1 := hone.eq_of_nhds
  refine ⟨?_, ?_⟩
  · show frameDeriv e i z x = -(w x * _)
    rw [ht]
    linear_combination (-(frameDeriv e i z x)) * hu1 + (z x / 2) * h1
  · show frameDeriv e i w x = z x * _
    rw [ht]
    linear_combination (-(frameDeriv e i w x)) * hu1 + (w x / 2) * h1

/-- The difference of the one-forms of two conjugations of the same directions is closed. -/
theorem frameCurl_conjugationForm_phase [BoundarylessManifold I M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x}
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) {W : Set M} (hW : IsOpen W)
    (h1 : ∀ y ∈ W, normSq (f y) = 1 ∧
      imQ (direction he u y) * f y = f y * imQ (direction he u y)) {x : M} (hx : x ∈ W)
    (k : Fin 3) : frameCurl he (fun l y => conjugationForm he u f y l) k x = 0 := by
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  set z : M → ℝ := fun y => (f y).re
  set w : M → ℝ := fun y => imVec (f y) ⬝ᵥ direction he u y
  have hz : ContMDiff I 𝓘(ℝ) ∞ z := reCoordCLM.contMDiff.comp hf
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := by
    have h : w = fun y => ∑ j : Fin 3, imVecCLM (f y) j * direction he u y j := rfl
    rw [h]
    exact ContMDiff.sum fun j _ => ((contMDiff_pi_space.1 (imVecCLM.contMDiff.comp hf)) j).mul
      ((contMDiff_pi_space.1 hdir) j)
  have hloc : ∀ y ∈ W, ∀ l, frameDeriv e l z y = -(w y * (conjugationForm he u f y l / 2)) ∧
      frameDeriv e l w y = z y * (conjugationForm he u f y l / 2) := fun y hy l =>
    frameDeriv_phaseCoords hdir hn hf (Filter.eventually_of_mem (hW.mem_nhds hy) h1) l
  have hu1 : ∀ y ∈ W, z y * z y + w y * w y = 1 := fun y hy => by
    rw [← (h1 y hy).1, (eq_re_add_smul_imQ_of_commute (hn y) (h1 y hy).2).2]
    ring
  -- the form is `2 (z dw - w dz)` near the point
  have hform : ∀ l, (fun y => conjugationForm he u f y l) =ᶠ[𝓝 x]
      fun y => 2 * (z y * frameDeriv e l w y - w y * frameDeriv e l z y) := fun l => by
    filter_upwards [hW.mem_nhds hx] with y hy
    rw [(hloc y hy l).1, (hloc y hy l).2]
    linear_combination (-(conjugationForm he u f y l)) * hu1 y hy
  rw [frameCurl_congr he hform k]
  have hd := fun (v : M → ℝ) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (l : Fin 3) =>
    (contMDiff_frameDeriv (hei l) hv).mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hzd := hz.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hwd := hw.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h2 : ∀ a b, frameDeriv e a
      (fun y => 2 * (z y * frameDeriv e b w y - w y * frameDeriv e b z y)) x =
      2 * (z x * frameDeriv e a (frameDeriv e b w) x + frameDeriv e a z x * frameDeriv e b w x -
        (w x * frameDeriv e a (frameDeriv e b z) x + frameDeriv e a w x * frameDeriv e b z x)) :=
    fun a b => by
      have hs : MDifferentiableAt I 𝓘(ℝ)
          (fun y => z y * frameDeriv e b w y - w y * frameDeriv e b z y) x :=
        (hzd.mul (hd w hw b)).sub (hwd.mul (hd z hz b))
      rw [← frameDeriv_mul_sub_mul a hzd (hd w hw b) hwd (hd z hz b)]
      exact frameDeriv_clm_apply e a ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) hs
  have hcz := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hz x
  have hcw := frameDeriv_frameDeriv_sub he (k + 1) (k + 2) hw x
  simp only [frameCurl, h2, Fin.sum_univ_three, smul_eq_mul] at hcz hcw ⊢
  simp only [(hloc x hx _).1, (hloc x hx _).2] at hcz hcw ⊢
  linear_combination (2 * z x) * hcw - (2 * w x) * hcz

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]

omit [TopologicalSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The square mean of a form is within that of a larger one. -/
theorem eLpNorm_le_of_abs_le {μ : Measure M} (F f : M → Fin 3 → ℝ) {S : Set M}
    (hS : MeasurableSet S) (h : ∀ x ∈ S, ∀ i, |f x i| ≤ |F x i|) :
    eLpNorm f 2 (μ.restrict S) ≤ eLpNorm F 2 (μ.restrict S) :=
  eLpNorm_mono_ae ((ae_restrict_mem hS).mono fun x hx =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (Real.norm_eq_abs _).trans_le ((h x hx i).trans (norm_le_pi_norm (F x) i)))

/-- A value is no closer to a number in absolute value at most one than that number clamped. -/
theorem abs_sub_clamp_le {r c : ℝ} (hr : |r| ≤ 1) : |r - max (-1) (min 1 c)| ≤ |r - c| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rcases le_total c (-1) with h | h
  · rw [min_eq_right (by linarith : c ≤ 1), max_eq_left h, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  rcases le_total c 1 with h' | h'
  · rw [min_eq_right h', max_eq_right h]
  · rw [min_eq_left h', max_eq_right (by norm_num), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [T2Space M] [SigmaCompactSpace M] in
/-- Functions close to constants which converge are close to the limit. -/
theorem tendsto_eLpNorm_sub_const {μ : Measure M} [IsFiniteMeasure μ] (hμ0 : μ ≠ 0)
    {P : ℕ → M → ℝ} {c : ℕ → ℝ} {a : ℝ} (hPc : ∀ n, Continuous (P n))
    (hP : Tendsto (fun n => eLpNorm (fun x => P n x - c n) 2 μ) atTop (𝓝 0))
    (ha : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun n => eLpNorm (fun x => P n x - a) 2 μ) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n => eLpNorm (fun _ : M => c n - a) 2 μ) atTop (𝓝 0) := by
    simp only [eLpNorm_const _ two_ne_zero hμ0]
    have h0 : Tendsto (fun n => ‖c n - a‖ₑ) atTop (𝓝 0) := by
      simpa using (ha.sub_const a).enorm
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      (by positivity) (measure_ne_top μ univ)))
  have h3 := hP.add h2
  rw [zero_add] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun n => zero_le)
    fun n => le_trans (le_of_eq (eLpNorm_congr_ae (ae_of_all _ fun x => ?_)))
      (eLpNorm_add_le ((hPc n).sub continuous_const).aestronglyMeasurable
        aestronglyMeasurable_const (by norm_num))
  show P n x - a = P n x - c n + (c n - a)
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace E]
  [BorelSpace E] [T2Space M] [SigmaCompactSpace M] in
/-- The limits of the coordinates of unit vectors are those of a unit vector. -/
theorem sq_add_sq_eq_one_of_tendsto {μ : Measure M} (hμ0 : μ ≠ 0) {R S : ℕ → M → ℝ} {a b : ℝ}
    (hR : ∀ n, Continuous (R n)) (hS : ∀ n, Continuous (S n))
    (h1 : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, R n x ^ 2 + S n x ^ 2 = 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hRa : Tendsto (fun n => eLpNorm (fun x => R n x - a) 2 μ) atTop (𝓝 0))
    (hSb : Tendsto (fun n => eLpNorm (fun x => S n x - b) 2 μ) atTop (𝓝 0)) :
    a ^ 2 + b ^ 2 = 1 := by
  by_contra hne
  set δ := a ^ 2 + b ^ 2 - 1
  have h2 : ∀ (F : ℕ → M → ℝ), Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (fun x => |F n x| * 2) 2 μ) atTop (𝓝 0) := fun F hF => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hF (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
      (fun n => zero_le) fun n => ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := F n)
      (ae_of_all _ fun x => ?_) 2).trans_eq (by rw [ENNReal.ofReal_ofNat])
    simp [Real.norm_eq_abs, mul_comm]
  have h3 := (h2 _ hRa).add (h2 _ hSb)
  rw [zero_add] at h3
  have h4 : ∀ᶠ n in atTop, eLpNorm (fun _ : M => δ) 2 μ ≤
      eLpNorm (fun x => |R n x - a| * 2) 2 μ + eLpNorm (fun x => |S n x - b| * 2) 2 μ := by
    filter_upwards [h1] with n hn
    refine le_trans (eLpNorm_mono_ae
      (g := (fun x => |R n x - a| * 2) + fun x => |S n x - b| * 2) (hn.mono fun x hx => ?_))
      (eLpNorm_add_le (f := fun x => |R n x - a| * 2) (g := fun x => |S n x - b| * 2)
        (((hR n).sub continuous_const).abs.mul continuous_const).aestronglyMeasurable
        (((hS n).sub continuous_const).abs.mul continuous_const).aestronglyMeasurable
        (by norm_num))
    have r1 : |R n x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (S n x)])
    have s1 : |S n x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (R n x)])
    simp only [Pi.add_apply, Real.norm_eq_abs, δ]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R n x - a| * 2 + |S n x - b| * 2), ← hx]
    have e : ∀ v r : ℝ, |v| ≤ 1 → |r| ≤ 1 → |v ^ 2 - r ^ 2| ≤ |r - v| * 2 := fun v r hv hr => by
      rw [sq_sub_sq, abs_mul, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
    refine le_trans ?_ (add_le_add (e _ _ ha r1) (e _ _ hb s1))
    exact le_of_eq_of_le (congrArg abs (by ring)) (abs_add_le _ _)
  have h5 := nonpos_iff_eq_zero.1 (ge_of_tendsto h3 h4)
  rw [eLpNorm_const _ two_ne_zero hμ0, mul_eq_zero, enorm_eq_zero] at h5
  rcases h5 with h5 | h5
  · exact hne (sub_eq_zero.1 h5)
  · exact (ENNReal.rpow_pos_of_nonneg (Measure.measure_univ_pos.2 hμ0) (by positivity)).ne' h5

/-- A primitive on a ball of a limit in square mean of closed forms. -/
theorem exists_primitive_of_tendsto (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {p : E} {s : ℝ}
    (hs : 0 < s) (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target)
    {β : ℕ → M → Fin 3 → ℝ} {b : M → Fin 3 → ℝ}
    (hβ : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (β n)) (hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hcl : ∀ᶠ n in atTop, ∀ x ∈ chartPatch I x₀ p (2 * s), ∀ k,
      frameCurl he (fun l y => β n y l) k x = 0)
    (hlim : Tendsto (fun n => eLpNorm (fun x => β n x - b x) 2
      ((frameVolume e).restrict (chartPatch I x₀ p (2 * s)))) atTop (𝓝 0)) :
    ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      ∀ x ∈ chartPatch I x₀ p s, ∀ i, frameDeriv e i ψ x = b x i := by
  have := isOpenPosMeasure_frameVolume he
  have hcurl : ∀ x ∈ chartPatch I x₀ p (2 * s), ∀ k, frameCurl he (fun l y => b y l) k x = 0 :=
    fun x hx k => frameCurl_eq_zero_of_tendsto he (isOpen_chartPatch _ _ _) hβ hb hcl hlim hx k
  obtain ⟨C, hC⟩ := exists_chartPatch_primitive he x₀ hs hs3
  obtain ⟨ψ, hψ, hψb⟩ := hC b hb
  refine ⟨ψ, hψ, ?_⟩
  have hzero : eLpNorm (fun x k => frameCurl he (fun i y => b y i) k x) 2
      ((frameVolume e).restrict (chartPatch I x₀ p (2 * s))) = 0 := by
    refine (eLpNorm_congr_ae ?_).trans eLpNorm_zero
    filter_upwards [ae_restrict_mem (isOpen_chartPatch x₀ p (2 * s)).measurableSet] with x hx
    exact funext fun k => hcurl x hx k
  rw [hzero, mul_zero, nonpos_iff_eq_zero] at hψb
  have hcont : Continuous fun x i => b x i - frameDeriv e i ψ x := continuous_pi fun i =>
    ((contMDiff_pi_space.1 hb i).sub (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hψ)).continuous
  intro x hx i
  have := Measure.eqOn_open_of_ae_eq ((eLpNorm_eq_zero_iff hcont.aestronglyMeasurable
    two_ne_zero).1 hψb) (isOpen_chartPatch x₀ p s) hcont.continuousOn continuousOn_const hx
  exact (sub_eq_zero.1 (congrFun this i)).symm

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- **The coordinates of a phase turned back** by half a function move as little as the one-form
differs from the differential of the function. -/
theorem abs_frameDeriv_turned_le {z w ψ : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) (hw : ContMDiff I 𝓘(ℝ) ∞ w)
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) {x : M} (h1 : z x ^ 2 + w x ^ 2 = 1) {i : Fin 3} {t b : ℝ}
    (hdz : frameDeriv e i z x = -(w x * (t / 2))) (hdw : frameDeriv e i w x = z x * (t / 2))
    (hdψ : frameDeriv e i ψ x = b) :
    |frameDeriv e i (fun y => z y * Real.cos (ψ y / 2) + w y * Real.sin (ψ y / 2)) x| ≤ |t - b| ∧
      |frameDeriv e i (fun y => w y * Real.cos (ψ y / 2) - z y * Real.sin (ψ y / 2)) x| ≤
        |t - b| := by
  have hψ2 : ContMDiff I 𝓘(ℝ) ∞ fun y => ψ y / 2 := by
    simp only [div_eq_mul_inv]
    exact hψ.mul contMDiff_const
  have hmd := fun (v : M → ℝ) (hv : ContMDiff I 𝓘(ℝ) ∞ v) =>
    hv.mdifferentiableAt (x := x) (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hd2 : frameDeriv e i (fun v => ψ v / 2) x = b / 2 := by
    rw [show (fun v => ψ v / 2) =
      fun v => ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (ψ v) by funext v; simp; ring,
      frameDeriv_clm_apply e i _ (hmd ψ hψ), hdψ]
    simp
    ring
  have hchain : ∀ (F : ℝ → ℝ) (F' : ℝ), HasDerivAt F F' (ψ x / 2) →
      frameDeriv e i (fun v => F (ψ v / 2)) x = b / 2 * F' := by
    intro F F' hF
    rw [← hd2]
    unfold frameDeriv
    rw [show (fun v => F (ψ v / 2)) = F ∘ fun v => ψ v / 2 from rfl,
      mfderiv_comp x hF.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (hmd _ hψ2),
      hF.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  have hdc := hchain _ _ (Real.hasDerivAt_cos _)
  have hds := hchain _ _ (Real.hasDerivAt_sin _)
  have hc := hmd _ (Real.contDiff_cos.contMDiff.comp hψ2)
  have hs := hmd _ (Real.contDiff_sin.contMDiff.comp hψ2)
  have hcs := Real.cos_sq_add_sin_sq (ψ x / 2)
  have key : ∀ {r : ℝ}, r ^ 2 ≤ 1 → |(t - b) / 2 * r| ≤ |t - b| := fun {r} hr => by
    rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (t - b), abs_nonneg r, (sq_le_one_iff_abs_le_one r).1 hr]
  set c := Real.cos (ψ x / 2)
  set s := Real.sin (ψ x / 2)
  have hsum : (w x * c - z x * s) ^ 2 + (z x * c + w x * s) ^ 2 = 1 := by
    linear_combination (z x ^ 2 + w x ^ 2) * hcs + h1
  refine ⟨?_, ?_⟩
  · rw [frameDeriv_fun_add e i (f := fun v => z v * Real.cos (ψ v / 2))
        (g := fun v => w v * Real.sin (ψ v / 2)) ((hmd _ hz).mul hc) ((hmd _ hw).mul hs),
      frameDeriv_fun_mul e i (q := fun v => Real.cos (ψ v / 2)) (hmd _ hz) hc,
      frameDeriv_fun_mul e i (q := fun v => Real.sin (ψ v / 2)) (hmd _ hw) hs, hdz, hdw, hdc, hds]
    refine le_of_eq_of_le ?_ (key (r := w x * c - z x * s)
      (by nlinarith [sq_nonneg (z x * c + w x * s)]))
    rw [← abs_neg ((t - b) / 2 * _)]
    congr 1
    ring
  · rw [frameDeriv_mul_sub_mul i (b := fun v => Real.cos (ψ v / 2))
        (d := fun v => Real.sin (ψ v / 2)) (hmd _ hw) hc (hmd _ hz) hs, hdz, hdw, hdc, hds]
    refine le_of_eq_of_le ?_ (key (r := z x * c + w x * s)
      (by nlinarith [sq_nonneg (w x * c - z x * s)]))
    congr 1
    ring

/-- **The limit of conjugations on a ball, up to constant phases.**  If maps `G n`, conjugating
the direction of `u` to that of `u'` near a closed chart ball, have one-forms tending in square
mean there to a smooth form `θ`, there are bounded constants `c n` such that along every
subsequence along which they converge the maps converge in square mean on the small ball to a
smooth conjugation with form `θ`. -/
theorem exists_phaseConstants (he : IsLocalFrameOn I E ∞ e univ)
    {u u' : (x : M) → TangentSpace I x} (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (x₀ : M) {p : E} {s : ℝ} (hs : 0 < s)
    (hs3 : Metric.closedBall p (3 * s) ⊆ (extChartAt I x₀).target) {W : Set M} (hW : IsOpen W)
    (hWB : chartPatch I x₀ p (2 * s) ⊆ W) {G : ℕ → M → ℍ[ℝ]}
    (hG : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (G n))
    (hconj : ∀ᶠ n in atTop, ∀ y ∈ W, normSq (G n y) = 1 ∧
      imQ (direction he u' y) = star (G n y) * imQ (direction he u y) * G n y)
    {θ : M → Fin 3 → ℝ} (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => conjugationForm he u (G n) x - θ x) 2
      ((frameVolume e).restrict (chartPatch I x₀ p (2 * s)))) atTop (𝓝 0)) :
    ∃ c : ℕ → ℝ × ℝ, (∀ n, c n ∈ Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      ∀ (φ : ℕ → ℕ) (c₀ : ℝ × ℝ), StrictMono φ → Tendsto (c ∘ φ) atTop (𝓝 c₀) →
        ∃ g : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
          (∀ x ∈ chartPatch I x₀ p s, normSq (g x) = 1 ∧
            imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x ∧
              conjugationForm he u g x = θ x) ∧
          Tendsto (fun n => eLpNorm (fun x => G (φ n) x - g x) 2
            ((frameVolume e).restrict (chartPatch I x₀ p s))) atTop (𝓝 0) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hei : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiff_totalSpace_of_isLocalFrameOn he i
  set B := chartPatch I x₀ p s
  set B₂ := chartPatch I x₀ p (2 * s)
  set μ := (frameVolume e).restrict B
  have hBB : B ⊆ B₂ := chartPatch_mono x₀ p (by linarith)
  have hBo : IsOpen B := isOpen_chartPatch x₀ p s
  have hB₂o : IsOpen B₂ := isOpen_chartPatch x₀ p (2 * s)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hconj
  set f : ℕ → M → ℍ[ℝ] := fun n y => G n y * star (G m y)
  have hf : ∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (f n) := fun n =>
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hG n) (contMDiff_star_quaternion (hG m))
  have hfW : ∀ n ≥ m, ∀ y ∈ W, normSq (f n y) = 1 ∧
      imQ (direction he u y) * f n y = f n y * imQ (direction he u y) ∧
      G n y = f n y * G m y := fun n hn' y hy => by
    obtain ⟨a, b, c⟩ := commute_mul_star_of_conjugate (hm m le_rfl y hy).1 (hm n hn' y hy).1
      (hm m le_rfl y hy).2 (hm n hn' y hy).2
    exact ⟨b, a, c⟩
  have hform : ∀ n ≥ m, ∀ y ∈ W, conjugationForm he u (G n) y =
      conjugationForm he u (f n) y + conjugationForm he u (G m) y := fun n hn' y hy => by
    obtain ⟨h1, h2, -⟩ := hfW n hn' y hy
    rw [conjugationForm_congr (u := u) (g' := fun z => f n z * G m z)
      (Filter.eventually_of_mem (hW.mem_nhds hy) fun z hz => (hfW n hn' z hz).2.2),
      conjugationForm_mul (u' := u) ((hf n).mdifferentiableAt (by simp))
        ((hG m).mdifferentiableAt (by simp)) (hm m le_rfl y hy).1]
    rw [mul_assoc, h2, ← mul_assoc, Quaternion.star_mul_self, h1, Quaternion.coe_one, one_mul]
  set b : M → Fin 3 → ℝ := fun x => θ x - conjugationForm he u (G m) x
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b := hθ.sub (contMDiff_conjugationForm hdir (hG m))
  have hβ : ∀ n, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (conjugationForm he u (f n)) := fun n =>
    contMDiff_conjugationForm hdir (hf n)
  have hlim2 : Tendsto (fun n => eLpNorm (fun x => conjugationForm he u (f n) x - b x) 2
      ((frameVolume e).restrict B₂)) atTop (𝓝 0) := by
    refine hlim.congr' ((eventually_ge_atTop m).mono fun n hn' => eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem hB₂o.measurableSet] with x hx
    simp only [b, hform n hn' x (hWB hx)]
    abel
  obtain ⟨ψ, hψ, hdψ⟩ := exists_primitive_of_tendsto he x₀ hs hs3 hβ hb
    ((eventually_ge_atTop m).mono fun n hn' y hy k =>
      frameCurl_conjugationForm_phase hdir hn (hf n) hW
        (fun z hz => ⟨(hfW n hn' z hz).1, (hfW n hn' z hz).2.1⟩) (hWB hy) k) hlim2
  obtain ⟨D, hD⟩ := exists_chartPatch_constant he x₀ hs hs3
  -- the rotated coordinates of the phases
  set z : ℕ → M → ℝ := fun n y => (f n y).re
  set w : ℕ → M → ℝ := fun n y => imVec (f n y) ⬝ᵥ direction he u y
  set R : ℕ → M → ℝ := fun n y => z n y * Real.cos (ψ y / 2) + w n y * Real.sin (ψ y / 2)
  set S : ℕ → M → ℝ := fun n y => w n y * Real.cos (ψ y / 2) - z n y * Real.sin (ψ y / 2)
  have hz : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (z n) := fun n => reCoordCLM.contMDiff.comp (hf n)
  have hw : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (w n) := fun n => by
    have h : w n = fun y => ∑ j : Fin 3, imVecCLM (f n y) j * direction he u y j := rfl
    rw [h]
    exact ContMDiff.sum fun j _ =>
      ((contMDiff_pi_space.1 (imVecCLM.contMDiff.comp (hf n))) j).mul
        ((contMDiff_pi_space.1 hdir) j)
  have hψ2 : ContMDiff I 𝓘(ℝ) ∞ fun y => ψ y / 2 := by
    simp only [div_eq_mul_inv]
    exact hψ.mul contMDiff_const
  have hcos : ContMDiff I 𝓘(ℝ) ∞ fun y => Real.cos (ψ y / 2) :=
    Real.contDiff_cos.contMDiff.comp hψ2
  have hsin : ContMDiff I 𝓘(ℝ) ∞ fun y => Real.sin (ψ y / 2) :=
    Real.contDiff_sin.contMDiff.comp hψ2
  have hR : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (R n) := fun n => ((hz n).mul hcos).add ((hw n).mul hsin)
  have hS : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (S n) := fun n => ((hw n).mul hcos).sub ((hz n).mul hsin)
  have hunit : ∀ n ≥ m, ∀ y ∈ W, R n y ^ 2 + S n y ^ 2 = 1 ∧
      G n y = phaseQuat (direction he u y) (ψ y / 2) *
        ((R n y : ℍ[ℝ]) + S n y • imQ (direction he u y)) * G m y := fun n hn' y hy => by
    obtain ⟨h1, h2, h3⟩ := hfW n hn' y hy
    obtain ⟨e1, e2⟩ := eq_re_add_smul_imQ_of_commute (hn y) h2
    have hcs := Real.cos_sq_add_sin_sq (ψ y / 2)
    refine ⟨?_, ?_⟩
    · rw [e2] at h1
      simp only [R, S, z, w]
      linear_combination ((f n y).re ^ 2 + (imVec (f n y) ⬝ᵥ direction he u y) ^ 2) * hcs + h1
    · rw [phaseQuat_mul_coords (hn y), h3]
      congr 1
      conv_lhs => rw [e1]
      congr 2
      · simp only [R, S, z, w]
        linear_combination (-(f n y).re) * hcs
      · simp only [R, S, z, w]
        linear_combination (-(imVec (f n y) ⬝ᵥ direction he u y)) * hcs
  have habs : ∀ n ≥ m, ∀ y ∈ W, |R n y| ≤ 1 ∧ |S n y| ≤ 1 := fun n hn' y hy => by
    have h := (hunit n hn' y hy).1
    exact ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (S n y)]),
      abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (R n y)])⟩
  have hderiv : ∀ n ≥ m, ∀ y ∈ B, ∀ i,
      |frameDeriv e i (R n) y| ≤ |conjugationForm he u (f n) y i - b y i| ∧
        |frameDeriv e i (S n) y| ≤ |conjugationForm he u (f n) y i - b y i| := by
    intro n hn' y hy i
    have hyW : y ∈ W := hWB (hBB hy)
    obtain ⟨e1, e2⟩ := frameDeriv_phaseCoords hdir hn (hf n) (x := y)
      (Filter.eventually_of_mem (hW.mem_nhds hyW) fun v hv =>
        ⟨(hfW n hn' v hv).1, (hfW n hn' v hv).2.1⟩) i
    obtain ⟨e3, e4⟩ := eq_re_add_smul_imQ_of_commute (hn y) (hfW n hn' y hyW).2.1
    exact abs_frameDeriv_turned_le (hz n) (hw n) hψ
      (e4.symm.trans (hfW n hn' y hyW).1) e1 e2 (hdψ y hy i)
  choose cR hcR using fun n => hD (R n) (hR n)
  choose cS hcS using fun n => hD (S n) (hS n)
  set clamp : ℝ → ℝ := fun c => max (-1) (min 1 c) with hclamp
  have hcl1 : ∀ c, clamp c ∈ Icc (-1 : ℝ) 1 := fun c =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨fun n => (clamp (cR n), clamp (cS n)), fun n => ⟨hcl1 _, hcl1 _⟩,
    fun φ c₀ hφ hc₀ => ?_⟩
  have hsmall : ∀ (P : ℕ → M → ℝ) (cP : ℕ → ℝ),
      (∀ n, eLpNorm (fun x => P n x - cP n) 2 μ ≤
        D * eLpNorm (fun x i => frameDeriv e i (P n) x) 2 μ) →
      (∀ n ≥ m, ∀ y ∈ W, |P n y| ≤ 1) →
      (∀ n ≥ m, ∀ y ∈ B, ∀ i,
        |frameDeriv e i (P n) y| ≤ |conjugationForm he u (f n) y i - b y i|) →
      Tendsto (fun n => eLpNorm (fun x => P n x - clamp (cP n)) 2 μ) atTop (𝓝 0) := by
    intro P cP hP h1 h2
    have hb0 : Tendsto (fun n => (D : ℝ≥0∞) * eLpNorm (fun x => conjugationForm he u (f n) x - b x)
        2 ((frameVolume e).restrict B₂)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hlim2 (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb0
      (Eventually.of_forall fun n => zero_le) ((eventually_ge_atTop m).mono fun n hn' => ?_)
    refine le_trans ?_ ((hP n).trans (mul_le_mul' le_rfl
      ((eLpNorm_le_of_abs_le _ _ hBo.measurableSet fun x hx i => h2 n hn' x hx i).trans
        (eLpNorm_mono_measure _ (Measure.restrict_mono hBB le_rfl)))))
    exact eLpNorm_mono_ae ((ae_restrict_mem hBo.measurableSet).mono fun x hx =>
      (Real.norm_eq_abs _).trans_le ((abs_sub_clamp_le (h1 n hn' x (hWB (hBB hx)))).trans_eq
        (Real.norm_eq_abs _).symm))
  have hBfin : frameVolume e B ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (chartPatch_subset_image x₀ p s))
      (isCompact_image_closedBall x₀
        ((Metric.closedBall_subset_closedBall (by linarith)).trans hs3)).measure_lt_top).ne
  have hμfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hBfin
  have hμ0 : μ ≠ 0 := by
    have hpT : p ∈ (extChartAt I x₀).target := hs3 (Metric.mem_closedBall_self (by linarith))
    have hne : B.Nonempty := ⟨(extChartAt I x₀).symm p, (extChartAt I x₀).map_target hpT, by
      rw [mem_preimage, (extChartAt I x₀).right_inv hpT]
      exact Metric.mem_ball_self hs⟩
    simpa [μ, Measure.restrict_eq_zero] using (hBo.measure_pos (frameVolume e) hne).ne'
  have hca : Tendsto (fun n => clamp (cR (φ n))) atTop (𝓝 c₀.1) :=
    (continuous_fst.tendsto c₀).comp hc₀
  have hcb : Tendsto (fun n => clamp (cS (φ n))) atTop (𝓝 c₀.2) :=
    (continuous_snd.tendsto c₀).comp hc₀
  have hRa : Tendsto (fun n => eLpNorm (fun x => R (φ n) x - c₀.1) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_const hμ0 (fun n => (hR _).continuous)
      ((hsmall R cR hcR (fun n hn' y hy => (habs n hn' y hy).1)
        fun n hn' y hy i => (hderiv n hn' y hy i).1).comp hφ.tendsto_atTop) hca
  have hSb : Tendsto (fun n => eLpNorm (fun x => S (φ n) x - c₀.2) 2 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_const hμ0 (fun n => (hS _).continuous)
      ((hsmall S cS hcS (fun n hn' y hy => (habs n hn' y hy).2)
        fun n hn' y hy i => (hderiv n hn' y hy i).2).comp hφ.tendsto_atTop) hcb
  have hc1 : c₀.1 ^ 2 + c₀.2 ^ 2 = 1 :=
    sq_add_sq_eq_one_of_tendsto hμ0 (fun n => (hR _).continuous) (fun n => (hS _).continuous)
      ((hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).mono fun n hn' =>
        (ae_restrict_mem hBo.measurableSet).mono fun x hx => (hunit _ hn' x (hWB (hBB hx))).1)
      (le_of_tendsto' hca.abs fun n => abs_le.2 ⟨(hcl1 _).1, (hcl1 _).2⟩)
      (le_of_tendsto' hcb.abs fun n => abs_le.2 ⟨(hcl1 _).1, (hcl1 _).2⟩) hRa hSb
  obtain ⟨α, hαc, hαs⟩ : ∃ α, Real.cos α = c₀.1 ∧ Real.sin α = c₀.2 := by
    set v : ℂ := ⟨c₀.1, c₀.2⟩
    have hv : ‖v‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hc1, Real.sqrt_one]
    have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
    exact ⟨v.arg, by rw [Complex.cos_arg hv0, hv, div_one],
      by rw [Complex.sin_arg, hv, div_one]⟩
  set g : M → ℍ[ℝ] := fun y => phaseQuat (direction he u y) (ψ y / 2 + α) * G m y
  have hψα : ContMDiff I 𝓘(ℝ) ∞ fun y => ψ y / 2 + α := hψ2.add contMDiff_const
  have hph : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => phaseQuat (direction he u y) (ψ y / 2 + α) := by
    have h : (fun y => phaseQuat (direction he u y) (ψ y / 2 + α)) = fun y =>
        Real.cos (ψ y / 2 + α) • (1 : ℍ[ℝ]) + Real.sin (ψ y / 2 + α) • imQ (direction he u y) :=
      funext fun y => by simp [phaseQuat, ← Quaternion.coe_mul_eq_smul]
    rw [h]
    exact ((Real.contDiff_cos.contMDiff.comp hψα).smul contMDiff_const).add
      ((Real.contDiff_sin.contMDiff.comp hψα).smul (imQCLM.contMDiff.comp hdir))
  refine ⟨g, contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hph (hG m),
    fun x hx => ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [g, map_mul, normSq_phaseQuat (hn x), (hm m le_rfl x (hWB (hBB hx))).1, mul_one]
  · rw [(hm m le_rfl x (hWB (hBB hx))).2]
    conv_lhs => rw [← star_phaseQuat_mul_imQ_mul (hn x) (ψ x / 2 + α)]
    simp only [g, star_mul, mul_assoc]
  · have hd : (fun i => 2 * frameDeriv e i (fun y => ψ y / 2 + α) x) = b x := funext fun i => by
      rw [frameDeriv_fun_add e i (hψ2.mdifferentiableAt (by simp))
        ((contMDiff_const (c := α)).mdifferentiableAt (n := ∞) (by simp)), frameDeriv_fun_const,
        show (fun y => ψ y / 2) =
          fun y => ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (ψ y) by funext y; simp; ring,
        frameDeriv_clm_apply e i _ (hψ.mdifferentiableAt (by simp)), hdψ x hx i]
      simp
    rw [conjugationForm_mul (u' := u) (hph.mdifferentiableAt (by simp))
      ((hG m).mdifferentiableAt (by simp)) (hm m le_rfl x (hWB (hBB hx))).1
      (star_phaseQuat_mul_imQ_mul (hn x) _).symm,
      conjugationForm_phaseQuat hdir hn (hψα.mdifferentiableAt (by simp)), hd]
    simp [b]
  · have hsum := hRa.add hSb
    rw [zero_add] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.one_ne_top)))
      (Eventually.of_forall fun n => zero_le)
      ((hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).mono fun n hn' => ?_)
    have hmb : eLpNorm (fun x => G (φ n) x - g x) 2 μ ≤
        eLpNorm (fun x => |R (φ n) x - c₀.1| + |S (φ n) x - c₀.2|) 2 μ := by
      refine eLpNorm_mono_ae ((ae_restrict_mem hBo.measurableSet).mono fun x hx => ?_)
      have hxW := hWB (hBB hx)
      have hsplit : G (φ n) x - g x = phaseQuat (direction he u x) (ψ x / 2) *
          (((R (φ n) x - c₀.1 : ℝ) : ℍ[ℝ]) + (S (φ n) x - c₀.2) • imQ (direction he u x)) *
            G m x := by
        rw [(hunit _ hn' x hxW).2, show g x = phaseQuat (direction he u x) (ψ x / 2) *
          phaseQuat (direction he u x) α * G m x by simp only [g, phaseQuat_add (hn x)],
          ← sub_mul, ← mul_sub]
        congr 2
        simp [phaseQuat, hαc, hαs, sub_smul]
        abel
      rw [hsplit, Real.norm_of_nonneg (by positivity)]
      exact norm_coords_mul_le (hn x) _ _ (normSq_phaseQuat (hn x) _) (hm m le_rfl x hxW).1
    refine hmb.trans ((eLpNorm_add_le (f := fun x => |R (φ n) x - c₀.1|)
      (g := fun x => |S (φ n) x - c₀.2|)
      ((hR (φ n)).continuous.sub continuous_const).abs.aestronglyMeasurable
      ((hS (φ n)).continuous.sub continuous_const).abs.aestronglyMeasurable
      (by norm_num)).trans (le_of_eq ?_))
    simp only [← Real.norm_eq_abs, eLpNorm_norm]

end SeibergWitten.Cylinder
