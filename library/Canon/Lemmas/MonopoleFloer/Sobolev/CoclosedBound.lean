/-
The function that makes a one-form co-closed is bounded by the one-form.
-/
import Canon.Lemmas.MonopoleFloer.Push.CoclosedForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeEquation

/-!
# The static Coulomb gauge

A function `f` on a closed three-manifold for which `b + 2 df` is co-closed is unique up to a
constant.  If it vanishes at a given point, then it is bounded by `b`.

## Main results

* `MonopoleFloer.exists_jetNorm_le_of_coclosed`: the bound.
* `MonopoleFloer.exists_tendsto_of_coclosed`: the functions of a convergent sequence of one-forms
  converge.
-/

open scoped Manifold ContDiff
open Filter Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The gauge condition is linear in the form. -/
theorem orbitAdjoint_zero_sub {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) : orbitAdjoint e.isFrame u 0 (a - b, 0) =
      orbitAdjoint e.isFrame u 0 (a, 0) - orbitAdjoint e.isFrame u 0 (b, 0) := funext fun y => by
  have h1 {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (i : Fin 3) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun z => a z i) y :=
    (contMDiff_pi_space.1 ha i).mdifferentiableAt (by simp)
  have h2 (i : Fin 3) : frameDeriv e.toFun i (fun z => a z i - b z i) y =
      frameDeriv e.toFun i (fun z => a z i) y - frameDeriv e.toFun i (fun z => b z i) y := by
    show mvfderiv (𝓡 3) (fun z => a z i - b z i) y (e.toFun i y) = _
    rw [mvfderiv_fun_sub (h1 ha i) (h1 hb i)]
    rfl
  simp only [Pi.sub_apply, orbitAdjoint_zero, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (1 / 2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h2]
  ring

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- A constant function does not move the trivial pair. -/
theorem orbitDirection_zero_const (c : ℝ) :
    orbitDirection e.isFrame u 0 (fun _ => c) = 0 :=
  Prod.ext (funext fun y => funext fun i => by
    simp [orbitDirection, FrameHodge.frameDeriv_constant]) (funext fun y => by
      simp [orbitDirection, SeibergWitten.spinorSMul])

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The directions of the orbit of the trivial pair are linear in the function. -/
theorem orbitDirection_zero_sub {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : orbitDirection e.isFrame u 0 (f - g) =
      orbitDirection e.isFrame u 0 f - orbitDirection e.isFrame u 0 g := by
  have h := orbitDirection_add_smul (e := e) (u := u) (x := 0) hf hg (-1)
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

omit [T2Space Y] [ConnectedSpace Y] in
/-- The norms of constant functions. -/
theorem jetNorm_const_le (k : ℕ) (c : ℝ) : jetNorm e.toFun k (fun _ : Y => c) ≤
    |c| * jetNorm e.toFun k fun _ : Y => (1 : ℝ) := by
  have h := jetNorm_clm_le e.isFrame (c • ContinuousLinearMap.id ℝ ℝ) k
    (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (M := Y) (n := ∞) (c := (1 : ℝ)))
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one] at h
  simpa using h

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- Two functions that make a one-form co-closed differ by a constant. -/
theorem sub_eq_sub_of_coclosed {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    {f g : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hfb : orbitAdjoint e.isFrame u 0 (b - (orbitDirection e.isFrame u 0 f).1, 0) = 0)
    (hgb : orbitAdjoint e.isFrame u 0 (b - (orbitDirection e.isFrame u 0 g).1, 0) = 0) (y y' : Y) :
    f y - g y = f y' - g y' := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f - g) := hf.sub hg
  have ho {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :=
    isSmoothField_orbitDirection (he := e.isFrame) (u := u) hf hn h0
  have h1 := orbitDirection_zero_sub (e := e) (u := u) hf hg
  set w := orbitDirection e.isFrame u 0 (f - g)
  have h2 {k : Y → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
      (hkb : orbitAdjoint e.isFrame u 0 (b - (orbitDirection e.isFrame u 0 k).1, 0) = 0) :
      IsSmoothField ((b, 0) - orbitDirection e.isFrame u 0 k) ∧
        fieldInner e.toFun ((b, 0) - orbitDirection e.isFrame u 0 k) w = 0 := by
    have h3 : (b, 0) - orbitDirection e.isFrame u 0 k =
        (b - (orbitDirection e.isFrame u 0 k).1, 0) :=
      Prod.ext rfl (funext fun y => by simp [orbitDirection, SeibergWitten.spinorSMul])
    have h4 := isSmoothField_sub (x := (b, 0)) ⟨hb, contMDiff_const⟩ (ho hk)
    refine ⟨h4, ?_⟩
    rw [fieldInner_comm, fieldInner_orbitDirection (he := e.isFrame) hn h0 h4 hh, h3, hkb]
    simp
  have h3 := fieldInner_sub_left e.isFrame (h2 hg hgb).1 (h2 hf hfb).1 (ho hh)
  rw [(h2 hg hgb).2, (h2 hf hfb).2, sub_sub_sub_cancel_left, ← h1, sub_zero] at h3
  have h4 := eq_zero_of_fieldInner_self e.isFrame (ho hh) h3
  refine eq_of_frameDeriv_eq_zero e.isFrame (hh.mdifferentiable (by simp)) (fun i y => ?_) y y'
  have h5 := congrFun (congrFun (congrArg Prod.fst h4) y) i
  simpa [w, orbitDirection] using h5

/-- Every one-form is co-closed up to the differential of a function which vanishes at a given
point. -/
theorem exists_coclosed_apply_eq_zero {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (y₀ : Y) :
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ f y₀ = 0 ∧
      orbitAdjoint e.isFrame u 0 (b - (orbitDirection e.isFrame u 0 f).1, 0) = 0 := by
  obtain ⟨C, hC⟩ := exists_coclosed_le (he := e.isFrame) hu hu0 0
  obtain ⟨f, hf, hfb, -⟩ := hC b hb
  have h1 := orbitDirection_zero_sub (e := e) (u := u) hf (contMDiff_const (c := f y₀))
  rw [orbitDirection_zero_const, sub_zero] at h1
  refine ⟨f - fun _ => f y₀, hf.sub contMDiff_const, by simp,
    (congrArg (fun w : Field Y => orbitAdjoint e.isFrame u 0 (b - w.1, 0)) h1).trans hfb⟩

/-- **The function of the static Coulomb gauge** is bounded by the one-form. -/
theorem exists_jetNorm_le_of_coclosed (k : ℕ) (y₀ : Y) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : Y → Fin 3 → ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → f y₀ = 0 →
      orbitAdjoint e.isFrame u 0 (b - (orbitDirection e.isFrame u 0 f).1, 0) = 0 →
        jetNorm e.toFun (k + 2) f ≤ C * fieldNorm e.toFun (k + 1) (b, 0) := by
  obtain ⟨C, hC⟩ := exists_coclosed_le (he := e.isFrame) hu hu0 k
  obtain ⟨D, hD0, hD⟩ := exists_norm_le_jetNorm (V := ℝ) e.isFrame finrank_euclideanSpace_fin
  set A := jetNorm e.toFun (k + 2) fun _ : Y => (1 : ℝ)
  have hA : 0 ≤ A := jetNorm_nonneg _ _
  refine ⟨(1 + D * A) * |C|, by positivity, fun b f hb hf hf0 hfb => ?_⟩
  obtain ⟨g, hg, hgb, hgC⟩ := hC b hb
  have h1 : f = g - fun _ => g y₀ := funext fun y => by
    have h2 := sub_eq_sub_of_coclosed hu hu0 hb hf hg hfb hgb y y₀
    rw [hf0] at h2
    simp only [Pi.sub_apply]
    linarith
  have h3 := jetNorm_sub_le e.isFrame (k + 2) hg
    (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (M := Y) (n := ∞) (c := g y₀))
  have h4 := (hD g hg y₀).trans (mul_le_mul_of_nonneg_left
    (jetNorm_mono (e := e.toFun) (Nat.le_add_left 2 k) g) hD0)
  rw [← h1] at h3
  have h5 : jetNorm e.toFun (k + 2) (fun _ : Y => g y₀) ≤ ‖g y₀‖ * A := jetNorm_const_le _ _
  have h6 : jetNorm e.toFun (k + 2) g ≤ |C| * fieldNorm e.toFun (k + 1) (b, 0) :=
    hgC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  calc jetNorm e.toFun (k + 2) f ≤ (1 + D * A) * jetNorm e.toFun (k + 2) g := by
        linarith [mul_le_mul_of_nonneg_right h4 hA]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **The functions of the static Coulomb gauge** of one-forms that converge to a smooth one
converge to a smooth function, if their values at a point are a Cauchy sequence. -/
theorem exists_tendsto_of_coclosed {k : ℕ} {b : ℕ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ}
    (hb : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (b n))
    (hb₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀) {f : ℕ → Y → ℝ}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n))
    (hfb : ∀ n, orbitAdjoint e.isFrame u 0 (b n - (orbitDirection e.isFrame u 0 (f n)).1, 0) = 0)
    (hl : ∀ r > 0, ∀ᶠ n in atTop, fieldNorm e.toFun (k + 1) (b n - b₀, 0) < r) {y₀ : Y}
    (hf₀ : CauchySeq fun n => f n y₀) :
    ∃ f₀, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ ∧
      ∀ r > 0, ∀ᶠ n in atTop, jetNorm e.toFun (k + 2) (f n - f₀) < r := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs {h : Y → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :=
    (isSmoothField_orbitDirection (he := e.isFrame) (u := u) hh hn
      (x := (0 : Field Y)) ⟨contMDiff_const, contMDiff_const⟩).1
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hf₀
  obtain ⟨g, hg, hg0, hgb⟩ := exists_coclosed_apply_eq_zero (e := e) hu hu0 hb₀ y₀
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_le_of_coclosed (e := e) hu hu0 k y₀
  set A := jetNorm e.toFun (k + 2) fun _ : Y => (1 : ℝ)
  have hA : 0 ≤ A := jetNorm_nonneg _ _
  have hc (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : Y => c := contMDiff_const
  -- the difference of the two functions, without its value at the point
  let h (n : ℕ) : Y → ℝ := f n - g - fun _ => f n y₀
  have hh n : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h n) := ((hf n).sub hg).sub (hc _)
  have hle n : jetNorm e.toFun (k + 2) (h n) ≤ C * fieldNorm e.toFun (k + 1) (b n - b₀, 0) := by
    refine hC _ _ ((hb n).sub hb₀) (hh n) (by simp [h, hg0]) ?_
    have h1 := orbitDirection_zero_sub (e := e) (u := u) (f := f n - g) ((hf n).sub hg)
      (hc (f n y₀))
    rw [orbitDirection_zero_sub (hf n) hg, orbitDirection_zero_const, sub_zero] at h1
    have h2 := orbitAdjoint_zero_sub (e := e) (u := u)
      (a := b n - (orbitDirection e.isFrame u 0 (f n)).1)
      (b := b₀ - (orbitDirection e.isFrame u 0 g).1) ((hb n).sub (hs (hf n))) (hb₀.sub (hs hg))
    rwa [hfb n, hgb, sub_zero, sub_sub_sub_comm, ← Prod.fst_sub, ← h1] at h2
  refine ⟨g + fun _ => a, hg.add (hc a), fun r hr => ?_⟩
  filter_upwards [hl (r / (2 * (C + 1))) (by positivity),
    (Metric.tendsto_nhds.1 ha) (r / (2 * (A + 1))) (by positivity)] with n h1 h2
  rw [dist_comm, Real.dist_eq] at h2
  have h3 : f n - (g + fun _ => a) = h n - fun _ => a - f n y₀ := by
    ext y
    simp [h]
    ring
  rw [h3]
  have h4 := jetNorm_sub_le e.isFrame (k + 2) (hh n) (hc (a - f n y₀))
  have h5 := jetNorm_const_le (e := e) (k + 2) (a - f n y₀)
  have h6 : C * fieldNorm e.toFun (k + 1) (b n - b₀, 0) < r / 2 := by
    rcases hC0.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; positivity
    · calc _ < C * (r / (2 * (C + 1))) := mul_lt_mul_of_pos_left h1 h0
        _ ≤ r / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have h7 : |a - f n y₀| * A ≤ r / 2 := by
    refine (mul_le_mul_of_nonneg_right h2.le hA).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith [hle n]

end MonopoleFloer
