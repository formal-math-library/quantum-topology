/-
Coclosed one-forms of gauge equivalent pairs are equal or far from each other.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.GenericIrreducible
import Canon.Lemmas.MonopoleFloer.Reducible.Periods
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.ClosedOrbit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue

/-!
# Coclosed one-forms in a gauge orbit

The gauge transformations which keep a one-form coclosed have harmonic forms, and the periods of
these forms are integers.  So such a gauge transformation is constant, or it moves the one-form by a
definite distance in square mean.

## Main results

* `MonopoleFloer.exists_forall_eq_const`: gauge transformations that move a pair by little.
* `MonopoleFloer.exists_forall_gaugeField_eq`: pairs in finitely many gauge orbits.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold Manifold.FrameHodge MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten (direction contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- **Gauge transformations between pairs with coclosed one-forms** are constant if the pairs are
near each other. -/
theorem exists_forall_eq_const (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ r > 0, ∀ (x : Field Y) (g : Y → ℂ), IsSmoothField x → g ∈ gaugeGroup Y →
      orbitAdjoint he u 0 x = 0 → orbitAdjoint he u 0 (gaugeField he u g x) = 0 →
      fieldNorm e 0 (gaugeField he u g x - x) < r → ∃ z : ℂ, ‖z‖ = 1 ∧ g = fun _ => z := by
  obtain ⟨n, h, hh, -, hspan, hm, -⟩ := exists_periods he
  have hs {b : Y → Fin 3 → ℝ} (hb : b ∈ harmonicForms he) : IsSmoothField ((b, 0) : Field Y) :=
    ⟨((mem_harmonicForms he).1 hb).1, contMDiff_const⟩
  have hn0 (x : Field Y) : 0 ≤ fieldNorm e 0 x := Real.sqrt_nonneg _
  have hH : 0 ≤ ∑ i, fieldNorm e 0 (h i, 0) := Finset.sum_nonneg fun i _ => hn0 _
  refine ⟨(1 + 2 * ∑ i, fieldNorm e 0 (h i, 0))⁻¹, by positivity, fun x g hx hg h1 h2 h3 => ?_⟩
  have hgx := isSmoothField_gaugeField (he := he) hn hg hx
  set b : Y → Fin 3 → ℝ := fun y k => angularForm (𝓡 3) g y fun _ => e k y with hb
  have hbg (y : Y) (k : Fin 3) : ((g y)⁻¹ * frameDeriv e k g y).im = 2 * Real.pi * b y k := by
    have h4 : b y k = _ := angularForm_apply_frame g k y
    rw [h4, inv_eq_conj hg, mul_inv_cancel_left₀ (by positivity)]
  have hbs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b :=
    contMDiff_pi_space.2 fun k => contMDiff_angularForm_frame he hg.1 k
  have hgb (y : Y) (k : Fin 3) :
      (gaugeField he u g x).1 y k = x.1 y k + (-4 * Real.pi) * b y k := by
    have h4 : (gaugeField he u g x).1 y k =
        x.1 y k - 2 * ((g y)⁻¹ * frameDeriv e k g y).im := rfl
    rw [h4, hbg]
    ring
  have hbh : b ∈ harmonicForms he := by
    refine (mem_harmonicForms he).2 ⟨hbs, frameCurl_angularForm he hg.1 hg.2, fun y => ?_⟩
    have h4 (k : Fin 3) : frameDeriv e k (fun y => x.1 y k + (-4 * Real.pi) * b y k) y =
        frameDeriv e k (fun y => x.1 y k) y +
          (-4 * Real.pi) * frameDeriv e k (fun y => b y k) y := by
      have h5 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (-4 * Real.pi) * b y k :=
        contMDiff_const.mul (contMDiff_pi_space.1 hbs k)
      rw [frameDeriv_fun_add e k ((contMDiff_pi_space.1 hx.1 k).mdifferentiableAt (by simp))
        (h5.mdifferentiableAt (by simp))]
      exact congrArg _ (frameDeriv_clm_apply e k ((-4 * Real.pi) • ContinuousLinearMap.id ℝ ℝ)
        ((contMDiff_pi_space.1 hbs k).mdifferentiableAt (by simp)))
    have h5 := congrFun h1 y
    have h6 := congrFun h2 y
    rw [orbitAdjoint_zero, Pi.zero_apply] at h5 h6
    simp only [hgb, h4, Fin.sum_univ_three] at h5 h6
    simp only [codifferential, Fin.sum_univ_three]
    have h7 := Real.pi_ne_zero
    refine mul_left_cancel₀ h7 ?_
    linear_combination (1 / 2) * h6 - (1 / 2) * h5
  have hbi (i : Fin n) : fieldInner e (h i, 0) (b, 0) = 0 := by
    obtain ⟨m, hm⟩ := hm g hg
    have h4 (c : ℝ) (z z' : Field Y) (hz : ∀ y, ⟪z.2 y, z'.2 y⟫ + 1 / 4 * ∑ k, z.1 y k * z'.1 y k =
        c * ∑ k, ((g y)⁻¹ * frameDeriv e k g y).im * h i y k) : fieldInner e z z' = c * m i := by
      rw [← hm, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ hz)
    have h5 := h4 (-(1 / 2)) (gaugeField he u g x - x) (h i, 0) fun y => by
      simp only [Prod.fst_sub, Pi.sub_apply, hgb, hbg, Pi.zero_apply, inner_zero_right,
        Fin.sum_univ_three]
      ring
    have h6 := abs_fieldInner_le he (x := gaugeField he u g x - x) ⟨hgx.1.sub hx.1, hgx.2.sub hx.2⟩
      (hs (hh i))
    have h7 := Finset.single_le_sum (fun j _ => hn0 (h j, 0)) (Finset.mem_univ i)
    have h8 : |(m i : ℝ)| < 1 := by
      rw [h5, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h6
      rw [← one_div, lt_div_iff₀ (by positivity)] at h3
      nlinarith [hn0 (gaugeField he u g x - x)]
    have h9 : m i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h8)
    rw [h4 (1 / (8 * Real.pi)) _ _ fun y => ?_, h9, Int.cast_zero, mul_zero]
    simp only [hbg, Pi.zero_apply, inner_zero_right, Fin.sum_univ_three]
    field_simp
    ring
  have hb0 : fieldInner e (b, 0) (b, 0) = 0 := by
    have h4 := hspan.ge hbh
    refine Submodule.span_induction (p := fun c _ => fieldInner e (c, 0) (b, 0) = 0) ?_ ?_ ?_ ?_ h4
    · rintro _ ⟨i, rfl⟩
      exact hbi i
    · simp [fieldInner]
    · intro c d hc hd h5 h6
      have h7 := fieldInner_add_left he (hs (hspan.le hc)) (hs (hspan.le hd)) (hs hbh)
      rwa [Prod.mk_add_mk, add_zero, h5, h6, add_zero] at h7
    · intro r c _ h5
      have h6 := fieldInner_smul_left (e := e) r ((c, 0) : Field Y) (b, 0)
      rwa [Prod.smul_mk, smul_zero, h5, mul_zero] at h6
  have hb1 : b = 0 := congrArg Prod.fst (eq_zero_of_fieldInner_self he (hs hbh) hb0)
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  refine ⟨g y₀, hg.2 y₀, funext fun y => eq_of_frameDeriv_eq_zero he
    (hg.1.mdifferentiable (by simp)) (fun i y => ?_) y y₀⟩
  rw [SeibergWitten.frameDeriv_eq_I_mul_im_mul hg.1 hg.2, ← inv_eq_conj hg, hbg, hb1]
  simp

/-- **Pairs with coclosed one-forms in finitely many gauge orbits** are equal, up to a constant
gauge transformation, or far from each other. -/
theorem exists_forall_gaugeField_eq
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {S : Set (Field Y)} (hS : S.Finite) (hSs : ∀ x ∈ S, IsSmoothField x) :
    ∃ r > 0, ∀ x ∈ S, ∀ x' ∈ S, ∀ g ∈ gaugeGroup Y, ∀ g' ∈ gaugeGroup Y,
      orbitAdjoint he u 0 (gaugeField he u g x) = 0 →
      orbitAdjoint he u 0 (gaugeField he u g' x') = 0 →
      fieldNorm e 0 (gaugeField he u g' x' - gaugeField he u g x) < r → ∃ z : ℂ, ‖z‖ = 1 ∧
        gaugeField he u g' x' = gaugeField he u (fun _ => z) (gaugeField he u g x) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨r₀, hr₀, h₀⟩ := exists_forall_eq_const (he := he) hn
  have hiso {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (a b : Field Y) :
      fieldNorm e 0 (gaugeField he u g a - gaugeField he u g b) = fieldNorm e 0 (a - b) := by
    have h1 := gaugeField_add_smul (he := he) (u := u) (g := g) b (a - b) 1
    rw [one_smul, one_smul, add_sub_cancel, ← sub_eq_iff_eq_add'] at h1
    rw [h1, fieldNorm_zero_turnField hu0 hg]
  have key (x : Field Y) (hx : x ∈ S) (x' : Field Y) (hx' : x' ∈ S) : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ g ∈ gaugeGroup Y, ∀ g' ∈ gaugeGroup Y, orbitAdjoint he u 0 (gaugeField he u g x) = 0 →
      orbitAdjoint he u 0 (gaugeField he u g' x') = 0 →
      fieldNorm e 0 (gaugeField he u g' x' - gaugeField he u g x) < r → ∃ z : ℂ, ‖z‖ = 1 ∧
        gaugeField he u g' x' = gaugeField he u (fun _ => z) (gaugeField he u g x) := by
    by_contra h
    choose r h1 h2 using fun n : ℕ => ((not_eventually.1 h).and_eventually
      (Ioo_mem_nhdsGT (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).exists
    simp only [not_forall, exists_prop, not_exists, not_and] at h1
    choose g hg g' hg' h3 h4 h5 h6 using h1
    have hk (n : ℕ) : (fun y => g' n y * (g n y)⁻¹) ∈ gaugeGroup Y :=
      mul_mem_gaugeGroup (hg' n) (inv_mem_gaugeGroup (hg n))
    have h7 (n : ℕ) : fieldNorm e 0 (gaugeField he u (fun y => g' n y * (g n y)⁻¹) x' - x) =
        fieldNorm e 0 (gaugeField he u (g' n) x' - gaugeField he u (g n) x) := by
      rw [← hiso (inv_mem_gaugeGroup (hg n)) (gaugeField he u (g' n) x'),
        gaugeField_inv_gaugeField hu0 (hg n),
        gaugeField_gaugeField hu0 (inv_mem_gaugeGroup (hg n)) (hg' n)]
    have h8 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    obtain ⟨k, hk, rfl⟩ := exists_gaugeField_eq_of_tendsto (he := he) hu hu0 (hSs x hx)
      (hSs x' hx') hk (k := 0) (squeeze_zero (fun n => Real.sqrt_nonneg _)
        (fun n => ((h7 n).trans_le ((h5 n).trans (h2 n).2).le)) h8)
    obtain ⟨n, hn'⟩ := (h8.eventually_lt_const hr₀).exists
    have hl : (fun y => (g n y)⁻¹ * (k y)⁻¹ * g' n y) ∈ gaugeGroup Y := mul_mem_gaugeGroup
      (mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg n)) (inv_mem_gaugeGroup hk)) (hg' n)
    have h9 : gaugeField he u (g' n) x' = gaugeField he u (fun y => (g n y)⁻¹ * (k y)⁻¹ * g' n y)
        (gaugeField he u (g n) (gaugeField he u k x')) := by
      rw [gaugeField_gaugeField hu0 (hg n) hk, gaugeField_gaugeField hu0 hl
        (mul_mem_gaugeGroup hk (hg n))]
      refine congrArg (fun g => gaugeField he u g x') (funext fun y => ?_)
      have h10 : g n y ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg n).2 y])
      have h11 : k y ≠ 0 := norm_ne_zero_iff.1 (by simp [hk.2 y])
      field_simp
    obtain ⟨z, hz, h10⟩ := h₀ _ _ (isSmoothField_gaugeField hn (hg n) (hSs _ hx)) hl (h3 n)
      (h9 ▸ h4 n) (h9 ▸ (h5 n).trans ((h2 n).2.trans hn'))
    exact h6 n z hz (h9.trans (by rw [h10]))
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ x' ∈ S, _ :=
    (eventually_all_finite hS).2 fun x hx => (eventually_all_finite hS).2 (key x hx)
  obtain ⟨r, h1, hr⟩ := (h1.and eventually_mem_nhdsWithin).exists
  exact ⟨r, hr, h1⟩

end MonopoleFloer
