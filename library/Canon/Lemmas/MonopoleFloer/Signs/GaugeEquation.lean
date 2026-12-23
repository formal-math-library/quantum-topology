/-
The equation for infinitesimal gauge transformations on a cylinder has a dense image.
-/
import Canon.Lemmas.MonopoleFloer.Signs.CylinderLaplacian
import Canon.Lemmas.MonopoleFloer.Signs.DenseImage
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.ScalarGap

/-!
# The gauge equation on the cylinder

Along a path in the blow-up the gauge fixing of an infinitesimal gauge transformation `F` is
`-div (dF) + m F + p ∫ p F`, the integral over the slice, with bounded functions `m` and `p` which
are not negative, `p` a density of total mass one on each slice.  On the cylinder over a closed
connected three-manifold these functions, `F` smooth with compact support, are dense in square mean.

## Main results

* `MonopoleFloer.testFunctions`: the smooth functions with compact support.
* `MonopoleFloer.exists_integral_sq_le_energy_add_sq`: the bound on a slice.
* `MonopoleFloer.ae_eq_zero_of_forall_integral_mul_eq_zero`: the functions are dense.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_cylinderFrame_succ norm_sq_eq_integral)

noncomputable section

namespace MonopoleFloer

/-- A linear map to square integrable functions as a map to `L²`. -/
def toLpMap {D X : Type*} [AddCommGroup D] [Module ℝ D] [MeasurableSpace X] {μ : Measure X}
    {T : D → X → ℝ} (hT : ∀ F, MemLp (T F) 2 μ) (h : ∀ F G (c : ℝ), T (F + c • G) = T F + c • T G) :
    D →ₗ[ℝ] Lp ℝ 2 μ where
  toFun F := (hT F).toLp
  map_add' F G := by
    have h1 := h F G 1
    simp only [one_smul] at h1
    simp only [h1]
    exact MemLp.toLp_add _ _
  map_smul' c F := by
    have h0 : T 0 = 0 := by simpa using h 0 0 1
    have h1 := h 0 F c
    simp only [zero_add, h0] at h1
    simp only [h1]
    exact MemLp.toLp_const_smul _ _

/-- The values of the map. -/
theorem coeFn_toLpMap {D X : Type*} [AddCommGroup D] [Module ℝ D] [MeasurableSpace X]
    {μ : Measure X} {T : D → X → ℝ} (hT : ∀ F, MemLp (T F) 2 μ)
    (h : ∀ F G (c : ℝ), T (F + c • G) = T F + c • T G) (F : D) : toLpMap hT h F =ᵐ[μ] T F :=
  (hT F).coeFn_toLp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth functions with compact support on the cylinder. -/
def testFunctions : Submodule ℝ (ℝ × Y → ℝ) where
  carrier := {F | ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F ∧ HasCompactSupport F}
  zero_mem' := ⟨contMDiff_const, HasCompactSupport.zero⟩
  add_mem' := fun hF hG => ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  smul_mem' := fun c F hF => ⟨(c • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hF.1,
    hF.2.mono (Function.support_const_smul_subset c F)⟩

/-- A function which vanishes at the times where another one of compact support does. -/
theorem hasCompactSupport_of_forall_slice {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] {F u : ℝ × Y → ℝ} (hF : HasCompactSupport F)
    (h : ∀ x, (∀ y, (x.1, y) ∉ tsupport F) → u x = 0) : HasCompactSupport u :=
  HasCompactSupport.intro ((hF.isCompact.image continuous_fst).prod isCompact_univ)
    fun x hx => h x fun _ hy => hx ⟨⟨_, hy, rfl⟩, mem_univ _⟩

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The square of the deviation from the mean for a density. -/
theorem integral_mul_sub_sq {ρ f : Y → ℝ} (hρ : Continuous ρ) (hρ1 : ∫ y, ρ y ∂frameVolume e = 1)
    (hf : Continuous f) : ∫ y, ρ y * (f y - ∫ y, ρ y * f y ∂frameVolume e) ^ 2 ∂frameVolume e =
      ∫ y, ρ y * f y ^ 2 ∂frameVolume e - (∫ y, ρ y * f y ∂frameVolume e) ^ 2 := by
  set s := ∫ y, ρ y * f y ∂frameVolume e
  have h (y : Y) : ρ y * (f y - s) ^ 2 =
      ρ y * f y ^ 2 - 2 * s * (ρ y * f y) + s ^ 2 * ρ y := by ring
  have i1 : Integrable (fun y => ρ y * f y ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hρ.mul (hf.pow 2))
  have i2 : Integrable (fun y => 2 * s * (ρ y * f y)) (frameVolume e) :=
    (integrable_frameVolume he (hρ.mul hf)).const_mul (2 * s)
  have i3 : Integrable (fun y => ρ y * f y ^ 2 - 2 * s * (ρ y * f y)) (frameVolume e) := i1.sub i2
  simp only [h]
  rw [integral_add i3 ((integrable_frameVolume he hρ).const_mul _), integral_sub i1 i2,
    integral_const_mul, integral_const_mul, hρ1]
  ring

variable [T2Space Y] [ConnectedSpace Y]

/-- **The bound on a slice.**  The square integral of a function is bounded by its energy and its
mean for a bounded density. -/
theorem exists_integral_sq_le_energy_add_sq (C : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ ρ : Y → ℝ, Continuous ρ →
    (∀ y, 0 ≤ ρ y ∧ ρ y ≤ C) → ∫ y, ρ y ∂frameVolume e = 1 → ∀ f : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ∫ y, f y ^ 2 ∂frameVolume e ≤
        K * ((∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e) +
          (∫ y, ρ y * f y ∂frameVolume e) ^ 2) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨P, hP, hle⟩ := exists_integral_sq_le_of_integral_eq_zero he
  set V := (frameVolume e).real univ
  have hV : 0 < V :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  refine ⟨2 * P + 4 * V * |C| * P + 4 * V, by positivity, fun ρ hρ hρC hρ1 f hf => ?_⟩
  set a := (∫ y, f y ∂frameVolume e) / V
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => f y - a := hf.sub contMDiff_const
  have h0 : ∫ y, f y - a ∂frameVolume e = 0 := by
    rw [integral_sub (integrable_frameVolume he hf.continuous) (integrable_const a), integral_const,
      smul_eq_mul, mul_div_cancel₀ _ hV.ne', sub_self]
  have hd (i : Fin 3) : frameDeriv e i (fun y => f y - a) = frameDeriv e i f := funext fun y => by
    simp only [sub_eq_add_neg]
    rw [frameDeriv_fun_add e i (hf.mdifferentiable (by simp) y) mdifferentiableAt_const,
      frameDeriv_fun_const, add_zero]
  have h1 := hle _ hu h0
  simp only [hd] at h1
  set D := ∫ y, ∑ i, frameDeriv e i f y ^ 2 ∂frameVolume e
  have i1 : Integrable (fun y => (f y - a) ^ 2) (frameVolume e) :=
    integrable_frameVolume he (hu.continuous.pow 2)
  have h2 : ∫ y, f y ^ 2 ∂frameVolume e ≤
      2 * ∫ y, (f y - a) ^ 2 ∂frameVolume e + V * (2 * a ^ 2) := by
    rw [← integral_const_mul, ← smul_eq_mul V, ← integral_const,
      ← integral_add (i1.const_mul 2) (integrable_const _)]
    refine integral_mono (integrable_frameVolume he (hf.continuous.pow 2))
      ((i1.const_mul 2).add (integrable_const _)) fun y => ?_
    have h3 := sq_nonneg (f y - 2 * a)
    change f y ^ 2 ≤ 2 * (f y - a) ^ 2 + 2 * a ^ 2
    linarith
  have h3 : (∫ y, ρ y * (f y - a) ∂frameVolume e) ^ 2 ≤
      |C| * ∫ y, (f y - a) ^ 2 ∂frameVolume e := by
    refine (sub_nonneg.1 ((integral_nonneg fun y => mul_nonneg (hρC y).1 (sq_nonneg _)).trans_eq
      (integral_mul_sub_sq he hρ hρ1 hu.continuous))).trans ?_
    rw [← integral_const_mul]
    exact integral_mono (integrable_frameVolume he (hρ.mul (hu.continuous.pow 2))) (i1.const_mul _)
      fun y => mul_le_mul_of_nonneg_right ((hρC y).2.trans (le_abs_self C)) (sq_nonneg _)
  have h4 : ∫ y, ρ y * (f y - a) ∂frameVolume e = ∫ y, ρ y * f y ∂frameVolume e - a := by
    have i2 : Integrable (fun y => ρ y * f y) (frameVolume e) :=
      integrable_frameVolume he (hρ.mul hf.continuous)
    simp only [mul_sub]
    rw [integral_sub i2 ((integrable_frameVolume he hρ).mul_const a), integral_mul_const, hρ1,
      one_mul]
  rw [h4] at h3
  set s := ∫ y, ρ y * f y ∂frameVolume e
  set U := ∫ y, (f y - a) ^ 2 ∂frameVolume e
  have hD : 0 ≤ D := integral_nonneg fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : a ^ 2 ≤ 2 * s ^ 2 + 2 * (|C| * U) := by nlinarith [sq_nonneg (2 * s - a)]
  calc ∫ y, f y ^ 2 ∂frameVolume e ≤ 2 * (P * D) + V * (2 * (2 * s ^ 2 + 2 * (|C| * (P * D)))) :=
        h2.trans (by gcongr; exact h5.trans (by gcongr))
    _ = (2 * P + 4 * V * |C| * P) * D + 4 * V * s ^ 2 := by ring
    _ ≤ (2 * P + 4 * V * |C| * P + 4 * V) * (D + s ^ 2) := by
      have h6 : 0 ≤ 4 * V * D := by positivity
      have h7 : 0 ≤ (2 * P + 4 * V * |C| * P) * s ^ 2 := by positivity
      linarith

omit [T2Space Y] [ConnectedSpace Y] in
/-- Integrals over the cylinder as integrals over the slices. -/
theorem integral_cylinderFrame {f : ℝ × Y → ℝ} (hf : Integrable f (frameVolume (cylinderFrame e))) :
    Integrable (fun t => ∫ y, f (t, y) ∂frameVolume e) ∧
      ∫ t, ∫ y, f (t, y) ∂frameVolume e = ∫ x, f x ∂frameVolume (cylinderFrame e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have := (𝓡 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hV : frameVolume (cylinderFrame e) = Measure.prod volume (frameVolume e) :=
    (FurtherProofs.InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  rw [hV] at hf ⊢
  exact ⟨hf.integral_prod_left, (integral_prod _ hf).symm⟩

omit [T2Space Y] [ConnectedSpace Y] in
/-- Integrals over the cylinder are compared on the slices. -/
theorem integral_cylinderFrame_mono {f g : ℝ × Y → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g)
    (h : ∀ t, ∫ y, f (t, y) ∂frameVolume e ≤ ∫ y, g (t, y) ∂frameVolume e) :
    ∫ x, f x ∂frameVolume (cylinderFrame e) ≤ ∫ x, g x ∂frameVolume (cylinderFrame e) := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  obtain ⟨i1, h1⟩ := integral_cylinderFrame he (hf.integrable_of_hasCompactSupport hfc)
  obtain ⟨i2, h2⟩ := integral_cylinderFrame he (hg.integrable_of_hasCompactSupport hgc)
  exact h1.symm.trans_le ((integral_mono i1 i2 h).trans_eq h2)

variable {m p : ℝ × Y → ℝ} (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ m)
  (hp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ p) {C : ℝ} (hmC : ∀ x, 0 ≤ m x ∧ m x ≤ C)
  (hpC : ∀ x, 0 ≤ p x ∧ p x ≤ C) (hp1 : ∀ t, ∫ y, p (t, y) ∂frameVolume e = 1)

include hm hp hmC hpC hp1

/-- **The gauge equation has a dense image**: on the cylinder the functions
`-div (dF) + m F + p ∫ p F`, `F` smooth with compact support, are dense in the square integrable
functions. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero {z : ℝ × Y → ℝ}
    (hz : MemLp z 2 (frameVolume (cylinderFrame e)))
    (h : ∀ F : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ F → HasCompactSupport F →
      ∫ x, z x * (-∑ i, (frameDeriv (cylinderFrame e) i (frameDeriv (cylinderFrame e) i F) x +
          frameDivergence (isLocalFrameOn_cylinderFrame he) i x *
            frameDeriv (cylinderFrame e) i F x) + m x * F x +
          p x * ∫ y, p (x.1, y) * F (x.1, y) ∂frameVolume e) ∂frameVolume (cylinderFrame e) = 0) :
    z =ᵐ[frameVolume (cylinderFrame e)] 0 := by
  have := isLocallyFiniteMeasure_frameVolume (isLocalFrameOn_cylinderFrame he)
  let s (F : ℝ × Y → ℝ) (t : ℝ) : ℝ := ∫ y, p (t, y) * F (t, y) ∂frameVolume e
  have hs {F : ℝ × Y → ℝ} (hF : Continuous F) : Continuous fun x : ℝ × Y => s F x.1 :=
    (continuous_integral_frameVolume he (hp.continuous.mul hF)).comp continuous_fst
  have hD (F : testFunctions Y) {u : ℝ × Y → ℝ}
      (h0 : ∀ x, (∀ y, (x.1, y) ∉ tsupport F.1) → u x = 0) : HasCompactSupport u :=
    hasCompactSupport_of_forall_slice F.2.2 h0
  have h0 {F : ℝ × Y → ℝ} {x : ℝ × Y} (hx : ∀ y, (x.1, y) ∉ tsupport F) :
      F x = 0 ∧ s F x.1 = 0 ∧ cylinderLaplacian he F x = 0 := by
    have h1 (y : Y) : F (x.1, y) = 0 := image_eq_zero_of_notMem_tsupport (hx y)
    exact ⟨h1 x.2, by simp [s, h1], cylinderLaplacian_eq_zero he (hx x.2)⟩
  let a (F : testFunctions Y) (x : ℝ × Y) : ℝ := -cylinderLaplacian he F.1 x + (m x + p x) * F.1 x
  let b (F : testFunctions Y) (x : ℝ × Y) : ℝ := p x * (s F.1 x.1 - F.1 x)
  have hab (F : testFunctions Y) : (Continuous (a F) ∧ HasCompactSupport (a F)) ∧
      Continuous (b F) ∧ HasCompactSupport (b F) := by
    refine ⟨⟨(contMDiff_cylinderLaplacian he F.2.1).continuous.neg.add
      ((hm.continuous.add hp.continuous).mul F.2.1.continuous), hD F fun x hx => ?_⟩,
        hp.continuous.mul ((hs F.2.1.continuous).sub F.2.1.continuous), hD F fun x hx => ?_⟩
    · simp only [a, h0 hx, mul_zero, neg_zero, add_zero]
    · simp only [b, h0 hx, sub_zero, mul_zero]
  have hLp {u : ℝ × Y → ℝ} (hu : Continuous u ∧ HasCompactSupport u) :
      MemLp u 2 (frameVolume (cylinderFrame e)) := hu.1.memLp_of_hasCompactSupport hu.2
  set ι : testFunctions Y →ₗ[ℝ] Lp ℝ 2 (frameVolume (cylinderFrame e)) :=
    toLpMap (T := fun F => F.1) (fun F => hLp ⟨F.2.1.continuous, F.2.2⟩) fun F G c => rfl
  set A : testFunctions Y →ₗ[ℝ] Lp ℝ 2 (frameVolume (cylinderFrame e)) :=
    toLpMap (T := a) (fun F => hLp (hab F).1) fun F G c => by
      funext x
      have h1 := congrFun (cylinderLaplacian_add_smul he F.2.1 G.2.1 c) x
      change -cylinderLaplacian he (F.1 + c • G.1) x + (m x + p x) * (F.1 x + c * G.1 x) =
        a F x + c * a G x
      rw [h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  set B : testFunctions Y →ₗ[ℝ] Lp ℝ 2 (frameVolume (cylinderFrame e)) :=
    toLpMap (T := b) (fun F => hLp (hab F).2) fun F G c => by
      funext x
      have i1 (F : testFunctions Y) : Integrable (fun y => p (x.1, y) * F.1 (x.1, y))
          (frameVolume e) :=
        integrable_frameVolume he ((hp.continuous.mul F.2.1.continuous).comp (by fun_prop))
      have h1 : s (F.1 + c • G.1) x.1 = s F.1 x.1 + c * s G.1 x.1 := by
        simp only [s]
        rw [← integral_const_mul, ← integral_add (i1 F) ((i1 G).const_mul c)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change p x * (s (F.1 + c • G.1) x.1 - (F.1 x + c * G.1 x)) = b F x + c * b G x
      rw [h1]
      ring
  have hι (F : testFunctions Y) : ι F =ᵐ[frameVolume (cylinderFrame e)] F.1 := coeFn_toLpMap _ _ F
  have hA (F : testFunctions Y) : A F =ᵐ[frameVolume (cylinderFrame e)] a F := coeFn_toLpMap _ _ F
  have hB (F : testFunctions Y) : B F =ᵐ[frameVolume (cylinderFrame e)] b F := coeFn_toLpMap _ _ F
  have hAB (F : testFunctions Y) : (A F + B F : Lp ℝ 2 (frameVolume (cylinderFrame e)))
      =ᵐ[frameVolume (cylinderFrame e)] fun x =>
        -cylinderLaplacian he F.1 x + m x * F.1 x + p x * s F.1 x.1 := by
    filter_upwards [Lp.coeFn_add (A F) (B F), hA F, hB F] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    simp only [a, b]
    ring
  -- the slices
  have hct {u : ℝ × Y → ℝ} (hu : Continuous u) (t : ℝ) : Continuous fun y => u (t, y) :=
    hu.comp (Continuous.prodMk_right t)
  have hsl (F : testFunctions Y) (t : ℝ) := integral_mul_sub_sq he (hct hp.continuous t) (hp1 t)
    (hct F.2.1.continuous t)
  have hsl0 (F : testFunctions Y) (t : ℝ) :
      s F.1 t ^ 2 ≤ ∫ y, p (t, y) * F.1 (t, y) ^ 2 ∂frameVolume e :=
    sub_nonneg.1 ((integral_nonneg fun y => mul_nonneg (hpC _).1 (sq_nonneg _)).trans_eq (hsl F t))
  have i1 (F : testFunctions Y) (t : ℝ) : Integrable (fun y => p (t, y) * F.1 (t, y) ^ 2)
      (frameVolume e) :=
    integrable_frameVolume he (hct (hp.continuous.mul (F.2.1.continuous.pow 2)) t)
  have i2 (F : testFunctions Y) (t : ℝ) : Integrable (fun y => s F.1 t * (p (t, y) * F.1 (t, y)))
      (frameVolume e) := (integrable_frameVolume he
        (hct (hp.continuous.mul F.2.1.continuous) t)).const_mul (s F.1 t)
  have hC0 : 0 ≤ C := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact (hpC (0, y)).1.trans (hpC (0, y)).2
  obtain ⟨K, hK, hle⟩ := exists_integral_sq_le_energy_add_sq he C
  obtain ⟨K', hK'⟩ := exists_integral_sq_le_energy he 1 (C + C) one_pos
  suffices h1 : hz.toLp = 0 from hz.coeFn_toLp.symm.trans (h1 ▸ Lp.coeFn_zero _ _ _)
  refine eq_zero_of_forall_inner_add_eq_zero (ι := ι) (A := A) (B := B) (inv_pos.2 hK) hC0
    (fun F => ?_) (fun F => ?_) (fun F => ?_) (fun w hw => ?_) fun F => ?_
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))).1 ?_
    rw [mul_pow, norm_sq_eq_integral (hB F), norm_sq_eq_integral (hι F), ← integral_const_mul]
    refine integral_cylinderFrame_mono he ((hab F).2.1.norm.pow 2) (hD F fun x hx => ?_)
      (continuous_const.mul (F.2.1.continuous.norm.pow 2)) (hD F fun x hx => ?_) fun t => ?_
    · simp [b, h0 hx]
    · simp [h0 hx]
    · calc ∫ y, ‖b F (t, y)‖ ^ 2 ∂frameVolume e
          ≤ ∫ y, C * (p (t, y) * (F.1 (t, y) - s F.1 t) ^ 2) ∂frameVolume e := by
            refine integral_mono (integrable_frameVolume he (hct ((hab F).2.1.norm.pow 2) t))
              (integrable_frameVolume he (continuous_const.mul ((hct hp.continuous t).mul
                (((hct F.2.1.continuous t).sub continuous_const).pow 2)))) fun y => ?_
            have h1 := mul_le_mul_of_nonneg_right (hpC (t, y)).2 (mul_nonneg (hpC (t, y)).1
              (sq_nonneg (F.1 (t, y) - s F.1 t)))
            refine le_trans (le_of_eq ?_) h1
            simp only [b, Real.norm_eq_abs, sq_abs]
            ring
        _ ≤ C * ∫ y, C * F.1 (t, y) ^ 2 ∂frameVolume e := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (((hsl F t).trans_le (sub_le_self _
              (sq_nonneg _))).trans (integral_mono (i1 F t) (integrable_frameVolume he
                (continuous_const.mul ((hct F.2.1.continuous t).pow 2))) fun y => ?_)) hC0
            exact mul_le_mul_of_nonneg_right (hpC _).2 (sq_nonneg _)
        _ = ∫ y, C ^ 2 * ‖F.1 (t, y)‖ ^ 2 ∂frameVolume e := by
            simp only [integral_const_mul, Real.norm_eq_abs, sq_abs]
            ring
  · rw [(inner_eq_integral_mul (hι F) (hB F)).2]
    refine (integral_cylinderFrame_mono he (g := fun _ => 0) (F.2.1.continuous.fun_mul
      (hab F).2.1) (hD F fun x hx => ?_) continuous_const HasCompactSupport.zero
        fun t => ?_).trans_eq (integral_zero _ _)
    · simp [h0 hx]
    · have h1 (y : Y) : F.1 (t, y) * b F (t, y) =
          s F.1 t * (p (t, y) * F.1 (t, y)) - p (t, y) * F.1 (t, y) ^ 2 := by
        simp only [b]
        ring
      simp only [h1]
      rw [integral_sub (i2 F t) (i1 F t), integral_const_mul, integral_zero, sub_nonpos]
      exact (sq (s F.1 t)).symm.trans_le (hsl0 F t)
  · rw [norm_sq_eq_integral (hι F), (inner_eq_integral_mul (hι F) (hAB F)).2, inv_mul_le_iff₀ hK]
    have hF := F.2.1
    have hd := fun i => (contMDiff_frameDeriv_cylinderFrame he hF i).continuous
    have hc : Continuous fun x => m x * F.1 x ^ 2 + s F.1 x.1 * (p x * F.1 x) :=
      (hm.continuous.mul (F.2.1.continuous.pow 2)).add ((hs F.2.1.continuous).mul
        (hp.continuous.mul F.2.1.continuous))
    have h1 : ∫ x, F.1 x * (-cylinderLaplacian he F.1 x + m x * F.1 x + p x * s F.1 x.1)
        ∂frameVolume (cylinderFrame e) = ∫ x, ∑ i, frameDeriv (cylinderFrame e) i F.1 x ^ 2 +
          (m x * F.1 x ^ 2 + s F.1 x.1 * (p x * F.1 x)) ∂frameVolume (cylinderFrame e) := by
      have hi {u : ℝ × Y → ℝ} (hu : Continuous u)
          (h0 : ∀ x, (∀ y, (x.1, y) ∉ tsupport F.1) → u x = 0) :
          Integrable u (frameVolume (cylinderFrame e)) :=
        hu.integrable_of_hasCompactSupport (hD F h0)
      have j1 := hi (hF.continuous.fun_mul (contMDiff_cylinderLaplacian he hF).continuous)
        fun x hx => by simp [h0 hx]
      have j2 := hi hc fun x hx => by simp [h0 hx]
      have j3 : Integrable (fun x => ∑ i, frameDeriv (cylinderFrame e) i F.1 x ^ 2)
          (frameVolume (cylinderFrame e)) :=
        hi (continuous_finsetSum _ fun i _ => (hd i).pow 2) fun x hx => by
          simp [frameDeriv_eq_zero_of_notMem_tsupport _ _ (hx x.2)]
      have j4 : Integrable (fun x => -(F.1 x * cylinderLaplacian he F.1 x))
        (frameVolume (cylinderFrame e)) := j1.neg
      rw [integral_add j3 j2, ← neg_eq_iff_eq_neg.2 (integral_mul_cylinderLaplacian he hF F.2.2),
        ← integral_neg, ← integral_add j4 j2]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [h1, ← integral_const_mul]
    refine integral_cylinderFrame_mono he (hF.continuous.norm.pow 2) (hD F fun x hx => ?_)
      (continuous_const.mul ((continuous_finsetSum _ fun i _ => (hd i).pow 2).add hc))
        (hD F fun x hx => ?_) fun t => ?_
    · simp [h0 hx]
    · simp [h0 hx, frameDeriv_eq_zero_of_notMem_tsupport _ _ (hx x.2)]
    · have h2 := hle _ (hct hp.continuous t) (fun y => hpC _) (hp1 t) (fun y => F.1 (t, y))
        (hF.comp (contMDiff_const.prodMk contMDiff_id))
      simp only [Real.norm_eq_abs, sq_abs]
      refine h2.trans ?_
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      have i3 : Integrable (fun y => ∑ i, frameDeriv e i (fun y => F.1 (t, y)) y ^ 2)
          (frameVolume e) := integrable_frameVolume he (continuous_finsetSum _ fun i _ =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
          (hF.comp (contMDiff_const.prodMk contMDiff_id))).continuous.pow 2)
      have h3 : s F.1 t ^ 2 = ∫ y, s F.1 t * (p (t, y) * F.1 (t, y)) ∂frameVolume e := by
        rw [integral_const_mul, sq]
      refine (congrArg (_ + ·) h3).trans_le ?_
      rw [← integral_add i3 (i2 F t)]
      refine integral_mono (i3.add (i2 F t)) (integrable_frameVolume he (hct
        ((continuous_finsetSum _ fun i _ => (hd i).pow 2).add hc) t)) fun y => add_le_add ?_
          (le_add_of_nonneg_left (mul_nonneg (hmC _).1 (sq_nonneg _)))
      rw [Fin.sum_univ_succ (n := 3)]
      refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
      rw [frameDeriv_cylinderFrame_succ (hF.mdifferentiable (by simp) _)]
  · refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_eq_zero_of_forall_integral_mul_laplacian he
      (hm.add hp) (fun x => add_nonneg (hmC x).1 (hpC x).1) (C := C + C) (K := K')
        (fun x => add_le_add (hmC x).2 (hpC x).2) (fun t f hf => ?_) (Lp.memLp w)
          fun F hF hFc => ?_)
    · refine hK' _ (hct (hm.continuous.add hp.continuous) t) (fun y =>
        ⟨add_nonneg (hmC _).1 (hpC _).1, add_le_add (hmC _).2 (hpC _).2⟩) ?_ f hf
      exact (hp1 t).symm.trans_le (integral_mono (integrable_frameVolume he (hct hp.continuous t))
        (integrable_frameVolume he (hct (hm.continuous.add hp.continuous) t))
          fun y => le_add_of_nonneg_left (hmC _).1)
    · exact ((inner_eq_integral_mul (.refl _ _) (hA ⟨F, hF, hFc⟩)).2.symm.trans (hw ⟨F, hF, hFc⟩))
  · rw [(inner_eq_integral_mul hz.coeFn_toLp (hAB F)).2]
    exact h F.1 F.2.1 F.2.2

end MonopoleFloer
