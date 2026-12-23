/-
A closed piece added to the fibre of a circle-valued map.
-/
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Manifold.RegularValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# A closed piece added to a regular fibre

Let `θ` be a map to the unit circle that misses the value `1` on an open set.  Multiplied by
`exp (2 π i s g)`, for a bump function `g` in the open set and almost every number `s ≥ 1`, it takes
the value `1` there, regularly and only on a compact set.  So a regular fibre can be given a further
closed piece without any change elsewhere.

## Main results

* `Supplements.SeifertFibre.exists_extraPiece`
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.SeifertFibre

/-- The turns `(arg (-z) + π) / 2π` of a number of the circle, between `0` and `1`. -/
def turns (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (Complex.arg (-z) + Real.pi)

/-- Off the positive reals the turns are a smooth function. -/
theorem contDiffAt_turns {z : ℂ} (hz : -z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ turns z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log (-w)).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z
      (((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z contDiff_neg.contDiffAt)
  simp only [Complex.log_im] at h
  exact contDiffAt_const.mul (h.add contDiffAt_const)

/-- The turns determine the number. -/
theorem exp_turns {z : ℂ} (hz : ‖z‖ = 1) : Complex.exp (2 * Real.pi * turns z * Complex.I) = z := by
  have h0 : (2 * Real.pi * turns z : ℂ) = Complex.arg (-z) + Real.pi := by
    rw [turns]
    push_cast
    field_simp
  have h1 := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, Complex.ofReal_one, one_mul] at h1
  rw [h0, add_mul, Complex.exp_add, h1, Complex.exp_pi_mul_I, neg_mul_neg, mul_one]

/-- They are less than one for every number other than one. -/
theorem turns_lt_one {z : ℂ} (hz : -z ∈ Complex.slitPlane) : turns z < 1 := by
  have h := (Complex.arg_le_pi (-z)).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hz).1
  rw [turns, inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- They are positive. -/
theorem turns_pos (z : ℂ) : 0 < turns z := by
  have h := Complex.neg_pi_lt_arg (-z)
  exact mul_pos (by positivity) (by linarith)

/-- A number of the circle other than one has its opposite in the slit plane. -/
theorem neg_mem_slitPlane {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : -z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => h1 ?_, fun h => ?_⟩
  · have h2 := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg, hz, h, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at h2
    exact (neg_injective h2).symm
  · rw [neg_eq_zero.1 h, norm_zero] at hz
    exact zero_ne_one hz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- If `h + s g` has no differential at a point where the quotient `(k - h) / g` has the value `s`,
then the quotient has no differential there. -/
theorem mfderiv_quotient_eq_zero {h g Q : M → ℝ} {k s : ℝ} {y : M}
    (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h y) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g y)
    (hQ : MDifferentiableAt I 𝓘(ℝ, ℝ) Q y) (hg0 : g y ≠ 0) (he : ∀ᶠ x in 𝓝 y, g x * Q x = k - h x)
    (hs : Q y = s) (hd : mfderiv I 𝓘(ℝ, ℝ) (fun x => h x + s * g x) y = 0) :
    mfderiv I 𝓘(ℝ, ℝ) Q y = 0 := by
  obtain ⟨a, ha⟩ : ∃ d : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) h y d := ⟨_, hh.hasMFDerivAt⟩
  obtain ⟨b, hb⟩ : ∃ d : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) g y d := ⟨_, hg.hasMFDerivAt⟩
  obtain ⟨c, hc⟩ : ∃ d : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) Q y d := ⟨_, hQ.hasMFDerivAt⟩
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => g x * Q x) y (g y • c + Q y • b) := hb.mul hc
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => g x * Q x) y (-a : E →L[ℝ] ℝ) := by
    refine HasMFDerivAt.congr_of_eventuallyEq ?_ he
    exact ((hasMFDerivAt_const k y).sub ha).congr_mfderiv (zero_sub a)
  have h3 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => h x + s * g x) y (a + s • b : E →L[ℝ] ℝ) :=
    ha.add (hb.const_smul s)
  have h4 : g y • c + Q y • b = -a := hasMFDerivAt_unique h1 h2
  have h5 : a + s • b = 0 := h3.mfderiv.symm.trans hd
  rw [hs] at h4
  have h6 : g y • c = 0 := by
    rw [eq_neg_of_add_eq_zero_left h5, neg_neg] at h4
    exact add_eq_right.1 h4
  exact hc.mfderiv.trans ((smul_eq_zero.1 h6).resolve_left hg0)

variable [T2Space M] [BoundarylessManifold I M] [LocallyCompactSpace M] [SecondCountableTopology M]

/-- **A closed piece can be added to a regular fibre**: a map `θ` to the circle that misses `1` on
an open set `V` can be multiplied by a map `ψ` to the circle that is `1` off a compact part of `V`,
so that the product has the value `1` in `V`, and regularly wherever it has.  The set `W` sees to it
that `V` is no discrete set. -/
theorem exists_extraPiece {V W : Set M} (hV : IsOpen V) (hW : IsPreconnected W) (hWV : W ⊆ V)
    {p q : M} (hp : p ∈ W) (hq : q ∈ W) (hpq : p ≠ q) {θ : M → ℂ}
    (hθ : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ θ V) (hn : ∀ y ∈ V, ‖θ y‖ = 1) (h1 : ∀ y ∈ V, θ y ≠ 1) :
    ∃ (C : Set M) (ψ : M → ℂ), IsCompact C ∧ C ⊆ V ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ ψ ∧ (∀ y, ‖ψ y‖ = 1) ∧
      (∀ y ∉ C, ψ y = 1) ∧ (∃ y ∈ V, θ y * ψ y = 1) ∧
        ∀ y ∈ V, θ y * ψ y = 1 → Manifold.angularForm I (fun y => θ y * ψ y) y ≠ 0 := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1
    ((hV.inter isOpen_compl_singleton).mem_nhds ⟨hWV hp, hpq⟩)
  set h : M → ℝ := fun y => turns (θ y) with hh
  have hslit : ∀ y ∈ V, -θ y ∈ Complex.slitPlane := fun y hy =>
    neg_mem_slitPlane (hn y hy) (h1 y hy)
  have hhs : ∀ y ∈ V, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h y := fun y hy =>
    (contDiffAt_turns (hslit y hy)).comp_contMDiffAt (hθ.contMDiffAt (hV.mem_nhds hy))
  have hgs : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := f.contMDiff
  let U : TopologicalSpace.Opens M := ⟨V ∩ {y | f y ≠ 0},
    hV.inter (isOpen_ne_fun hgs.continuous continuous_const)⟩
  let Q : ℤ → U → ℝ := fun k y => (k - h y) / f y
  have hval : ∀ y : U, ContMDiffAt I I ∞ (Subtype.val : U → M) y := fun y => contMDiff_subtype_val y
  have hhU : ∀ y : U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x : U => h x) y := fun y =>
    (hhs y y.2.1).comp y (hval y)
  have hgU : ∀ y : U, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x : U => f x) y := fun y =>
    (hgs y).comp y (hval y)
  have hQ : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Q k) := fun k y =>
    (contMDiffAt_const.sub (hhU y)).div₀ (hgU y) y.2.2
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  have hnull : volume (⋃ k, Q k '' {x | mfderiv I 𝓘(ℝ, ℝ) (Q k) x = 0}) = 0 :=
    measure_iUnion_null fun k => Manifold.volume_image_setOf_mfderiv_eq_zero
      (fun x => BoundarylessManifold.isInteriorPoint' x) (hQ k)
  obtain ⟨s, hs, hsn⟩ : ∃ s ∈ Ioo (1 : ℝ) 2,
      s ∉ ⋃ k, Q k '' {x | mfderiv I 𝓘(ℝ, ℝ) (Q k) x = 0} := by
    refine not_subset.1 fun hsub => ?_
    have := measure_mono_null hsub hnull
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  set v : M → ℝ := fun y => h y + s * f y with hv
  set ψ : M → ℂ := fun y => Complex.exp (2 * Real.pi * (s * f y : ℝ) * Complex.I) with hψ
  have hprod : ∀ y ∈ V, θ y * ψ y = Complex.exp (2 * Real.pi * v y * Complex.I) := fun y hy => by
    have e : (2 * Real.pi * v y * Complex.I : ℂ) =
        2 * Real.pi * turns (θ y) * Complex.I + 2 * Real.pi * (s * f y : ℝ) * Complex.I := by
      rw [hv, hh]
      push_cast
      ring
    rw [e, Complex.exp_add, exp_turns (hn y hy)]
  refine ⟨tsupport f, ψ, f.hasCompactSupport, fun y hy => (hf hy).1, ?_, fun y => ?_,
    fun y hy => ?_, ?_, fun y hy hy1 h0 => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (2 * Real.pi * (s * t : ℝ) * Complex.I) :=
      Complex.contDiff_exp.comp ((contDiff_const.mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).mul contDiff_const)
    exact h2.comp_contMDiff hgs
  · show ‖Complex.exp (2 * Real.pi * (s * f y : ℝ) * Complex.I)‖ = 1
    rw [show (2 * Real.pi * (s * f y : ℝ) * Complex.I : ℂ) =
      ((2 * Real.pi * (s * f y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · simp [hψ, image_eq_zero_of_notMem_tsupport hy]
  · have hvc : ContinuousOn v W := fun y hy =>
      ((hhs y (hWV hy)).continuousAt.add
        (continuousAt_const.mul hgs.continuous.continuousAt)).continuousWithinAt
    have hvq : v q < 1 := by
      have : f q = 0 := image_eq_zero_of_notMem_tsupport fun hmem => (hf hmem).2 rfl
      rw [hv]
      simpa [this] using turns_lt_one (hslit q (hWV hq))
    have hvp : 1 < v p := by
      have h3 := turns_pos (θ p)
      have h4 := hs.1
      simp only [hv, hh, f.eq_one, mul_one]
      linarith
    obtain ⟨y, hy, hy1⟩ := hW.intermediate_value hq hp hvc ⟨hvq.le, hvp.le⟩
    refine ⟨y, hWV hy, ?_⟩
    rw [hprod y (hWV hy), hy1]
    simp
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, v y = k := by
      rw [hprod y hy, Complex.exp_eq_one_iff] at hy1
      obtain ⟨k, hk⟩ := hy1
      refine ⟨k, ?_⟩
      have h2 : (v y : ℂ) = k := by
        refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
        linear_combination hk
      exact_mod_cast h2
    have hfy : f y ≠ 0 := fun h0 => by
      have h2 := turns_lt_one (hslit y hy)
      have h3 := turns_pos (θ y)
      have h4 : turns (θ y) = k := by
        rw [← hk]
        show _ = turns (θ y) + s * f y
        rw [h0, mul_zero, add_zero]
      rw [h4] at h2 h3
      have h5 : (0 : ℤ) < k := by exact_mod_cast h3
      have h6 : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hvs : MDifferentiableAt I 𝓘(ℝ, ℝ) v y :=
      ((hhs y hy).add (contMDiffAt_const.mul (hgs y))).mdifferentiableAt (by simp)
    have hdv : mfderiv I 𝓘(ℝ, ℝ) v y = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      have e : (fun x => θ x * ψ x) =ᶠ[𝓝 y] fun x => Complex.exp (2 * Real.pi * v x * Complex.I) :=
        eventually_of_mem (hV.mem_nhds hy) hprod
      refine (Manifold.angularForm_exp_apply I hvs fun _ => w).symm.trans (Eq.trans ?_
        (DFunLike.congr_fun h0 fun _ => w))
      show (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (Complex.exp (2 * Real.pi * v y * Complex.I)) *
        mvfderiv I (fun x => Complex.exp (2 * Real.pi * v x * Complex.I)) y w).im =
          (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (θ y * ψ y) * mvfderiv I (fun x => θ x * ψ x) y w).im
      rw [hprod y hy]
      exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) _ * a).im)
        (DFunLike.congr_fun e.mfderiv_eq w).symm
    let y' : U := ⟨y, hy, hfy⟩
    have hs' : Q k y' = s := by
      show (k - h y) / f y = s
      rw [← hk]
      show (h y + s * f y - h y) / f y = s
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hfy]
    refine hsn (mem_iUnion.2 ⟨k, y', mfderiv_quotient_eq_zero (k := k)
      ((hhU y').mdifferentiableAt (by simp)) ((hgU y').mdifferentiableAt (by simp))
      ((hQ k y').mdifferentiableAt (by simp)) hfy
      (Eventually.of_forall fun x => mul_div_cancel₀ _ x.2.2) hs' ?_, hs'⟩)
    have h2 := mfderiv_comp y' (g := v) (f := (Subtype.val : U → M)) hvs
      ((hval y').mdifferentiableAt (by simp))
    exact h2.trans (by rw [hdv]; rfl)

end Supplements.SeifertFibre
