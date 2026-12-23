/-
Equations which differ by a factor without zeros.
-/
import Canon.Lemmas.Manifold.EquationSystem
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The ratio of two equations

Two complex functions are local equations of the same submanifold up to factors and conjugation.  If
the submanifold is connected, then one of them is a multiple of the other one or of its conjugate.

## Main results

* `Manifold.exists_eq_mul_algHom_of_isConformalAt`: **the ratio is smooth**.
-/

open scoped Manifold ContDiff Topology
open Filter Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℂ}
  {σ : ℂ →ₐ[ℝ] ℂ} {x : M}

/-- Near `x` the function `g` is a multiple of `f` or of its conjugate. -/
private def IsMultipleAt (I : ModelWithCorners ℝ E H) (f g : M → ℂ) (σ : ℂ →ₐ[ℝ] ℂ) (x : M) :
    Prop :=
  ∃ a : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y) ∧ a x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, g y = a y * σ (f y)

private theorem isOpen_isMultipleAt : IsOpen {x | IsMultipleAt I f g σ x} :=
  isOpen_iff_mem_nhds.2 fun x ⟨a, ha, h0, hx⟩ => by
    filter_upwards [ha.eventually_nhds, hx.eventually_nhds,
      ha.self_of_nhds.continuousAt.eventually_ne h0] with y hy hy' hy0 using ⟨a, hy, hy0, hy'⟩

/-- The derivative at a zero. -/
private theorem IsMultipleAt.exists_mfderiv_eq (h : IsMultipleAt I f g σ x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (h0 : f x = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ v, mvfderiv I g x v = c * σ (mvfderiv I f x v) := by
  obtain ⟨a, ha, ha0, hx⟩ := h
  refine ⟨a x, ha0, fun v => ?_⟩
  have h1 := (ha.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (σ.toLinearMap.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt)
  have h2 : g =ᶠ[𝓝 x] a * (σ.toLinearMap.toContinuousLinearMap ∘ f) := hx
  refine (DFunLike.congr_fun (h2.mfderiv_eq.trans h1.mfderiv) v).trans ?_
  show a x * σ (mvfderiv I f x v) + σ (f x) * mvfderiv I a x v = _
  rw [h0, map_zero, zero_mul, add_zero]

/-- **The ratio of two equations**: if the zeros are connected, then one equation is a multiple of
the other one or of its conjugate. -/
theorem exists_eq_mul_algHom_of_isConformalAt (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h : ∀ x, IsConformalAt I g f x)
    (hs : ∀ x, f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) (hc : IsPreconnected {x | f x = 0}) :
    ∃ (σ : ℂ →ₐ[ℝ] ℂ) (a : M → ℂ), ContMDiff I 𝓘(ℝ, ℂ) ∞ a ∧
      ∀ x, a x ≠ 0 ∧ g x = a x * σ (f x) := by
  have hs' (x) (hx : f x = 0) (z : ℂ) : ∃ v, mvfderiv I f x v = z := hs x hx z
  obtain ⟨σ, hσ⟩ : ∃ σ, ∀ x, f x = 0 → IsMultipleAt I f g σ x := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hc {x | IsMultipleAt I f g (.id ℝ ℂ) x}
      {x | IsMultipleAt I f g Complex.conjAe x} isOpen_isMultipleAt isOpen_isMultipleAt
      (fun x _ => ?_) (Set.eq_empty_of_forall_notMem fun x ⟨hx, h1, h2⟩ => ?_)).elim
      (fun h1 => ⟨_, h1⟩) fun h1 => ⟨_, h1⟩
    · obtain ⟨a, ha, h0, h1⟩ := h x
      exact h1.imp (fun h1 => ⟨a, ha, h0, h1⟩) fun h1 => ⟨a, ha, h0, h1⟩
    · obtain ⟨c, hc, h1⟩ := h1.exists_mfderiv_eq (hf.mdifferentiableAt (by simp)) hx
      obtain ⟨d, -, h2⟩ := h2.exists_mfderiv_eq (hf.mdifferentiableAt (by simp)) hx
      obtain ⟨v, hv⟩ := hs' x hx 1
      obtain ⟨w, hw⟩ := hs' x hx Complex.I
      have h3 := (h1 v).symm.trans (h2 v)
      have h4 := (h1 w).symm.trans (h2 w)
      rw [hv, map_one, map_one] at h3
      rw [hw, ← mul_right_cancel₀ one_ne_zero h3] at h4
      have h5 := mul_left_cancel₀ hc h4
      norm_num [Complex.ext_iff] at h5
  have h1 (x : M) : IsMultipleAt I f g σ x := by
    by_cases hx : f x = 0
    · exact hσ x hx
    have h2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => σ (f y) :=
      σ.toLinearMap.toContinuousLinearMap.contMDiff.comp hf
    have h3 : ∀ᶠ y in 𝓝 x, σ (f y) ≠ 0 :=
      h2.continuous.continuousAt.eventually_ne ((map_ne_zero σ).2 hx)
    refine ⟨fun y => g y * (σ (f y))⁻¹, ?_, mul_ne_zero ?_ (inv_ne_zero ((map_ne_zero σ).2 hx)), ?_⟩
    · filter_upwards [h3] with y hy
        using contMDiffAt_complex_mul hg.contMDiffAt (contMDiffAt_complex_inv h2.contMDiffAt hy)
    · obtain ⟨a, -, h0, h4⟩ := h x
      obtain h4 | h4 := h4 <;> rw [h4.self_of_nhds]
      exacts [mul_ne_zero h0 hx, mul_ne_zero h0 ((map_ne_zero _).2 hx)]
    · filter_upwards [h3] with y hy using (inv_mul_cancel_right₀ hy _).symm
  choose A hA h0 hgA using h1
  -- the zeros are nowhere dense
  have h2 (x : M) : ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
    intro h2
    simp only [not_not] at h2
    obtain ⟨v, hv⟩ := hs' x h2.self_of_nhds 1
    have h3 : f =ᶠ[𝓝 x] fun _ => 0 := h2
    refine one_ne_zero (hv.symm.trans ((DFunLike.congr_fun h3.mfderiv_eq v).trans ?_))
    exact DFunLike.congr_fun (mvfderiv_const (I := I) (0 : ℂ)) v
  have h3 (x : M) : ∀ᶠ y in 𝓝 x, A y y = A x y := by
    filter_upwards [hA x, (hgA x).eventually_nhds] with y hy hy'
    refine tendsto_nhds_unique_of_frequently_eq (hA y).self_of_nhds.continuousAt hy.continuousAt ?_
    refine ((h2 y).and_eventually ((hgA y).and hy')).mono fun z hz => ?_
    exact mul_right_cancel₀ ((map_ne_zero σ).2 hz.1) (hz.2.1.symm.trans hz.2.2)
  exact ⟨σ, fun x => A x x, fun x => (hA x).self_of_nhds.congr_of_eventuallyEq (h3 x),
    fun x => ⟨h0 x, (hgA x).self_of_nhds⟩⟩

end Manifold
