/-
The derivative of an involution at an isolated fixed point is `-1`.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The derivative of an involution at an isolated fixed point

Let `f` be an involution of a real Banach space, strictly differentiable at a fixed point `z`
with derivative `M`.  Then `M ∘ M = 1`, and the map `φ x = ((x - z) + M (f x - z)) / 2` has
derivative `1` at `z` and conjugates `f` to `M`: `φ (f x) = M (φ x)` (Bochner's linearisation).
So near `z` the fixed points of `f` correspond to the fixed vectors of `M`.  If `z` is isolated
among the fixed points of `f`, then `M` fixes no vector but `0`, and therefore `M = -1`.

## Main results

* `Function.Involutive.comp_self_fderiv`: `M ∘ M = 1`.
* `Function.Involutive.fderiv_eq_neg_id_of_isolated`: `M = -1` at an isolated fixed point.
* `Function.Involutive.hasFDerivAt_sub_id_of_isolated`: the displacement `x ↦ f x - x` then has
  derivative `-2` at the fixed point.
-/

open Filter Topology

namespace Function.Involutive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative `M` of an involution at a fixed point satisfies `M ∘ M = 1`. -/
theorem comp_self_fderiv {f : E → E} {M : E →L[ℝ] E} {z : E} (hf : Function.Involutive f)
    (hz : f z = z) (hM : HasFDerivAt f M z) : M.comp M = ContinuousLinearMap.id ℝ E := by
  have h1 : HasFDerivAt f M (f z) := by rw [hz]; exact hM
  have h2 : HasFDerivAt (f ∘ f) (M.comp M) z := h1.comp z hM
  rw [hf.comp_self] at h2
  exact h2.unique (hasFDerivAt_id z)

/-- **Bochner's linearisation at an isolated fixed point.** If `z` is a fixed point of the
involution `f`, isolated among its fixed points, and `f` is strictly differentiable at `z`, then
the derivative of `f` at `z` is `-1`. -/
theorem fderiv_eq_neg_id_of_isolated [CompleteSpace E] {f : E → E} {M : E →L[ℝ] E} {z : E}
    (hf : Function.Involutive f) (hz : f z = z) (hM : HasStrictFDerivAt f M z)
    (hiso : ∀ᶠ x in 𝓝 z, f x = x → x = z) : M = -ContinuousLinearMap.id ℝ E := by
  have hMM : M.comp M = ContinuousLinearMap.id ℝ E := hf.comp_self_fderiv hz hM.hasFDerivAt
  have hMM' : ∀ w, M (M w) = w := fun w => by
    have := congrArg (fun L : E →L[ℝ] E => L w) hMM
    simpa using this
  -- the linearising map
  set φ : E → E := fun x => (1 / 2 : ℝ) • ((x - z) + M (f x - z)) with hφdef
  have hφz : φ z = 0 := by simp [hφdef, hz]
  have hφf : ∀ x, φ (f x) = M (φ x) := fun x => by
    simp only [hφdef, hf x, map_smul, map_add, hMM']
    rw [add_comm]
  have hφ' : HasStrictFDerivAt φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) z := by
    have h1 : HasStrictFDerivAt (fun x : E => x - z) (ContinuousLinearMap.id ℝ E) z :=
      (hasStrictFDerivAt_id z).sub_const z
    have h2 : HasStrictFDerivAt (fun x : E => M (f x - z)) (M.comp M) z :=
      HasStrictFDerivAt.comp (g := fun y : E => M y) (f := fun x : E => f x - z) z
        M.hasStrictFDerivAt (hM.sub_const z)
    have h3 := (h1.add h2).const_smul (1 / 2 : ℝ)
    refine h3.congr_fderiv ?_
    rw [hMM]
    ext w
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
    rw [← two_smul ℝ w, smul_smul]
    norm_num
  -- a vector fixed by `M` vanishes
  have hker : ∀ v, M v = v → v = 0 := by
    intro v hv
    set g := hφ'.localInverse φ _ z with hgdef
    have hleft : ∀ᶠ x in 𝓝 z, g (φ x) = x := hφ'.eventually_left_inverse
    have hright : ∀ᶠ y in 𝓝 (0 : E), φ (g y) = y := by
      have := hφ'.eventually_right_inverse
      rwa [hφz] at this
    have hgt : Tendsto g (𝓝 (0 : E)) (𝓝 z) := by
      have := hφ'.localInverse_tendsto
      rwa [hφz] at this
    have hfc : Tendsto f (𝓝 z) (𝓝 z) := by
      have := hM.hasFDerivAt.continuousAt.tendsto
      rwa [hz] at this
    have hsm : Tendsto (fun ε : ℝ => ε • v) (𝓝 0) (𝓝 (0 : E)) := by
      have : Continuous fun ε : ℝ => ε • v := by fun_prop
      simpa using this.tendsto 0
    have hx : Tendsto (fun ε : ℝ => g (ε • v)) (𝓝 0) (𝓝 z) := hgt.comp hsm
    have hfx : Tendsto (fun ε : ℝ => f (g (ε • v))) (𝓝 0) (𝓝 z) := hfc.comp hx
    have hall : ∀ᶠ ε : ℝ in 𝓝 0, ε • v = 0 := by
      filter_upwards [hsm.eventually hright, hx.eventually hiso, hfx.eventually hleft]
        with ε h1 h2 h3
      -- `g (ε v)` is a fixed point of `f`
      have h4 : φ (f (g (ε • v))) = ε • v := by rw [hφf, h1, map_smul, hv]
      have h5 : f (g (ε • v)) = g (ε • v) := by rw [← h3, h4]
      have h6 : g (ε • v) = z := h2 h5
      rw [← h1, h6, hφz]
    have hne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε • v = 0 ∧ ε ≠ 0 :=
      (hall.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨ε, hε, hε0⟩ := hne.exists
    exact (smul_eq_zero.1 hε).resolve_left hε0
  ext w
  have h := hker (M w + w) (by rw [map_add, hMM', add_comm])
  simp only [neg_apply, ContinuousLinearMap.id_apply]
  exact eq_neg_of_add_eq_zero_left h

/-- At an isolated fixed point of an involution the displacement `x ↦ f x - x` has derivative
`-2`. -/
theorem hasFDerivAt_sub_id_of_isolated [CompleteSpace E] {f : E → E} {M : E →L[ℝ] E} {z : E}
    (hf : Function.Involutive f) (hz : f z = z) (hM : HasStrictFDerivAt f M z)
    (hiso : ∀ᶠ x in 𝓝 z, f x = x → x = z) :
    HasFDerivAt (fun x => f x - x) ((-2 : ℝ) • ContinuousLinearMap.id ℝ E) z := by
  have h := hf.fderiv_eq_neg_id_of_isolated hz hM hiso
  have h1 : HasFDerivAt (fun x => f x - x) (M - ContinuousLinearMap.id ℝ E) z :=
    hM.hasFDerivAt.sub (hasFDerivAt_id z)
  refine h1.congr_fderiv ?_
  rw [h]
  ext w
  simp only [sub_apply, neg_apply, ContinuousLinearMap.id_apply, smul_apply]
  rw [neg_smul, two_smul]
  abel

end Function.Involutive
