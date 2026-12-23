/-
Zeros whose tangent planes are complex lines.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Zeros with complex tangent planes

Let the tangent planes of the zeros of a smooth function on `ℂ × ℂ`, with values in a real plane, be
complex lines. We show that near a zero where the second coordinate is transverse to them the zeros
are the graph of a function with complex linear derivatives.

## Main result

* `SeibergWitten.VortexSurface.exists_zero_graph`
-/

open Complex Filter Function Module Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Zeros with complex tangent planes** are a graph over the first complex line near a zero where
the second one is transverse to them. -/
theorem exists_zero_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hF : finrank ℝ F = 2) {f : ℂ × ℂ → F} {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {x : ℂ × ℂ} (hx : x ∈ N) (h0 : f x = 0)
    (hi : ∀ b, fderiv ℝ f x (0, b) = 0 → b = 0)
    (hI : ∀ y ∈ N, f y = 0 → ∀ a, fderiv ℝ f y a = 0 → fderiv ℝ f y (I • a) = 0) :
    ∃ (U : Set ℂ) (ψ : ℂ → ℂ), IsOpen U ∧ x.1 ∈ U ∧ ContDiffOn ℝ ∞ ψ U ∧ ψ x.1 = x.2 ∧
      ∀ z ∈ U, (z, ψ z) ∈ N ∧ f (z, ψ z) = 0 ∧ ∀ a, fderiv ℝ ψ z (I * a) = I * fderiv ℝ ψ z a := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  have hd (y : ℂ × ℂ) (hy : y ∈ N) : ContDiffAt ℝ ∞ f y := hf.contDiffAt (hN.mem_nhds hy)
  -- the coordinates `(z, f (z, w))`
  let Ψ (y : ℂ × ℂ) : ℂ × F := (y.1, f y)
  have hΨ (y : ℂ × ℂ) (hy : y ∈ N) : ContDiffAt ℝ ∞ Ψ y := contDiffAt_fst.prodMk (hd y hy)
  have hΨ' (y : ℂ × ℂ) (hy : y ∈ N) (h : ∀ b, fderiv ℝ f y (0, b) = 0 → b = 0) :
      ∃ L : (ℂ × ℂ) ≃L[ℝ] ℂ × F, HasFDerivAt Ψ (L : ℂ × ℂ →L[ℝ] ℂ × F) y := by
    let L := ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (fderiv ℝ f y)).toLinearMap
    have hL : Injective L := (injective_iff_map_eq_zero L).2 fun a ha => by
      have h1 : a.1 = 0 := congrArg Prod.fst ha
      have h2 : fderiv ℝ f y a = 0 := congrArg Prod.snd ha
      exact Prod.ext h1 (h _ (by rwa [← h1]))
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq L hL (by simp [hF])).toContinuousLinearEquiv,
      hasFDerivAt_fst.prodMk ((hd y hy).differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨L, hL⟩ := hΨ' x hx hi
  let e := (hΨ x hx).toOpenPartialHomeomorph Ψ hL (by simp)
  have he (y : ℂ × ℂ) : e y = (y.1, f y) := rfl
  -- the points where the coordinates are regular
  let N' : Set (ℂ × ℂ) := N ∩ {y | Injective ((fderiv ℝ f y).comp (.inr ℝ ℂ ℂ))}
  have hN' : IsOpen N' := (((hf.fderiv_of_isOpen hN (m := ∞) (by simp)).clm_comp
    contDiffOn_const).continuousOn.isOpen_inter_preimage hN ContinuousLinearMap.isOpen_injective)
  have hxN' : x ∈ N' := ⟨hx, (injective_iff_map_eq_zero _).2 hi⟩
  have hxe : x ∈ e.source := (hΨ x hx).mem_toOpenPartialHomeomorph_source hL (by simp)
  have hex : e.symm (x.1, 0) = x := by
    rw [← h0, ← he, e.left_inv hxe]
  let ψ (z : ℂ) : ℂ := (e.symm (z, 0)).2
  have hU := (e.isOpen_inter_preimage_symm hN').preimage
    (continuous_id.prodMk continuous_const : Continuous fun z : ℂ => (z, (0 : F)))
  have hy {z : ℂ} (hz : (z, (0 : F)) ∈ e.target) :
      e.symm (z, 0) = (z, ψ z) ∧ f (z, ψ z) = 0 := by
    have h1 := (he _).symm.trans (e.right_inv hz)
    have h2 : e.symm (z, 0) = (z, ψ z) := Prod.ext (Prod.mk.inj h1).1 rfl
    exact ⟨h2, h2 ▸ (Prod.mk.inj h1).2⟩
  have hψ (z : ℂ) (hz : (z, (0 : F)) ∈ e.target ∩ e.symm ⁻¹' N') : ContDiffAt ℝ ∞ ψ z := by
    obtain ⟨L', hL'⟩ := hΨ' _ hz.2.1 fun b hb => (injective_iff_map_eq_zero _).1 hz.2.2 b hb
    exact contDiffAt_snd.comp z ((e.contDiffAt_symm hz.1 hL' (hΨ _ hz.2.1)).comp z
      (contDiffAt_id.prodMk contDiffAt_const))
  refine ⟨_, ψ, hU, ⟨?_, ?_⟩, fun z hz => (hψ z hz).contDiffWithinAt, congrArg Prod.snd hex,
    fun z hz => ?_⟩
  · show (x.1, (0 : F)) ∈ e.target
    rw [← h0]
    exact e.map_source hxe
  · show e.symm (x.1, 0) ∈ N'
    rwa [hex]
  · obtain ⟨h1, h2⟩ := hy hz.1
    have h3 : (z, ψ z) ∈ N' := h1 ▸ hz.2
    have h4 (a : ℂ) : fderiv ℝ f (z, ψ z) (a, fderiv ℝ ψ z a) = 0 := by
      have h5 := ((hd _ h3.1).differentiableAt (by simp)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).prodMk ((hψ z hz).differentiableAt (by simp)).hasFDerivAt)
      have h6 : f ∘ (fun z => (id z, ψ z)) =ᶠ[𝓝 z] fun _ => 0 :=
        eventually_of_mem (hU.mem_nhds hz) fun w hw => (hy hw.1).2
      exact DFunLike.congr_fun (h5.unique ((hasFDerivAt_const 0 z).congr_of_eventuallyEq h6)) a
    refine ⟨h3.1, h2, fun a => ?_⟩
    have h5 := (h4 (I * a)).trans (hI _ h3.1 h2 _ (h4 a)).symm
    rw [← sub_eq_zero, ← map_sub] at h5
    exact sub_eq_zero.1 ((injective_iff_map_eq_zero _).1 h3.2 _ (by simpa using h5))

end SeibergWitten.VortexSurface
