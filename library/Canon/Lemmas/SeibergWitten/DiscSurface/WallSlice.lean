/-
Operators with walls that do not depend on the time.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Slices of operators with walls

The coefficients of an operator with walls at one time are those of an operator with the same walls
at all times.

## Main result

* `SeibergWitten.DiscSurface.IsWallOperator.slice`
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- The coefficients at one time give an operator that does not depend on the time. -/
theorem IsWallOperator.slice {K κ ℓ r τ s : ℝ} {p q : ℂ} {V : Set ℂ} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) (hV : IsOpen V)
    (hs : ∀ x : ℝ, x + s * I ∈ V) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r) :
    let t (z : ℂ) : ℂ := z.re + s * I
    IsWallOperator K κ ℓ r τ p q univ B (fun z => m (t z)) (fun z => c (t z)) (fun z => A (t z))
      (fun z => A' (t z)) fun z => C (t z) := by
  intro t
  obtain ⟨M, N, S, hM, hN, hS, hw, h1⟩ := h.exists_factors
  have ht : ContDiff ℝ ∞ t := (ofRealCLM.contDiff.comp reCLM.contDiff).add contDiff_const
  have htV (z : ℂ) : t z ∈ V := hs z.re
  have htr (z : ℂ) : (t z).re = z.re := by simp [t]
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f V) : ContDiffOn ℝ ∞ (fun z => f (t z)) univ :=
    hf.comp ht.contDiffOn fun z _ => htV z
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f V) (z : ℂ) : fderiv ℝ (fun z => f (t z)) z I = 0 := by
    have h2 : HasFDerivAt t (ofRealCLM ∘L reCLM) z :=
      (ofRealCLM ∘L reCLM).hasFDerivAt.add_const (s * I)
    have h3 := (((hf.contDiffAt (hV.mem_nhds (htV z))).differentiableAt (by simp)).hasFDerivAt.comp
      z h2).fderiv
    rw [show (fun z => f (t z)) = f ∘ t from rfl, h3]
    simp
  refine ⟨h.abs_sign, fun z => M (t z), fun z => N (t z), fun z => S (t z), hc hM, hc hN, hc hS,
    ⟨hw.norm_left, hw.norm_right, hw.measurableSet, hw.volume_le, hc hw.contDiffOn_mass,
      hc hw.contDiffOn_shear, (hc hS).continuousOn, fun z _ hz => ?_, fun z _ hz => ?_,
      fun z _ hz hz' => ?_, fun z _ hz a => ?_, fun z _ hz a => ?_⟩, fun z _ => ?_⟩
  · exact hw.page _ (htV z) (by rwa [htr])
  · obtain ⟨h2, h3, -⟩ := hw.layer _ (htV z) (by rwa [htr])
    rw [hd hw.contDiffOn_mass, hd hw.contDiffOn_shear, abs_zero]
    exact ⟨h2, h3, by positivity, by positivity⟩
  · obtain ⟨h2, h3, -⟩ := hw.mass _ (htV z) (by rwa [htr]) (by rwa [htr])
    rw [hd hw.contDiffOn_mass, hd hw.contDiffOn_shear, abs_zero]
    exact ⟨h2, h3, mul_nonneg hκ ((inv_pos.2 hr).le.trans h2), rfl⟩
  · exact hw.left _ (htV z) (by rwa [htr]) a
  · exact hw.right _ (htV z) (by rwa [htr]) a
  · obtain ⟨h2, h3, -, h4, h5⟩ := h1 _ (htV z)
    rw [hd hN, norm_zero]
    exact ⟨h2, h3, hK, fun hz => h4 (by rwa [htr]), h5⟩

end SeibergWitten.DiscSurface
