/-
Moving hypersurfaces are carried by families of diffeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.FurtherNotions.AnnularCobordism.MovingZeroSet
import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-!
# Moving hypersurfaces

A smooth hypersurface in the product of the time axis and a vector space, transverse to the levels
of the time and at rest outside a compact set, is the track of a moving hypersurface.  A family of
diffeomorphisms with compact support carries its first stage to its last one.

## Main results

* `Manifold.exists_isSupportedFamily_of_track`: the family.
-/

open Set Filter Topology
open scoped ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two local equations of one hypersurface** have proportional differentials. -/
theorem exists_fderiv_eq_smul [CompleteSpace E] {f g : E → ℝ} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) (h0 : f p = 0) (hf0 : fderiv ℝ f p ≠ 0)
    (h : ∀ᶠ x in 𝓝 p, f x = 0 → g x = 0) : ∃ c : ℝ, fderiv ℝ g p = c • fderiv ℝ f p := by
  have hext : IsLocalExtrOn g {x | f x = f p} p := by
    left
    have hgp : g p = 0 := h.self_of_nhds h0
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with x hx hxp
    rw [hgp, hx (hxp.trans h0)]
  obtain ⟨a, b, hab, h1⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt (by simp)) (hg.hasStrictFDerivAt (by simp))
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero, smul_eq_zero] at h1
    exact hab (by rw [h1.resolve_right hf0]; rfl)
  refine ⟨-(b⁻¹ * a), ?_⟩
  rw [neg_smul, mul_smul, ← smul_neg, eq_inv_smul_iff₀ hb]
  exact eq_neg_of_add_eq_zero_right h1

variable [FiniteDimensional ℝ E]

/-- **Moving hypersurfaces.**  The track `T` of a hypersurface that moves inside a compact set only
is cut out, near each of its points, by a function with a nonzero differential in the directions of
the space. -/
theorem exists_isSupportedFamily_of_track {T : Set (ℝ × E)} (hTc : IsClosed T)
    (hT : ∀ y ∈ T, ∃ (U : Set (ℝ × E)) (f : ℝ × E → ℝ), IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, x ∈ T ↔ f x = 0) ∧ ∃ u : E, fderiv ℝ f y (0, u) ≠ 0)
    {O C : Set E} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ T → x ∈ C ∨ ∀ s, (s, x) ∈ T) :
    ∃ Θ, IsSupportedFamily O Θ ∧ ∀ x, (1, Θ 1 x) ∈ T ↔ (0, x) ∈ T := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨G, hG⟩ := FurtherNotions.IsHypersurface.exists_isSubmersiveLevelSet (S := T) (fun y hy => by
    obtain ⟨U, f, hU, hyU, hf, h, u, hu⟩ := hT y hy
    exact ⟨U, f, hU, hyU, hf, h, fun h0 => hu (by rw [h0]; rfl)⟩) hTc
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, G (t, x) = 0 → fderiv ℝ (fun x => G (t, x)) x ≠ 0 := by
    intro t _ x _ hx h0
    have hy := (hG.mem_iff (t, x)).2 hx
    obtain ⟨U, f, hU, hyU, hf, h, u, hu⟩ := hT _ hy
    have hfy := hf.contDiffAt (hU.mem_nhds hyU)
    obtain ⟨c, hc⟩ := exists_fderiv_eq_smul hfy hG.contDiff.contDiffAt ((h _ hyU).1 hy)
      (fun h1 => hu (by rw [h1]; rfl)) (by
        filter_upwards [hU.mem_nhds hyU] with z hz h1
        exact (hG.mem_iff z).1 ((h z hz).2 h1))
    have h1 : fderiv ℝ G (t, x) (0, u) = 0 := by
      have h2 := ((hG.contDiff.differentiable (by simp) (t, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
      exact DFunLike.congr_fun (h2.symm.trans h0) u
    rw [hc, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_left hu] at h1
    obtain ⟨v, hv⟩ := hG.surjective_fderiv _ hy 1
    rw [hc, h1, zero_smul] at hv
    exact zero_ne_one hv
  obtain ⟨Θ, hΘ, h⟩ := FurtherNotions.exists_isSupportedFamily_of_regular (G := fun t x => G (t, x))
    hG.contDiff hO hC hCO (fun t ht x hx => (hfix t ht x ((hG.mem_iff _).2 hx)).imp_right
      fun h s => (hG.mem_iff _).1 (h s)) hreg
  exact ⟨Θ, hΘ, fun x => by rw [hG.mem_iff, hG.mem_iff, h]⟩

end Manifold
