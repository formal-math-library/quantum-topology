/-
The homotopy from a smooth chain to its flattening.
-/
import Canon.Lemmas.Manifold.CornerSimplices.NullIntegrals

/-!
# The homotopy from a smooth chain to its flattening

The straight homotopy from a smooth simplex to its flattening is smooth and stays in the image of
the simplex, so forms of the degree of the homotopy have integral zero over it.

## Main results

* `Manifold.DeRhamPeriods.flattenHomotopy_mem_smoothChains`: the homotopy of a smooth chain is
  smooth.
* `Manifold.DeRhamPeriods.schainIntegral_flattenHomotopy`: integrals over it vanish.
-/

open Set Finsupp SingularSubdivision
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace Manifold.DeRhamPeriods

section Push

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}

/-- The flattening is natural. -/
theorem push_flattenChain (φ : C(X, Y)) (c : SChain X k) :
    push φ k (flattenChain X k c) = flattenChain Y k (push φ k c) := by
  suffices h : push φ k ∘ₗ flattenChain X k = flattenChain Y k ∘ₗ push φ k from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, flattenChain_single, push_single, ContinuousMap.comp_assoc]

/-- The homotopy to the flattening is natural. -/
theorem push_flattenHomotopy (φ : C(X, Y)) (c : SChain X k) :
    push φ (k + 1) (flattenHomotopy X k c) = flattenHomotopy Y k (push φ k c) := by
  suffices h : push φ (k + 1) ∘ₗ flattenHomotopy X k = flattenHomotopy Y k ∘ₗ push φ k from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, push_single, flattenHomotopy, prismChain,
    Finsupp.linearCombination_single, one_smul]
  rw [push_real, ContinuousMap.comp_assoc]

end Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- The straight homotopy from a smooth simplex to its flattening is smooth. -/
theorem comp_flattenPrism_mem_smoothMaps {σ : C(Splx k, M)} (hσ : σ ∈ smoothMaps I M k) :
    σ.comp (flattenPrism k) ∈ smoothMaps I M (k + 1 + k) := by
  obtain ⟨W, g, hW, hWsub, hg, hσg⟩ := hσ
  let a : (Fin (k + 1 + k + 1) → ℝ) → Fin (k + 1) → ℝ := fun x l => ∑ m, x m *
    (vertices k (Sum.elim id id ((finSumFinEquiv (m := k + 1) (n := k + 1)).symm m)) :
      Fin (k + 1) → ℝ) l
  have ha : ContDiff ℝ ∞ a :=
    contDiff_pi.2 fun l => ContDiff.sum fun m _ => (contDiff_apply ℝ ℝ m).mul contDiff_const
  have hl : ContDiff ℝ ∞ (secondWeight k) :=
    ContDiff.sum fun m _ => (contDiff_apply ℝ ℝ m).mul contDiff_const
  let P : (Fin (k + 1 + k + 1) → ℝ) → Fin (k + 1) → ℝ := fun x =>
    (1 - secondWeight k x) • a x + secondWeight k x • flattenVec (a x)
  have ho : IsOpen {t : Fin (k + 1) → ℝ | ∑ j, t j ≠ 0} :=
    isOpen_ne.preimage (continuous_finsetSum _ fun j _ => continuous_apply j)
  have hP : ContDiffOn ℝ ∞ P (a ⁻¹' {t | ∑ j, t j ≠ 0}) :=
    ((contDiff_const.sub hl).smul ha).contDiffOn.add
      (hl.contDiffOn.smul ((contDiffOn_flattenVec k).comp ha.contDiffOn fun _ h => h))
  have hPx : ∀ x : Splx (k + 1 + k), P x = flattenPrism k x := fun _ => rfl
  refine ⟨a ⁻¹' {t | ∑ j, t j ≠ 0} ∩ P ⁻¹' W, g ∘ P,
    hP.continuousOn.isOpen_inter_preimage (ho.preimage ha.continuous) hW, fun x hx => ⟨?_, ?_⟩,
    hg.comp (hP.mono inter_subset_left).contMDiffOn fun _ h => h.2, fun x => ?_⟩
  · exact (collapse k ⟨x, hx⟩).2.2.trans_ne one_ne_zero
  · exact hWsub (flattenPrism k ⟨x, hx⟩).2
  · exact hσg (flattenPrism k x)

/-- **The homotopy from a smooth chain to its flattening is smooth.** -/
theorem flattenHomotopy_mem_smoothChains {c : SChain M k} (hc : c ∈ smoothChains I M k) :
    flattenHomotopy M k c ∈ smoothChains I M (k + 1) := by
  refine map_mem_supported _ (fun σ hσ => ?_) hc
  simp only [flattenHomotopy, prismChain, Finsupp.linearCombination_single, one_smul]
  exact real_mem_supported (comp_flattenPrism_mem_smoothMaps hσ) _

/-- Forms have integral zero over the homotopy from a smooth chain to its flattening. -/
theorem schainIntegral_flattenHomotopy (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    {c : SChain M k} (hc : c ∈ smoothChains I M k) :
    schainIntegral I Ω (flattenHomotopy M k c) = 0 :=
  (formIntegral_eq_schainIntegral Ω (flattenHomotopy_mem_smoothChains hc)).symm.trans
    (formIntegral_flattenHomotopy (smoothChains_le_closedSmoothChains hc) Ω)

end Manifold.DeRhamPeriods
