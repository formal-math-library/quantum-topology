/-
First lemmas: smooth limits of families of maps.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Smooth limits of families of maps: first lemmas

## Main results

* `SmoothLimit.contDiffOn_of_tendsto`: a family of smooth maps on an open set, all of whose iterated
  derivatives converge locally uniformly, has a smooth limit with the limits as derivatives.
* `SmoothLimit.exists_limit`: uniformly Cauchy derivatives of all orders give a smooth limit.
-/

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {U : Set E}

section Limit

variable {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → E → F} {g : E → F}

/-- Maps smooth on an open set whose iterated derivatives converge locally uniformly have a smooth
limit, whose iterated derivatives are the limits. -/
theorem contDiffOn_of_tendsto (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (G : (k : ℕ) → E → E [×k]→L[ℝ] F)
    (hG : ∀ k, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (G k) l U) :
    ContDiffOn ℝ ∞ g U ∧ ∀ k, ∀ x ∈ U, iteratedFDeriv ℝ k g x = G k x := by
  have hd : ∀ (k : ℕ) i, ∀ x ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f i)) x := by
    intro k i x hx
    have h1 : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ k (f i) U) U x :=
      (hf i).differentiableOn_iteratedFDerivWithin (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top k))
        hU.uniqueDiffOn x hx
    exact ((h1.differentiableAt (hU.mem_nhds hx))).congr_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hx) fun z hz => (iteratedFDerivWithin_of_isOpen k hU hz).symm)
  have hcont : ∀ k, ContinuousOn (G k) U := fun k =>
    (hG k).continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun i x hx =>
      ((hd k i x hx).continuousAt).continuousWithinAt))
  have hder : ∀ k, ∀ x ∈ U, HasFDerivAt (G k) (G (k + 1) x).curryLeft x := by
    intro k x hx
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn hU (f := fun i => iteratedFDeriv ℝ k (f i))
      (f' := fun i z => L (iteratedFDeriv ℝ (k + 1) (f i) z)) (g' := fun z => L (G (k + 1) z))
      (UniformContinuous.comp_tendstoLocallyUniformlyOn L.isometry.uniformContinuous (hG (k + 1)))
      (fun i z hz => ?_) (fun z hz => (hG k).tendsto_at hz) hx
    have := (hd k i z hz).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at this
  have hp : HasFTaylorSeriesUpToOn ∞ g (fun x k => G k x) U :=
    { zero_eq := fun x hx => by
        have h0 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto (G 0 x)).comp
          ((hG 0).tendsto_at hx)
        refine tendsto_nhds_unique (l := l) h0 ?_
        refine (hg x hx).congr fun i => ?_
        simp
      fderivWithin := fun k _ x hx => (hder k x hx).hasFDerivWithinAt
      cont := fun k _ => hcont k }
  refine ⟨hp.contDiffOn, fun k x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  exact (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn (WithTop.coe_le_coe.2 le_top)
    hU.uniqueDiffOn hx).symm

end Limit

section Complete

variable [FiniteDimensional ℝ E] [CompleteSpace F] {ι : Type*} {l : Filter ι} [NeBot l]
  {f : ι → E → F}

/-- A family of smooth maps all of whose derivatives are uniformly Cauchy on compact sets has a
smooth limit, to which all derivatives converge locally uniformly. -/
theorem exists_limit (hU : IsOpen U) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hC : ∀ (k : ℕ) (K : Set E), K ⊆ U → IsCompact K →
      UniformCauchySeqOn (fun i => iteratedFDeriv ℝ k (f i)) l K) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ k, TendstoLocallyUniformlyOn
      (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k g) l U := by
  classical
  let G : (k : ℕ) → E → E [×k]→L[ℝ] F := fun k x =>
    limUnder l fun i => iteratedFDeriv ℝ k (f i) x
  have hG : ∀ k, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ k (f i)) (G k) l U :=
    fun k => by
    have := FiniteDimensional.proper ℝ E
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).2 fun K hKU hK =>
      (hC k K hKU hK).tendstoUniformlyOn_of_tendsto fun x hx =>
        tendsto_nhds_limUnder (CompleteSpace.complete ((hC k K hKU hK).cauchy_map hx))
  let g : E → F := fun x => continuousMultilinearCurryFin0 ℝ E F (G 0 x)
  have hg : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)) := fun x hx => by
    refine (((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
      ((hG 0).tendsto_at hx)).congr fun i => ?_
    simp
  obtain ⟨hgs, hgd⟩ := contDiffOn_of_tendsto hU hf hg G hG
  exact ⟨g, hgs, fun k => (hG k).congr_right fun x hx => (hgd k x hx).symm⟩

end Complete

end SmoothLimit
