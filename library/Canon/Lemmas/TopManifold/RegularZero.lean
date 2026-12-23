/-
Regular zero sets are locally flat.
-/
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Regular zero sets are locally flat

The zero set of a continuously differentiable function is locally flat at each point at which the
differential does not vanish, by the implicit function theorem.

## Main results

* `TopManifold.hasFlatChartAt_of_fderiv_ne_zero`
-/

open Set Topology Module

namespace TopManifold

/-- **Regular zero sets are locally flat**: a set which near the point `p` is the zero set of a
continuously differentiable function whose differential at `p` is not zero has a flat chart at
`p`. -/
theorem hasFlatChartAt_of_fderiv_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : finrank ℝ E = k + 1) {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hd : fderiv ℝ f p ≠ 0) {S : Set E}
    (hS : ∀ᶠ q in 𝓝 p, q ∈ S ↔ f q = 0) : HasFlatChartAt (k + 1) k S p := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs : HasStrictFDerivAt f (fderiv ℝ f p) p := hf.hasStrictFDerivAt one_ne_zero
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective (f := (fderiv ℝ f p).toLinearMap) fun h =>
      hd (by ext v; exact congr($h v)))
  have hker : finrank ℝ (fderiv ℝ f p).ker = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    have h1 := (fderiv ℝ f p).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.range_eq_top.1 hr), finrank_top, finrank_self, hk] at h1
    have h2 : finrank ℝ (fderiv ℝ f p).ker = finrank ℝ (fderiv ℝ f p).toLinearMap.ker := rfl
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  let A : (fderiv ℝ f p).ker ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ContinuousLinearEquiv.ofFinrankEq hker
  let u : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (PiLp.homeomorph 2 _).symm
  let Φ := (hs.implicitToOpenPartialHomeomorph f _ hr).transHomeomorph
    ((Homeomorph.prodComm _ _).trans ((A.toHomeomorph.prodCongr u).trans (euclideanAppend k 1)))
  have hp : p ∈ Φ.source := hs.mem_implicitToOpenPartialHomeomorph_source hr
  have hΦ : ∀ q, Φ q ∈ coordPlane (k + 1) k ↔ f q = 0 := fun q => by
    refine (euclideanAppend_mem_coordPlane _ _).trans ?_
    rw [← hs.implicitToOpenPartialHomeomorph_fst hr q]
    constructor
    · intro h
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    · intro h
      ext i
      exact h
  obtain ⟨W, hWS, hW, hpW⟩ := eventually_nhds_iff.1 hS
  refine ⟨Φ.restrOpen W hW, ⟨hp, hpW⟩, image_source_inter_eq_of_mem_iff _ _ _ fun q hq => ?_⟩
  exact (hWS q hq.2).trans (hΦ q).symm

end TopManifold
