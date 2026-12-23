/-
The values of monopoles for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Flow
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearLimits

/-!
# Values near a nondegenerate monopole

The functional at a monopole and its degree change under gauge transformations, but together they
have a value that does not.  If the perturbation changes less and less, then the values of monopoles
that tend to a nondegenerate one in square mean, up to gauge transformations, tend to its value.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.tendsto_value`
-/

open Filter Manifold MonopoleFloer
open FarTopology.InstantonClosed
open SeibergWitten (contMDiff_direction)
open scoped Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {x : MonopoleFloer.Field D.Slice}

/-- The change of the functional under a gauge transformation does not depend on the
perturbation. -/
theorem functional_change_gaugeField_sub (hx : IsSmoothField x) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) (ε : E) :
    (D.change Q ε).functional (gaugeField D.isLocalFrameOn D.field g x) -
      (D.change Q ε).functional x =
        D.functional (gaugeField D.isLocalFrameOn D.field g x) - D.functional x := by
  have h1 := D.isTame.exists_gradient.choose_spec.1 g hg x hx
  have h2 := (D.change Q ε).isTame.exists_gradient.choose_spec.1 g hg x hx
  simp only [functional]
  rw [h1]
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) rfl h2) rfl).trans ?_
  ring

/-- **The values of monopoles** of changed perturbations tend to that of a nondegenerate one. -/
theorem IsNondegenerate.tendsto_value [CompleteSpace E] (hx : D.IsNondegenerate x) {k : ℤ}
    (hk : D.HasDegree x k) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {y : ℕ → MonopoleFloer.Field D.Slice} {l : ℕ → ℤ}
    (hy : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (y n))
    (h : ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (y n) x)
    (hl : ∀ n, (D.change Q (ε n)).HasDegree (y n) (l n)) :
    Tendsto (fun n => D.value (y n) (l n)) atTop (𝓝 (D.value x k)) := by
  have he := D.isLocalFrameOn
  have hxs := hx.1.smooth
  have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hεn := hε.comp hns
  obtain ⟨φ, hφ, g, hg, h1⟩ := (isTameFamily_change (Q := Q) hεn).exists_subseq_of_isNearPair
    D.contMDiff_field D.field_ne_zero D.isTame (fun x hx => tendsto_perturbation_change hεn hx)
    (fun n => hy (ns n)) hxs fun r hr => hns.eventually (h r hr)
  have hs (n : ℕ) := isSmoothField_gaugeField (he := he) (contMDiff_direction he D.field
    D.contMDiff_field D.field_ne_zero) (hg n) (hy (ns (φ n))).smooth
  choose m hm hm' using fun n => (hl (ns (φ n))).gaugeField (hy (ns (φ n))).smooth (hg n)
  refine ⟨φ, Tendsto.congr' ?_ (((D.tendsto_functional hs hxs h1).sub_const
    (D.functional 0)).add_const (2 * Real.pi ^ 2 * k))⟩
  filter_upwards [hx.eventually_boundedFlow_eq_zero (Q := Q) (hεn.comp hφ.tendsto_atTop) hs h1]
    with n h2
  have h3 : k = m n := by
    obtain ⟨t, h3, h4⟩ := (hk.and (hm n)).exists
    have h5 := boundedFlow_add
      (compactResolvent_diracL isCliffordSystem_sliceSymbol he isFrameChange_one)
      (zeroPart_mem_symmOps hxs) (zeroPart_mem_symmOps (D := D.change Q (ε (ns (φ n)))) (hs n))
      (zeroPart_mem_symmOps (D := D.unperturbed) (x := (0, fun _ => (t : ℍ[ℝ])))
        ⟨contMDiff_const, contMDiff_const⟩)
    exact h3.symm.trans (h5.symm.trans ((congrArg₂ (· + ·) h2 h4).trans (zero_add _)))
  have h4 := functional_change_gaugeField_sub (Q := Q) (hy (ns (φ n))).smooth (hg n) (ε (ns (φ n)))
  have h5 : (D.change Q (ε (ns (φ n)))).functional (gaugeField D.isLocalFrameOn D.field (g n)
      (y (ns (φ n)))) - _ + 2 * Real.pi ^ 2 * (m n : ℝ) =
        (D.change Q (ε (ns (φ n)))).functional (y (ns (φ n))) - _ + _ := hm' n
  rw [value, h3]
  linarith

end FurtherProofs.MonopoleKnot.SliceDatum
