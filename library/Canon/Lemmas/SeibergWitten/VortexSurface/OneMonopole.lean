/-
Monopoles of small perturbations near a nondegenerate one.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.NearLimits

/-!
# One monopole near a nondegenerate one

Monopoles of small perturbations that are near a monopole in square mean are near it in all norms
after gauge transformations, by the compactness of the set of monopoles.  If it is nondegenerate,
there is therefore only one of them, up to gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_gaugeField_eq_of_isNearPair`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MonopoleFloer Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : MonopoleFloer.Field D.Slice}

/-- **There is only one monopole** of small perturbations near a nondegenerate one, up to gauge
transformations. -/
theorem IsNondegenerate.eventually_gaugeField_eq_of_isNearPair (hx : D.IsNondegenerate x)
    (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
    {x' : Fin 2 → ℕ → MonopoleFloer.Field D.Slice}
    (hx' : ∀ i n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' i n))
    (h : ∀ i, ∀ r > 0, ∀ᶠ n in atTop, IsNearPair D.isLocalFrameOn D.field 0 r (x' i n) x) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g (x' 0 n) = x' 1 n := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨y, -, -, -, huniq⟩ := IsNondegenerate.exists_tendsto (Q := Q) hε hx
  have key (i : Fin 2) : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g (x' i n) = y n := by
    by_contra hcon
    obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have hεφ := hε.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, g, hg, hlim⟩ := (isTameFamily_change (Q := Q) hεφ).exists_subseq_of_isNearPair
      hu hu0 D.isTame (fun x hx => tendsto_perturbation_change hεφ hx)
        (fun n => hx' i (φ n)) hx.1.smooth
          fun r hr => hφ.tendsto_atTop.eventually (h i r hr)
    obtain ⟨n, k, hk, h2⟩ := (huniq (φ ∘ ψ) _ (hφ.comp hψ) (fun n =>
      IsStationary.gaugeField (D.change Q (ε (φ (ψ n)))).isTame hu0 hn (hg n) (hx' i _)) hlim).exists
    refine h1 (ψ n) ⟨_, mul_mem_gaugeGroup (hg n) hk, ?_⟩
    rw [← gaugeField_gaugeField hu0 hk (hg n), h2]
    rfl
  filter_upwards [key 0, key 1] with n ⟨g, hg, h1⟩ ⟨k, hk, h2⟩
  refine ⟨_, mul_mem_gaugeGroup hg (inv_mem_gaugeGroup hk), ?_⟩
  rw [← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hk) hg, h1, ← h2,
    gaugeField_inv_gaugeField hu0 hk]

end FurtherProofs.MonopoleKnot.SliceDatum
