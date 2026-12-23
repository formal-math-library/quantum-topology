/-
Monopoles near nondegenerate ones, for small changes of the perturbation.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.ZeroLimits
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem

/-!
# Monopoles near a nondegenerate one are unique

Stationary pairs for small changes of the perturbation which tend to a nondegenerate monopole are
gauge equivalent in the end.  If the stationary pairs within some distance of a pair are gauge
transforms of a nondegenerate monopole then so it is for the changed perturbations, within each
smaller distance.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_exists_gaugeField_eq`
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.eventually_forall_isNearPair`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  {x : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x)
include hε hx

/-- **Monopoles near a nondegenerate one are unique**, for small changes of the perturbation. -/
theorem IsNondegenerate.eventually_exists_gaugeField_eq {y y' : ℕ → MonopoleFloer.Field D.Slice}
    (hy : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (y n))
    (hy' : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (y' n))
    (h : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0))
    (h' : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y' n - x)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup D.Slice,
      gaugeField D.isLocalFrameOn D.field g (y' n) = y n := by
  obtain ⟨x', -, -, -, h1⟩ := hx.exists_tendsto (Q := Q) hε
  filter_upwards [h1 id y strictMono_id hy h, h1 id y' strictMono_id hy' h'] with n ⟨g, hg, h2⟩
    ⟨g', hg', h3⟩
  have hg1 := inv_mem_gaugeGroup hg
  refine ⟨_, mul_mem_gaugeGroup hg' hg1, ?_⟩
  rw [← gaugeField_gaugeField D.field_ne_zero hg1 hg', h3, ← h2,
    gaugeField_inv_gaugeField D.field_ne_zero hg]

/-- **Stationary pairs near a pair** `x₀` are gauge transforms of the monopoles `x' n` which tend to
`x`, for small changes of the perturbation, if those of the datum are gauge transforms of `x`. -/
theorem IsNondegenerate.eventually_forall_isNearPair {x' : ℕ → MonopoleFloer.Field D.Slice}
    (hx' : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n))
    (hxx : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0))
    {x₀ : MonopoleFloer.Field D.Slice} (hx₀ : IsSmoothField x₀) {ρ ρ' : ℝ} (hρ : ρ < ρ')
    (h : ∀ y, IsStationary D.isLocalFrameOn D.field D.perturbation y →
      IsNearPair D.isLocalFrameOn D.field 0 ρ' y x₀ →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x) :
    ∀ᶠ n in atTop, ∀ y, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation y →
      IsNearPair D.isLocalFrameOn D.field 0 ρ y x₀ →
        ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x' n := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  simp only [not_forall] at h1
  choose y hy hyx hne using h1
  have hεφ := hε.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, g, hg, w, hw, hw0, hlim⟩ := (isTameFamily_change (Q := Q)
    hεφ).exists_subseq_gradient_eq_zero hu hu0 D.isTame
      (fun _ hx => tendsto_perturbation_change (Q := Q) hεφ hx) (fun n => (hy n).smooth)
        fun n => (hy n).gradient_eq_zero
  -- the limit is gauge equivalent to the given monopole
  obtain ⟨k, hk, rfl⟩ := h w ⟨hw, hw0⟩ <| by
    obtain ⟨n, h2⟩ := ((hlim 0).eventually_le_const (sub_pos.2 hρ)).exists
    exact (IsNearPair.trans hu hu0 ⟨_, hg n, h2⟩ (hyx (ψ n)) (hy (ψ n)).smooth hw hx₀).mono le_rfl
      (sub_add_cancel ρ' ρ).le
  have h2 (n : ℕ) := mul_mem_gaugeGroup (hg n) hk
  obtain ⟨n, l, hl, h3⟩ := (hx.eventually_exists_gaugeField_eq (Q := Q)
    (hεφ.comp hψ.tendsto_atTop) (fun n => hx' (φ (ψ n)))
    (fun n => (hy (ψ n)).gaugeField (D.change Q _).isTame hu0 hn (h2 n))
    (fun m => (hxx m).comp (hφ.comp hψ).tendsto_atTop) fun m => by
      have h3 := tendsto_fieldNorm_gaugeField (he := D.isLocalFrameOn) hu hu0 hk
        (fun n => isSmoothField_gaugeField hn (hg n) (hy (ψ n)).smooth) hw m (hlim m)
      simpa only [gaugeField_gaugeField hu0 hk (hg _)] using h3).exists
  refine hne (ψ n) ⟨_, mul_mem_gaugeGroup (h2 n) hl, ?_⟩
  rw [← gaugeField_gaugeField hu0 hl (h2 n), h3]

end FurtherProofs.MonopoleKnot.SliceDatum
