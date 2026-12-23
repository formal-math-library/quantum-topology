/-
Trajectories of small perturbations near a nondegenerate monopole come to rest.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Monopoles
import Canon.Lemmas.MonopoleFloer.Stable.NearSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearEnergy

/-!
# Trajectories near a nondegenerate monopole

The stationary pairs of small perturbations near a nondegenerate monopole, in square mean, are
nondegenerate.  So trajectories of these perturbations on half-lines that stay near the monopole
have limits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.exists_eventually_isMorseAt`: the
  stationary pairs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.exists_forall_tendsToField`: **the
  trajectories converge**.
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MonopoleFloer Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {x : MonopoleFloer.Field D.Slice}

/-- **Stationary pairs of small perturbations** near a nondegenerate monopole are nondegenerate. -/
theorem IsNondegenerate.exists_eventually_isMorseAt (hx : D.IsNondegenerate x)
    (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ ρ > 0, ∀ᶠ n in atTop, ∀ y,
      IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation y →
      IsNearPair D.isLocalFrameOn D.field 0 ρ y x →
      IsMorseAt D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation y := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨ρ, hρ, h1⟩ := (IsMonopole.isMorseAt hu hu0 D.isTame hx.1 hx.2).exists_forall_isNearPair
    hu hu0 D.isTame hx.1.smooth
  obtain ⟨x', -, -, hN, huniq⟩ := IsNondegenerate.exists_tendsto (Q := Q) hε hx
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at h2
  choose y hy hyx hne using h2
  have hεφ := hε.comp hφ.tendsto_atTop
  obtain ⟨ψ, hψ, g, hg, w, hw, hw0, hlim⟩ := (isTameFamily_change (Q := Q)
    hεφ).exists_subseq_gradient_eq_zero hu hu0 D.isTame
      (fun x hx => tendsto_perturbation_change hεφ hx) (fun n => (hy n).smooth)
        fun n => (hy n).gradient_eq_zero
  have hgs (n : ℕ) := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hg n) (hy (ψ n)).smooth
  obtain ⟨f, hf, rfl⟩ := h1 w ⟨hw, hw0⟩ <| by
    obtain ⟨n, h3⟩ := ((hlim 0).eventually_le_const (half_pos hρ)).exists
    exact (IsNearPair.trans hu hu0 ⟨_, hg n, h3⟩ (hyx (ψ n)) (hy (ψ n)).smooth hw
      hx.1.smooth).mono le_rfl (add_halves ρ).le
  -- so they are transforms of the nondegenerate ones
  have hgf (n : ℕ) := mul_mem_gaugeGroup (hg n) hf
  obtain ⟨n, ⟨k, hk, h3⟩, h4⟩ := ((huniq (φ ∘ ψ) _ (hφ.comp hψ) (fun n => IsStationary.gaugeField
    (D.change Q (ε (φ (ψ n)))).isTame hu0 hn (hgf n) (hy _)) fun k =>
      (tendsto_fieldNorm_gaugeField (he := D.isLocalFrameOn) hu hu0 hf hgs hw k (hlim k)).congr
        fun n => by rw [gaugeField_gaugeField hu0 hf (hg n)]).and
          ((hφ.comp hψ).tendsto_atTop.eventually hN)).exists
  have h5 := mul_mem_gaugeGroup (hgf n) hk
  have ht := (D.change Q (ε (φ (ψ n)))).isTame
  refine hne (ψ n) ?_
  rw [gaugeField_gaugeField hu0 hk (hgf n)] at h3
  rw [← gaugeField_inv_gaugeField (he := D.isLocalFrameOn) hu0 h5 (y (ψ n)), h3]
  exact (IsMonopole.isMorseAt hu hu0 ht h4.1 h4.2).gaugeField hu hu0 ht (inv_mem_gaugeGroup h5)

/-- **Trajectories of small perturbations** on half-lines that stay near a nondegenerate monopole
have limits. -/
theorem IsNondegenerate.exists_forall_tendsToField (hx : D.IsNondegenerate x)
    (Q : TameFamily D.isLocalFrameOn D.field E) {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0)) {σ : ℝ}
    {l : Filter ℝ} (hσ : σ = -1 ∧ l = atBot ∨ σ = 1 ∧ l = atTop) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ (S : ℝ) (z : ℝ → MonopoleFloer.Field D.Slice), IsFlowOn
        D.isLocalFrameOn D.field (fun _ => (D.change Q (ε n)).perturbation) {t | S ≤ σ * t} z →
      (∀ t, S ≤ σ * t → IsNearPair D.isLocalFrameOn D.field 0 r (z t) x) →
      ∃ y, IsSmoothField y ∧ TendsToField D.frame l z y := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  obtain ⟨ρ, hρ, h1⟩ := hx.exists_eventually_isMorseAt Q hε
  obtain ⟨r, hr, h2⟩ := D.exists_forall_integral_le_of_isNearPair hx.1.smooth
  refine ⟨min r (ρ / 2), lt_min hr (half_pos hρ), h1.mono fun n h1 S z hz hzx => ?_⟩
  have ht := (D.change Q (ε n)).isTame
  have hσ' : σ * σ = 1 := by
    rcases hσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hM : IsMorse D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation
      (nearPairs D.isLocalFrameOn D.field (fun _ : Unit => x) (ρ / 2)) :=
    ⟨isRegion_nearPairs hu hu0 (fun _ => hx.1.smooth) _, fun y hy hy0 =>
      h1 y hy0 (hy ρ (half_lt_self hρ)).choose_spec⟩
  obtain ⟨E, hE⟩ := h2 _ ht σ S z hσ' hz fun t ht => (hzx t ht).mono le_rfl (min_le_left _ _)
  obtain ⟨δ, -, h3⟩ := hM.exists_tendsToField_mul hu hu0 ht
  obtain ⟨y, hy, hzy, -⟩ := h3 σ z S E hσ' fun a b hab ha hb => by
    have h4 : Icc a b ⊆ {t | S ≤ σ * t} :=
      (convex_halfSpace_ge (IsLinearMap.isLinearMap_smul σ) S).ordConnected.out ha hb
    exact ⟨⟨hz.mono h4, fun t ht ρ' hρ' => ⟨(), (hzx t (h4 ht)).mono le_rfl
      ((min_le_right _ _).trans hρ'.le)⟩⟩, hE a b hab ha hb⟩
  refine ⟨y, hy.smooth, ?_⟩
  rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using hzy.comp tendsto_neg_atBot_atTop
  · simpa using hzy

end FurtherProofs.MonopoleKnot.SliceDatum
