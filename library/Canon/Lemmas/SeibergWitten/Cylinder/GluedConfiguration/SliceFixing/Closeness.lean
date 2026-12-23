/-
Monopoles near an approximate monopole move into its slice, uniformly along long necks.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.SliceFixing
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.UniformBound
import Canon.Lemmas.SeibergWitten.GaugeGroup.SmoothConjugation
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# Moving nearby monopoles into slices

A monopole of a smooth perturbation has, for every length of the neck, a spinor with one bound
almost everywhere: it is gauge equivalent to a smooth solution and gauge transformations preserve
the norm of the spinor.  With this bound, monopoles close in `L²_1` to approximate monopoles with
uniformly invertible linearisations can be moved into their slices.

## Main results

* `SeibergWitten.Cylinder.forall_exists_eventually_isInSlice`: nearby monopoles in the slices.
* `SeibergWitten.Cylinder.IsCollar.exists_norm_spinor_le`: one bound on all stretched manifolds.
* `SeibergWitten.Cylinder.IsGlued.ae_norm_spinor_le`: the bound at glued configurations.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- **Nearby monopoles move into the slices**, uniformly along the family. -/
theorem forall_exists_eventually_isInSlice [ConnectedSpace M] (hE : finrank ℝ E = 3)
    {α ι : Type*} [Finite ι] {l : Filter α}
    {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
    {u : α → (x : M) → TangentSpace I x}
    (hu : ∀ n, ContMDiff I I.tangent ∞ (fun x => (⟨x, u n x⟩ : TangentBundle I M)) ∧
      ∀ x, u n x ≠ 0)
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c : ∀ n, ι → Configuration (he n)}
    {c₀ B : ℝ} (hc₀ : 0 ≤ c₀)
    (hinv : ∀ i, ∀ᶠ n in l,
      ∀ T : ↥(frameSobolevJets V₈ (he n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e n)),
        (∀ J, T J =ᵐ[frameVolume (e n)] fun y => tripleEquiv
          (linearizationSymbol (he n) (u n) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y))) →
        Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖)
    (hres : ∀ i, Tendsto (fun n => eLpNorm (fun y => seibergWittenAt (he n) (u n) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n))) l (𝓝 0))
    (hcB : ∀ᶠ n in l, ∀ i, ∀ᵐ x ∂frameVolume (e n), ‖((c n i).1 x).1.1‖ ≤ B)
    (hmB : ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m →
      ∀ᵐ x ∂frameVolume (e n), ‖(m.1 x).1.1‖ ≤ B) :
    ∀ r > 0, ∃ ε > 0, ∀ᶠ n in l, ∀ i m, IsMonopole (he n) (u n) (η n) m →
      ‖m - c n i‖ ≤ ε → ∃ h, ‖h‖ ≤ r ∧ IsInSlice (he n) (u n) (c n i) h ∧
        GaugeEquivalent (he n) (u n) m (c n i + h) := by
  intro r hr
  have hK := residualConstant_nonneg
  set C := c₀ * ‖pairToTripleSpace‖ * (1 + 8 * residualConstant * max B 0)
  have hC : 0 ≤ C := by positivity
  set δ := r / (C + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  have hres' : ∀ᶠ n in l, ∀ i, eLpNorm (fun y => seibergWittenAt (he n) (u n) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n)) ≤ ENNReal.ofReal δ :=
    eventually_all.2 fun i => (hres i).eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hδ))
  filter_upwards [hres', hcB, hmB, eventually_all.2 hinv] with n hρ hc hb hT i m hm hnear
  have h4 := memLp_four_fst hE (he n) (c n i)
  set T := linearizationL hE (he n) (hu n) h4.toLp
  have hTJ : ∀ J, T J =ᵐ[frameVolume (e n)] fun y => tripleEquiv
      (linearizationSymbol (he n) (u n) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y)) := fun J => by
    filter_upwards [coeFn_linearizationL hE (he n) (hu n) h4.toLp J, h4.coeFn_toLp] with y h1 h2
    rw [h1, h2]
  have hε : ‖jetValue (he n) C₇ (m - c n i)‖ ≤ δ := by
    refine le_trans (Lp.norm_le_norm_of_ae_le ?_) hnear
    filter_upwards [coeFn_jetValue (he n) (m - c n i)] with x hx
    rw [hx]
    exact norm_fst_le _
  obtain ⟨h, hh, hs, hg⟩ := exists_isInSlice_near hE (hu n) hTJ hc₀ (hT i T hTJ).2
    (le_max_right B 0) hδ.le hm ((hb m hm).mono fun x hx => hx.trans (le_max_left _ _))
    ((hc i).mono fun x hx => hx.trans (le_max_left _ _)) (hρ i) hε
  refine ⟨h, hh.trans ?_, hs, hg⟩
  calc c₀ * (‖pairToTripleSpace‖ * (δ + 8 * residualConstant * max B 0 * δ)) = C * δ := by ring
    _ ≤ (C + 1) * δ := by nlinarith
    _ = r := mul_div_cancel₀ _ (by positivity)

/-- **One bound on the spinors of the monopoles of all stretched manifolds.** -/
theorem IsCollar.exists_norm_spinor_le [ConnectedSpace M] (hE : finrank ℝ E = 3)
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ} (hU : IsCollar he u U τ)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ → ℝ) (hρ : IsNeckProfile ρ)
        (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞
        fun x => η x ![stretchFrame U τ ρ e i x, stretchFrame U τ ρ e j x]) →
      (∀ x, ∑ k, η x ![stretchFrame U τ ρ e (k + 1) x, stretchFrame U τ ρ e (k + 2) x] ^ 2 ≤ B) →
      ∀ m : Configuration (hU.isLocalFrameOn_stretchFrame hρ),
        IsMonopole (hU.isLocalFrameOn_stretchFrame hρ) u η m →
        ∀ᵐ x ∂frameVolume (stretchFrame U τ ρ e), ‖(m.1 x).1.1‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := hU.exists_uniform_bound (contMDiff_direction he u hu.1 hu.2)
    (fun x => direction_sq_add_sq_add_sq he u (hu.2 x)) B
  refine ⟨√C, C.sqrt_nonneg, fun ρ hρ η hη hηB m hm => ?_⟩
  obtain ⟨f, m', hf, heq, hfm, hg⟩ := exists_smooth_gaugeEquivalent hE hu hη hm
  filter_upwards [ae_norm_spinor_eq_of_gaugeEquivalent hg, hfm] with x h1 h2
  rw [← h1, h2]
  exact Real.le_sqrt_of_sq_le ((hbound ρ hρ η hηB f hf heq).1 x)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]

omit [T2Space M] in
/-- **The spinor of a glued configuration is bounded by those of its parts.** -/
theorem IsGlued.ae_norm_spinor_le
    {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
    {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
    {u : (x : M) → TangentSpace I x} {u' : (x : N) → TangentSpace I x}
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {η' : (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ} {S : Set N}
    (hG : IsGlueing he he' u u' η η' j δ χ χ' S) {R : Configuration he} {d : Configuration he'}
    {c : Configuration he} (hc : IsGlued j χ' R d c) {B B' : ℝ} (hB' : 0 ≤ B')
    (hR : ∀ᵐ y ∂frameVolume e, ‖(R.1 y).1.1‖ ≤ B)
    (hd : ∀ᵐ x ∂frameVolume e', ‖(d.1 x).1.1‖ ≤ B') :
    ∀ᵐ y ∂frameVolume e, ‖(c.1 y).1.1‖ ≤ B + B' := by
  have hj := Manifold.IsFrameIdentification.symm hG.identification
  have hmap := hj.map_restrict
  simp only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target] at hmap
  have hd' : ∀ᵐ y ∂frameVolume e, y ∈ j.target → ‖(d.1 (j.symm y)).1.1‖ ≤ B' := by
    have h1 : ∀ᵐ x ∂((frameVolume e).restrict j.target).map j.symm, ‖(d.1 x).1.1‖ ≤ B' := by
      rw [hmap]
      exact ae_restrict_of_ae hd
    exact (ae_restrict_iff' j.open_target.measurableSet).1 (ae_of_ae_map (hj.aemeasurable _) h1)
  filter_upwards [hc, hR, hd'] with y h1 h2 h3
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add h2 ?_)
  by_cases hy : y ∈ j.target
  · simp only [Prod.smul_fst, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hG.cutoff.abs_le y)).trans (h3 hy)
  · simp [hG.cutoff.eq_zero' hy, hB']

end SeibergWitten.Cylinder
