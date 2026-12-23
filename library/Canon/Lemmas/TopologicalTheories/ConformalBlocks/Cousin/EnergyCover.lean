/-
The energy of a form bounded through a finite cover.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Energy
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Mathlib.Topology.UrysohnsLemma

/-!
# The energy through a cover

When compact sets in finitely many charts cover a compact surface, the energy of a form is at most
the sum of the integrals of its squared coefficients over slightly larger compact sets.

## Main results

* `FarTopology.ConformalBlocks.formEnergy_le_sum_setIntegral`: the bound.
-/

noncomputable section

open Complex MeasureTheory Set Filter Metric RiemannSurface StableMappingClass.Moduli
open scoped Topology ContDiff

namespace FarTopology.ConformalBlocks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **The energy through a cover**: compact sets `K i` of the charts `e i` cover the surface, and
each is sent into an open subset of the compact set `S i` of the target. -/
theorem formEnergy_le_sum_setIntegral {τ : atlas ℂ X → ℂ → ℂ} (hτ : τ ∈ zeroOneForms X)
    {ι : Type*} [Fintype ι] {e : ι → atlas ℂ X} {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hKe : ∀ i, K i ⊆ (e i).1.source) (hcov : ∀ y, ∃ i, y ∈ K i) {U S : ι → Set ℂ}
    (hU : ∀ i, IsOpen (U i)) (hKU : ∀ i, (e i).1 '' K i ⊆ U i) (hUS : ∀ i, U i ⊆ S i)
    (hS : ∀ i, IsCompact (S i)) (hSt : ∀ i, S i ⊆ (e i).1.target) :
    formEnergy τ ≤ ∑ i, ∫ z in S i, normSq (τ (e i) z) := by
  classical
  have hex : ∀ i, ∃ f : C(X, ℝ), EqOn f 0 ((e i).1.source ∩ (e i).1 ⁻¹' U i)ᶜ ∧
      EqOn f 1 (K i) ∧ ∀ y, f y ∈ Icc (0 : ℝ) 1 := fun i =>
    exists_continuous_zero_one_of_isClosed
      ((e i).1.isOpen_inter_preimage (hU i)).isClosed_compl (hK i).isClosed
      (disjoint_left.2 fun y hy hyK => hy ⟨hKe i hyK, hKU i (mem_image_of_mem _ hyK)⟩)
  choose f hf0 hf1 hf01 using hex
  set T : ι → Set X := fun i => (e i).1.symm '' S i with hT
  have hTc : ∀ i, IsCompact (T i) := fun i =>
    (hS i).image_of_continuousOn ((e i).1.continuousOn_symm.mono (hSt i))
  have hTe : ∀ i, T i ⊆ (e i).1.source := fun i => by
    rintro _ ⟨z, hz, rfl⟩
    exact (e i).1.map_target (hSt i hz)
  have hout : ∀ i, ∀ y ∉ T i, f i y = 0 := fun i y hy => hf0 i fun h =>
    hy ⟨_, hUS i h.2, (e i).1.left_inv h.1⟩
  set d : ι → atlas ℂ X → ℂ → ℂ := fun i e' z => ((f i (e'.1.symm z) * normSq (τ e' z) : ℝ) : ℂ)
    with hd
  have hdD : ∀ i, IsDensity (d i) := fun i e' e'' => by
    have h1 := isDensity_normSq_of_mem hτ e' e''
    refine ⟨(continuous_ofReal.comp_continuousOn (((f i).continuous.comp_continuousOn
      e'.1.continuousOn_symm).mul (continuous_normSq.comp_continuousOn
        (hτ e' e'').1.continuousOn))).locallyIntegrableOn e'.1.open_target.measurableSet,
      fun z hz => ?_⟩
    simp only [hd, symm_transition e' e'' hz, ofReal_mul, h1.2 z hz]
    ring
  have hsum : IsDensity fun e' z => ((∑ i, f i (e'.1.symm z) * normSq (τ e' z) : ℝ) : ℂ) :=
    fun e' e'' => by
      refine ⟨(continuous_ofReal.comp_continuousOn (continuousOn_finsetSum _ fun i _ =>
        ((f i).continuous.comp_continuousOn e'.1.continuousOn_symm).mul
          (continuous_normSq.comp_continuousOn (hτ e' e'').1.continuousOn))).locallyIntegrableOn
            e'.1.open_target.measurableSet, fun z hz => ?_⟩
      simp only [ofReal_sum]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (hdD i e' e'').2 z hz
  have hle := integralForm_re_mono (d := fun e' z => normSq (τ e' z))
    (d' := fun e' z => ∑ i, f i (e'.1.symm z) * normSq (τ e' z)) (isDensity_normSq_of_mem hτ) hsum
    fun e' z _ => by
      obtain ⟨i, hi⟩ := hcov (e'.1.symm z)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => f i (e'.1.symm z) * normSq (τ e' z))
        (fun j _ => mul_nonneg (hf01 j _).1 (normSq_nonneg _)) (Finset.mem_univ i))
      simp [hf1 i hi]
  refine hle.trans ?_
  have heq : (fun e' z => ((∑ i, f i (e'.1.symm z) * normSq (τ e' z) : ℝ) : ℂ)) =
      fun e' z => ∑ i, d i e' z := by
    funext e' z
    simp [hd, ofReal_sum]
  rw [heq, integralForm_sum _ fun i _ => hdD i, re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integralForm_eq_setIntegral (hdD i) (e i) (hTc i) (hTe i)
    fun e' z _ hz => by simp [hd, hout i _ hz]]
  simp only [hd]
  rw [integral_complex_ofReal, ofReal_re]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (e i).1.open_target.measurableSet
    (hSt i) fun z hz => ?_).trans_le ?_
  · rw [hout i _ fun h => hz.2 ?_, zero_mul]
    obtain ⟨w, hw, hwz⟩ := h
    exact (e i).1.symm.injOn (hSt i hw) hz.1 hwz ▸ hw
  · have hc : ContinuousOn (fun z => normSq (τ (e i) z)) (S i) :=
      continuous_normSq.comp_continuousOn ((hτ (e i) (e i)).1.continuousOn.mono (hSt i))
    refine setIntegral_mono_on ((((f i).continuous.comp_continuousOn
      ((e i).1.continuousOn_symm.mono (hSt i))).mul hc).integrableOn_compact (hS i))
      (hc.integrableOn_compact (hS i)) (hS i).measurableSet fun z _ => ?_
    exact mul_le_of_le_one_left (normSq_nonneg _) (hf01 i _).2

end FarTopology.ConformalBlocks

end
