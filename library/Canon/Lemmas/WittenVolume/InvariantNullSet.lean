/-
Closed sets of a compact group that meet the curves of a generating family in null sets.
-/
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Null sets in compact groups from one-parameter curves

Let `Z` be a closed subset of a compact group with a right invariant probability measure, other
than the whole group, and let one-parameter curves generate the group, such that each translate of
each curve lies in `Z` or meets it in a null set of parameters.  Then `Z` is null: it is almost
everywhere invariant under every right translation, so null or dense.

## Main results

* `WittenVolume.measure_eq_zero_of_curves`
-/

open MeasureTheory Set Filter Topology

namespace WittenVolume

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  [μ.IsMulRightInvariant]

/-- A right invariant probability measure on a compact group charges nonempty open sets. -/
theorem measure_ne_zero_of_isOpen {U : Set K} (hU : IsOpen U) (hne : U.Nonempty) : μ U ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := hne
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k : K => (· * k) ⁻¹' U)
    (fun k => hU.preimage (continuous_mul_const k)) fun x _ =>
      mem_iUnion.2 ⟨x⁻¹ * u, show x * (x⁻¹ * u) ∈ U by rwa [mul_inv_cancel_left]⟩
  have h : μ univ = 0 := measure_mono_null ht <| (measure_biUnion_null_iff t.countable_toSet).2
    fun k _ => by rw [measure_preimage_mul_right, h0]
  simp at h

variable [SecondCountableTopology K]

/-- **Null sets from curves.** A closed set other than the whole group that meets the translates
of a generating family of one-parameter curves trivially or in null sets of parameters is
null. -/
theorem measure_eq_zero_of_curves {Z : Set K} (hZ : IsClosed Z) (hne : Z ≠ univ)
    (T : Set (ℝ → K)) (hcont : ∀ γ ∈ T, Continuous γ)
    (hmul : ∀ γ ∈ T, ∀ s t, γ (s + t) = γ s * γ t)
    (hgen : ∀ P : K → Prop, P 1 → (∀ a b, P a → P b → P (a * b)) →
      (∀ γ ∈ T, ∀ t, P (γ t)) → ∀ k, P k)
    (hdich : ∀ γ ∈ T, ∀ g, (∀ t, g * γ t ∈ Z) ∨ volume {t | g * γ t ∈ Z} = 0) : μ Z = 0 := by
  have hinv : ∀ k, ∀ᵐ g ∂μ, g ∈ Z → g * k ∈ Z := by
    refine hgen _ (ae_of_all _ fun g hg => by simpa using hg) (fun a b ha hb => ?_)
      fun γ hγ t => ?_
    · filter_upwards [ha, (measurePreserving_mul_right μ a).quasiMeasurePreserving.ae hb]
        with g hga hgb hg
      simpa [mul_assoc] using hgb (hga hg)
    · set Y := ⋂ t, (fun g => g * γ t) ⁻¹' Z
      have hY : MeasurableSet Y :=
        (isClosed_iInter fun t => hZ.preimage (continuous_mul_const _)).measurableSet
      have hYinv : ∀ g s, g * γ s ∈ Y → g ∈ Y := fun g s h => mem_iInter.2 fun t => by
        have := mem_iInter.1 h (-s + t)
        rwa [mem_preimage, mul_assoc, ← hmul γ hγ, add_neg_cancel_left] at this
      have hS : MeasurableSet ((fun p : K × ℝ => p.1 * γ p.2) ⁻¹' (Z \ Y)) :=
        (continuous_fst.mul ((hcont γ hγ).comp continuous_snd)).measurable
          (hZ.measurableSet.diff hY)
      have h1 : (μ.prod (volume.restrict (Icc (0 : ℝ) 1)))
          ((fun p : K × ℝ => p.1 * γ p.2) ⁻¹' (Z \ Y)) = 0 := by
        rw [Measure.prod_apply hS]
        refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun g => ?_)
        refine measure_mono_null ?_ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self
          (?_ : volume {t | g * γ t ∈ Z ∧ ∃ t, g * γ t ∉ Z} = 0))
        · refine fun s hs => ⟨hs.1, ?_⟩
          by_contra! hc
          exact hs.2 (mem_iInter.2 fun u => by
            show g * γ s * γ u ∈ Z
            rw [mul_assoc, ← hmul γ hγ]
            exact hc _)
        · rcases hdich γ hγ g with h | h
          · simp [h]
          · exact measure_mono_null (fun t ht => ht.1) h
      rw [Measure.prod_apply_symm hS] at h1
      have hA : μ (Z \ Y) = 0 := by
        simp only [← preimage_comp, Function.comp_def, measure_preimage_mul_right,
          lintegral_const, mul_eq_zero] at h1
        exact h1.resolve_right (by simp)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA] with g hg hgZ
      by_contra h
      exact hg ⟨hgZ, fun hgY => h (mem_iInter.1 hgY t)⟩
  by_contra h0
  have hS : MeasurableSet {p : K × K | p.1 ∈ Z ∧ p.1 * p.2 ∉ Z} :=
    (hZ.measurableSet.preimage measurable_fst).inter
      ((hZ.measurableSet.compl).preimage continuous_mul.measurable)
  have h1 : (μ.prod μ) {p : K × K | p.1 ∈ Z ∧ p.1 * p.2 ∉ Z} = 0 := by
    rw [Measure.prod_apply_symm hS]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun k =>
      measure_mono_null (t := {g | ¬(g ∈ Z → g * k ∈ Z)}) (fun g hg h => hg.2 (h hg.1))
        (ae_iff.1 (hinv k)))
  rw [Measure.measure_prod_null hS] at h1
  obtain ⟨g, hg, hgZ⟩ := (h1.and_frequently
    (frequently_ae_mem_iff.2 h0)).exists
  have hU : μ ((fun k => g * k) ⁻¹' Zᶜ) = 0 :=
    measure_mono_null (t := Prod.mk g ⁻¹' {p : K × K | p.1 ∈ Z ∧ p.1 * p.2 ∉ Z})
      (fun k hk => ⟨hgZ, hk⟩) hg
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem Z).1 hne
  exact measure_ne_zero_of_isOpen μ (hZ.isOpen_compl.preimage (continuous_const_mul g))
    ⟨g⁻¹ * z, by simpa using hz⟩ hU

end WittenVolume
