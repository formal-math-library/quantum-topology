/-
Periods of closed forms on singular chains of a manifold determined by periods.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Engine

/-!
# The de Rham theorem on chains

When the whole manifold is determined by periods relative to `R`, every singular relative cycle is
homologous to a smooth one, a smooth relative cycle which bounds does so smoothly, a closed form
has its periods given by a linear function on all singular chains which vanishes on boundaries and
on the chains in `R`, every such function gives the periods of a closed form, and a closed form
with zero periods is exact.

## Main results

* `Manifold.DeRhamPeriods.IsPeriodDetermined.exists_relCycle_eq_add`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.mem_relBoundaries_of_eq`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.exists_periodFunctional`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.exists_cocycle_periods`
* `Manifold.DeRhamPeriods.IsPeriodDetermined.mem_coboundariesOn_univ`
-/

open Set SingularSubdivision Finsupp
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace Manifold.DeRhamPeriods.IsPeriodDetermined

open LocalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ)} {R : Set M} {q : ℕ}

/-- The chains in the whole manifold are all chains. -/
theorem mem_chainsIn_univ (c : SChain M q) : c ∈ chainsIn (univ : Set M) q :=
  fun _ _ => subset_univ _

variable (h : IsPeriodDetermined P R (univ : Set M))
include h

/-- A chain with boundary smooth relative to `R` is homologous to one smooth relative to `R`. -/
theorem exists_sbdry_add_mem {c : SChain M (q + 1)}
    (hc : sbdry M q c ∈ relSmoothChains I R q) :
    ∃ w, c + sbdry M (q + 1) w ∈ relSmoothChains I R (q + 1) := by
  obtain ⟨W, -, hW, -, hs⟩ := h.exists_smoothing univ isOpen_univ subset_rfl
  obtain ⟨w, -, hw⟩ := hs q c
    ⟨chainsIn_mono hW (mem_chainsIn_univ c), fun _ _ => mem_univ _⟩ hc
  exact ⟨w, hw⟩

/-- **Every relative cycle is homologous to a smooth one.** -/
theorem exists_relCycle_eq_add {z : SChain M q} (hz : IsRelCycle R q z) :
    ∃ a ∈ relCycles I R univ q, ∃ w, ∃ r ∈ chainsIn R q, z = a + sbdry M q w + r := by
  obtain ⟨a, ha, w, -, r, hr, -, e⟩ :=
    h.exists_smoothing.exists_relCycle_eq_add isAffineStable_univ hz fun _ _ => mem_univ _
  exact ⟨a, ha, w, r, hr, e⟩

/-- **A smooth relative cycle which bounds relative to `R` does so smoothly.** -/
theorem mem_relBoundaries_of_eq {z : SChain M q} (hz : z ∈ relCycles I R univ q)
    {w : SChain M (q + 1)} {r : SChain M q} (hr : r ∈ chainsIn R q)
    (e : z = sbdry M q w + r) : z ∈ relBoundaries I R univ q := by
  have hzs := (relCycles_le_smoothIn hz).1
  obtain ⟨v, hv⟩ := h.exists_sbdry_add_mem (c := w) (by
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem (smoothChains_le R hzs) (chainsIn_le_relSmoothChains R hr))
  rw [relSmoothChains_eq] at hv
  obtain ⟨a, ha, r', hr', e'⟩ := Submodule.mem_sup.1 hv
  have hd : sbdry M q a + sbdry M q r' = sbdry M q w := by
    rw [← map_add, e', map_add, sbdry_sbdry, add_zero]
  have hzr : z = sbdry M q a + (sbdry M q r' + r) := by rw [e, ← hd, add_assoc]
  rw [hzr]
  refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨ha, mem_chainsIn_univ a⟩) ?_
  refine ⟨?_, ?_⟩
  · rw [eq_sub_of_add_eq' hzr.symm]
    exact sub_mem hzs (sbdry_mem_smoothChains ha)
  · rw [univ_inter]
    exact add_mem (sbdry_mem_chainsIn hr') hr

/-- A closed form with zero periods is exact. -/
theorem mem_coboundariesOn_univ {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P univ q)
    (h0 : ∀ z ∈ relCycles I R univ q, schainIntegral I η z = 0) :
    η ∈ coboundariesOn P univ q := by
  obtain ⟨W, -, hW, -, he⟩ := h.exists_primitive q univ isOpen_univ subset_rfl η hη h0
  rwa [univ_subset_iff.1 hW] at he

/-- **A function on chains which vanishes on boundaries and on the chains in `R` gives the
periods of a closed form.** -/
theorem exists_cocycle_periods (c : SChain M q →ₗ[ℤ] ℝ) (hb : ∀ w, c (sbdry M q w) = 0)
    (hR : ∀ r ∈ chainsIn R q, c r = 0) :
    ∃ η ∈ cocyclesOn P univ q, ∀ z ∈ relCycles I R univ q, schainIntegral I η z = c z := by
  obtain ⟨W, -, hW, -, η, hη, he⟩ := h.exists_form q univ isOpen_univ subset_rfl c fun z hz => by
    obtain ⟨_, ⟨a, -, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add, hb, hR r (chainsIn_mono inter_subset_right hr.2), add_zero]
  rw [univ_subset_iff.1 hW] at hη he
  exact ⟨η, hη, he⟩

/-- **The periods of a closed form extend to all singular chains.** -/
theorem exists_periodFunctional [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (hvan : IntegralVanishesOn P R) {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : η ∈ cocyclesOn P univ q) :
    ∃ c : SChain M q →ₗ[ℤ] ℝ, (∀ w, c (sbdry M q w) = 0) ∧ (∀ r ∈ chainsIn R q, c r = 0) ∧
      ∀ z ∈ relCycles I R univ q, c z = schainIntegral I η z := by
  let pz : relCycles I R univ q × SChain M (q + 1) × chainsIn R q →ₗ[ℤ] SChain M q :=
    (relCycles I R univ q).subtype ∘ₗ LinearMap.fst ℤ _ _
  let pw : relCycles I R univ q × SChain M (q + 1) × chainsIn R q →ₗ[ℤ] SChain M q :=
    sbdry M q ∘ₗ LinearMap.fst ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _
  let pr : relCycles I R univ q × SChain M (q + 1) × chainsIn R q →ₗ[ℤ] SChain M q :=
    (chainsIn R q).subtype ∘ₗ LinearMap.snd ℤ _ _ ∘ₗ LinearMap.snd ℤ _ _
  obtain ⟨c, hc⟩ := AlgebraicTopology.exists_linearMap_comp_eq_of_ker_le
    (Module.Baer.of_divisible ℝ) (pz + pw + pr) (schainIntegral I η ∘ₗ pz)
    fun ⟨⟨z, hz⟩, w, ⟨r, hr⟩⟩ hker => by
      have e : z = sbdry M q (-w) + -r := by
        have e' : z + sbdry M q w + r = 0 := hker
        rw [map_neg]
        linear_combination (norm := abel) e'
      exact schainIntegral_eq_zero_of_mem_relBoundaries hvan isOpen_univ hη
        (h.mem_relBoundaries_of_eq hz (neg_mem hr) e)
  have hc' : ∀ z ∈ relCycles I R univ q, ∀ (w : SChain M (q + 1)), ∀ r ∈ chainsIn R q,
      c (z + sbdry M q w + r) = schainIntegral I η z :=
    fun z hz w r hr => LinearMap.congr_fun hc (⟨z, hz⟩, w, ⟨r, hr⟩)
  refine ⟨c, fun w => ?_, fun r hr => ?_, fun z hz => ?_⟩
  · simpa using hc' 0 (zero_mem _) w 0 (zero_mem _)
  · simpa using hc' 0 (zero_mem _) 0 r hr
  · simpa using hc' z hz 0 0 (zero_mem _)

end Manifold.DeRhamPeriods.IsPeriodDetermined
