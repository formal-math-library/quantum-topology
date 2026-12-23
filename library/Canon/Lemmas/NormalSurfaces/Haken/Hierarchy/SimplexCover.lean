/-
Linear images of a simplex that cover it because their determinants add up to one.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Covering a simplex by volume

Linear maps of the space of weights that carry the standard simplex into itself carry the solid
simplex of weights of sum at most one into itself, and scale its volume by the absolute values of
their determinants.  When these add up to one and any two of the images overlap in a proper
subspace only, the images fill the solid simplex, so the images of the standard simplex cover it.

## Main results

* `NormalSurfaces.Haken.exists_preimage_of_sum_abs_det_eq_one`.
-/

open Set MeasureTheory

namespace NormalSurfaces.Haken

variable {κ : Type*} [Fintype κ]

/-- The weights of sum at most one. -/
def solidSimplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) := {y | (∀ b, 0 ≤ y b) ∧ ∑ b, y b ≤ 1}

/-- The solid simplex is convex. -/
theorem convex_solidSimplex : Convex ℝ (solidSimplex κ) := by
  intro x hx y hy r s hr hs hrs
  refine ⟨fun b => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hr (hx.1 b)) (mul_nonneg hs (hy.1 b))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [hx.2, hy.2, mul_le_mul_of_nonneg_left hx.2 hr, mul_le_mul_of_nonneg_left hy.2 hs]

/-- The solid simplex is compact. -/
theorem isCompact_solidSimplex : IsCompact (solidSimplex κ) := by
  have e : solidSimplex κ = (⋂ b, {y : κ → ℝ | 0 ≤ y b}) ∩ {y | ∑ b, y b ≤ 1} := by
    ext y
    simp [solidSimplex]
  have hcl : IsClosed (solidSimplex κ) := e ▸ (isClosed_iInter fun b =>
    isClosed_le continuous_const (continuous_apply b)).inter
      (isClosed_le (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)
  exact (isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun y hy b _ => ⟨hy.1 b,
      (Finset.single_le_sum (fun c _ => hy.1 c) (Finset.mem_univ b)).trans hy.2⟩

/-- The solid simplex has inner points. -/
theorem nonempty_interior_solidSimplex : (interior (solidSimplex κ)).Nonempty := by
  set O : Set (κ → ℝ) := (⋂ b, {y | 0 < y b}) ∩ {y | ∑ b, y b < 1}
  have hopen : IsOpen O := (isOpen_iInter_of_finite fun b => isOpen_lt continuous_const
    (continuous_apply b)).inter
      (isOpen_lt (continuous_finsetSum _ fun b _ => continuous_apply b) continuous_const)
  have hsub : O ⊆ solidSimplex κ := fun y hy =>
    ⟨fun b => le_of_lt (show (0 : ℝ) < y b from mem_iInter.1 hy.1 b),
      le_of_lt (show ∑ b, y b < 1 from hy.2)⟩
  refine ⟨fun _ => 1 / ((Fintype.card κ : ℝ) + 1), interior_maximal hsub hopen
    ⟨mem_iInter.2 fun b => show (0 : ℝ) < _ by positivity, show ∑ _b : κ, _ < (1 : ℝ) from ?_⟩⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_lt_one (by positivity)]
  linarith

/-- A map that keeps the standard simplex keeps the solid one. -/
theorem mapsTo_solidSimplex {f : (κ → ℝ) →ₗ[ℝ] κ → ℝ}
    (hf : MapsTo f (stdSimplex ℝ κ) (stdSimplex ℝ κ)) :
    MapsTo f (solidSimplex κ) (solidSimplex κ) := by
  intro y hy
  rcases eq_or_ne (∑ b, y b) 0 with h0 | h0
  · have : y = 0 := funext fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hy.1 c).1 h0 b (Finset.mem_univ b)
    rw [this, map_zero]
    exact ⟨fun _ => le_rfl, by simp⟩
  · set r := ∑ b, y b
    have hr : 0 < r := lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hy.1 c) (Ne.symm h0)
    have hu : r⁻¹ • y ∈ stdSimplex ℝ κ := ⟨fun b => mul_nonneg (inv_nonneg.2 hr.le) (hy.1 b), by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ h0⟩
    obtain ⟨hpos, hsum⟩ := hf hu
    rw [← smul_inv_smul₀ h0 y, map_smul]
    refine ⟨fun b => mul_nonneg hr.le (hpos b), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hsum, mul_one]
    exact hy.2

/-- **Images whose determinants add up to one, overlapping in proper subspaces only, cover.** -/
theorem exists_preimage_of_sum_abs_det_eq_one {ι : Type*} [Fintype ι]
    (f : ι → (κ → ℝ) →ₗ[ℝ] κ → ℝ) (hmap : ∀ i, MapsTo (f i) (stdSimplex ℝ κ) (stdSimplex ℝ κ))
    (hdet : ∑ i, |LinearMap.det (f i)| = 1)
    (hover : ∀ i k, i ≠ k → ∃ s : Submodule ℝ (κ → ℝ), s ≠ ⊤ ∧
      f i '' solidSimplex κ ∩ f k '' solidSimplex κ ⊆ s)
    {z : κ → ℝ} (hz : z ∈ stdSimplex ℝ κ) :
    ∃ i, ∃ u ∈ stdSimplex ℝ κ, f i u = z := by
  classical
  set C := solidSimplex κ
  set μ : Measure (κ → ℝ) := volume
  set U := ⋃ i, f i '' C
  have hcpt : ∀ i, IsCompact (f i '' C) := fun i =>
    isCompact_solidSimplex.image (f i).continuous_of_finiteDimensional
  have hUC : U ⊆ C := iUnion_subset fun i => (mapsTo_solidSimplex (hmap i)).image_subset
  have hU : μ U = μ C := by
    rw [measure_iUnion₀ (fun i k hik => ?_) fun i => (hcpt i).measurableSet.nullMeasurableSet,
      tsum_fintype]
    · simp only [μ, Measure.addHaar_image_linearMap]
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _, hdet,
        ENNReal.ofReal_one, one_mul]
    · obtain ⟨s, hs, hsub⟩ := hover i k hik
      exact measure_mono_null hsub (Measure.addHaar_submodule μ s hs)
  have hsubset : interior C ⊆ U := by
    by_contra hne
    have hopen : IsOpen (interior C \ U) :=
      isOpen_interior.sdiff (isCompact_iUnion hcpt).isClosed
    have hpos := hopen.measure_pos μ (nonempty_of_not_subset hne)
    have hzero : μ (interior C \ U) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left interior_subset)
      (by rw [measure_sdiff hUC (isCompact_iUnion hcpt).measurableSet.nullMeasurableSet
        (hU.trans_ne isCompact_solidSimplex.measure_lt_top.ne), hU, tsub_self])
    exact hpos.ne' hzero
  have hCU : C ⊆ U := fun y hy => by
    have := closure_minimal hsubset (isCompact_iUnion hcpt).isClosed
    rw [convex_solidSimplex.closure_interior_eq_closure_of_nonempty_interior
      nonempty_interior_solidSimplex] at this
    exact this (subset_closure hy)
  obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 (hCU ⟨hz.1, hz.2.le⟩)
  rcases eq_or_ne (∑ b, y b) 0 with h0 | h0
  · have : y = 0 := funext fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hy.1 c).1 h0 b (Finset.mem_univ b)
    have h1 := hz.2
    simp [this] at h1
  · set r := ∑ b, y b
    have hr : 0 < r := lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hy.1 c) (Ne.symm h0)
    have hu : r⁻¹ • y ∈ stdSimplex ℝ κ := ⟨fun b => mul_nonneg (inv_nonneg.2 hr.le) (hy.1 b), by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ h0⟩
    have hr1 : r⁻¹ = 1 := by
      have h1 := (hmap i hu).2
      rw [map_smul] at h1
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
      rwa [hz.2, mul_one] at h1
    exact ⟨i, y, by rwa [hr1, one_smul] at hu, rfl⟩

end NormalSurfaces.Haken
