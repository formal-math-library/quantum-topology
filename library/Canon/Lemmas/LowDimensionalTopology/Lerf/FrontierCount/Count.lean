/-
Counting orbits near the frontier of an invariant convex set.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Counting orbits near a frontier

A countable group `Γ` acts by isometries on hyperbolic 3-space and preserves a closed convex set
`P`.  If finitely many centres lie near the frontier of `P`, and their translates have bounded
multiplicity, then their number is linear in the area of the frontier modulo `Γ` and in the
number of unit balls that cover a connected spanning set `T` modulo `Γ`.

## Main results

* `LowDimensionalTopology.sum_tsum_measure_le`: pieces of bounded multiplicity.
* `LowDimensionalTopology.card_le_of_near_frontier`: the count.
-/

open MeasureTheory Metric Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped ENNReal

noncomputable section

namespace LowDimensionalTopology

/-- The indicators of sets with at most `M` of them through a point add up to at most `M`. -/
theorem sum_tsum_indicator_le {ι β X : Type*} (I : Finset ι) (s : ι → β → Set X) (x : X) {M : ℕ}
    (hfin : {ib : ι × β | ib.1 ∈ I ∧ x ∈ s ib.1 ib.2}.Finite)
    (hcard : {ib : ι × β | ib.1 ∈ I ∧ x ∈ s ib.1 ib.2}.ncard ≤ M) :
    ∑ i ∈ I, ∑' b, (s i b).indicator (1 : X → ℝ≥0∞) x ≤ M := by
  classical
  set J : Finset (ι × β) := hfin.toFinset with hJ
  set B : Finset β := J.image Prod.snd with hB
  have hmem : ∀ {i b}, i ∈ I → x ∈ s i b → (i, b) ∈ J := fun hi hx =>
    hfin.mem_toFinset.2 ⟨hi, hx⟩
  have h1 : ∀ i ∈ I, (∑' b, (s i b).indicator (1 : X → ℝ≥0∞) x) =
      ∑ b ∈ B, if x ∈ s i b then 1 else 0 := fun i hi => by
    rw [tsum_eq_sum (s := B) fun b hb => indicator_of_notMem
      (fun hx => hb (Finset.mem_image.2 ⟨(i, b), hmem hi hx, rfl⟩)) _]
    exact Finset.sum_congr rfl fun b _ => by rw [indicator_apply, Pi.one_apply]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_product', Finset.sum_boole, Nat.cast_le]
  refine le_trans (Finset.card_le_card (t := J) fun ib hib => ?_) ?_
  · rw [Finset.mem_filter, Finset.mem_product] at hib
    exact hmem hib.1.1 hib.2
  · rwa [hJ, ← ncard_eq_toFinset_card _ hfin]

/-- Measurable sets with at most `M` through every point have total measure inside `A` at most
`M` times the measure of `A`. -/
theorem sum_tsum_measure_le {ι β X : Type*} [Countable β] [MeasurableSpace X] (μ : Measure X)
    (I : Finset ι) (s : ι → β → Set X) (hs : ∀ i b, MeasurableSet (s i b)) {M : ℕ}
    (hfin : ∀ x, {ib : ι × β | ib.1 ∈ I ∧ x ∈ s ib.1 ib.2}.Finite)
    (hcard : ∀ x, {ib : ι × β | ib.1 ∈ I ∧ x ∈ s ib.1 ib.2}.ncard ≤ M) (A : Set X) :
    ∑ i ∈ I, ∑' b, μ (A ∩ s i b) ≤ M * μ A := by
  have : ∀ i b, μ (A ∩ s i b) = ∫⁻ x, (s i b).indicator 1 x ∂μ.restrict A := fun i b => by
    rw [lintegral_indicator_one (hs i b), Measure.restrict_apply (hs i b), inter_comm]
  simp only [this]
  have hm : ∀ (i : ι) (b : β), Measurable fun x => (s i b).indicator (1 : X → ℝ≥0∞) x :=
    fun i b => measurable_one.indicator (hs i b)
  calc ∑ i ∈ I, ∑' b, ∫⁻ x, (s i b).indicator 1 x ∂μ.restrict A
      = ∫⁻ x, ∑ i ∈ I, ∑' b, (s i b).indicator (1 : X → ℝ≥0∞) x ∂μ.restrict A := by
        rw [lintegral_finsetSum _ fun i _ => Measurable.tsum fun b => hm i b]
        exact Finset.sum_congr rfl fun i _ =>
          (lintegral_tsum fun b => (hm i b).aemeasurable).symm
    _ ≤ ∫⁻ _, (M : ℝ≥0∞) ∂μ.restrict A := by
        exact lintegral_mono fun x => sum_tsum_indicator_le I s x (hfin x) (hcard x)
    _ = M * μ A := by simp

/-- The area of a part of an invariant set is at most the sum over the group of the areas of the
translated parts inside a fundamental set. -/
theorem measure_inter_le_tsum {Γ : Type*} [Group Γ] [Countable Γ]
    {ψ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {A F : Set UpperHalfSpace}
    (hA : ∀ b, ψ b '' A = A)
    (hF : ∀ p ∈ A, ∃ b, ψ b p ∈ F) (c : UpperHalfSpace) (r : ℝ) :
    μH[2] (A ∩ closedBall c r) ≤ ∑' b, μH[2] (A ∩ F ∩ closedBall (ψ b c) r) := by
  have hsub : A ∩ closedBall c r ⊆ ⋃ b, ψ b ⁻¹' (A ∩ F ∩ closedBall (ψ b c) r) := by
    rintro p ⟨hpA, hpc⟩
    obtain ⟨b, hb⟩ := hF p hpA
    refine mem_iUnion.2 ⟨b, ⟨?_, hb⟩, ?_⟩
    · rw [← hA b]; exact mem_image_of_mem _ hpA
    · rwa [mem_closedBall, (ψ b).dist_eq]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => ?_))
  rw [IsometryEquiv.hausdorffMeasure_preimage]

/-- **Few orbits near the frontier.**  Centres within `D` of the frontier of an invariant closed
convex set, with at most `M` translates in a ball of radius `D + 2`, number at most `M` times a
multiple of the area modulo the group plus the number of unit balls that cover the spanning set
modulo the group. -/
theorem card_le_of_near_frontier {Γ ι : Type*} [Group Γ] [Countable Γ]
    (ψ : Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) {P T F : Set UpperHalfSpace}
    (hP : ∀ a ∈ P, ∀ b ∈ P, ∀ u, dist a u + dist u b = dist a b → u ∈ P) (hPc : IsClosed P)
    (hPinv : ∀ b, ψ b '' P = P) (hTP : T ⊆ P) (hT : IsPreconnected T)
    (hgen : ∀ C : Set UpperHalfSpace, IsClosed C →
      (∀ a ∈ C, ∀ b ∈ C, ∀ u, dist a u + dist u b = dist a b → u ∈ C) → T ⊆ C →
        ∀ p ∈ P, ∃ q ∈ C, dist p q ≤ 1 / 6)
    (hF : ∀ p ∈ frontier P, ∃ b, ψ b p ∈ F)
    (Z : Finset UpperHalfSpace) (hZ : ∀ t ∈ T, ∃ b, ∃ z ∈ Z, dist (ψ b t) z ≤ 1)
    (I : Finset ι) (c : ι → UpperHalfSpace) {D : ℝ}
    (hc : ∀ i ∈ I, ∃ x ∈ frontier P, dist (c i) x ≤ D)
    {M : ℕ} (hfin : ∀ p, {ib : ι × Γ | ib.1 ∈ I ∧ dist p (ψ ib.2 (c ib.1)) ≤ D + 2}.Finite)
    (hcard : ∀ p, {ib : ι × Γ | ib.1 ∈ I ∧ dist p (ψ ib.2 (c ib.1)) ≤ D + 2}.ncard ≤ M) :
    (I.card : ℝ≥0∞) ≤ M * (μH[2] (frontier P ∩ F) / ENNReal.ofReal (1 / 160000) + Z.card) := by
  classical
  set c₀ := ENNReal.ofReal (1 / 160000) with hc₀
  have hc00 : c₀ ≠ 0 := by rw [hc₀]; simp
  have hc0t : c₀ ≠ ∞ := ENNReal.ofReal_ne_top
  set Ic := I.filter fun i => ∃ t ∈ T, dist (c i) t ≤ D + 1 with hIc
  set Ia := I.filter fun i => ¬∃ t ∈ T, dist (c i) t ≤ D + 1 with hIa
  have hsplit : I.card = Ia.card + Ic.card := by
    rw [hIa, hIc, Nat.add_comm, Finset.card_filter_add_card_filter_not]
  -- centres with area nearby
  have harea : (Ia.card : ℝ≥0∞) * c₀ ≤ M * μH[2] (frontier P ∩ F) := by
    have hA : ∀ b, ψ b '' frontier P = frontier P := fun b => by
      conv_rhs => rw [← hPinv b]
      exact (ψ b).toHomeomorph.image_frontier P
    set s : ι → Γ → Set UpperHalfSpace := fun i b => closedBall (ψ b (c i)) (D + 2) with hs
    have hmemS : ∀ p, {ib : ι × Γ | ib.1 ∈ I ∧ p ∈ s ib.1 ib.2} =
        {ib : ι × Γ | ib.1 ∈ I ∧ dist p (ψ ib.2 (c ib.1)) ≤ D + 2} := fun p => by
      simp only [hs, mem_closedBall]
    have hpack : ∑ i ∈ I, ∑' b, μH[2] (frontier P ∩ F ∩ closedBall (ψ b (c i)) (D + 2)) ≤
        M * μH[2] (frontier P ∩ F) :=
      sum_tsum_measure_le (μH[2]) I s (fun _ _ => isClosed_closedBall.measurableSet)
        (fun p => by rw [hmemS p]; exact hfin p) (fun p => by rw [hmemS p]; exact hcard p)
        (frontier P ∩ F)
    calc (Ia.card : ℝ≥0∞) * c₀ = ∑ _i ∈ Ia, c₀ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Ia, ∑' b, μH[2] (frontier P ∩ F ∩ closedBall (ψ b (c i)) (D + 2)) := by
          refine Finset.sum_le_sum fun i hi => le_trans ?_ (measure_inter_le_tsum hA hF _ _)
          rw [hIa, Finset.mem_filter] at hi
          obtain ⟨x, hx, hix⟩ := hc i hi.1
          rcases le_hausdorffMeasure_frontier_or_exists_dist_le hP hPc hTP hT hgen hx with
            h | ⟨t, ht, hxt⟩
          · refine h.trans (measure_mono (inter_subset_inter_right _ fun p hp => ?_))
            rw [mem_closedBall] at hp ⊢
            linarith [dist_triangle p x (c i), dist_comm x (c i)]
          · exact absurd ⟨t, ht, by linarith [dist_triangle (c i) x t]⟩ hi.2
      _ ≤ ∑ i ∈ I, ∑' b, μH[2] (frontier P ∩ F ∩ closedBall (ψ b (c i)) (D + 2)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ M * μH[2] (frontier P ∩ F) := hpack
  -- centres near the spanning set
  have hcarrier : Ic.card ≤ M * Z.card := by
    have hex : ∀ i : Ic, ∃ bz : Γ × UpperHalfSpace, bz.2 ∈ Z ∧
        dist bz.2 (ψ bz.1 (c i)) ≤ D + 2 := by
      rintro ⟨i, hi⟩
      rw [hIc, Finset.mem_filter] at hi
      obtain ⟨-, t, ht, hit⟩ := hi
      obtain ⟨b, z, hz, htz⟩ := hZ t ht
      refine ⟨(b, z), hz, ?_⟩
      show dist z (ψ b (c i)) ≤ D + 2
      have h1 := dist_triangle z (ψ b t) (ψ b (c i))
      rw [(ψ b).dist_eq, dist_comm t, dist_comm z (ψ b t)] at h1
      linarith
    choose f hfZ hfd using hex
    have hle : (Finset.univ : Finset Ic).card ≤ M * Z.card := by
      refine Finset.card_le_mul_card_image_of_maps_to (f := fun i => (f i).2)
        (fun i _ => hfZ i) M fun z _ => ?_
      refine le_trans ?_ (hcard z)
      rw [ncard_eq_toFinset_card _ (hfin z)]
      refine Finset.card_le_card_of_injOn (fun i : Ic => ((i : ι), (f i).1)) (fun i hi => ?_)
        fun i _ j _ h => Subtype.ext (congrArg Prod.fst h)
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      rw [Finset.mem_coe, (hfin z).mem_toFinset]
      exact ⟨(Finset.mem_filter.1 i.2).1, hi.2 ▸ hfd i⟩
    rwa [Finset.card_univ, Fintype.card_coe] at hle
  rw [hsplit, Nat.cast_add, mul_add, mul_div_assoc']
  refine add_le_add ?_ (by exact_mod_cast hcarrier)
  rwa [ENNReal.le_div_iff_mul_le (Or.inl hc00) (Or.inl hc0t)]

end LowDimensionalTopology
