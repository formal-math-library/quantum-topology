/-
Fibre norms of vector bundles over compact spaces.
-/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibre norms

A vector bundle over a compact Hausdorff space has a continuous function on its total space that is
absolutely homogeneous and positive off the zero section: the sum of the norms in local
trivialisations, weighted by a partition of unity.

## Main results

* `Geometry.SimplicialComplex.exists_fibreNorm`: such a function exists.
-/

noncomputable section

open Bundle Set Function Topology

namespace Geometry.SimplicialComplex

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)]
  [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A trivialisation is linear in the fibres. -/
theorem trivializationAt_smul_snd {i b : B} (hb : b ∈ (trivializationAt F V i).baseSet) (c : ℝ)
    (v : V b) : (trivializationAt F V i ⟨b, c • v⟩).2 = c • (trivializationAt F V i ⟨b, v⟩).2 :=
  ((trivializationAt F V i).linear ℝ hb).map_smul c v

/-- Multiples of continuous families of vectors are continuous. -/
theorem continuousWithinAt_totalSpace_smul {Y : Type*} [TopologicalSpace Y] {b : Y → B}
    {v : ∀ t, V (b t)} {c : Y → ℝ} {Q : Set Y} {t₀ : Y}
    (hv : ContinuousWithinAt (fun t => (⟨b t, v t⟩ : TotalSpace F V)) Q t₀)
    (hc : ContinuousWithinAt c Q t₀) :
    ContinuousWithinAt (fun t => (⟨b t, c t • v t⟩ : TotalSpace F V)) Q t₀ := by
  rw [FiberBundle.continuousWithinAt_totalSpace] at hv ⊢
  have hb : ∀ᶠ t in 𝓝[Q] t₀, b t ∈ (trivializationAt F V (b t₀)).baseSet :=
    hv.1.eventually_mem ((trivializationAt F V (b t₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V (b t₀)))
  exact ⟨hv.1, (hc.smul hv.2).congr_of_eventuallyEq
    (hb.mono fun t ht => trivializationAt_smul_snd ht (c t) (v t))
    (trivializationAt_smul_snd (mem_baseSet_trivializationAt F V (b t₀)) (c t₀) (v t₀))⟩

/-- Multiples of continuous families of vectors are continuous. -/
theorem continuousAt_totalSpace_smul {Y : Type*} [TopologicalSpace Y] {b : Y → B}
    {v : ∀ t, V (b t)} {c : Y → ℝ} {t₀ : Y}
    (hv : ContinuousAt (fun t => (⟨b t, v t⟩ : TotalSpace F V)) t₀) (hc : ContinuousAt c t₀) :
    ContinuousAt (fun t => (⟨b t, c t • v t⟩ : TotalSpace F V)) t₀ := by
  rw [← continuousWithinAt_univ] at hv hc ⊢
  exact continuousWithinAt_totalSpace_smul hv hc

/-- A vector bundle over a compact Hausdorff space has a continuous norm. -/
theorem exists_fibreNorm [CompactSpace B] [T2Space B] :
    ∃ G : TotalSpace F V → ℝ, Continuous G ∧
      (∀ (b : B) (c : ℝ) (v : V b), G ⟨b, c • v⟩ = |c| * G ⟨b, v⟩) ∧
        ∀ (b : B) (v : V b), v ≠ 0 → 0 < G ⟨b, v⟩ := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : B => (trivializationAt F V i).baseSet) (fun i => (trivializationAt F V i).open_baseSet)
    fun i _ => mem_iUnion.2 ⟨i, mem_baseSet_trivializationAt F V i⟩
  let G : B → TotalSpace F V → ℝ := fun i p => ρ i p.proj * ‖(trivializationAt F V i p).2‖
  have hG : ∀ i, Continuous (G i) := fun i => by
    have hsrc : IsOpen (trivializationAt F V i).source := (trivializationAt F V i).open_source
    refine ContinuousOn.continuous_of_tsupport_subset (s := (trivializationAt F V i).source) ?_
      hsrc ?_
    · exact ((ρ i).continuous.comp (FiberBundle.continuous_proj F V)).continuousOn.mul
        (continuous_snd.comp_continuousOn (trivializationAt F V i).continuousOn).norm
    · rw [(trivializationAt F V i).source_eq]
      refine Subset.trans ?_ (preimage_mono (hρ i))
      refine closure_minimal ?_
        ((isClosed_tsupport _).preimage (FiberBundle.continuous_proj F V))
      intro p hp
      exact subset_tsupport _ fun h0 => hp (by simp [G, h0])
  have hfin : LocallyFinite fun i => support (G i) :=
    (ρ.locallyFinite.preimage_continuous (FiberBundle.continuous_proj F V)).subset fun i p hp h0 =>
      hp (by simp [G, show ρ i p.proj = 0 from h0])
  have hpos : ∀ i p, 0 ≤ G i p := fun i p => mul_nonneg (ρ.nonneg i _) (norm_nonneg _)
  refine ⟨fun p => ∑ᶠ i, G i p, continuous_finsum hG hfin, fun b c v => ?_, fun b v hv => ?_⟩
  · show ∑ᶠ i, G i ⟨b, c • v⟩ = |c| * ∑ᶠ i, G i ⟨b, v⟩
    rw [mul_finsum]
    refine finsum_congr fun i => ?_
    by_cases hb : b ∈ (trivializationAt F V i).baseSet
    · show ρ i b * _ = |c| * (ρ i b * _)
      rw [trivializationAt_smul_snd hb, norm_smul, Real.norm_eq_abs]
      ring
    · have h0 : ρ i b = 0 := by
        by_contra h
        exact hb (hρ i (subset_tsupport _ h))
      simp [G, h0]
  · obtain ⟨i, hi⟩ : ∃ i, 0 < ρ i b := ρ.exists_pos (mem_univ b)
    have hb : b ∈ (trivializationAt F V i).baseSet := hρ i (subset_tsupport _ hi.ne')
    refine finsum_pos (fun j => hpos j _) ⟨i, mul_pos hi (norm_pos_iff.2 fun h0 => hv ?_)⟩
      (hfin.point_finite ⟨b, v⟩)
    have hz : (trivializationAt F V i ⟨b, (0 : ℝ) • v⟩).2 = 0 := by
      rw [trivializationAt_smul_snd hb, zero_smul]
    rw [zero_smul] at hz
    have he : trivializationAt F V i ⟨b, v⟩ = trivializationAt F V i ⟨b, 0⟩ := by
      refine Prod.ext ?_ (h0.trans hz.symm)
      rw [Trivialization.coe_fst' _ hb, Trivialization.coe_fst' _ hb]
    have := (trivializationAt F V i).injOn
      ((trivializationAt F V i).mem_source.2 hb) ((trivializationAt F V i).mem_source.2 hb) he
    exact TotalSpace.mk_inj.1 this

end Geometry.SimplicialComplex

end
