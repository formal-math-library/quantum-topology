/-
Regular levels and regular superlevel sets of smooth functions on manifolds.
-/
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.TopManifold.Basic

/-!
# The topology of regular levels

Let `H` be a smooth real function on a manifold `M` of dimension `m + 1` without boundary, with
differential not zero where `H` vanishes.  The zero set of `H` has a chart onto an open subset of
`ℝᵐ` at each of its points, so when it is compact and `M` is Hausdorff it is a topological
manifold of dimension `m` without boundary.  The set where `H` is nonnegative is a smooth
manifold with boundary, on which a map from `M` fixing it is smooth.

## Main results

* `Manifold.exists_chart_regularLevel`: the charts of a regular level.
* `Manifold.isTopologicalManifold_regularLevel`: a compact regular level is a manifold.
* `Manifold.exists_manifold_superlevel_retraction`: the superlevel set, with maps fixing it.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]
  {H : M → ℝ}

omit [IsManifold (𝓡 (m + 1)) ∞ M] in
/-- A nonzero differential of a real function is surjective. -/
theorem surjective_mfderiv_of_ne_zero {x : M}
    (h : mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x ≠ 0) :
    Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x) := by
  let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x
  show Surjective L
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! hall
    exact h (ContinuousLinearMap.ext hall)
  exact fun r => ⟨(r / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ r hv]⟩

/-- **A regular level has charts onto open subsets of `ℝᵐ`.** -/
theorem exists_chart_regularLevel (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x ≠ 0) (x : {x | H x = 0}) :
    ∃ Φ : OpenPartialHomeomorph {x | H x = 0} (EuclideanSpace ℝ (Fin m)), x ∈ Φ.source := by
  have hsurj : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H y) :=
    fun y hy => surjective_mfderiv_of_ne_zero (hreg y hy)
  obtain ⟨c, hc, hc0⟩ :=
    exists_subdomainChart_superlevel (K := {y | 0 ≤ H y}) hH (fun _ => Iff.rfl) hsurj x.2
  -- the coordinates after the first, and the hyperplane they parametrise
  let tail : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun z => WithLp.toLp 2 (Fin.tail z.ofLp)
  let slice : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun u => WithLp.toLp 2 (Fin.cons 0 u.ofLp)
  have htail : Continuous tail := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous
  have hslice : Continuous slice := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hts : ∀ u, tail (slice u) = u := fun u => by simp [tail, slice]
  have hst : ∀ z : EuclideanSpace ℝ (Fin (m + 1)), z 0 = 0 → slice (tail z) = z := fun z hz => by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [tail, slice, hz, Fin.tail]
  have hS : ∀ u, slice u ∈ c.toFlat.target → H (c.toFlat.symm (slice u)) = 0 := fun u hu => by
    rw [← hc0 _ (c.toFlat.map_target hu), c.toFlat.right_inv hu]
    simp [slice]
  classical
  refine ⟨
    { toFun := fun y => tail (c.toFlat y)
      invFun := fun u =>
        if hu : slice u ∈ c.toFlat.target then ⟨c.toFlat.symm (slice u), hS u hu⟩ else x
      source := {y | (y : M) ∈ c.toFlat.source}
      target := slice ⁻¹' c.toFlat.target
      map_source' := fun y hy => by
        show slice (tail (c.toFlat y)) ∈ c.toFlat.target
        rw [hst _ ((hc0 _ hy).trans y.2)]
        exact c.toFlat.map_source hy
      map_target' := fun u hu => by
        show ((dite _ _ _ : {x | H x = 0}) : M) ∈ c.toFlat.source
        rw [dif_pos (show slice u ∈ c.toFlat.target from hu)]
        exact c.toFlat.map_target hu
      left_inv' := fun y hy => by
        have e : slice (tail (c.toFlat y)) = c.toFlat y := hst _ ((hc0 _ hy).trans y.2)
        rw [dif_pos (show slice (tail (c.toFlat y)) ∈ c.toFlat.target by
          rw [e]; exact c.toFlat.map_source hy)]
        exact Subtype.ext ((congrArg c.toFlat.symm e).trans (c.toFlat.left_inv hy))
      right_inv' := fun u hu => by
        rw [dif_pos (show slice u ∈ c.toFlat.target from hu)]
        show tail (c.toFlat (c.toFlat.symm (slice u))) = u
        rw [c.toFlat.right_inv hu, hts]
      open_source := c.toFlat.open_source.preimage continuous_subtype_val
      open_target := c.toFlat.open_target.preimage hslice
      continuousOn_toFun := htail.comp_continuousOn
        (c.toFlat.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        refine (c.toFlat.continuousOn_symm.comp hslice.continuousOn fun _ hu => hu).congr
          fun u hu => ?_
        simp only [Function.comp_apply]
        rw [dif_pos (show slice u ∈ c.toFlat.target from hu)] }, hc⟩

/-- **A compact regular level is a topological manifold.** -/
theorem isTopologicalManifold_regularLevel [T2Space M]
    (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hS : IsCompact {x | H x = 0}) :
    TopManifold.IsTopologicalManifold m {x | H x = 0} := by
  have := isCompact_iff_compactSpace.1 hS
  have : SecondCountableTopology {x | H x = 0} := by
    choose Φ hΦ using exists_chart_regularLevel hH hreg
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (Φ x).source)
      (fun x => (Φ x).open_source) fun x _ => mem_iUnion.2 ⟨x, hΦ x⟩
    have : ∀ i : t, SecondCountableTopology (Φ i).source :=
      fun i => (Φ i).toHomeomorphSourceTarget.secondCountableTopology
    refine TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun i : t => (Φ i).source) (fun i => (Φ i).open_source)
      (eq_univ_of_forall fun x => ?_)
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  exact TopManifold.isTopologicalManifold_of_forall_exists_euclidean_chart
    (exists_chart_regularLevel hH hreg)

/-- A regular level has no boundary points. -/
theorem boundary_regularLevel_eq_empty [NeZero m]
    (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x ≠ 0) :
    TopManifold.boundary m {x | H x = 0} = ∅ :=
  TopManifold.boundary_eq_empty_of_forall_exists_chart (exists_chart_regularLevel hH hreg)

/-- **A regular superlevel set is a smooth manifold with boundary**: the inclusion is smooth, the
boundary, also as a topological manifold, is the level, and every map from `M` which fixes the
set is smooth on it. -/
theorem exists_manifold_superlevel_retraction (hH : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ H x},
      IsManifold (𝓡∂ (m + 1)) ∞ {x // 0 ≤ H x} ∧
      ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (Subtype.val : {x // 0 ≤ H x} → M) ∧
      (𝓡∂ (m + 1)).boundary {x // 0 ≤ H x} = {x : {x // 0 ≤ H x} | H x = 0} ∧
      TopManifold.boundary (m + 1) {x // 0 ≤ H x} = {x : {x // 0 ≤ H x} | H x = 0} ∧
      ∀ r : M → {x // 0 ≤ H x}, (∀ x : {x // 0 ≤ H x}, r x = x) →
        ContMDiffOn (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ r {x | 0 ≤ H x} := by
  have hsurj : ∀ y, H y = 0 → Surjective (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) H y) :=
    fun y hy => surjective_mfderiv_of_ne_zero (hreg y hy)
  have hi : ∀ y : M, 0 < H y → y ∈ interior {y | 0 ≤ H y} := fun y hy =>
    mem_interior.2 ⟨{z | 0 < H z}, fun z (hz : 0 < H z) => hz.le,
      isOpen_lt continuous_const hH.continuous, hy⟩
  have hc : ∀ x : {y | 0 ≤ H y},
      ∃ c : SubdomainChart (m + 1) {y | 0 ≤ H y}, (x : M) ∈ c.toFlat.source := fun x => by
    rcases (show (0 : ℝ) ≤ H x from x.2).lt_or_eq with h | h
    · exact SubdomainChart.exists_of_mem_interior (hi x h)
    · exact (exists_subdomainChart_superlevel hH (fun _ => Iff.rfl) hsurj h.symm).imp
        fun c hc => hc.1
  let cs : ChartedSpace (EuclideanHalfSpace (m + 1)) {x // 0 ≤ H x} :=
    SubdomainChart.chartedSpace hc
  have hb : (𝓡∂ (m + 1)).boundary {x // 0 ≤ H x} = {x : {x // 0 ≤ H x} | H x = 0} := by
    ext x
    show (𝓡∂ (m + 1)).IsBoundaryPoint x ↔ H x = 0
    rcases x.2.lt_or_eq with h | h
    · refine iff_of_false (fun hb => ?_) h.ne'
      exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (SubdomainChart.isInteriorPoint_of_mem_interior hc (hi x h)) hb
    · obtain ⟨c, hcx, hc0⟩ :=
        exists_subdomainChart_superlevel (K := {y | 0 ≤ H y}) hH (fun _ => Iff.rfl) hsurj h.symm
      exact (SubdomainChart.isBoundaryPoint_iff hc c x hcx).trans (by rw [hc0 _ hcx])
  refine ⟨cs, SubdomainChart.isManifold hc, SubdomainChart.contMDiff_val hc, hb, ?_,
    fun r hr y hy => ?_⟩
  · rw [TopManifold.boundary_eq_modelBoundary, hb]
  · refine SubdomainChart.contMDiffWithinAt_of_comp_val hc (ContMDiffWithinAt.congr
      (contMDiffWithinAt_id (s := {x : M | 0 ≤ H x}) (x := y)) (fun z hz => ?_) ?_)
    · exact congrArg Subtype.val (hr ⟨z, hz⟩)
    · exact congrArg Subtype.val (hr ⟨y, hy⟩)

end Manifold

end
