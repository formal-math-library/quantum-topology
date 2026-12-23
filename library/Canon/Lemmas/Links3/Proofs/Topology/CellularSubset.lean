/-
Cellular sets of decomposition spaces are the cellular subsets of a manifold.
-/
import Canon.Lemmas.DecompositionSpace.Cellular
import Canon.Published3.Topology.CellularSubset
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Cellular subsets

The proofs about decomposition spaces call a set cellular if every neighbourhood of it contains a
closed round ball of a chart with the set inside the open ball.  The official definition asks for a
decreasing sequence of closed cells whose intersection is the set.  In a Hausdorff space each says,
of a set with a point, that it is compact and has arbitrarily small neighbourhoods homeomorphic to
`ℝⁿ`.  The empty set is cellular in the first sense only.

## Main results

* `Published3.Links.CellularSubset.isCellular_iff`: the definitions agree for sets with a point.
* `Published3.Links.CellularSubset.isCellular_empty`, `not_isCellularSubset_empty`: the empty set.
-/

namespace Published3.Links.CellularSubset

open Metric Set Topology Module

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] {K : Set M} {n : ℕ}

/-- A cellular set with a point has arbitrarily small neighbourhoods homeomorphic to `E`. -/
theorem exists_isOpenEmbedding [NormedSpace ℝ E] (hK : K.Nonempty)
    (h : DecompositionSpace.IsCellular E K) {U : Set M} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → M, IsOpenEmbedding f ∧ K ⊆ range f ∧ range f ⊆ U := by
  obtain ⟨e, c, r, hct, hKb, hbU⟩ := h U hU hKU
  have hr : 0 < r := by
    obtain ⟨x, hx⟩ := hK
    obtain ⟨y, hy, -⟩ := hKb hx
    exact pos_of_mem_ball hy
  let b : OpenPartialHomeomorph E E := .univBall c r
  have hb : range b = ball c r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source c r, b.image_source_eq_target]
    exact OpenPartialHomeomorph.univBall_target c hr
  have hs : (b.trans e.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter,
      eq_univ_iff_forall]
    exact fun x => hct (ball_subset_closedBall (hb ▸ mem_range_self x))
  have hrange : range (b.trans e.symm) = e.symm '' ball c r := by
    rw [OpenPartialHomeomorph.coe_trans, range_comp, hb]
  exact ⟨b.trans e.symm, OpenPartialHomeomorph.isOpenEmbedding _ hs, hrange ▸ hKb,
    hrange ▸ (image_mono ball_subset_closedBall).trans hbU⟩

/-- A cellular set with a point is compact in a Hausdorff space. -/
theorem isCompact_of_isCellular [T2Space M] [ProperSpace E]
    (h : DecompositionSpace.IsCellular E K) : IsCompact K := by
  have hball : ∀ U : Set M, IsOpen U → K ⊆ U → ∃ C : Set M, IsCompact C ∧ K ⊆ C ∧ C ⊆ U := by
    intro U hU hKU
    obtain ⟨e, c, r, hct, hKb, hbU⟩ := h U hU hKU
    exact ⟨_, (isCompact_closedBall c r).image_of_continuousOn (e.continuousOn_symm.mono hct),
      hKb.trans (image_mono ball_subset_closedBall), hbU⟩
  obtain ⟨C, hC, hKC, -⟩ := hball univ isOpen_univ (subset_univ K)
  refine hC.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) hKC
  by_contra hxK
  obtain ⟨B, hB, hKB, hBx⟩ := hball {x}ᶜ isOpen_compl_singleton fun y hy hyx => hxK (hyx ▸ hy)
  exact hBx (closure_minimal hKB hB.isClosed hx) rfl

/-- A compact set with arbitrarily small neighbourhoods homeomorphic to `E` is cellular. -/
theorem isCellular_of_isOpenEmbedding (hK : IsCompact K)
    (h : ∀ U : Set M, IsOpen U → K ⊆ U →
      ∃ f : E → M, IsOpenEmbedding f ∧ K ⊆ range f ∧ range f ⊆ U) :
    DecompositionSpace.IsCellular E K := by
  intro U hU hKU
  obtain ⟨f, hf, hKf, hfU⟩ := h U hU hKU
  obtain ⟨R, hR⟩ := (hf.isInducing.isCompact_preimage' hK hKf).isBounded.subset_ball 0
  refine ⟨(hf.toOpenPartialHomeomorph f).symm, 0, R, subset_univ _, fun x hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := hKf hx
    exact ⟨y, hR hx, rfl⟩
  · exact (image_subset_range _ _).trans hfU

/-- The interior of a closed cell of a Hausdorff space is homeomorphic to `ℝⁿ`. -/
theorem exists_range_eq [T2Space M] {e : EuclideanSpace ℝ (Fin n) → M}
    (hc : ContinuousOn e (closedBall 0 1)) (hi : InjOn e (closedBall 0 1))
    (ho : IsOpen (e '' ball 0 1)) :
    ∃ f : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding f ∧ range f = e '' ball 0 1 := by
  have hr : range (fun x : EuclideanSpace ℝ (Fin n) => e (Homeomorph.unitBall x).1) =
      e '' ball 0 1 := by
    rw [range_comp' e, range_comp' Subtype.val, EquivLike.range_eq_univ, image_univ,
      Subtype.range_val]
  have he : IsClosedEmbedding ((closedBall 0 1).domRestrict e) :=
    hc.domRestrict.isClosedEmbedding hi.injective
  exact ⟨_, ⟨he.isEmbedding.comp ((IsEmbedding.inclusion ball_subset_closedBall).comp
    Homeomorph.unitBall.isEmbedding), hr ▸ ho⟩, hr⟩

/-- An intersection of cells has arbitrarily small neighbourhoods homeomorphic to `ℝⁿ`. -/
theorem exists_isOpenEmbedding_of_isCellularSubset [T2Space M] (h : IsCellularSubset n K)
    {U : Set M} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding f ∧ K ⊆ range f ∧ range f ⊆ U := by
  obtain ⟨e, he, hs, rfl⟩ := h
  have hanti : Antitone fun i => e i '' closedBall 0 1 :=
    antitone_nat_of_succ_le fun i => (hs i).trans (image_mono ball_subset_closedBall)
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact (V := fun i => e i '' closedBall 0 1)
    hanti.directed_ge (fun i => (isCompact_closedBall _ _).image_of_continuousOn (he i).1)
    (U := U) fun x hx => hU.mem_nhds (hKU hx)
  obtain ⟨f, hf, hr⟩ := exists_range_eq (he i).1 (he i).2.1 (he i).2.2
  exact ⟨f, hf, hr ▸ (iInter_subset _ (i + 1)).trans (hs i),
    hr ▸ (image_mono ball_subset_closedBall).trans hi⟩

/-- An intersection of cells is compact in a Hausdorff space. -/
theorem isCompact_of_isCellularSubset [T2Space M] (h : IsCellularSubset n K) : IsCompact K := by
  obtain ⟨e, he, -, rfl⟩ := h
  have hc i :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image_of_continuousOn (he i).1
  exact (hc 0).of_isClosed_subset (isClosed_iInter fun i => (hc i).isClosed) (iInter_subset _ 0)

/-- A compact set with arbitrarily small neighbourhoods homeomorphic to `ℝⁿ` is an intersection of
cells. -/
theorem isCellularSubset_of_isOpenEmbedding [T2Space M] (hK : IsCompact K)
    (h : ∀ U : Set M, IsOpen U → K ⊆ U →
      ∃ f : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding f ∧ K ⊆ range f ∧ range f ⊆ U) :
    IsCellularSubset n K := by
  -- neighbourhoods of the set whose intersection is the set
  obtain ⟨V, hV, hKV, hVK⟩ :
      ∃ V : ℕ → Set M, (∀ i, IsOpen (V i)) ∧ (∀ i, K ⊆ V i) ∧ ⋂ i, V i ⊆ K := by
    obtain ⟨f, hf, hKf, -⟩ := h univ isOpen_univ (subset_univ K)
    refine ⟨fun i => f '' Metric.thickening (1 / ((i : ℝ) + 1)) (f ⁻¹' K),
      fun i => hf.isOpenMap _ isOpen_thickening, fun i => ?_, fun x hx => ?_⟩
    · refine (image_preimage_eq_of_subset hKf).symm.subset.trans (image_mono ?_)
      exact self_subset_thickening (by positivity) _
    · obtain ⟨y, -, rfl⟩ := mem_iInter.1 hx 0
      have hc : IsClosed (f ⁻¹' K) := hK.isClosed.preimage hf.continuous
      refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
      obtain ⟨z, hz, hzy⟩ := mem_iInter.1 hx i
      rw [hf.injective hzy] at hz
      obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 hz
      exact ⟨w, hw, hyw.trans hi⟩
  -- cells in any neighbourhood
  have hcell : ∀ U : Set M, IsOpen U → K ⊆ U → ∃ g : EuclideanSpace ℝ (Fin n) → M,
      IsOpenEmbedding g ∧ K ⊆ g '' ball 0 1 ∧ range g ⊆ U := fun U hU hKU => by
    obtain ⟨f, hf, hKf, hfU⟩ := h U hU hKU
    obtain ⟨R, hR0, hR⟩ := (hf.isInducing.isCompact_preimage' hK hKf).isBounded.subset_ball_lt 0 0
    refine ⟨f ∘ Homeomorph.smulOfNeZero R hR0.ne', hf.comp (Homeomorph.isOpenEmbedding _),
      fun x hx => ?_, (range_comp_subset_range _ _).trans hfU⟩
    obtain ⟨y, rfl⟩ := hKf hx
    refine ⟨R⁻¹ • y, ?_, congrArg f (smul_inv_smul₀ hR0.ne' y)⟩
    have hy : ‖y‖ < R := mem_ball_zero_iff.1 (hR hx)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le]
    exact (inv_mul_lt_one₀ hR0).2 hy
  -- the sequence of cells
  let S := {g : EuclideanSpace ℝ (Fin n) → M // IsOpenEmbedding g ∧ K ⊆ g '' ball 0 1}
  have hstep : ∀ (i : ℕ) (s : S), ∃ t : S, range t.1 ⊆ V i ∩ s.1 '' ball 0 1 := fun i s => by
    obtain ⟨g, hg, hKg, hgU⟩ := hcell (V i ∩ s.1 '' ball 0 1)
      ((hV i).inter (s.2.1.isOpenMap _ isOpen_ball)) (subset_inter (hKV i) s.2.2)
    exact ⟨⟨g, hg, hKg⟩, hgU⟩
  choose next hnext using hstep
  obtain ⟨g, hg, hKg, -⟩ := hcell univ isOpen_univ (subset_univ K)
  let e : ℕ → S := fun i => Nat.rec ⟨g, hg, hKg⟩ next i
  have he : ∀ i, range (e (i + 1)).1 ⊆ V i ∩ (e i).1 '' ball 0 1 := fun i => hnext i (e i)
  refine ⟨fun i => (e i).1, fun i => ⟨(e i).2.1.continuous.continuousOn, (e i).2.1.injective.injOn,
    (e i).2.1.isOpenMap _ isOpen_ball⟩, fun i => ?_, subset_antisymm (fun x hx => hVK ?_) ?_⟩
  · exact (image_subset_range _ _).trans ((he i).trans inter_subset_right)
  · exact mem_iInter.2 fun i => (he i (image_subset_range _ _ (mem_iInter.1 hx (i + 1)))).1
  · exact subset_iInter fun i => (e i).2.2.trans (image_mono ball_subset_closedBall)

/-- **The two definitions of cellular sets agree** for a set with a point in a Hausdorff space. -/
theorem isCellular_iff [NormedSpace ℝ E] [FiniteDimensional ℝ E] [T2Space M] (hK : K.Nonempty) :
    DecompositionSpace.IsCellular E K ↔ IsCellularSubset (finrank ℝ E) K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  constructor
  · intro h
    refine isCellularSubset_of_isOpenEmbedding (isCompact_of_isCellular h) fun U hU hKU => ?_
    obtain ⟨f, hf, hKf, hfU⟩ := exists_isOpenEmbedding hK h hU hKU
    exact ⟨f ∘ L.symm, hf.comp L.symm.toHomeomorph.isOpenEmbedding,
      (L.symm.surjective.range_comp f).symm ▸ hKf, (L.symm.surjective.range_comp f).symm ▸ hfU⟩
  · intro h
    refine isCellular_of_isOpenEmbedding (isCompact_of_isCellularSubset h) fun U hU hKU => ?_
    obtain ⟨f, hf, hKf, hfU⟩ := exists_isOpenEmbedding_of_isCellularSubset h hU hKU
    exact ⟨f ∘ L, hf.comp L.toHomeomorph.isOpenEmbedding,
      (L.surjective.range_comp f).symm ▸ hKf, (L.surjective.range_comp f).symm ▸ hfU⟩

/-- The proofs call the empty set cellular: a ball of negative radius is empty. -/
theorem isCellular_empty [Nonempty M] : DecompositionSpace.IsCellular E (∅ : Set M) := by
  intro U _ _
  inhabit M
  let e : OpenPartialHomeomorph M E :=
    { toFun := fun _ => 0
      invFun := fun _ => default
      source := ∅
      target := ∅
      map_source' := fun _ h => h
      map_target' := fun _ h => h
      left_inv' := fun _ h => h.elim
      right_inv' := fun _ h => h.elim
      open_source := isOpen_empty
      open_target := isOpen_empty
      continuousOn_toFun := continuousOn_empty _
      continuousOn_invFun := continuousOn_empty _ }
  exact ⟨e, 0, -1, by simp, empty_subset _, by simp⟩

/-- The empty set is not an intersection of cells. -/
theorem not_isCellularSubset_empty [T2Space M] : ¬ IsCellularSubset n (∅ : Set M) := fun h => by
  obtain ⟨f, -, -, hf⟩ := exists_isOpenEmbedding_of_isCellularSubset h isOpen_empty subset_rfl
  exact hf (mem_range_self 0)

end Published3.Links.CellularSubset
