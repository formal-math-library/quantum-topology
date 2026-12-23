/-
Closed forms which vanish tangentially on a part of the boundary are exact near it.
-/
import Canon.Lemmas.Manifold.LocalCohomology.Relative

/-!
# Exactness near the boundary

A compact set `K` is acyclic for a pointwise condition `P` when every closed form on a
neighbourhood of `K` is exact on a smaller one.  By Mayer-Vietoris this passes to unions with
acyclic intersection.  A part `R` of the boundary, closed and open in it, is acyclic for the forms
which vanish on the vectors tangent to `R`: relative to its edge a collar has no cohomology.

## Main results

* `Manifold.LocalCohomology.IsAcyclicNear.union`
* `Manifold.LocalCohomology.isAcyclicNear_tangentialZero`: closed forms vanishing tangentially on
  `R` are exact near `R`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (P : (q : ℕ) → (x : M) → Submodule ℝ (TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ))

/-- Every open neighbourhood `U` of `K` contains an open neighbourhood `V` of `K` on which the
forms closed on `U` are exact. -/
def IsAcyclicNear (K : Set M) : Prop :=
  ∀ (q : ℕ) (U : Set M), IsOpen U → K ⊆ U →
    ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ cocyclesOn P U q ≤ coboundariesOn P V q

variable {P}

/-- A set with acyclic sets arbitrarily close above it is acyclic. -/
theorem isAcyclicNear_of_forall_exists_between {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ K', K ⊆ K' ∧ K' ⊆ U ∧ IsAcyclicNear P K') :
    IsAcyclicNear P K := fun q U hU hKU => by
  obtain ⟨K', hKK', hK'U, hK'⟩ := h U hU hKU
  obtain ⟨V, hV, hK'V, hVU, hle⟩ := hK' q U hU hK'U
  exact ⟨V, hV, hKK'.trans hK'V, hVU, hle⟩

/-- The empty set is acyclic. -/
theorem isAcyclicNear_empty : IsAcyclicNear P (∅ : Set M) := fun q U _ _ =>
  ⟨∅, isOpen_empty, subset_rfl, empty_subset U, fun η _ => by
    cases q with
    | zero => exact fun x hx => hx.elim
    | succ q => exact ⟨0, Submodule.zero_mem _, fun x hx => hx.elim⟩⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Mayer-Vietoris.**  The union of two compact acyclic sets with acyclic intersection is
acyclic. -/
theorem IsAcyclicNear.union {K₁ K₂ : Set M} (hd : IsStableUnderExtDeriv P) (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h₁ : IsAcyclicNear P K₁) (h₂ : IsAcyclicNear P K₂)
    (h₁₂ : IsAcyclicNear P (K₁ ∩ K₂)) : IsAcyclicNear P (K₁ ∪ K₂) := by
  intro q U hU hKU
  obtain ⟨V₁, hV₁, hKV₁, hV₁U, hle₁⟩ := h₁ q U hU (subset_union_left.trans hKU)
  obtain ⟨V₂, hV₂, hKV₂, hV₂U, hle₂⟩ := h₂ q U hU (subset_union_right.trans hKU)
  cases q with
  | zero =>
    exact ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, union_subset hV₁U hV₂U,
      fun η hη x hx => hx.elim (hle₁ hη x) (hle₂ hη x)⟩
  | succ p =>
    obtain ⟨W, hW, hKW, hWV, hleW⟩ := h₁₂ p (V₁ ∩ V₂) (hV₁.inter hV₂)
      (inter_subset_inter hKV₁ hKV₂)
    have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    have := Manifold.metrizableSpace I M
    have hdisj : Disjoint (K₁ \ W) (K₂ \ W) :=
      disjoint_left.2 fun x hx hx' => hx.2 (hKW ⟨hx.1, hx'.1⟩)
    obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
      (hK₁.diff hW).isClosed (hK₂.diff hW).isClosed hdisj
    set V₁' := V₁ ∩ (interior {x | f x = 0} ∪ W)
    set V₂' := V₂ ∩ (interior {x | f x = 1} ∪ W)
    have hV₁₂ : V₁' ∩ V₂' ⊆ W := by
      rintro x ⟨⟨-, h0 | h⟩, -, h1 | h'⟩
      · have e0 : f x = 0 := interior_subset (s := {y | f y = 0}) h0
        have e1 : f x = 1 := interior_subset (s := {y | f y = 1}) h1
        exact absurd (e0.symm.trans e1) zero_ne_one
      all_goals assumption
    refine ⟨V₁' ∪ V₂', (hV₁.inter (isOpen_interior.union hW)).union
      (hV₂.inter (isOpen_interior.union hW)), union_subset_union (fun x hx => ⟨hKV₁ hx, ?_⟩)
      (fun x hx => ⟨hKV₂ hx, ?_⟩), union_subset (inter_subset_left.trans hV₁U)
        (inter_subset_left.trans hV₂U), fun η hη => ?_⟩
    · by_cases hxW : x ∈ W
      · exact Or.inr hxW
      · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf0 ⟨hx, hxW⟩)
    · by_cases hxW : x ∈ W
      · exact Or.inr hxW
      · exact Or.inl (subset_interior_iff_mem_nhdsSet.2 hf1 ⟨hx, hxW⟩)
    · obtain ⟨α, hα, hαd⟩ := hle₁ hη
      obtain ⟨β, hβ, hβd⟩ := hle₂ hη
      have h1 := smoothFormsOn_anti (P := P) (inter_subset_left : V₁ ∩ V₂ ⊆ V₁) p hα
      have h2 := smoothFormsOn_anti (P := P) (inter_subset_right : V₁ ∩ V₂ ⊆ V₂) p hβ
      have hc : α - β ∈ cocyclesOn P (V₁ ∩ V₂) p :=
        ⟨Submodule.sub_mem _ h1 h2, fun x hx => (extDeriv_sub_apply h1 h2 hx).trans
          (sub_eq_zero.2 ((hαd x hx.1).trans (hβd x hx.2).symm))⟩
      exact exists_glued_primitive hd (hV₁.inter (isOpen_interior.union hW))
        (hV₂.inter (isOpen_interior.union hW)) hW f.contMDiff inter_subset_right inter_subset_right
        hV₁₂ (smoothFormsOn_anti inter_subset_left p hα) (fun x hx => hαd x hx.1)
        (smoothFormsOn_anti inter_subset_left p hβ) (fun x hx => hβd x hx.1) (hleW hc)

/-- A finite union of members of a class of compact acyclic sets which is closed under
intersections is acyclic. -/
theorem isAcyclicNear_biUnion (hd : IsStableUnderExtDeriv P) (𝒞 : Set (Set M))
    (hc : ∀ C ∈ 𝒞, IsCompact C) (hi : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, C ∩ D ∈ 𝒞)
    (hac : ∀ C ∈ 𝒞, IsAcyclicNear P C) {ι : Type*} (s : Finset ι) (C : ι → Set M)
    (hC : ∀ i ∈ s, C i ∈ 𝒞) : IsAcyclicNear P (⋃ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on generalizing C with
  | empty => simpa using isAcyclicNear_empty (P := P)
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine IsAcyclicNear.union hd (hc _ (hC a (Finset.mem_insert_self a s)))
      (s.finite_toSet.isCompact_biUnion fun i hi => hc _ (hC i (Finset.mem_insert_of_mem hi)))
      (hac _ (hC a (Finset.mem_insert_self a s)))
      (ih C fun i hi => hC i (Finset.mem_insert_of_mem hi)) ?_
    rw [inter_iUnion₂]
    exact ih _ fun i hi' =>
      hi _ (hC a (Finset.mem_insert_self a s)) _ (hC i (Finset.mem_insert_of_mem hi'))

end General

section Boundary

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] {R : Set M}
  (hRc : IsClosed R) (hRb : R ⊆ (𝓡∂ n).boundary M)
  (hRo : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → y ∈ R)

include hRc hRb hRo in
/-- A compact part of `R` inside the domain of a chart, whose image is convex, is acyclic. -/
theorem isAcyclicNear_image_of_convex {c : M} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsCompact C) (hCc : Convex ℝ C) (hCt : C ⊆ (extChartAt (𝓡∂ n) c).target)
    (hCR : ∀ z ∈ C, (extChartAt (𝓡∂ n) c).symm z ∈ R) :
    IsAcyclicNear (I := 𝓡∂ n) (tangentialZero R) ((extChartAt (𝓡∂ n) c).symm '' C) := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · rw [image_empty]
    exact isAcyclicNear_empty
  set e := extChartAt (𝓡∂ n) c
  intro q U hU hCU
  -- an open set of the model space over `U`
  obtain ⟨A, hA, hAeq⟩ := (_root_.continuousOn_iff'.1
    (continuousOn_extChartAt_symm (I := 𝓡∂ n) c)) U hU
  set G := A ∩ (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) c).target
  have hG : IsOpen G := hA.inter ((chartAt (EuclideanHalfSpace n) c).open_target.preimage
    (𝓡∂ n).continuous_symm)
  have hGsub : ∀ z ∈ G ∩ range (𝓡∂ n), z ∈ e.target ∧ e.symm z ∈ U := fun z hz => by
    have hzt : z ∈ e.target := by
      rw [extChartAt_target]
      exact ⟨hz.1.2, hz.2⟩
    exact ⟨hzt, (hAeq.symm ▸ ⟨hz.1.1, hzt⟩ : z ∈ e.symm ⁻¹' U ∩ e.target).1⟩
  have hCG : C ⊆ G := fun z hz => by
    have hzA : z ∈ A ∩ e.target := hAeq ▸ ⟨hCU (mem_image_of_mem _ hz), hCt hz⟩
    rw [extChartAt_target] at hzA
    exact ⟨hzA.1, hzA.2.1⟩
  obtain ⟨δ, hδ, hδG⟩ := hC.exists_thickening_subset_open hG hCG
  have hOt : thickening δ C ∩ range (𝓡∂ n) ⊆ e.target := fun z hz =>
    (hGsub z ⟨hδG hz.1, hz.2⟩).1
  set V := e.source ∩ e ⁻¹' thickening δ C
  have hVU : V ⊆ U := fun x hx => by
    have := (hGsub (e x) ⟨hδG hx.2, extChartAt_target_subset_range c (e.map_source hx.1)⟩).2
    rwa [e.left_inv hx.1] at this
  have hCV : ∀ z ∈ C, e.symm z ∈ V := fun z hz => ⟨e.map_target (hCt hz), by
    rw [mem_preimage, e.right_inv (hCt hz)]
    exact self_subset_thickening hδ C hz⟩
  refine ⟨V, (continuousOn_extChartAt c).isOpen_inter_preimage (isOpen_extChartAt_source c)
    isOpen_thickening, by rintro _ ⟨z, hz, rfl⟩; exact hCV z hz, hVU,
    (cocyclesOn_anti hVU q).trans ?_⟩
  cases q with
  | zero =>
    intro η hη x hx
    have hzero : η (e.symm p) ![] = 0 :=
      (hη.1 _ (hCV p hp)).2 (hCR p hp) ![] fun i => i.elim0
    exact ContinuousAlternatingMap.ext fun v =>
      (apply_eq_apply_of_convex isOpen_thickening (hCc.thickening δ) hOt hη hx (hCV p hp) v).trans
        hzero
  | succ l =>
    exact cocyclesOn_le_coboundariesOn_of_convex hRc hRb hRo isOpen_thickening (hCc.thickening δ)
      hOt l

variable [T2Space M] [SigmaCompactSpace M]

include hRc hRb hRo in
/-- A compact part of `R` inside the domain of a chart is acyclic. -/
theorem isAcyclicNear_of_subset_source {c : M} {K : Set M} (hK : IsCompact K) (hKR : K ⊆ R)
    (hKc : K ⊆ (extChartAt (𝓡∂ n) c).source) :
    IsAcyclicNear (I := 𝓡∂ n) (tangentialZero R) K := by
  set e := extChartAt (𝓡∂ n) c
  refine isAcyclicNear_of_forall_exists_between fun U hU hKU => ?_
  set W : Set (EuclideanSpace ℝ (Fin n)) := {z | z 0 = 0}
  have hWc : Convex ℝ W := (convex_singleton (0 : ℝ)).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap
  have hWcl : IsClosed W :=
    isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous continuous_const
  set 𝒞 : Set (Set M) := (fun C => e.symm '' C) ''
    {C | IsCompact C ∧ Convex ℝ C ∧ C ⊆ e.target ∧ ∀ z ∈ C, e.symm z ∈ R}
  have hcomp : ∀ D ∈ 𝒞, IsCompact D := by
    rintro _ ⟨C, ⟨hC, -, hCt, -⟩, rfl⟩
    exact hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)
  have hinter : ∀ D ∈ 𝒞, ∀ D' ∈ 𝒞, D ∩ D' ∈ 𝒞 := by
    rintro _ ⟨C, ⟨hC, hCc, hCt, hCR⟩, rfl⟩ _ ⟨C', ⟨hC', hC'c, hC't, -⟩, rfl⟩
    exact ⟨C ∩ C', ⟨hC.inter hC', hCc.inter hC'c, inter_subset_left.trans hCt,
      fun z hz => hCR z hz.1⟩, e.symm.injOn.image_inter (s := C) (t := C') hCt hC't⟩
  have hac : ∀ D ∈ 𝒞, IsAcyclicNear (I := 𝓡∂ n) (tangentialZero R) D := by
    rintro _ ⟨C, ⟨hC, hCc, hCt, hCR⟩, rfl⟩
    exact isAcyclicNear_image_of_convex hRc hRb hRo hC hCc hCt hCR
  have hsmall : ∀ x ∈ K, ∃ r > 0, closedBall (e x) r ∩ range (𝓡∂ n) ⊆ e.target ∩ e.symm ⁻¹' U :=
      fun x hx => by
    have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝[range (𝓡∂ n)] (e x) := by
      refine inter_mem (extChartAt_target_mem_nhdsWithin' (hKc hx)) ?_
      refine mem_nhdsWithin_of_mem_nhds ?_
      exact (continuousAt_extChartAt_symm' (hKc hx)).preimage_mem_nhds
        (hU.mem_nhds (by rw [e.left_inv (hKc hx)]; exact hKU hx))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨r / 2, half_pos hr,
      fun z hz => hsub ⟨closedBall_subset_ball (half_lt_self hr) hz.1, hz.2⟩⟩
  choose r hr hrsub using hsmall
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover'
    (fun x hx => e.source ∩ e ⁻¹' ball (e x) (r x hx)) fun x hx =>
      inter_mem ((isOpen_extChartAt_source c).mem_nhds (hKc hx))
        ((continuousAt_extChartAt' (hKc hx)).preimage_mem_nhds (ball_mem_nhds _ (hr x hx)))
  have hbd : ∀ x ∈ e.source, x ∈ R → e x ∈ W := fun x hx hxR =>
    (isBoundaryPoint_iff_extChartAt_apply_zero hx).1 (hRb hxR)
  refine ⟨⋃ a ∈ s, e.symm '' (closedBall (e a.1) (r a.1 a.2) ∩ range (𝓡∂ n) ∩ W),
    fun x hx => ?_, iUnion₂_subset fun a _ => ?_, isAcyclicNear_biUnion
      (isStableUnderExtDeriv_tangentialZero hRb hRo) 𝒞 hcomp hinter hac s _ fun a _ => ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨a, ha, e x, ⟨⟨ball_subset_closedBall hxa.2,
      extChartAt_target_subset_range c (e.map_source hxa.1)⟩, hbd x hxa.1 (hKR hx)⟩,
      e.left_inv hxa.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hrsub a.1 a.2 hz.1).2
  · have ha0 : e a.1 ∈ W := hbd a.1 (hKc a.2) (hKR a.2)
    have hcb : e a.1 ∈ closedBall (e a.1) (r a.1 a.2) ∩ range (𝓡∂ n) ∩ W :=
      ⟨⟨mem_closedBall_self (hr a.1 a.2).le,
        extChartAt_target_subset_range c (e.map_source (hKc a.2))⟩, ha0⟩
    have hSc : Convex ℝ (closedBall (e a.1) (r a.1 a.2) ∩ range (𝓡∂ n) ∩ W) :=
      ((convex_closedBall _ _).inter (𝓡∂ n).convex_range).inter hWc
    have hSt : closedBall (e a.1) (r a.1 a.2) ∩ range (𝓡∂ n) ∩ W ⊆ e.target :=
      fun z hz => (hrsub a.1 a.2 hz.1).1
    refine mem_image_of_mem _ ⟨((isCompact_closedBall _ _).inter_right
      (𝓡∂ n).isClosed_range).inter_right hWcl, hSc, hSt, fun z hz => ?_⟩
    refine symm_mem_of_convex hRc hRo hSc hSt hcb ha0 hz hz.2 ?_
    rw [e.left_inv (hKc a.2)]
    exact hKR a.2

include hRc hRb hRo in
/-- **Closed forms which vanish on the vectors tangent to `R` are exact near `R`**, for a
compact part `R` of the boundary which is closed and open in it. -/
theorem isAcyclicNear_tangentialZero [CompactSpace M] :
    IsAcyclicNear (I := 𝓡∂ n) (tangentialZero R) R := by
  have hnhds : ∀ x : M, ∃ L, IsCompact L ∧ L ∈ 𝓝 x ∧ L ⊆ (extChartAt (𝓡∂ n) x).source := fun x => by
    obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset (isOpen_extChartAt_source (I := 𝓡∂ n) x)
      (mem_extChartAt_source x)
    exact ⟨L, hL, mem_interior_iff_mem_nhds.1 hxL, hLs⟩
  choose L hLc hLn hLs using hnhds
  obtain ⟨s, -, hs⟩ := hRc.isCompact.elim_nhds_subcover L fun x _ => hLn x
  have h := isAcyclicNear_biUnion (isStableUnderExtDeriv_tangentialZero hRb hRo)
    {D | IsCompact D ∧ D ⊆ R ∧ ∃ c, D ⊆ (extChartAt (𝓡∂ n) c).source} (fun D hD => hD.1)
    (fun D hD D' hD' => ⟨hD.1.inter hD'.1, inter_subset_left.trans hD.2.1,
      hD.2.2.imp fun _ h => inter_subset_left.trans h⟩)
    (fun D hD => hD.2.2.elim fun _ h =>
      isAcyclicNear_of_subset_source hRc hRb hRo hD.1 hD.2.1 h)
    s (fun x => R ∩ L x) fun x _ => ⟨(hLc x).inter_left hRc, inter_subset_left, x,
      inter_subset_right.trans (hLs x)⟩
  rwa [← inter_iUnion₂, inter_eq_left.2 hs] at h

end Boundary

end Manifold.LocalCohomology
