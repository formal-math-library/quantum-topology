/-
Disjoint arcs of a marked surface that are isotopic one by one are isotopic all at once.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.Basis.Irreducible
import Canon.Lemmas.MarkedSurface.Parallel.Product

/-!
# Isotopies of several disjoint arcs

Let finitely many arcs run between marked points of a surface, each between two different ones, and
let them meet in marked points only.  Their union is an irreducible diagram, because it contains no
circle through fewer than two marked points.  Its class in the skein algebra is the product of the
classes of the arcs, and irreducible diagrams with the same class are isotopic.  So a second family,
whose arcs are isotopic to the given ones one by one, is isotopic to the given one all at once.

## Main definition and results

* `MarkedSurface.IsArcFamily`: such families of arcs.
* `MarkedSurface.IsArcFamily.isIrreducible`: their unions are irreducible diagrams.
* `MarkedSurface.IsArcFamily.ambientIsotopic_iUnion`: two such families.
* `MarkedSurface.IsArcFamily.exists_isotopy`: one isotopy carries every arc to its partner.
-/

open Set Topology
open scoped Manifold ContDiff unitInterval

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {κ : Type*}

/-- The paths `γ i` run between different marked points, do not meet themselves, avoid the marked
points in between, and meet one another in marked points only. -/
structure IsArcFamily (M : Set S) (γ : κ → I → S) : Prop where
  /-- The paths are continuous. -/
  continuous : ∀ i, Continuous (γ i)
  /-- They do not meet themselves. -/
  injective : ∀ i, Function.Injective (γ i)
  /-- They start at marked points. -/
  zero_mem : ∀ i, γ i 0 ∈ M
  /-- They end at marked points. -/
  one_mem : ∀ i, γ i 1 ∈ M
  /-- They avoid the marked points in between. -/
  notMem : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ M
  /-- They meet one another in marked points only. -/
  inter_subset : ∀ i j, i ≠ j → range (γ i) ∩ range (γ j) ⊆ M

namespace IsArcFamily

variable {M : Set S} {γ γ' : κ → I → S}

/-- The marked points on an arc are its ends. -/
theorem eq_of_mem (h : IsArcFamily M γ) {i : κ} {x : S} (hx : x ∈ range (γ i)) (hxM : x ∈ M) :
    x = γ i 0 ∨ x = γ i 1 := by
  obtain ⟨t, rfl⟩ := hx
  by_cases h0 : t = 0
  · exact Or.inl (by rw [h0])
  by_cases h1 : t = 1
  · exact Or.inr (by rw [h1])
  exact absurd hxM (h.notMem i t h0 h1)

/-- Homeomorphisms carry such families to such families. -/
theorem image {T : Type*} [TopologicalSpace T] (h : IsArcFamily M γ) (e : S ≃ₜ T) :
    IsArcFamily (e '' M) fun i t => e (γ i t) where
  continuous i := e.continuous.comp (h.continuous i)
  injective i := e.injective.comp (h.injective i)
  zero_mem i := mem_image_of_mem e (h.zero_mem i)
  one_mem i := mem_image_of_mem e (h.one_mem i)
  notMem i t h0 h1 := fun hm => h.notMem i t h0 h1 (e.injective.mem_set_image.1 hm)
  inter_subset i j hij := by
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    exact mem_image_of_mem e (h.inter_subset i j hij ⟨⟨s, rfl⟩, t, e.injective ht⟩)

variable [T2Space S]

/-- A connected part of an arc with both ends is the whole arc. -/
theorem range_subset (h : IsArcFamily M γ) {i : κ} {s : Set S} (hs : IsPreconnected s)
    (hsub : s ⊆ range (γ i)) (h0 : γ i 0 ∈ s) (h1 : γ i 1 ∈ s) : range (γ i) ⊆ s := by
  have he := (h.continuous i).isClosedEmbedding (h.injective i)
  have hp : IsPreconnected (γ i ⁻¹' s) := by
    rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact hs
  rintro _ ⟨t, rfl⟩
  exact hp.Icc_subset h0 h1 ⟨unitInterval.nonneg', unitInterval.le_one'⟩

variable [Finite κ]

/-- A connected set on the arcs without marked points lies on one arc. -/
theorem exists_subset_range (h : IsArcFamily M γ) {s : Set S} (hs : IsPreconnected s)
    (hne : s.Nonempty) (hsM : Disjoint s M) (hsub : s ⊆ ⋃ i, range (γ i)) :
    ∃ i, s ⊆ range (γ i) := by
  have hcl : ∀ i, IsClosed (range (γ i)) := fun i => (isCompact_range (h.continuous i)).isClosed
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨i, fun y hy => by_contra fun hyi => ?_⟩
  obtain ⟨z, hz, hzi, hzj⟩ := isPreconnected_closed_iff.1 hs (range (γ i))
    (⋃ j ∈ {j | j ≠ i}, range (γ j)) (hcl i) ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j)
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hz)
      by_cases e : j = i
      · exact Or.inl (e ▸ hj)
      · exact Or.inr (mem_biUnion (s := {j | j ≠ i}) e hj)) ⟨x, hx, hxi⟩ ⟨y, hy, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
      exact mem_biUnion (s := {j | j ≠ i}) (fun e : j = i => hyi (e ▸ hj)) hj⟩
  obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzj
  exact disjoint_left.1 hsM hz (h.inter_subset j i hj ⟨hzj, hzi⟩)

/-- The arcs carry no circle through fewer than two marked points. -/
theorem not_range_circle_subset (h : IsArcFamily M γ) {c : Circle → S} (hc : Continuous c)
    (hci : Function.Injective c) {z₀ : Circle} (hz₀ : ∀ z, z ≠ z₀ → c z ∉ M) :
    ¬ range c ⊆ ⋃ i, range (γ i) := by
  intro hsub
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z₀
  set f : ℝ → S := c ∘ Circle.exp with hf
  have hfc : Continuous f := hc.comp Circle.exp.continuous
  have hpi := Real.two_pi_pos
  obtain ⟨i, hi⟩ := h.exists_subset_range (s := f '' Ioo a (a + 2 * Real.pi))
    (isPreconnected_Ioo.image f hfc.continuousOn)
    ((nonempty_Ioo.2 (by linarith)).image f) (disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩
      refine hz₀ _ fun e => ?_
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have h1 : 0 < (m : ℝ) * (2 * Real.pi) := by linarith [ht.1]
      have h2 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
      have h3 : 0 < m := by exact_mod_cast (pos_iff_pos_of_mul_pos h1).2 hpi
      have h4 : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hpi.le
      omega)) (by
      rintro _ ⟨t, -, rfl⟩
      exact hsub ⟨_, rfl⟩)
  have hcl : IsClosed (range (γ i)) := (isCompact_range (h.continuous i)).isClosed
  have hall : ∀ z, c z ∈ range (γ i) := by
    intro z
    obtain ⟨b, rfl⟩ := Circle.exp_surjective z
    have hb : Circle.exp b = Circle.exp (toIcoMod hpi a b) := by
      refine Circle.exp_eq_exp.2 ⟨toIcoDiv hpi a b, ?_⟩
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    rw [hb]
    have hm := Ico_subset_Icc_self (toIcoMod_mem_Ico hpi a b)
    rw [← closure_Ioo (by linarith)] at hm
    exact closure_minimal hi hcl (image_closure_subset_closure_image hfc ⟨_, hm, rfl⟩)
  let e := ((h.continuous i).isClosedEmbedding (h.injective i)).isEmbedding.toHomeomorph
  refine Circle.not_injective_of_continuous (f := fun z => (e.symm ⟨c z, hall z⟩ : ℝ))
    (continuous_subtype_val.comp (e.symm.continuous.comp (hc.subtype_mk _))) fun z w hzw => ?_
  exact hci (congrArg Subtype.val (e.symm.injective (Subtype.ext hzw)))

/-- No disc is bounded by a circle on the arcs with fewer than two marked points. -/
theorem not_isDisk (h : IsArcFamily M γ) {B C : Set S} (hB : IsDisk B C) {p : S}
    (hC : C ⊆ ⋃ i, range (γ i)) (hp : C ∩ M ⊆ {p}) : False := by
  obtain ⟨f, hf, -, rfl⟩ := hB
  let j : Circle → Metric.closedBall (0 : ℂ) 1 := fun z =>
    ⟨z, by rw [mem_closedBall_zero_iff, z.norm_coe]⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hji : Function.Injective j := fun z w e =>
    Subtype.ext (congrArg (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ)) e)
  have hmem : ∀ z, f (j z) ∈ f '' {w | ‖(w : ℂ)‖ = 1} := fun z => ⟨j z, z.norm_coe, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ z, z ≠ z₀ → f (j z) ∉ M := by
    by_cases hex : ∃ z₀, f (j z₀) ∈ M
    · obtain ⟨z₀, h0⟩ := hex
      exact ⟨z₀, fun z hz hzM => hz (hji (hf.injective
        ((hp ⟨hmem z, hzM⟩).trans (hp ⟨hmem z₀, h0⟩).symm)))⟩
    · exact ⟨1, fun z _ hzM => hex ⟨z, hzM⟩⟩
  exact h.not_range_circle_subset (hf.continuous.comp hj) (hf.injective.comp hji) hz₀
    (range_subset_iff.2 fun z => hC (hmem z))

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Disjoint arcs between different marked points form an irreducible diagram.** -/
theorem isIrreducible (h : IsArcFamily M γ)
    (hb : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ (𝓡∂ 2).boundary S) :
    IsIrreducible M (⋃ i, range (γ i)) := by
  have hinj : ∀ i s t, γ i s = γ i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
    fun i s t e => Or.inl (h.injective i e)
  have hint : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ M ∧ γ i t ∉ (𝓡∂ 2).boundary S :=
    fun i t h0 h1 => ⟨h.notMem i t h0 h1, hb i t h0 h1⟩
  refine ⟨isCurveDiagram_iUnion_range h.continuous h.zero_mem h.one_mem hinj hint
    h.inter_subset, fun x hx hxM => ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    refine (planarAt_line_range (h.continuous i) (h.zero_mem i) (h.one_mem i) (hinj i)
      (hint i) hxi hxM).of_inter_eq (U := (⋃ j ∈ {j | j ≠ i}, range (γ j))ᶜ)
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (h.continuous j)).isClosed).isOpen_compl (fun hU => ?_) ?_
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hU
      exact hxM (h.inter_subset j i hj ⟨hxj, hxi⟩)
    · ext y
      refine ⟨fun hy => ⟨mem_iUnion.2 ⟨i, hy.1⟩, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy.1
      by_cases e : j = i
      · exact e ▸ hj
      · exact absurd (mem_biUnion (s := {j | j ≠ i}) e hj) hy.2
  · rintro K' ⟨B, C, hB, hK, -, hP, -⟩
    obtain ⟨f, hf, rfl, rfl⟩ := id hB
    exact h.not_isDisk hB (p := f 0) (hK ▸ subset_union_right) fun x hx =>
      absurd (hP.subset ⟨image_subset_range _ _ hx.1, hx.2⟩) (notMem_empty x)
  · rintro K' p ⟨B, C, hB, hK, -, hP, -⟩
    obtain ⟨f, hf, rfl, rfl⟩ := id hB
    exact h.not_isDisk hB (hK ▸ subset_union_right) fun x hx =>
      hP.subset ⟨image_subset_range _ _ hx.1, hx.2⟩
  · rintro ⟨B, C, K', p, hB, -, hK, -, hP, -⟩
    obtain ⟨f, hf, rfl, rfl⟩ := id hB
    exact h.not_isDisk hB (hK ▸ subset_union_right) fun x hx =>
      hP.subset ⟨image_subset_range _ _ hx.1, hx.2⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H S] [IsManifold J ∞ S] [SecondCountableTopology S]
  [CompactSpace S]

/-- **Families of arcs that are isotopic one by one are isotopic all at once.** -/
theorem ambientIsotopic_iUnion (hSM : IsMarkedSurface J S M) (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    (h : IsArcFamily M γ) (hb : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ (𝓡∂ 2).boundary S)
    (h' : IsArcFamily M γ') (hb' : ∀ i t, t ≠ 0 → t ≠ 1 → γ' i t ∉ (𝓡∂ 2).boundary S)
    (hi : ∀ i, AmbientIsotopic M (range (γ i)) (range (γ' i))) :
    AmbientIsotopic M (⋃ i, range (γ i)) (⋃ i, range (γ' i)) := by
  have := Fintype.ofFinite κ
  have hcd : ∀ {β : κ → I → S}, IsArcFamily M β →
      (∀ i t, t ≠ 0 → t ≠ 1 → β i t ∉ (𝓡∂ 2).boundary S) → ∀ i, IsCurveDiagram M (range (β i)) :=
    fun hβ hβb i => isCurveDiagram_range (hβ.continuous i) (hβ.zero_mem i) (hβ.one_mem i)
      (fun s t e => Or.inl (hβ.injective i e)) fun t h0 h1 => ⟨hβ.notMem i t h0 h1, hβb i t h0 h1⟩
  have hmk : ∀ {β : κ → I → S}, IsArcFamily M β →
      (∀ i t, t ≠ 0 → t ≠ 1 → β i t ∉ (𝓡∂ 2).boundary S) →
      SkeinAlgebra.mk M (⋃ i, range (β i)) = ∏ i, SkeinAlgebra.mk M (range (β i)) :=
    fun hβ hβb => by
      simpa using mk_biUnion_eq_prod hSM.finite Finset.univ (fun i _ => hcd hβ hβb i)
        fun i _ j _ hij => hβ.inter_subset i j hij
  refine ((irreducible_basis hSM hS).2.2 _ _ (h.isIrreducible hb) (h'.isIrreducible hb')).1 ?_
  rw [hmk h hb, hmk h' hb']
  exact Finset.prod_congr rfl fun i _ =>
    SkeinAlgebra.mk_eq_of_ambientIsotopic (hcd h hb i) (hcd h' hb' i) (hi i)

/-- **One isotopy carries every arc to its partner**, if the arcs are isotopic to their partners one
by one and no two of them have the same ends. -/
theorem exists_isotopy (hSM : IsMarkedSurface J S M) (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    (h : IsArcFamily M γ) (hb : ∀ i t, t ≠ 0 → t ≠ 1 → γ i t ∉ (𝓡∂ 2).boundary S)
    (h' : IsArcFamily M γ') (hb' : ∀ i t, t ≠ 0 → t ≠ 1 → γ' i t ∉ (𝓡∂ 2).boundary S)
    (hi : ∀ i, AmbientIsotopic M (range (γ i)) (range (γ' i)))
    (h0 : ∀ i, γ' i 0 = γ i 0) (h1 : ∀ i, γ' i 1 = γ i 1)
    (hends : ∀ i j, γ i 0 ∈ range (γ j) → γ i 1 ∈ range (γ j) → i = j) :
    ∃ H : I → S ≃ₜ S, Continuous (fun x : I × S => H x.1 x.2) ∧ H 0 = Homeomorph.refl S ∧
      (∀ t, ∀ x ∈ M, H t x = x) ∧ ∀ i, H 1 '' range (γ i) = range (γ' i) := by
  obtain ⟨H, hH, hH0, hfix, hH1⟩ := h.ambientIsotopic_iUnion hSM hS hb h' hb' hi
  refine ⟨H, hH, hH0, hfix, fun i => ?_⟩
  have hcont : Continuous fun t => H 1 (γ i t) := (H 1).continuous.comp (h.continuous i)
  have hne : ∀ t : I, t ∈ Ioo (0 : I) 1 → t ≠ 0 ∧ t ≠ 1 := fun t ht => ⟨ht.1.ne', ht.2.ne⟩
  -- the arc without its ends goes into one arc, and so does the arc
  obtain ⟨j, hj⟩ := h'.exists_subset_range (s := (fun t => H 1 (γ i t)) '' Ioo 0 1)
    (isPreconnected_Ioo.image _ hcont.continuousOn) ((nonempty_Ioo.2 zero_lt_one).image _)
    (disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩ hm
      refine h.notMem i t (hne t ht).1 (hne t ht).2 ?_
      rwa [← (H 1).injective (hfix 1 _ hm)])) (by
      rintro _ ⟨t, -, rfl⟩
      exact hH1.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)))
  have hsub : H 1 '' range (γ i) ⊆ range (γ' j) := by
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine closure_minimal hj (isCompact_range (h'.continuous j)).isClosed
      (image_closure_subset_closure_image hcont ⟨t, ?_, rfl⟩)
    rw [closure_Ioo zero_ne_one]
    exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  have hend : ∀ x ∈ M, x ∈ range (γ i) → x ∈ H 1 '' range (γ i) := fun x hx hxi =>
    ⟨x, hxi, hfix 1 x hx⟩
  have hmem : ∀ x ∈ M, x ∈ range (γ i) → x ∈ range (γ j) := fun x hx hxi => by
    rcases h'.eq_of_mem (hsub (hend x hx hxi)) hx with e | e
    · exact ⟨0, by rw [e, h0]⟩
    · exact ⟨1, by rw [e, h1]⟩
  obtain rfl := hends i j (hmem _ (h.zero_mem i) ⟨0, rfl⟩) (hmem _ (h.one_mem i) ⟨1, rfl⟩)
  refine hsub.antisymm (h'.range_subset ((isPreconnected_range (h.continuous i)).image _
    (H 1).continuous.continuousOn) hsub ?_ ?_)
  · rw [h0]
    exact hend _ (h.zero_mem i) ⟨0, rfl⟩
  · rw [h1]
    exact hend _ (h.one_mem i) ⟨1, rfl⟩

end IsArcFamily

end MarkedSurface
