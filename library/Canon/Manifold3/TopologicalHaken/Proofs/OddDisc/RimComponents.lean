/-
The rim test on the components of a listed manifold.
-/
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComplete
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents

/-!
# The rim test component by component

When the rim test passes every component of a listed manifold without involutions, a closed curve
off the marked lines of the boundary that is not null-homotopic there is not so in the manifold.
Conversely an injective open rim passes every component.

## Main results

* `NormalSurfaces.Haken.not_nullhomotopic_of_forall_isPassingRim`.
* `NormalSurfaces.Haken.forall_isPassingRim_of_isPi1Injective`.
-/

open Set Filter Topology Canon Manifold3

namespace NormalSurfaces.Haken

variable {c : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)} {l : List ℕ}

/-- A component lies open and closed in the space of its list. -/
theorem isOpenEmbedding_inclusion_componentList (hl : l ∈ c.2) :
    IsOpenEmbedding (inclusion (tetrahedraSpace_componentList_subset hl)) ∧
      IsClosed (range (inclusion (tetrahedraSpace_componentList_subset hl))) := by
  have h : range (inclusion (tetrahedraSpace_componentList_subset hl)) =
      Subtype.val ⁻¹' (tetrahedraSpace (componentList c l)) := range_inclusion _
  have hclopen := isClopen_componentList_space hl
  exact ⟨⟨IsEmbedding.inclusion _, h ▸ hclopen.2⟩, h ▸ hclopen.1⟩

/-- The group of a component injects. -/
theorem injective_map_inclusion_componentList (hl : l ∈ c.2)
    (x : tetrahedraSpace (componentList c l)) :
    Function.Injective (FundamentalGroup.map (⟨inclusion (tetrahedraSpace_componentList_subset hl),
      continuous_inclusion _⟩ :
      C(tetrahedraSpace (componentList c l), tetrahedraSpace c)) x) := by
  refine fundamentalGroup_map_injective_of_relClopen _ ?_ (fun y hy => ?_) x
  · rw [isClosed_componentList_space.closure_eq]
    exact inter_subset_left
  · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (isClopen_componentList_space hl).2
    have hmem : ∀ p : tetrahedraSpace c, (p : Fin (c.1 + 1) → ℝ) ∈ O ↔
        (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList c l) := fun p =>
      Set.ext_iff.1 hO' p
    filter_upwards [hO.mem_nhds ((hmem ⟨y, tetrahedraSpace_componentList_subset hl hy⟩).2 hy)]
      with v hv hvc using (hmem ⟨v, hvc⟩).1 hv

/-- A set injective on fundamental groups meets an open and closed set in one. -/
theorem isPi1Injective_inter_isClopen {M : Type*} [TopologicalSpace M] {S W : Set M}
    (hS : Canon.IsPi1Injective S) (hW : IsClopen W) : Canon.IsPi1Injective (S ∩ W) := fun x => by
  have hin := fundamentalGroup_map_injective_of_relClopen (U := S) (V := S ∩ W)
    inter_subset_left (fun y hy => ⟨hy.2, hW.1.closure_eq.subset
      (closure_mono inter_subset_right hy.1)⟩)
    (fun y hy => (eventually_mem_nhds_iff.2 (hW.2.mem_nhds hy.2)).mono fun v hv hvS =>
      ⟨hvS, mem_of_mem_nhds hv⟩) x
  intro p q h
  refine hin (hS ⟨x.1, x.2.1⟩ ?_)
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  exact h

/-- **A passed component test sees every compression**: a closed curve off the marked lines of
the boundary that is not null-homotopic there is not null-homotopic in the manifold. -/
theorem not_nullhomotopic_of_forall_isPassingRim (hc : IsTetrahedronList c)
    (hX : IsOrientableManifold 3 (tetrahedraSpace c))
    (hno : ∀ (x : tetrahedraSpace c) (g : FundamentalGroup (tetrahedraSpace c) x),
      g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines (c.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace c))
    (hpass : ∀ e ∈ componentsList c, isPassingRim e z = true)
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace c))}
    (hγz : ∀ t, ((γ t).1 : Fin (c.1 + 1) → ℝ) ∉ avoidedLines (c.1 + 1) z)
    (hγ : ¬ γ.Nullhomotopic) :
    ¬ ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace c), tetrahedraSpace c)).comp γ).Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  obtain ⟨l, hl, hmem, hxl⟩ := exists_mem_componentsList (γ 1).1.2
  obtain ⟨hi, hcl⟩ := isOpenEmbedding_inclusion_componentList hl
  set i := inclusion (tetrahedraSpace_componentList_subset hl)
  -- the whole null homotopy stays in the component
  have : ConnectedSpace Circle := inferInstance
  have hin : ∀ q, H q ∈ range i := fun q =>
    ((isPreconnected_range H.continuous).subset_isClopen ⟨hcl, hi.isOpen_range⟩
      ⟨_, ⟨(0, 1), rfl⟩, by
        rw [H.apply_zero]
        exact ⟨⟨_, hxl⟩, rfl⟩⟩) ⟨q, rfl⟩
  choose H' hH' using hin
  have hH'c : Continuous H' := hi.isEmbedding.continuous_iff.2 (by
    rw [show i ∘ H' = H from funext hH']
    exact H.continuous)
  have hb : ∀ t, H' (0, t) ∈ manifoldBoundary 3 (tetrahedraSpace (componentList c l)) := fun t => by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi, hH', H.apply_zero]
    exact (γ t).2
  let γ' : C(Circle, manifoldBoundary 3 (tetrahedraSpace (componentList c l))) :=
    ⟨fun t => ⟨H' (0, t), hb t⟩, (hH'c.comp (by fun_prop)).subtype_mk _⟩
  let j : C(manifoldBoundary 3 (tetrahedraSpace (componentList c l)),
      manifoldBoundary 3 (tetrahedraSpace c)) :=
    ⟨fun p => ⟨i p.1, (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi p.1).2 p.2⟩,
      (hi.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hval : ∀ t, i (γ' t).1 = (γ t).1 := fun t => (hH' (0, t)).trans (H.apply_zero t)
  have : Nonempty (tetrahedraSpace (componentList c l)) := ⟨⟨_, hxl⟩⟩
  have : ConnectedSpace (tetrahedraSpace (componentList c l)) :=
    isConnected_iff_connectedSpace.1
      (isConnected_componentList (ne_nil_and_le_of_isTetrahedronList hc) hl)
  have hfalse := isPassingRim_eq_false_of_loop (γ := γ') (z := z)
    (isTetrahedronList_componentList hc hl) (hX.of_isOpenEmbedding hi) (fun x g hg => ?_)
    (fun p hp => (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi p).1 (hz (a := i p) hp))
    (fun t => by
      have h := hγz t
      rwa [← hval t] at h)
    (fun h => hγ (by
      have := h.comp_right j
      rwa [show j.comp γ' = γ from ContinuousMap.ext fun t => Subtype.ext (hval t)] at this))
    ⟨H' (1, 1), ⟨{
      toFun := H'
      continuous_toFun := hH'c
      map_zero_left := fun t => rfl
      map_one_left := fun t => hi.injective (by
        show i (H' (1, t)) = i (H' (1, 1))
        rw [hH', hH', H.apply_one, H.apply_one]
        rfl) }⟩⟩
  · rw [hpass _ hmem] at hfalse
    exact Bool.noConfusion hfalse
  · -- the component embeds its group
    refine injective_map_inclusion_componentList hl x ?_
    rw [map_one]
    exact hno _ _ (by rw [← map_mul, hg, map_one])

/-- **An injective open rim passes every component.** -/
theorem forall_isPassingRim_of_isPi1Injective (hc : IsTetrahedronList c)
    (hX : IsOrientableManifold 3 (tetrahedraSpace c))
    (h : Canon.IsPi1Injective (openRim c z)) : ∀ e ∈ componentsList c, isPassingRim e z = true := by
  intro e he
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  obtain ⟨hi, -⟩ := isOpenEmbedding_inclusion_componentList hl
  obtain ⟨x, hx⟩ := (isConnected_componentList (ne_nil_and_le_of_isTetrahedronList hc) hl).1
  have : Nonempty (tetrahedraSpace (componentList c l)) := ⟨⟨x, hx⟩⟩
  refine isPassingRim_of_isPi1Injective (isTetrahedronList_componentList hc hl)
    (hX.of_isOpenEmbedding hi) ?_
  have hpre : openRim (componentList c l) z =
      inclusion (tetrahedraSpace_componentList_subset hl) ⁻¹' openRim c z := by
    ext p
    exact and_congr_left' (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) hi p).symm
  rw [hpre]
  refine Canon.IsPi1Injective.of_image hi.isEmbedding ?_
  rw [image_preimage_eq_inter_range]
  exact isPi1Injective_inter_isClopen h
    ⟨(isOpenEmbedding_inclusion_componentList hl).2, hi.isOpen_range⟩

end NormalSurfaces.Haken
