/-
The parity of the frames along the boundary of a formally immersed surface.
-/
import Canon.Lemmas.Surface.FrameParity.BoundaryCircles
import Canon.Lemmas.Topology.PermuteComponents

/-!
# Frames along the boundary of a surface

Let a compact surface have a formal immersion in `ℝ³`, and let a second vector field along its
boundary be independent of the velocity of the boundary and of the transverse field.  With the
transverse field it gives every boundary circle a loop of frames, and the opposites of the signs of
these loops have product one.  The circles may be parametrised continuously.

## Main results

* `Surface.exists_equiv_comp_homeomorph`: two families of disjoint circles with the same union.
* `Surface.FormalImmersion.exists_circles_boundary`: the boundary consists of circles.
* `Surface.FormalImmersion.prod_neg_loopSign_eq_one`: the product of the signs.
-/

open Set Function Topology Manifold Skein.FrameSign Matrix
open scoped ContDiff

noncomputable section

namespace Surface

/-- Two finite families of disjoint embedded circles with the same union consist of the same circles
up to the parametrisation. -/
theorem exists_equiv_comp_homeomorph {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    [Finite κ] {c : ι → C(Circle, X)} {γ : κ → C(Circle, X)} (hc : ∀ i, Injective (c i))
    (hγ : ∀ k, Injective (γ k)) (hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (h : ⋃ i, range (c i) = ⋃ k, range (γ k)) :
    ∃ σ : ι ≃ κ, ∀ i, ∃ e : Circle ≃ₜ Circle, c i = (γ (σ i)).comp (e : C(Circle, Circle)) := by
  have hp : ∀ i, ∃ k, range (c i) ⊆ range (γ k) := fun i => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h ▸ mem_iUnion_of_mem i (mem_range_self (1 : Circle)))
    exact ⟨k, (isPreconnected_range (c i).continuous).subset_of_subset_iUnion_of_isClosed
      (fun k => (isCompact_range (γ k).continuous).isClosed) hγd
      (h ▸ subset_iUnion (fun i => range (c i)) i) ⟨_, mem_range_self 1, hk⟩⟩
  have hq : ∀ k, ∃ i, range (γ k) ⊆ range (c i) := fun k => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h ▸ mem_iUnion_of_mem k (mem_range_self (1 : Circle)))
    exact ⟨i, (isPreconnected_range (γ k).continuous).subset_of_subset_iUnion_of_isClosed
      (fun i => (isCompact_range (c i).continuous).isClosed) hcd
      (h ▸ subset_iUnion (fun k => range (γ k)) k) ⟨_, mem_range_self 1, hi⟩⟩
  choose p hp using hp
  choose q hq using hq
  have hqp : ∀ i, q (p i) = i := fun i => by
    by_contra hne
    exact disjoint_left.1 (hcd hne) (hq _ (hp i (mem_range_self 1))) (mem_range_self 1)
  have hpq : ∀ k, p (q k) = k := fun k => by
    by_contra hne
    exact disjoint_left.1 (hγd hne) (hp _ (hq k (mem_range_self 1))) (mem_range_self 1)
  refine ⟨⟨p, q, hqp, hpq⟩, fun i => ?_⟩
  have hr : range (c i) = range (γ (p i)) :=
    (hp i).antisymm (by simpa only [hqp] using hq (p i))
  let e₁ := ((c i).continuous.isClosedEmbedding (hc i)).isEmbedding.toHomeomorph
  let e₂ := ((γ (p i)).continuous.isClosedEmbedding (hγ (p i))).isEmbedding.toHomeomorph
  refine ⟨(e₁.trans (Homeomorph.setCongr hr)).trans e₂.symm, ContinuousMap.ext fun z => ?_⟩
  exact (congrArg Subtype.val (e₂.apply_symm_apply (Homeomorph.setCongr hr (e₁ z)))).symm

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The product of the signs along the boundary of a connected surface. -/
theorem FormalImmersion.prod_neg_loopSign_eq_one_of_connectedSpace [ConnectedSpace F]
    (T : FormalImmersion (𝓡∂ 2) F)
    {V : F → Fin 3 → ℝ} (hV : Continuous V)
    (hli : ∀ γ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → (∀ t, γ t ∈ (𝓡∂ 2).boundary F) →
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0 →
        LinearIndependent ℝ ![T.map (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)), V (γ t),
          T.normal (γ t)])
    {ι : Type*} [Fintype ι] {c : ι → C(Circle, F)} (hc : ∀ i, Injective (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hb : ⋃ i, range (c i) = (𝓡∂ 2).boundary F) {κ : ι → C(Circle, Frame)}
    (hκ : ∀ i z, κ i z = flagFrame (V (c i z)) (T.normal (c i z))) :
    ∏ i, -loopSign (κ i) = 1 := by
  obtain ⟨m, γ, hγ, hreg, hγi, hγd, hγb, hprod⟩ := T.exists_boundaryCircles
  obtain ⟨σ, hσ⟩ := exists_equiv_comp_homeomorph hc hγi hd hγd (hb.trans hγb.symm)
  rw [← hprod]
  refine Fintype.prod_equiv σ _ _ fun i => congrArg Neg.neg ?_
  obtain ⟨e, he⟩ := hσ i
  set k := σ i
  let w := PuncturedTangentBundle.tangentLift (γ k) (hγ k) (hreg k)
  have hli' : ∀ z, LinearIndependent ℝ ![T.map (w z).1.1 (w z).1.2, V (γ k z), T.normal (γ k z)] :=
    fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have h := hli _ (hγ k) (fun t => hγb ▸ mem_iUnion_of_mem k (mem_range_self _)) t fun h0 =>
        hreg k t (ContinuousLinearMap.ext_ring h0)
      have h1 : (w (Circle.exp t)).1 = tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => γ k (Circle.exp t))
        ⟨t, (1 : ℝ)⟩ := circleVelocity_exp_eq_tangentMap (γ k) ((hγ k).of_le (by simp)) t
      rwa [h1]
  have hne : ∀ (u : ℝ) z, ((1 - u) • V (γ k z) + u • T.map (w z).1.1 (w z).1.2) ⨯₃
      T.normal (γ k z) ≠ 0 := fun u z => by
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
    intro a b hab
    have h := Fintype.linearIndependent_iff.1 (hli' z) ![a * u, a * (1 - u), b] (by
      rw [← hab, Fin.sum_univ_three, smul_add, smul_smul, smul_smul, add_comm ((a * (1 - u)) • _)]
      rfl)
    have h0 : a * u = 0 := h 0
    have h1 : a * (1 - u) = 0 := h 1
    exact ⟨by linarith, h 2⟩
  have hc : Continuous fun p : ℝ × Circle => flagFrame ((1 - p.1) • V (γ k p.2) +
      p.1 • T.map (w p.2).1.1 (w p.2).1.2) (T.normal (γ k p.2)) := by
    rw [← continuousOn_univ]
    refine continuousOn_flagFrame_comp (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun p _ => hne p.1 p.2
    · exact ((continuous_const.sub continuous_fst).smul
        (hV.comp ((γ k).continuous.comp continuous_snd))).add (continuous_fst.smul
          (T.continuous_map.comp (continuous_subtype_val.comp (w.continuous.comp continuous_snd))))
    · exact T.continuous_normal.comp ((γ k).continuous.comp continuous_snd)
  have hκ' : κ i = ContinuousMap.comp ⟨fun z => flagFrame (V (γ k z)) (T.normal (γ k z)),
      (hc.comp (Continuous.prodMk_right (0 : ℝ))).congr fun z => by simp⟩ (e : C(Circle, Circle)) :=
    ContinuousMap.ext fun z => by rw [hκ, he]; rfl
  rw [hκ', loopSign_comp_homeomorph]
  refine loopSign_eq_of_homotopic ⟨⟨⟨fun p => _, hc.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
      fun z => ?_, fun z => ?_⟩⟩
  · simp
  · simp
    rfl

section Component

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]

omit [CompactSpace F] in
/-- The components of a surface are clopen. -/
theorem isClopen_component (C : ConnectedComponents F) :
    IsClopen (ConnectedComponents.mk ⁻¹' {C} : Set F) :=
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  (isClopen_discrete {C}).preimage ConnectedComponents.continuous_coe

/-- A component of a surface, as an open set. -/
def component (C : ConnectedComponents F) : TopologicalSpace.Opens F :=
  ⟨ConnectedComponents.mk ⁻¹' {C}, (isClopen_component C).isOpen⟩

instance (C : ConnectedComponents F) : CompactSpace (component C) :=
  isCompact_iff_compactSpace.1 (isClopen_component C).isClosed.isCompact

omit [CompactSpace F] in
instance (C : ConnectedComponents F) : ConnectedSpace (component C) :=
  isConnected_iff_connectedSpace.1 (by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent)

end Component

/-- The boundary of a compact surface with a formal immersion consists of finitely many disjoint
circles. -/
theorem FormalImmersion.exists_circles_boundary (T : FormalImmersion (𝓡∂ 2) F) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → C(Circle, F)), (∀ i, Injective (c i)) ∧
      Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
      ⋃ i, range (c i) = (𝓡∂ 2).boundary F := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  have : Fintype (ConnectedComponents F) := Fintype.ofFinite _
  have hval := fun C : ConnectedComponents F =>
    isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (component C)
  choose m γ hγ hreg hγi hγd hγb hprod using fun C => (T.comap (hval C).contMDiff fun x =>
    ((hval C x).bijective_mfderiv (by simp)).1).exists_boundaryCircles
  refine ⟨Σ C, Fin (m C), inferInstance, fun i => ⟨fun z => γ i.1 i.2 z,
    continuous_subtype_val.comp (γ i.1 i.2).continuous⟩, fun i z w h =>
      hγi i.1 i.2 (Subtype.ext h), ?_, ?_⟩
  · rintro ⟨C, i⟩ ⟨C', j⟩ hij
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain rfl : C' = C := (γ C' j w).2.symm.trans ((congrArg _ hw).trans (γ C i z).2)
    exact disjoint_left.1 (hγd C' fun h => hij (congrArg (Sigma.mk C') h)) ⟨z, rfl⟩
      ⟨w, Subtype.ext hw⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, z, rfl⟩
      exact (hγb i.1).subset (mem_iUnion_of_mem i.2 (mem_range_self z))
    · intro hx
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 ((hγb (ConnectedComponents.mk x)).superset
        (show (⟨x, rfl⟩ : component (ConnectedComponents.mk x)) ∈ _ from hx))
      exact ⟨⟨_, k⟩, z, congrArg Subtype.val hz⟩

/-- Let `V` be a vector field on a compact surface with a formal immersion, independent along the
boundary of the velocity of the boundary and of the transverse field.  Then the opposites of the
signs of the frames of `V` and the transverse field along the boundary circles have product one. -/
theorem FormalImmersion.prod_neg_loopSign_eq_one (T : FormalImmersion (𝓡∂ 2) F)
    {V : F → Fin 3 → ℝ} (hV : Continuous V)
    (hli : ∀ γ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ → (∀ t, γ t ∈ (𝓡∂ 2).boundary F) →
      ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) ≠ 0 →
        LinearIndependent ℝ ![T.map (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)), V (γ t),
          T.normal (γ t)])
    {ι : Type*} [Fintype ι] {c : ι → C(Circle, F)} (hc : ∀ i, Injective (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hb : ⋃ i, range (c i) = (𝓡∂ 2).boundary F) {κ : ι → C(Circle, Frame)}
    (hκ : ∀ i z, κ i z = flagFrame (V (c i z)) (T.normal (c i z))) :
    ∏ i, -loopSign (κ i) = 1 := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  have : Fintype (ConnectedComponents F) := Fintype.ofFinite _
  rw [← Fintype.prod_fiberwise fun i => ConnectedComponents.mk (c i 1)]
  refine Finset.prod_eq_one fun C _ => ?_
  have hval := isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) (component C)
  have hvi : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : component C → F) x) := fun x =>
    ((hval x).bijective_mfderiv (by simp)).1
  have hcU : ∀ (i : {i // ConnectedComponents.mk (c i 1) = C}) z, c i z ∈ component C := fun i z =>
    (isPreconnected_range (c i).continuous).subset_isClopen (isClopen_component C)
      ⟨_, mem_range_self 1, i.2⟩ (mem_range_self z)
  refine (T.comap hval.contMDiff hvi).prod_neg_loopSign_eq_one_of_connectedSpace
    (V := fun x => V x) (hV.comp continuous_subtype_val) (fun γ hγ hγb t ht => ?_)
    (c := fun i : {i // ConnectedComponents.mk (c i 1) = C} =>
      ⟨fun z => ⟨c i z, hcU i z⟩, (c i).continuous.subtype_mk (hcU i)⟩)
    (fun i z w h => hc i (congrArg Subtype.val h)) (fun i j hij => ?_) ?_ fun i z => hκ i z
  · have h := mfderiv_comp t (hval.contMDiff.mdifferentiableAt (by simp) (x := γ t))
      (hγ.mdifferentiableAt (by simp))
    have h1 := hli (Subtype.val ∘ γ) (hval.contMDiff.comp hγ) hγb t (by
      rw [h]
      exact fun h0 => ht (hvi _ (h0.trans (map_zero _).symm)))
    rw [h] at h1
    exact h1
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hd (Subtype.coe_injective.ne hij)) ⟨z, rfl⟩ ⟨w, congrArg Subtype.val hw⟩
  · ext x
    have hx : (x : F) ∈ (𝓡∂ 2).boundary F ↔ ∃ i, (x : F) ∈ range (c i) := by rw [← hb, mem_iUnion]
    refine mem_iUnion.trans (Iff.trans ⟨?_, ?_⟩ hx.symm)
    · rintro ⟨i, z, rfl⟩
      exact ⟨i, z, rfl⟩
    · rintro ⟨i, z, hz⟩
      have hi : ConnectedComponents.mk (c i 1) = C :=
        (isPreconnected_range (c i).continuous).subset_isClopen (isClopen_component C)
          ⟨_, mem_range_self z, hz ▸ x.2⟩ (mem_range_self 1)
      exact ⟨⟨i, hi⟩, z, Subtype.ext hz⟩

end Surface
