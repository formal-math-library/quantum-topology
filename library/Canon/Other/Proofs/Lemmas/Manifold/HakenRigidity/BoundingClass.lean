import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.BoundaryFundamentalChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SphereParity

/-!
# A boundary component carried by a set of the boundary

A compact component of the boundary of a connected 3-manifold has a fundamental cycle modulo two.
If every cycle of degree two of the manifold is homologous to one in a part `A` of the boundary
that does not contain the component, then the cycle and one in `A` bound a chain whose class
relative to the boundary is nowhere null. So the manifold is compact and its boundary is `A` and
the component.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_relCycle_of_isCompact`
* `Canon.IsTopologicalManifoldWithBoundary.exists_relCycle_of_isClopen`
* `Canon.compactSpace_and_manifoldBoundary_eq_union_of_homologous`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

/-- On a compact part of a manifold there is a chain modulo two that is a cycle relative to the
boundary there and null at none of its points. -/
theorem IsTopologicalManifoldWithBoundary.exists_relCycle_of_isCompact {Y : Type}
    [TopologicalSpace Y] {m : ℕ} (hY : IsTopologicalManifoldWithBoundary (m + 2) Y) {U : Set Y}
    (hc : IsCompact U) :
    ∃ c : TwistedChains Y (ZMod 2) (m + 2), IsRelCycle (manifoldBoundary (m + 2) Y) U c ∧
      ∀ x ∈ U, ¬ IsRelNull (manifoldBoundary (m + 2) Y) {x} c := by
  classical
  have := hY.t2Space
  set B := manifoldBoundary (m + 2) Y
  choose N hN g hg hgen using fun x ↦ hY.exists_nhds_isLocalGenerator x
  let s : Y → TwistedChains Y (ZMod 2) (m + 2) := fun x ↦
    mapCoeffs (Int.castRingHom (ZMod 2)) (m + 2) (g x)
  have hgR : ∀ x y, y ∈ N x → IsLocalGenerator B y (s x) := fun x y hy ↦
    hY.mapCoeffs_isLocalGenerator (R := ZMod 2) (hgen x y hy)
  have hloc : ∀ x ∈ U, ∃ N' ∈ 𝓝 x, ∃ c, IsRelCycle B N' c ∧
      ∀ y ∈ N', y ∈ U → IsRelNull B {y} (c - s y) := fun x _ ↦ by
    refine ⟨N x, hN x, s x, ?_, fun y hy _ ↦ ?_⟩
    · rw [IsRelCycle, ← mapCoeffs_chainBoundary]
      exact mapCoeffs_mem_awayChains (hg x)
    obtain ⟨a, ha⟩ := (hgR y y (mem_of_mem_nhds (hN y))).exists_smul _ (hgR x y hy).isRelCycle
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) a with rfl | rfl
    · exact absurd ((hgR x y hy).eq_zero 1 (by simpa using ha)) one_ne_zero
    · simpa using ha
  obtain ⟨c, hcyc, hcs⟩ := exists_isRelCycle_of_local hc s hloc
    fun L hL _ ↦ hY.isRelAcyclicAbove_compact hL le_rfl
  refine ⟨c, hcyc, fun x hx hnull ↦ ?_⟩
  have h' := hnull.sub (hcs x hx)
  rw [sub_sub_cancel] at h'
  exact one_ne_zero ((hgR x x (mem_of_mem_nhds (hN x))).eq_zero 1 (by rwa [one_smul]))

/-- On a compact open and closed part of a manifold there is a chain modulo two with boundary in
the boundary of the manifold that is null at none of its points. -/
theorem IsTopologicalManifoldWithBoundary.exists_relCycle_of_isClopen {Y : Type}
    [TopologicalSpace Y] {m : ℕ} (hY : IsTopologicalManifoldWithBoundary (m + 2) Y) {U : Set Y}
    (hU : IsClopen U) (hc : IsCompact U) :
    ∃ c : TwistedChains Y (ZMod 2) (m + 2), c ∈ twistedWithin (ZMod 2) U (m + 2) ∧
      chainBoundary Y (ZMod 2) (m + 1) c ∈
        twistedWithin (ZMod 2) (U ∩ manifoldBoundary (m + 2) Y) (m + 1) ∧
      ∀ x ∈ U, ¬ IsRelNull (manifoldBoundary (m + 2) Y) {x} c := by
  classical
  have := hY.t2Space
  set B := manifoldBoundary (m + 2) Y
  obtain ⟨c, hcyc, hcn⟩ := hY.exists_relCycle_of_isCompact hc
  set c₁ := c.filter fun σ : SingularSimplex Y (m + 2) ↦ range σ ⊆ U with hc₁
  have h₁ : c₁ ∈ twistedWithin (ZMod 2) U (m + 2) := fun σ hσ ↦ by
    rw [Finset.mem_coe, hc₁, support_filter, Finset.mem_filter] at hσ
    exact hσ.2
  have h₂ : c - c₁ ∈ twistedWithin (ZMod 2) Uᶜ (m + 2) := fun σ hσ ↦ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hσ
    rcases (isPreconnected_range σ.continuous).subset_or_subset hU.isOpen hU.compl.isOpen
      disjoint_compl_right (by simp) with h | h
    · simp [hc₁, filter_apply_pos (fun σ : SingularSimplex Y (m + 2) ↦ range σ ⊆ U) c h] at hσ
    · exact h
  refine ⟨c₁, h₁, ?_, fun x hx hnull ↦ ?_⟩
  · have hU' : chainBoundary Y (ZMod 2) (m + 1) c₁ ∈ awayChains (ZMod 2) B U (m + 1) := by
      have h := sub_mem hcyc (Submodule.mem_sup_left (T := twistedWithin (ZMod 2) B (m + 1))
        ((EdgeTwist.trivial Y (ZMod 2)).boundary_mem_within h₂))
      rwa [map_sub, sub_sub_cancel] at h
    intro σ hσ
    have hσU := (EdgeTwist.trivial Y (ZMod 2)).boundary_mem_within h₁ hσ
    simp only [awayChains, twistedWithin, ← supported_union, mem_supported] at hU'
    refine subset_inter hσU ((hU' hσ).resolve_left fun h ↦ ?_)
    exact h ⟨simplexVertex 0, rfl⟩ (hσU ⟨simplexVertex 0, rfl⟩)
  · have h : IsRelNull B {x} (c - c₁) := isRelNull_of_mem <| Submodule.mem_sup_left <|
      twistedWithin_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) h₂
    exact hcn x hx (by simpa using h.add hnull)

/-- A chain sent into a set by an injective map lies in the preimage of the set. -/
lemma mem_twistedWithin_of_pushTwisted {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Type} [CommRing R] {k : ℕ} {f : C(X, Y)} (hf : Function.Injective f) {B : Set Y}
    {c : TwistedChains X R k} (hc : pushTwisted R f k c ∈ twistedWithin R B k) :
    c ∈ twistedWithin R (f ⁻¹' B) k := by
  classical
  have hinj : Function.Injective fun σ : SingularSimplex X k ↦ f.comp σ := fun σ τ h ↦
    ContinuousMap.ext fun t ↦ hf (DFunLike.congr_fun h t)
  simp only [twistedWithin, mem_supported, pushTwisted, lmapDomain_apply,
    mapDomain_support_of_injective hinj, Finset.coe_image, image_subset_iff] at hc ⊢
  exact fun σ hσ ↦ fun y ⟨t, ht⟩ ↦ ht ▸ hc hσ ⟨t, rfl⟩

/-- If every cycle of degree two modulo two of a connected 3-manifold is homologous to one in a
part `A` of its boundary, and a compact component of the boundary has a point off `A`, then the
manifold is compact and its boundary is `A` and that component. -/
theorem compactSpace_and_manifoldBoundary_eq_union_of_homologous {X : Type} [TopologicalSpace X]
    [ConnectedSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X) {A : Set X}
    (hA : A ⊆ manifoldBoundary 3 X) {y : X} (hy : y ∈ manifoldBoundary 3 X)
    (hC : IsCompact (connectedComponentIn (manifoldBoundary 3 X) y))
    (hyA : y ∉ A)
    (hsurj : ∀ z : TwistedChains X (ZMod 2) 2, chainBoundary X (ZMod 2) 1 z = 0 →
      ∃ w, z - chainBoundary X (ZMod 2) 2 w ∈ twistedWithin (ZMod 2) A 2) :
    CompactSpace X ∧
      manifoldBoundary 3 X = A ∪ connectedComponentIn (manifoldBoundary 3 X) y := by
  have := hX.t2Space
  set B := manifoldBoundary 3 X
  set C := connectedComponentIn B y
  set y' : B := ⟨y, hy⟩
  have hCU : Subtype.val '' connectedComponent y' = C := (connectedComponentIn_eq_image hy).symm
  -- the component is compact and open in the boundary
  have hopen : IsOpen (connectedComponent y') := isOpen_iff_mem_nhds.2 fun p hp ↦ by
    obtain ⟨V, -, hV, hpV, hconv⟩ := hX.hasConvexNhds_boundary p univ univ_mem
    have := hconv.contractibleSpace ⟨p, hpV⟩
    rw [connectedComponent_eq hp]
    exact mem_of_superset (hV.mem_nhds hpV) ((isPreconnected_iff_preconnectedSpace.2
      inferInstance).subset_connectedComponent hpV)
  obtain ⟨c, hc, hc0, hcn⟩ :=
    hX.isTopologicalManifoldWithBoundary_boundary.exists_relCycle_of_isClopen
      ⟨isClosed_connectedComponent, hopen⟩ (IsEmbedding.subtypeVal.isCompact_iff.2 (hCU ▸ hC))
  rw [manifoldBoundary_eq_empty_iff.2 hX.manifoldInterior_boundary_eq_univ] at hc0 hcn
  rw [inter_empty, twistedWithin_empty, Submodule.mem_bot] at hc0
  set zC := pushTwisted (ZMod 2) (subtypeInclusion B) 2 c
  have hzC : zC ∈ twistedWithin (ZMod 2) C 2 :=
    pushTwisted_mem_within _ (fun p hp ↦ hCU ▸ mem_image_of_mem _ hp) hc
  obtain ⟨w, hw⟩ := hsurj zC (by rw [← chainBoundary_pushTwisted, hc0, map_zero])
  have hAB : zC - (zC - chainBoundary X (ZMod 2) 2 w) ∈ twistedWithin (ZMod 2) B 2 :=
    sub_mem (twistedWithin_mono (connectedComponentIn_subset _ _) hzC) (twistedWithin_mono hA hw)
  rw [sub_sub_cancel] at hAB
  have hcyc : ∀ x, IsRelCycle B {x} w := fun x ↦ Submodule.mem_sup_right hAB
  -- the class of the chain is null at no point
  have hyn : ¬ IsRelNull B {y} w := fun ⟨u, hu⟩ ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hu
    have hd : chainBoundary X (ZMod 2) 2 w - chainBoundary X (ZMod 2) 2 b =
        chainBoundary X (ZMod 2) 2 a := by
      have := congrArg (chainBoundary X (ZMod 2) 2) hab
      rw [map_add, map_sub, EdgeTwist.boundary_boundary, sub_zero] at this
      rw [← this, add_sub_cancel_right]
    obtain ⟨b₀, rfl⟩ := exists_pushTwisted_eq hb
    have hya : zC - chainBoundary X (ZMod 2) 2 w ∈ twistedWithin (ZMod 2) {y}ᶜ 2 :=
      twistedWithin_mono (fun p hp (h : p = y) ↦ hyA (h ▸ hp)) hw
    have key := add_mem hya (hd ▸ (EdgeTwist.trivial X (ZMod 2)).boundary_mem_within ha :
      chainBoundary X (ZMod 2) 2 w - chainBoundary X (ZMod 2) 2 _ ∈ _)
    rw [sub_add_sub_cancel, ← chainBoundary_pushTwisted, ← map_sub] at key
    refine hcn y' mem_connectedComponent ⟨b₀, ?_⟩
    rw [awayChains_empty_left]
    refine twistedWithin_mono ?_ (mem_twistedWithin_of_pushTwisted Subtype.val_injective key)
    exact fun p hp (h : p = y') ↦ hp (congrArg Subtype.val h)
  have hno : ∀ x, ¬ IsRelNull B {x} w := by
    have hl : IsLocallyConstant fun x ↦ IsRelNull B {x} w :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦
        (hX.eventually_isRelNull_iff (m := 1) (hcyc x)).mono fun _ h ↦ propext h
    exact fun x hx ↦ hyn (hl.apply_eq_of_preconnectedSpace x y ▸ hx)
  refine ⟨⟨(w.support.isCompact_biUnion fun σ _ ↦ isCompact_range σ.continuous).of_isClosed_subset
    isClosed_univ fun x _ ↦ ?_⟩, Subset.antisymm (fun x hx ↦ ?_)
      (union_subset hA (connectedComponentIn_subset _ _))⟩
  · by_contra hx
    refine hno x (isRelNull_of_mem (Submodule.mem_sup_left fun σ hσ p hp (h : p = x) ↦ ?_))
    exact hx (mem_iUnion₂.2 ⟨σ, hσ, h ▸ hp⟩)
  · by_contra h
    rw [mem_union, not_or] at h
    refine hno x ((hX.isRelAcyclic_boundary hx w ?_).of_empty)
    rw [IsRelCycle, awayChains_empty_left]
    have := sub_mem (twistedWithin_mono (fun p hp (e : p = x) ↦ h.2 (e ▸ hp)) hzC :
      zC ∈ twistedWithin (ZMod 2) {x}ᶜ 2) (twistedWithin_mono
        (fun p hp (e : p = x) ↦ h.1 (e ▸ hp)) hw)
    rwa [sub_sub_cancel] at this

end Canon
