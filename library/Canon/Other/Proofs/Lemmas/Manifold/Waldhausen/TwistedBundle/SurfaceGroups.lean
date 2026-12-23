import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SurfaceSubgroup
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# Surface groups killed by a map to the integers

A finite covering of a closed surface is a closed surface, so a subgroup of finite index of a
surface group is one again. If a group has a subgroup of finite index that is a surface group, the
kernel of a nonzero map to the integers has infinite index and so holds no infinite surface group.

## Main definitions

* `Canon.HasNoSurfaceSubgroup`

## Main results

* `Canon.IsClosedTopologicalManifold.exists_covering_range_eq`
* `Canon.hasNoSurfaceSubgroup_ker`
-/

noncomputable section

open Set Function Topology

namespace Canon

/-- No group of a closed connected surface that is infinite embeds in the group. -/
def HasNoSurfaceSubgroup (G : Type*) [Group G] : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [ConnectedSpace A], IsClosedTopologicalManifold 2 A →
    ∀ (a : A) [Infinite (FundamentalGroup A a)] (φ : FundamentalGroup A a →* G), ¬ Injective φ

/-- A group that embeds in one without surface subgroups has none. -/
theorem HasNoSurfaceSubgroup.of_injective {G G' : Type*} [Group G] [Group G']
    (h : HasNoSurfaceSubgroup G) {f : G' →* G} (hf : Injective f) : HasNoSurfaceSubgroup G' :=
  fun A _ _ hA a _ φ hφ => h A hA a (f.comp φ) (hf.comp hφ)

/-- A subgroup of finite index of the group of a closed surface is the group of one. -/
theorem IsClosedTopologicalManifold.exists_covering_range_eq {A : Type} [TopologicalSpace A]
    [ConnectedSpace A] (hA : IsClosedTopologicalManifold 2 A) (a : A)
    (H : Subgroup (FundamentalGroup A a)) [H.FiniteIndex] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ConnectedSpace X) (x : X)
      (f : FundamentalGroup X x →* FundamentalGroup A a),
      IsClosedTopologicalManifold 2 X ∧ Injective f ∧ f.range = H := by
  have := hA.compactSpace; have := hA.t2Space; have := hA.secondCountable
  have hm : IsTopologicalManifoldWithBoundary 2 A :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hA.interior_eq_univ
  have := hm.locallyPathConnectedSpace
  have : PathConnectedSpace A := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨W, _, p, hp⟩ := hm.exists_isUniversalCover
  obtain ⟨X, _, π, hπ, e, hX, hrange⟩ := hp.exists_isCoveringMap_range_eq a H
  -- the fibre is the image of the cosets
  have hfin : (π ⁻¹' {a}).Finite := by
    have h : ∀ z : π ⁻¹' {a}, ∃ γ : FundamentalGroup A a, hπ.monodromy γ e = z := fun z => by
      obtain ⟨η⟩ : Nonempty (Path (e : X) z) := ⟨PathConnectedSpace.somePath _ _⟩
      exact ⟨((Path.Homotopic.Quotient.mk η).map ⟨π, hπ.continuous⟩).cast e.2.symm z.2.symm,
        hπ.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk η) rfl⟩
    let _ := hπ.fundamentalGroupMulAction a
    have horb : MulAction.orbit (FundamentalGroup A a) e = univ :=
      eq_univ_of_forall fun z => let ⟨γ, hγ⟩ := h z; ⟨γ, hγ⟩
    have hstab : MulAction.stabilizer (FundamentalGroup A a) e = H := by
      ext γ
      rw [← hrange, hπ.mem_range_mapOfEq_iff_o]
      rfl
    have : (MulAction.stabilizer (FundamentalGroup A a) e).FiniteIndex := hstab ▸ ‹H.FiniteIndex›
    have : Finite (MulAction.orbit (FundamentalGroup A a) e) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (FundamentalGroup A a) e).symm
    rw [horb] at this
    exact Set.finite_coe_iff.1 (Finite.of_equiv _ (Equiv.Set.univ _))
  have := t2Space_of_isCoveringMap hπ
  have := secondCountableTopology_of_isCoveringMap hπ
  -- all fibres are finite and small compact sets have compact preimages
  have hfib : ∀ y, (π ⁻¹' {y}).Finite := fun y =>
    Set.finite_coe_iff.1 <| by
      have := hfin.to_subtype
      exact Finite.of_equiv _ (Equiv.ofBijective _
        (hπ.monodromy_bijective (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a y))))
  have hK : ∀ y, ∃ K ∈ 𝓝 y, IsCompact (π ⁻¹' K) := fun y => by
    obtain ⟨_, U, hyU, hU, hpU, t, ht⟩ := hπ y
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hU.mem_nhds hyU)
    have := (hfib y).to_subtype
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set U) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_iff.2
        (by rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hKU])
    refine ⟨K, hK, ?_⟩
    convert ((hK'.prod (isCompact_univ (X := π ⁻¹' {y}))).image
      (continuous_subtype_val.comp t.symm.continuous)) using 1
    ext z
    constructor
    · intro hz
      refine ⟨t ⟨z, hKU hz⟩, ⟨?_, mem_univ _⟩, by simp⟩
      show ((t ⟨z, hKU hz⟩).1 : A) ∈ K
      rwa [ht]
    · rintro ⟨q, ⟨hq, -⟩, rfl⟩
      show π (t.symm q) ∈ K
      have := ht (t.symm q)
      rw [t.apply_symm_apply] at this
      exact this ▸ hq
  choose K hKn hKc using hK
  obtain ⟨s, hs⟩ := finite_cover_nhds hKn
  have : CompactSpace X := ⟨by
    rw [show (univ : Set X) = ⋃ y ∈ s, π ⁻¹' K y from (eq_univ_of_forall fun z => by
      obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (hs.ge (mem_univ (π z)))
      exact mem_iUnion₂.2 ⟨y, hy, hz⟩).symm]
    exact s.isCompact_biUnion fun y _ => hKc y⟩
  have hint : manifoldInterior 2 X = univ := eq_univ_of_forall fun z => by
    obtain ⟨c, hc, -⟩ := hπ.isLocalHomeomorph z
    obtain ⟨d, hd⟩ : ∃ d : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 2)), c z ∈ d.source :=
      hA.interior_eq_univ.ge (mem_univ (c z))
    exact ⟨c.trans d, hc, hd⟩
  refine ⟨X, inferInstance, inferInstance, e, _, ⟨inferInstance, inferInstance, inferInstance,
    hint⟩, ?_, hrange⟩
  obtain ⟨e, he : π e = a⟩ := e
  subst he
  intro γ δ h
  refine hπ.injective_path_homotopic_map e e ?_
  have h' := (FundamentalGroup.mapOfEq_apply (f := ⟨π, hπ.continuous⟩) (h := rfl) γ).symm.trans
    (h.trans (FundamentalGroup.mapOfEq_apply (f := ⟨π, hπ.continuous⟩) (h := rfl) δ))
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using h'

/-- The kernel of a nonzero map to the integers of a group with a surface subgroup of finite index
has no surface subgroup. -/
theorem hasNoSurfaceSubgroup_ker {G : Type*} [Group G] {B : Type} [TopologicalSpace B]
    [ConnectedSpace B] (hB : IsClosedTopologicalManifold 2 B) {b : B}
    (ι : FundamentalGroup B b →* G) (hι : Injective ι) [ι.range.FiniteIndex]
    {χ : G →* Multiplicative ℤ} (hχ : χ ≠ 1) : HasNoSurfaceSubgroup χ.ker := by
  intro A _ _ hA a _ φ hφ
  let φ' : FundamentalGroup A a →* G := χ.ker.subtype.comp φ
  have hφ' : Injective φ' := Subtype.val_injective.comp hφ
  have : (ι.range.comap φ').FiniteIndex := ⟨fun h0 => Subgroup.index_ne_zero_of_finite
    (H := (ι.range.subgroupOf φ'.range)) (by rwa [Subgroup.index_comap] at h0)⟩
  obtain ⟨X, _, _, x, f, hX, hf, hfr⟩ := hA.exists_covering_range_eq a (ι.range.comap φ')
  have hmem : ∀ γ, φ' (f γ) ∈ ι.range := fun γ =>
    Subgroup.mem_comap.1 (hfr.le ⟨γ, rfl⟩)
  let g : FundamentalGroup X x →* FundamentalGroup B b :=
    (MonoidHom.ofInjective hι).symm.toMonoidHom.comp ((φ'.comp f).codRestrict ι.range hmem)
  have hg : ∀ γ, ι (g γ) = φ' (f γ) := fun γ => by
    show ι ((MonoidHom.ofInjective hι).symm ⟨_, hmem γ⟩) = _
    rw [MonoidHom.apply_ofInjective_symm]
  have hgi : Injective g := fun γ δ h => (hφ'.comp hf) (by
    show φ' (f γ) = φ' (f δ)
    rw [← hg, ← hg, h])
  have : Infinite (FundamentalGroup X x) := by
    have : Infinite f.range := by
      rw [hfr, ← not_finite_iff_infinite]
      intro hfin
      refine (Nat.card_pos (α := ι.range.comap φ')).ne' ?_
      have h := Subgroup.card_mul_index (ι.range.comap φ')
      rw [Nat.card_eq_zero_of_infinite (α := FundamentalGroup A a), mul_eq_zero] at h
      exact h.resolve_right Subgroup.FiniteIndex.index_ne_zero
    exact Infinite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have := finiteIndex_range_of_isClosedTopologicalManifold_two hX hB g hgi
  -- the kernel would have finite index
  have hle : g.range.map ι ≤ χ.ker := by
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    rw [hg]
    exact (φ (f γ)).2
  have hfi : (g.range.map ι).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_of_injective _ hι]; exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  have hker : χ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  refine hχ (MonoidHom.ext fun y => ?_)
  obtain ⟨n, hn, -, hy⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hker.index_ne_zero y
  rw [MonoidHom.mem_ker, map_pow] at hy
  exact (pow_eq_one_iff_left hn.ne').1 hy

end Canon

end
