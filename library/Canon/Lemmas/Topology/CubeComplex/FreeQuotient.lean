/-
Quotients of cube complexes by free cocompact actions.
-/
import Canon.Lemmas.Topology.CubeComplex.Separation
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homotopy.Lifting

/-!
# Free cocompact cubical actions

When a cubical action is proper and cocompact, only finitely many cubes meet a compact set, so
the complex is locally compact. When it is moreover free, the projection onto the orbit space is
a covering, and if the complex is simply connected the group is the fundamental group of the
orbit space.

## Main results

* `CubeComplex.finite_cells_of_compactSpace`: a compact cube complex has finitely many cubes.
* `CubeComplex.IsCubicalAction.locallyCompactSpace`: local compactness.
* `CubeComplex.IsCubicalAction.isQuotientCoveringMap`: the covering onto the orbit space.
* `CubeComplex.IsCATZero.nonempty_fundamentalGroup_mulEquiv`: the fundamental group of the orbit
  space.
* `CubeComplex.IsCubicalAction.compactSpace_quotient_of_finiteIndex`: a subgroup of finite index
  still acts cocompactly.
-/

noncomputable section

universe u v

open Set MulAction

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] (K : CubeComplex X)

/-- A compact cube complex has finitely many cubes. -/
theorem finite_cells_of_compactSpace [CompactSpace X] : Finite (Σ n, K.cell n) :=
  finite_univ_iff.1 ((K.finite_openCell_image isCompact_univ).subset fun p _ =>
    ⟨K.cubeCentre p, mem_univ _, K.openCell_cubeCentre p⟩)

variable {K} {G : Type v} [Group G] [MulAction G X]

namespace IsCubicalAction

/-- A cubical action restricts to each subgroup. -/
theorem subgroup (h : K.IsCubicalAction G) (H : Subgroup G) : K.IsCubicalAction H :=
  fun g => h g

/-- A translate of a cube is the cube at the translated centre. -/
theorem smul_range_map (h : K.IsCubicalAction G) (g : G) (p q : Σ n, K.cell n)
    (hpq : g • K.cubeCentre p = K.cubeCentre q) :
    (g • ·) '' range (K.map p.2) = range (K.map q.2) := by
  obtain ⟨n, e⟩ := p
  obtain ⟨e', σ, hσ⟩ := h g n e
  obtain rfl : (⟨n, e'⟩ : Σ k, K.cell k) = q :=
    K.cubeCentre_injective (Eq.trans (by simp [cubeCentre, hσ]) hpq)
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨σ.apply z, (hσ z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, ⟨σ.symm.apply z, rfl⟩, by simp [hσ]⟩

variable [ProperlyDiscontinuousSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)]

/-- Only finitely many cubes meet a compact set. -/
theorem finite_cells_meeting (h : K.IsCubicalAction G) {C : Set X} (hC : IsCompact C) :
    {q : Σ n, K.cell n | (range (K.map q.2) ∩ C).Nonempty}.Finite := by
  obtain ⟨s, hs, hall⟩ := h.compactSpace_iff.1 inferInstance
  choose f hf g hg using hall
  have hG : ∀ p : Σ n, K.cell n,
      {g : G | ((g • ·) '' range (K.map p.2) ∩ C).Nonempty}.Finite :=
    fun p => ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_range (K.map p.2).continuous) hC
  have hT : {r : (Σ n, K.cell n) × G | r.1 ∈ s ∧
      ((r.2 • ·) '' range (K.map r.1.2) ∩ C).Nonempty}.Finite :=
    ((hs.biUnion fun p _ => (hG p).image (Prod.mk p))).subset fun r hr =>
      mem_biUnion hr.1 ⟨r.2, hr.2, rfl⟩
  refine (hT.image fun r => K.openCell (r.2 • K.cubeCentre r.1)).subset fun q hq => ?_
  refine ⟨(f q, g q), ⟨hf q, ?_⟩, ?_⟩
  · rw [h.smul_range_map (g q) (f q) q (hg q)]
    exact hq
  · change K.openCell (g q • K.cubeCentre (f q)) = q
    rw [hg q, K.openCell_cubeCentre]

/-- A complex with a proper cocompact cubical action is locally compact. -/
theorem locallyCompactSpace (h : K.IsCubicalAction G) : LocallyCompactSpace X := by
  have := K.t2Space
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    set N := {q : Σ n, K.cell n | x ∈ range (K.map q.2)} with hN
    have hNfin : N.Finite := (h.finite_cells_meeting isCompact_singleton).subset
      fun q hq => ⟨x, hq, rfl⟩
    set A := ⋃ q ∈ Nᶜ, range (K.map q.2) with hA
    have hclosed : IsClosed A := by
      refine K.isClosed_of_preimage _ fun n e => ?_
      have : K.map e ⁻¹' A = ⋃ q ∈ Nᶜ ∩ {q | (range (K.map q.2) ∩ range (K.map e)).Nonempty},
          K.map e ⁻¹' range (K.map q.2) := by
        ext z
        simp only [hA, mem_preimage, mem_iUnion, exists_prop, mem_inter_iff]
        exact ⟨fun ⟨q, hq, hz⟩ => ⟨q, ⟨hq, _, hz, z, rfl⟩, hz⟩,
          fun ⟨q, hq, hz⟩ => ⟨q, hq.1, hz⟩⟩
      rw [this]
      exact ((h.finite_cells_meeting (isCompact_range (K.map e).continuous)).inter_of_right
        _).isClosed_biUnion fun q _ =>
          (isCompact_range (K.map q.2).continuous).isClosed.preimage (K.map e).continuous
    refine ⟨⋃ q ∈ N, range (K.map q.2),
      hNfin.isCompact_biUnion fun q _ => isCompact_range (K.map q.2).continuous,
      Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds ?_) fun y hy => ?_⟩
    · simp only [hA, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      exact fun q hq hx => hq hx
    · obtain ⟨n, e, z, -, rfl⟩ := K.exists_interior y
      by_cases hq : (⟨n, e⟩ : Σ k, K.cell k) ∈ N
      · exact mem_biUnion hq ⟨z, rfl⟩
      · exact absurd (show K.map e z ∈ A from mem_biUnion hq (mem_range_self z)) hy⟩
  infer_instance

omit [ProperlyDiscontinuousSMul G X] [CompactSpace (MulAction.orbitRel.Quotient G X)] in
/-- A free cubical action is properly discontinuous. -/
theorem properlyDiscontinuousSMul [IsCancelSMul G X] (h : K.IsCubicalAction G) :
    ProperlyDiscontinuousSMul G X :=
  h.properlyDiscontinuousSMul_iff.2 fun _ =>
    (finite_singleton (1 : G)).subset fun _ hg => IsCancelSMul.eq_one_of_smul hg

omit [ProperlyDiscontinuousSMul G X] in
/-- The projection of a complex to its orbit space under a free cocompact cubical action is a
covering. -/
theorem isQuotientCoveringMap [IsCancelSMul G X] (h : K.IsCubicalAction G) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G := by
  have := h.properlyDiscontinuousSMul
  have := h.continuousConstSMul
  have := K.t2Space
  have := h.locallyCompactSpace
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

omit [ProperlyDiscontinuousSMul G X] in
/-- A subgroup of finite index of a group acting cocompactly acts cocompactly. -/
theorem compactSpace_quotient_of_finiteIndex (h : K.IsCubicalAction G) (H : Subgroup G)
    [H.FiniteIndex] : CompactSpace (MulAction.orbitRel.Quotient H X) := by
  obtain ⟨s, hs, hall⟩ := h.compactSpace_iff.1 inferInstance
  refine (h.subgroup H).compactSpace_iff.2
    ⟨(fun r : (Σ n, K.cell n) × (G ⧸ H) => K.openCell (r.2.out⁻¹ • K.cubeCentre r.1)) ''
      s ×ˢ univ, (hs.prod finite_univ).image _, fun p => ?_⟩
  obtain ⟨q, hq, g, hg⟩ := hall p
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨_, ⟨(q, ((g⁻¹ : G) : G ⧸ H)), ⟨hq, mem_univ _⟩, rfl⟩, k, ?_⟩
  simp only
  rw [hk]
  have hc : ((g⁻¹ * k.1)⁻¹ : G) • K.cubeCentre q =
      K.cubeCentre (K.openCell (((g⁻¹ * k.1)⁻¹ : G) • K.cubeCentre q)) := by
    conv_lhs => rw [← K.openCell_cubeCentre q, h.smul_cubeCentre]
  rw [← hc, Subgroup.smul_def, ← mul_smul, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel,
    one_mul, hg]

end IsCubicalAction

/-- The group of a free cocompact action on a CAT(0) cube complex is the fundamental group of
the orbit space. -/
theorem IsCATZero.nonempty_fundamentalGroup_mulEquiv (hK : K.IsCATZero)
    (h : K.IsCubicalAction G) [IsCancelSMul G X]
    [CompactSpace (MulAction.orbitRel.Quotient G X)] (y : MulAction.orbitRel.Quotient G X) :
    Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient G X) y ≃* G) := by
  have := hK.1
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
  exact ⟨(h.isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩).trans (MulEquiv.inv' G).symm⟩

end CubeComplex

end
