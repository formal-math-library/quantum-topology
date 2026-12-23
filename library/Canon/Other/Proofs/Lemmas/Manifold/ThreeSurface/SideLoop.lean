import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InteriorPush
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedKernel
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# A surface that is not π₁-injective is not injective on one of its sides

If a smooth two-sided surface in a compact 3-manifold is not π₁-injective, then in the interior of
the manifold its copy at a small level on one side of a product neighbourhood is not injective on
fundamental groups into the complement of the slab between that level and the opposite one. This
is the first step from the loop theorem to compressing discs.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_side_not_injective`: the side.
-/

open Set Filter Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- Points of an open subset of a 3-manifold have small simply connected neighbourhoods in it. -/
theorem exists_simplyConnected_nhds_subtype {V : Set M} (hV : IsOpen V) (z : V) {O : Set V}
    (hO : O ∈ 𝓝 z) : ∃ N : Set V, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N := by
  rw [nhds_subtype, mem_comap] at hO
  obtain ⟨O', hO', hsub⟩ := hO
  obtain ⟨N, hNO, hN, hzN, hs⟩ :=
    exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) (z : M) _ (inter_mem hO' (hV.mem_nhds z.2))
  refine ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val, hzN,
    fun w hw => hsub (hNO hw).1, ?_⟩
  have e : ↥(Subtype.val ⁻¹' N : Set V) ≃ₜ N :=
    { toFun := fun w => ⟨w.1.1, w.2⟩
      invFun := fun w => ⟨⟨w.1, (hNO w.2).2⟩, w.2⟩
      left_inv := fun w => rfl
      right_inv := fun w => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have := hs.simplyConnectedSpace
  exact e.toHomotopyEquiv.simplyConnectedSpace

variable [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A smooth two-sided surface that is not π₁-injective: at some point of it and on one side, each
small level is not injective on fundamental groups into the interior of the manifold without the
slab up to that level. -/
theorem IsSmoothTwoSidedSurface.exists_side_not_injective (hS : IsSmoothTwoSidedSurface S)
    (hinj : ¬ IsPi1Injective S) {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (hmid : ∀ s : S, c (s, ⟨0, by norm_num⟩) = s)
    (hbd : ∀ s t, c (s, t) ∈ (𝓡∂ 3).boundary M ↔ (s : M) ∈ (𝓡∂ 3).boundary M) :
    ∃ (y : ↥(S ∩ (𝓡∂ 3).interior M)) (ε : ℝ), |ε| = 1 ∧
      ∀ t : Ioo (-1 : ℝ) 1, 0 < ε * t → ε * t ≤ 1 / 2 →
        ∀ P : C(↥(S ∩ (𝓡∂ 3).interior M),
            ↥((𝓡∂ 3).interior M \ c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})),
          (∀ z, (P z : M) = c (Set.inclusion inter_subset_left z, t)) →
            ¬ Function.Injective (FundamentalGroup.map P y) := by
  obtain ⟨F, hF, h1⟩ := hS.exists_interiorPush
  let T := ↥(S ∩ (𝓡∂ 3).interior M)
  let X := ↥((𝓡∂ 3).interior M)
  have hI : IsOpen ((𝓡∂ 3).interior M) :=
    (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hiff : ∀ (s : S) t, c (s, t) ∈ (𝓡∂ 3).interior M ↔ (s : M) ∈ (𝓡∂ 3).interior M :=
    fun s t => by simp only [← ModelWithCorners.compl_boundary, mem_compl_iff, hbd]
  have hint : ∀ (z : T) t, c (Set.inclusion inter_subset_left z, t) ∈ (𝓡∂ 3).interior M :=
    fun z t => (hiff _ t).2 z.2.2
  let c' : T × Ioo (-1 : ℝ) 1 → X := fun p =>
    ⟨c (Set.inclusion inter_subset_left p.1, p.2), hint p.1 p.2⟩
  have hc' : IsOpenEmbedding c' := by
    refine hI.isOpenEmbedding_subtypeVal.of_comp _ (hc.comp (IsOpenEmbedding.prodMap ?_
      IsOpenEmbedding.id))
    refine IsOpenEmbedding.inclusion inter_subset_left ?_
    rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
    exact hI.preimage continuous_subtype_val
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  have hK : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    have hI2 : IsCompact (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2) : Set (Ioo (-1 : ℝ) 1)) :=
      Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2
          (Icc_subset_Ioo (by norm_num) (by norm_num))]
        exact isCompact_Icc)
    rw [show {p : S × Ioo (-1 : ℝ) 1 | |(p.2 : ℝ)| ≤ 1 / 2} =
      univ ×ˢ (Subtype.val ⁻¹' Icc (-(1 / 2)) (1 / 2)) by ext p; simp [abs_le]]
    exact ((isCompact_univ.prod hI2).image hc.continuous).isClosed
  have hcl : IsClosed (c' '' {p | |(p.2 : ℝ)| ≤ 1 / 2}) := by
    convert hK.preimage (continuous_subtype_val (p := (· ∈ (𝓡∂ 3).interior M))) using 1
    ext z
    refine ⟨?_, fun ⟨⟨s, t⟩, ht, e⟩ => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
    · have hs : (s : M) ∈ (𝓡∂ 3).interior M := (hiff s t).1 (e.symm ▸ z.2)
      exact ⟨(⟨s, s.2, hs⟩, t), ht, Subtype.ext e⟩
  obtain ⟨x, hx⟩ := not_forall.1 hinj
  let g : C(S, T) := ⟨fun z => ⟨F (1, z), hF.mapsTo 1 _ z.2, h1 _⟩, by fun_prop⟩
  let f : C(T, X) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  have hg : Function.Injective (FundamentalGroup.map g x) := by
    refine fundamentalGroup_map_injective_of_comp
      (g := (⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C(T, S))) ?_
    have hH : (ContinuousMap.id S).Homotopic
        ((⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩ : C(T, S)).comp g) := ⟨{
      toFun := fun q => ⟨F (q.1, q.2), hF.mapsTo q.1 _ q.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (hF.apply_zero _)
      map_one_left := fun z => rfl }⟩
    exact fundamentalGroup_map_injective_of_homotopic hH (fundamentalGroup_map_id_injective x)
  have hfx : ¬ Function.Injective (FundamentalGroup.map f (g x)) := by
    intro hf
    refine hx ?_
    rw [fundamentalGroup_map_injective_iff] at hf hg ⊢
    intro q hq
    refine hg q (hf _ ?_)
    induction q using Path.Homotopic.Quotient.ind with | mk γ =>
    exact congrArg
      (fun p => Path.Homotopic.Quotient.map p
        (⟨fun z => ⟨F (1, z), h1 z⟩, by fun_prop⟩ : C(M, X))) hq
  have hnice : ∀ z : X, ∀ O ∈ 𝓝 z,
      ∃ N : Set X, IsOpen N ∧ z ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N :=
    fun z _ hO => exists_simplyConnected_nhds_subtype hI z hO
  obtain ⟨y, ε, hε, hy⟩ := Canon.exists_side_not_injective hc' hcl hnice f
    (fun z => Subtype.ext (hmid (Set.inclusion inter_subset_left z)).symm) hfx
  refine ⟨y, ε, hε, fun t h0 h2 P hP hPinj => ?_⟩
  let Y : Set M := (𝓡∂ 3).interior M \ c '' {p | |(p.2 : ℝ)| < |(t : ℝ)|}
  let P' : C(T, ↥(c' '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ) :=
    ⟨fun z => ⟨⟨(P z).1, (P z).2.1⟩, fun ⟨p, hp, e⟩ =>
      (P z).2.2 ⟨_, hp, congrArg Subtype.val e⟩⟩, by fun_prop⟩
  refine hy t h0 h2 P' (fun z => Subtype.ext (hP z)) ?_
  have hback : ∀ w : ↥(c' '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ, (w.1 : M) ∈ Y := by
    refine fun w => ⟨w.1.2, fun ⟨⟨s, u⟩, hu, e⟩ => ?_⟩
    have hs : (s : M) ∈ (𝓡∂ 3).interior M := (hiff s u).1 (e.symm ▸ w.1.2)
    exact w.2 ⟨(⟨s, s.2, hs⟩, u), hu, Subtype.ext e⟩
  exact fundamentalGroup_map_injective_of_comp (f := P')
    (g := (⟨fun w => ⟨(w.1 : M), hback w⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      C(↥(c' '' {p | |(p.2 : ℝ)| < |(t : ℝ)|})ᶜ, Y))) hPinj

end Canon
