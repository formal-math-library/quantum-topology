/-
A torus with one slope on both sides can be left out of a torus decomposition.
-/
import Canon.Lemmas.NormalSurfaces.TorusFamily.Remove
import Canon.Manifold3.TorusDecomposition.Proofs.Collar
import Canon.Manifold3.TorusDecomposition.Proofs.CommonCollar
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyOrientable
import Canon.Manifold3.TorusDecomposition.Proofs.MergedPiece
import Canon.Manifold3.TorusDecomposition.Proofs.PieceOfCollar

/-!
# A torus with one slope on both sides can be left out

If the pieces at the two sides of a torus of a decomposition are Seifert fibred with one slope on
the torus, they and the band between them make a Seifert fibred piece, so the family without the
torus is a decomposition.

## Main results

* `NormalSurfaces.TorusUniqueness.isTorusDecomposition_sdiff_of_slopes`, for a given collar;
* `NormalSurfaces.TorusUniqueness.isTorusDecomposition_sdiff_of_hasSlope`.
-/

open Set Topology Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

open TorusFamily

/-- Connected rays of levels in the coordinates of a collar lie in one component. -/
theorem mem_connectedComponentIn_ray {A X : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace X] {Z : Set X} {d : A × ℝ → X} (hd : Continuous d)
    (hdZ : ∀ a t, d (a, t) ∈ Z ↔ 1 ≤ |t|) {K : Set ℝ} {s : ℝ} (hK : IsPreconnected K) (hs : s ∈ K)
    (habs : ∀ t ∈ K, 1 ≤ |t|) (a₀ a : A) {t : ℝ} (ht : t ∈ K) :
    d (a, t) ∈ connectedComponentIn Z (d (a₀, s)) := by
  have hcon : IsPreconnected (d '' (univ ×ˢ K)) :=
    (isPreconnected_univ.prod hK).image d hd.continuousOn
  refine hcon.subset_connectedComponentIn ⟨(a₀, s), ⟨trivial, hs⟩, rfl⟩ ?_
    ⟨(a, t), ⟨trivial, ht⟩, rfl⟩
  rintro _ ⟨⟨a', t'⟩, ⟨-, ht'⟩, rfl⟩
  exact (hdZ a' t').2 (habs t' ht')

/-- The open band over one set of a family, in coordinates of that set. -/
theorem image_collar_coordinates {A X : Type*} {S T : Set X} (c : ↥S × ℝ → X) (hTS : T ⊆ S)
    (τ : A → ↥T) (hτ : Function.Surjective τ) (I : Set ℝ) :
    (fun p : A × ℝ => c (inclusion hTS (τ p.1), p.2)) '' {p | p.2 ∈ I} =
      c '' {p | (p.1 : X) ∈ T ∧ p.2 ∈ I} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(inclusion hTS (τ p.1), p.2), ⟨(τ p.1).2, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpT, hp⟩, rfl⟩
    obtain ⟨a, ha⟩ := hτ ⟨p.1, hpT⟩
    exact ⟨(a, p.2), hp, congrArg c (Prod.ext (Subtype.ext (by simp [ha])) rfl)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {𝒯 : Set (Set M)} {T : Set M}

/-- **A torus left out.** A torus of a decomposition whose two sides are Seifert fibred with one
slope on it can be left out, for any collar whose pieces are Seifert fibred or atoroidal and for
which the merged piece is an orientable manifold. -/
theorem isTorusDecomposition_sdiff_of_slopes (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hT : T ∈ 𝒯)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (hpiece : ∀ x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) ∨
        IsAtoroidal ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x))
    (γ : C(Circle, ↥(⋃₀ 𝒯))) (hγT : ∀ z, (γ z : M) ∈ T)
    (hmerged : IsOrientableManifold
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (γ 1, 1)) ∪
        connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (γ 1, -1)) ∪
          c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1}))
    (hside : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ S : SeifertFibration
          ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (γ 1, s))),
        ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
          c (γ 1, s') ∈ connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (γ 1, s)) →
          ∀ f : Circle → ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ (c (γ 1, s))),
            (∀ z, (f z : M) = c (γ z, s')) → HasSlope S f) :
    IsTorusDecomposition (𝓡∂ 3) (𝒯 \ {T}) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hfin := TorusFamily.finite h
  have hinc := fun S (hS : S ∈ 𝒯) => isIncompressibleTorus_of_mem h hS
  have : CompactSpace ↥(⋃₀ 𝒯) := isCompact_iff_compactSpace.1
    (hfin.isCompact_sUnion fun S hS => TorusFamily.isCompact (hinc S hS))
  have hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
    rw [show {p : ↥(⋃₀ 𝒯) × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1) 1 by ext; simp]
    exact ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
  refine isTorusDecomposition_sdiff_of_merged h hT hc h0 hcl hpiece (hγT 1) rfl (.inl ?_)
  set Z : Set M := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ with hZ
  -- the collar of the torus in coordinates
  obtain ⟨τ⟩ := nonempty_homeomorph (hinc T hT)
  let j : Circle × Circle → ↥(⋃₀ 𝒯) := fun a => inclusion (subset_sUnion_of_mem hT) (τ a)
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_inclusion hfin (pairwiseDisjoint h) hinc hT).comp τ.isOpenEmbedding
  let γ' : C(Circle, Circle × Circle) :=
    ⟨fun z => τ.symm ⟨γ z, hγT z⟩, τ.symm.continuous.comp
      ((continuous_subtype_val.comp γ.continuous).subtype_mk _)⟩
  have hjγ : ∀ z, j (γ' z) = γ z := fun z => Subtype.ext (by simp [j, γ'])
  let d : (Circle × Circle) × ℝ → M := fun p => c (j p.1, p.2)
  have hd : IsOpenEmbedding d := hc.comp (hj.prodMap .id)
  have hband : d '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} :=
    image_collar_coordinates c (subset_sUnion_of_mem hT) τ τ.surjective _
  -- the pieces beside the torus
  set P := connectedComponentIn Z (c (γ 1, 1))
  set Q := connectedComponentIn Z (c (γ 1, -1))
  have hdZ : ∀ a t, d (a, t) ∈ Z ↔ 1 ≤ |t| := fun a t => by
    simp only [hZ, d, mem_compl_iff, hc.injective.mem_set_image, mem_ofPred_eq, mem_Ioo,
      ← abs_lt, not_lt]
  have hstart : ∀ s, d (γ' 1, s) = c (γ 1, s) := fun s => by simp [d, hjγ]
  have hposP : ∀ a t, 1 ≤ t → d (a, t) ∈ P := fun a t ht => by
    simpa only [P, hstart] using mem_connectedComponentIn_ray hd.continuous hdZ isPreconnected_Ici
      self_mem_Ici (fun u (hu : 1 ≤ u) => hu.trans (le_abs_self u)) (γ' 1) a ht
  have hnegQ : ∀ a t, t ≤ -1 → d (a, t) ∈ Q := fun a t ht => by
    simpa only [Q, hstart] using mem_connectedComponentIn_ray hd.continuous hdZ isPreconnected_Iic
      self_mem_Iic (fun u (hu : u ≤ -1) => (by linarith : 1 ≤ -u).trans (neg_le_abs u)) (γ' 1) a ht
  have habs : ∀ x a t, d (a, t) ∈ connectedComponentIn Z x → 1 ≤ |t| := fun x a t hm =>
    (hdZ a t).1 (connectedComponentIn_subset _ _ hm)
  have hcpt : ∀ x, IsCompact (connectedComponentIn Z x) := fun x =>
    (Canon.TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      (isClosed_compl_band hc) x).isCompact
  obtain ⟨SP, hSP⟩ := hside 1 (.inl rfl)
  have hmem : ∀ s : ℝ, (s = 1 ∨ s = -1) → c (γ 1, s) ∈ Z := fun s hs => by
    rw [← hjγ 1]
    exact (hdZ _ s).2 (by rcases hs with rfl | rfl <;> norm_num)
  by_cases hPQ : P = Q
  · rw [← hPQ, union_self] at hmerged ⊢
    refine nonempty_seifertFibration_band_self hd (by rw [hband]) hmerged (hcpt _)
      (fun a t _ => ⟨habs _ a t, fun ht => ?_⟩) SP γ' fun s hs f hf =>
        hSP s hs ?_ f fun z => (hf z).trans (by simp [d, hjγ])
    · rcases le_abs'.1 ht with ht | ht
      exacts [hPQ.symm.subset (hnegQ a t ht), hposP a t ht]
    · rcases hs with rfl | rfl
      exacts [mem_connectedComponentIn (hmem 1 (.inl rfl)),
        hPQ.symm.subset (mem_connectedComponentIn (hmem (-1) (.inr rfl)))]
  · have hdisj : Disjoint P Q := disjoint_left.2 fun y hyP hyQ =>
      hPQ ((connectedComponentIn_eq hyP).trans (connectedComponentIn_eq hyQ).symm)
    obtain ⟨SQ, hSQ⟩ := hside (-1) (.inr rfl)
    refine nonempty_seifertFibration_band hd (by rw [hband]) hmerged (hcpt _) (hcpt _) hdisj
      (fun a t _ => ⟨fun hm => ?_, hposP a t⟩) (fun a t _ => ⟨fun hm => ?_, hnegQ a t⟩) SP SQ γ'
      (fun f hf => hSP 1 (.inl rfl) (mem_connectedComponentIn (hmem 1 (.inl rfl))) f
        fun z => (hf z).trans (by simp [d, hjγ]))
      fun f hf => hSQ (-1) (.inr rfl) (mem_connectedComponentIn (hmem (-1) (.inr rfl))) f
        fun z => (hf z).trans (by simp [d, hjγ])
    · exact (le_abs'.1 (habs _ a t hm)).resolve_left fun ht =>
        disjoint_left.1 hdisj hm (hnegQ a t ht)
    · exact (le_abs'.1 (habs _ a t hm)).resolve_right fun ht =>
        disjoint_left.1 hdisj (hposP a t ht) hm

section Orientable

variable [SecondCountableTopology M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **A torus with one slope on both sides can be left out.** -/
theorem isTorusDecomposition_sdiff_of_hasSlope (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (hT : T ∈ 𝒯)
    {c : ↥(⋃₀ 𝒯) × ℝ → M} (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x)
    (γ : C(Circle, ↥(⋃₀ 𝒯))) (hγT : ∀ z, (γ z : M) ∈ T)
    (hside : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∃ S : SeifertFibration ↥(connectedComponentIn (cutSet c) (c (γ 1, s))),
        ∀ s' : ℝ, (s' = 1 ∨ s' = -1) →
          c (γ 1, s') ∈ connectedComponentIn (cutSet c) (c (γ 1, s)) →
          ∀ f : Circle → ↥(connectedComponentIn (cutSet c) (c (γ 1, s))),
            (∀ z, (f z : M) = c (γ z, s')) → HasSlope S f) :
    IsTorusDecomposition (𝓡∂ 3) (𝒯 \ {T}) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hfin := TorusFamily.finite h
  have hd := TorusFamily.pairwiseDisjoint h
  have hinc := fun S (hS : S ∈ 𝒯) => isIncompressibleTorus_of_mem h hS
  have hS : IsCompact (⋃₀ 𝒯) :=
    hfin.isCompact_sUnion fun S hS => TorusFamily.isCompact (hinc S hS)
  refine isTorusDecomposition_sdiff_of_slopes h hT hc h0 (fun x hx => ?_) γ hγT ?_ hside
  · obtain ⟨c', hc', hc'0, hpiece⟩ := TorusFamily.exists_collar h
    obtain ⟨φ, hφ⟩ := exists_homeomorph_collar hS hc hc' h0 hc'0
    obtain ⟨y, hy, rfl⟩ := hφ.superset hx
    rw [← hφ, ← φ.image_connectedComponentIn hy]
    exact (hpiece y hy).imp (fun ⟨F⟩ => ⟨F.map (φ.image _)⟩)
      (TorusFamily.isAtoroidal_congr (φ.image _))
  -- the merged piece is a piece of the smaller family
  have hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := isClosed_band hS hc
  have hTc : IsClosed ((↑) ⁻¹' T : Set ↥(⋃₀ 𝒯)) :=
    (TorusFamily.isCompact (hinc T hT)).isClosed.preimage continuous_subtype_val
  have hconn : IsPreconnected ((↑) ⁻¹' T : Set ↥(⋃₀ 𝒯)) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (subset_sUnion_of_mem hT)]
    exact (TorusFamily.isConnected (hinc T hT)).isPreconnected
  rw [← connectedComponentIn_union_band hc hcl hTc hconn (hγT 1)]
  have hsub : ⋃₀ (𝒯 \ {T}) ⊆ ⋃₀ 𝒯 := sUnion_mono sdiff_subset
  let c' : ↥(⋃₀ (𝒯 \ {T})) × ℝ → M := fun p => c (inclusion hsub p.1, p.2)
  have hX : (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∪
      c '' {p | (p.1 : M) ∈ T ∧ p.2 ∈ Ioo (-1 : ℝ) 1} =
        (c' '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ := by
    ext y
    constructor
    · rintro (hy | ⟨p, hp, rfl⟩) ⟨q, hq, e⟩
      · exact hy ⟨(inclusion hsub q.1, q.2), hq, e⟩
      · obtain ⟨S, hS', hqS⟩ := q.1.2
        have hqT : (q.1 : M) ∈ T := congrArg (fun r => (r.1 : M)) (hc.injective e) ▸ hp.1
        exact disjoint_left.1 (hd hS'.1 hT hS'.2) hqS hqT
    · intro hy
      refine or_iff_not_imp_left.2 fun hyZ => ?_
      obtain ⟨p, hp, rfl⟩ := not_not.1 hyZ
      obtain ⟨S, hS', hpS⟩ := p.1.2
      refine ⟨p, ⟨by_contra fun hpT => hy ⟨(⟨p.1, S, ⟨hS', ?_⟩, hpS⟩, p.2), hp, rfl⟩, hp⟩, rfl⟩
      exact fun e => hpT (e ▸ hpS)
  rw [hX]
  refine manifold3IsOrientable_piece_tori hM (hfin.sdiff (t := {T})) (hd.subset sdiff_subset)
    (fun S hS' => hinc S hS'.1)
    (isOpenEmbedding_collar_restrict hc hsub (isOpen_preimage_sUnion_subfamily hfin hd
      (fun S hS' => TorusFamily.isCompact (hinc S hS')) sdiff_subset)) ?_
  rintro ⟨p, hp, e⟩
  have hpT : (p.1 : M) ∈ T := congrArg (fun r => (r.1 : M)) (hc.injective e) ▸ hγT 1
  obtain ⟨S, hS', hpS⟩ := p.1.2
  exact disjoint_left.1 (hd hS'.1 hT hS'.2) hpS hpT

end Orientable

end NormalSurfaces.TorusUniqueness
