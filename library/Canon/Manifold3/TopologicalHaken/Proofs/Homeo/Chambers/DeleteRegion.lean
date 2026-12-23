/-
A least mirror surface has no component with a region that retracts into it.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeast
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Delete

/-!
# Deleting a component with a region beside it

When a component of a mirror surface with cyclic fundamental group bounds a region whose paths
can be pushed into it, and no boundary component has cyclic image in the fundamental group, every
boundary point of the region reaches the component along the boundary.  So the label of the other
side extends over the region within the given sets, and the surface was not least.

## Main results

* `LowDimensionalTopology.Chambers.exists_path_boundary`: boundary points of the region reach the component.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.false_of_region`: a least surface has no region.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff unitInterval
open Canon (Labelling TwoSidedCut manifoldBoundary)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] {a K Z : Set M}

/-- A point of the closed set `Z` in a region reaches the component inside the region and `Z`,
unless the loops of `Z` at it have cyclic image. -/
theorem exists_path_boundary (ha : IsClosed a) (hK : IsClosed K) (hW : IsOpen (K \ a))
    (h₁ : ∀ x ∈ K, ∃ b ∈ a, ∃ η : Path x b, ∀ t, η t ∈ K)
    (h₂ : ∀ b b', b ∈ a → b' ∈ a → ∀ ζ : Path b b', (∀ t, ζ t ∈ K) →
      ∃ ζ' : Path b b', (∀ t, ζ' t ∈ a) ∧ ζ.Homotopic ζ')
    (hcyc : ∀ u : a, IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(a, M)) u).range)
    (x : Z) (hx : (x : M) ∈ K)
    (hnc : ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, M)) x).range) :
    ∃ u ∈ a, ∃ η : Path (x : M) u, ∀ t, η t ∈ K ∩ Z := by
  classical
  by_contra hno
  push Not at hno
  -- paths of `Z` from the point stay in the open part
  have hstay : ∀ {y : Z} (γ : Path x y) t, (γ t : M) ∈ K \ a := by
    intro y γ
    have hA : IsClosed {t : I | (γ t : M) ∈ a} :=
      ha.preimage (continuous_subtype_val.comp γ.continuous)
    have hkey : ∀ t : I, (∀ s : I, s < t → (γ s : M) ∉ a) → ∀ s : I, s ≤ t → (γ s : M) ∈ K := by
      intro t ht
      have hpre : IsPreconnected (Iio t) := isPreconnected_Iio
      have hsub : ∀ s : I, s < t → (γ s : M) ∈ K \ a := by
        intro s hs
        have h0 : (0 : I) < t := lt_of_le_of_lt s.2.1 hs
        have hne : ((fun s => (γ s : M)) '' Iio t ∩ (K \ a)).Nonempty :=
          ⟨(x : M), ⟨0, h0, by simp⟩, hx, fun h => ht 0 h0 (by simpa using h)⟩
        refine ((hpre.image (fun s => (γ s : M))
          (continuous_subtype_val.comp γ.continuous).continuousOn).subset_left_of_subset_union hW
          hK.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) ?_ hne)
          ⟨s, hs, rfl⟩
        rintro _ ⟨r, hr, rfl⟩
        by_cases h : (γ r : M) ∈ K
        exacts [.inl ⟨h, ht r hr⟩, .inr h]
      intro s hs
      rcases hs.lt_or_eq with hs | rfl
      · exact (hsub s hs).1
      rcases eq_or_lt_of_le (show (0 : I) ≤ s from s.2.1) with rfl | h0
      · rwa [γ.source]
      refine hK.closure_subset ?_
      have hmem : s ∈ closure (Iio s) := (closure_Iio' (a := s) ⟨0, h0⟩).ge self_mem_Iic
      exact closure_mono (image_subset_iff.2 fun r hr => (hsub r hr).1)
        (image_closure_subset_closure_image (continuous_subtype_val.comp γ.continuous)
          (mem_image_of_mem _ hmem))
    have hnone : ∀ t, (γ t : M) ∉ a := by
      intro t₁ ht₁
      obtain ⟨t₀, ht₀, hmin⟩ := hA.isCompact.exists_isLeast ⟨t₁, ht₁⟩
      have hK' := hkey t₀ fun s hs h => (hmin h).not_gt hs
      let scale : I → I := fun t => ⟨t₀ * t, mul_nonneg t₀.2.1 t.2.1,
        (mul_le_of_le_one_right t₀.2.1 t.2.2).trans t₀.2.2⟩
      let η : Path (x : M) (γ t₀) :=
        { toFun := fun t => γ (scale t)
          continuous_toFun := continuous_subtype_val.comp (γ.continuous.comp (by fun_prop))
          source' := by simp [scale]
          target' := by simp [scale] }
      obtain ⟨t, ht⟩ := hno _ ht₀ η
      exact ht ⟨hK' _ (show (t₀ : ℝ) * t ≤ t₀ from mul_le_of_le_one_right t₀.2.1 t.2.2),
        Subtype.coe_prop _⟩
    exact fun t => ⟨hkey 1 (fun s _ => hnone s) t t.2.2, hnone t⟩
  -- so its loops go into the component
  obtain ⟨u, hu, η, hη⟩ := h₁ x hx
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath η
  refine hnc ?_
  have hle : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, M)) x).range ≤
      ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(a, M)) ⟨u, hu⟩).range).comap
        Φ.toMonoidHom := by
    rintro _ ⟨g, rfl⟩
    induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
    let γ' : Path (x : M) x := γ.map continuous_subtype_val
    obtain ⟨ζ', hζ', hhom⟩ := h₂ u u hu hu (η.symm.trans (γ'.trans η)) fun t => by
      have ht : η.symm.trans (γ'.trans η) t ∈ range (η.symm.trans (γ'.trans η)) := mem_range_self t
      rw [Path.trans_range, Path.symm_range, Path.trans_range] at ht
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
      exacts [hs ▸ hη s, hs ▸ (hstay γ s).1, hs ▸ hη s]
    refine ⟨FundamentalGroup.fromPath (qmk (Path.mk ⟨fun t => (⟨ζ' t, hζ' t⟩ : a),
      ζ'.continuous.subtype_mk _⟩ (Subtype.ext ζ'.source) (Subtype.ext ζ'.target))), ?_⟩
    exact (Path.Homotopic.Quotient.eq.2 hhom).symm
  have hinj : Function.Injective Φ.toMonoidHom := Φ.injective
  have := hcyc ⟨u, hu⟩
  let φ : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, M)) x).range →*
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(a, M)) ⟨u, hu⟩).range :=
    { toFun := fun g => ⟨Φ g, hle g.2⟩
      map_one' := Subtype.ext (map_one Φ)
      map_mul' := fun g h => Subtype.ext (map_mul Φ _ _) }
  exact isCyclic_of_injective φ fun g h e => Subtype.ext (hinj (congrArg Subtype.val e))

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*}
  [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- **No region beside a component.**  A least mirror surface has no component bounding a region
into which paths of the region can be pushed, when the component has cyclic and no boundary
component has cyclic image in the fundamental group. -/
theorem IsLeast.false_of_region [T2Space M] [CompactSpace M] {S : MirrorSurface T B}
    (hS : S.IsLeast) (C : TwoSidedCut M) (hC : C.surface = S.surface)
    (hCb : ∀ (s : C.surface) (t : ℝ),
      C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M)
    {y₀ : M} (hy₀ : y₀ ∈ S.surface)
    (hcyc : ∀ u : connectedComponentIn S.surface y₀, IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S.surface y₀, M)) u).range)
    (hnc : ∀ x : manifoldBoundary 3 M, ¬ IsCyclic (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)) x).range)
    {K : Set M} (hK : IsClosed K) (haK : connectedComponentIn S.surface y₀ ⊆ K)
    (hW : IsOpen (K \ connectedComponentIn S.surface y₀))
    (hcl : connectedComponentIn S.surface y₀ ⊆
      closure (K \ connectedComponentIn S.surface y₀))
    (hint : ¬ connectedComponentIn S.surface y₀ ⊆ interior K)
    (h₁ : ∀ x ∈ K, ∃ b ∈ connectedComponentIn S.surface y₀, ∃ η : Path x b, ∀ t, η t ∈ K)
    (h₂ : ∀ b b', b ∈ connectedComponentIn S.surface y₀ →
      b' ∈ connectedComponentIn S.surface y₀ → ∀ ζ : Path b b', (∀ t, ζ t ∈ K) →
      ∃ ζ' : Path b b', (∀ t, ζ' t ∈ connectedComponentIn S.surface y₀) ∧ ζ.Homotopic ζ') :
    False := by
  obtain ⟨hS', hlt⟩ := S.isSurface.surfaceMeasure_diff_lt hy₀ hK hW haK
  obtain ⟨hacl, harest⟩ := S.isSurface.isClosed_component y₀
  set a := connectedComponentIn S.surface y₀ with hadef
  have haS : a ⊆ S.surface := connectedComponentIn_subset _ _
  -- the collar over the component
  let ι : a → C.surface := fun u => ⟨u, hC.ge (haS u.2)⟩
  have hι : IsOpenEmbedding ι :=
    ⟨IsEmbedding.inclusion (haS.trans hC.ge), by
      have : range ι = Subtype.val ⁻¹' (S.surface \ a)ᶜ := by
        ext s
        exact ⟨fun ⟨u, hu⟩ h => h.2 (hu ▸ u.2),
          fun h => ⟨⟨s, by_contra fun hsa => h ⟨hC.le s.2, hsa⟩⟩, rfl⟩⟩
      rw [this]
      exact harest.isOpen_compl.preimage continuous_subtype_val⟩
  let c : a × ℝ → M := fun z => C.collar (ι z.1, z.2)
  have hc : IsOpenEmbedding c := C.isOpenEmbedding.comp (hι.prodMap IsOpenEmbedding.id)
  have hc₀ : ∀ u : a, c (u, 0) = u := fun u => C.collar_zero _
  have hlevel : ∀ z : a × ℝ, c z ∈ S.surface → z.2 = 0 := fun z hz => by
    have := C.isOpenEmbedding.injective ((C.collar_zero ⟨c z, hC.ge hz⟩).trans
      (rfl : c z = C.collar (ι z.1, z.2)))
    exact (congrArg Prod.snd this).symm
  have hcS : range c ∩ S.surface ⊆ a := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    rw [show z = (z.1, 0) from Prod.ext rfl (hlevel z hz), hc₀]
    exact z.1.2
  have hpre : IsPreconnected a := isPreconnected_connectedComponentIn
  obtain ⟨L, hL⟩ := Canon.exists_labelling_of_region hc hc₀ S.label hK S.isSurface.1 haK hW hcS
    hcl hint hpre h₁ h₂
  -- one side of the component leaves the region
  obtain ⟨τ, hτ, hτK⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ ∀ (u : a) (s : ℝ), 0 < τ * s → c (u, s) ∉ K := by
    have := Subtype.preconnectedSpace hpre
    have hside : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
        c '' (univ ×ˢ J) ⊆ K ∨ c '' (univ ×ˢ J) ⊆ Kᶜ := fun J hJ h0 => by
      rcases ((isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn).subset_or_subset
        hW hK.isOpen_compl (disjoint_compl_right.mono_left sdiff_subset) (by
          rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
          by_cases hzK : c z ∈ K
          · exact .inl ⟨hzK, fun hza => h0 (hlevel z (haS hza) ▸ hz)⟩
          · exact .inr hzK) with h | h
      exacts [.inl (h.trans sdiff_subset), .inr h]
    rcases hside (Ioi 0) isPreconnected_Ioi (by simp) with hp | hp
    · rcases hside (Iio 0) isPreconnected_Iio (by simp) with hn | hn
      · refine absurd (fun u hu => mem_interior.2 ⟨range c, ?_, hc.isOpen_range,
          ⟨(⟨u, hu⟩, 0), hc₀ _⟩⟩) hint
        rintro _ ⟨z, rfl⟩
        rcases lt_trichotomy z.2 0 with h | h | h
        · exact hn ⟨z, ⟨mem_univ _, h⟩, rfl⟩
        · rw [show z = (z.1, 0) from Prod.ext rfl h, hc₀]
          exact haK z.1.2
        · exact hp ⟨z, ⟨mem_univ _, h⟩, rfl⟩
      · exact ⟨-1, by norm_num, fun u s hs =>
          hn ⟨(u, s), ⟨mem_univ _, show s < 0 by linarith⟩, rfl⟩⟩
    · exact ⟨1, one_ne_zero, fun u s hs =>
        hp ⟨(u, s), ⟨mem_univ _, show 0 < s by linarith⟩, rfl⟩⟩
  -- the boundary labels
  have hmem : ∀ x (hx : x ∈ (S.surface \ K)ᶜ) (hb : x ∈ manifoldBoundary 3 M) p,
      L.toFun x hx p ∈ B.toFun x hb p := by
    intro x hx hb p
    by_cases hxK : x ∈ K
    · obtain ⟨u, hu, η, hη⟩ := exists_path_boundary hacl hK hW h₁ h₂ hcyc ⟨x, hb⟩ hxK (hnc ⟨x, hb⟩)
      have hub : u ∈ manifoldBoundary 3 M := by simpa using (hη 1).2
      let fibre : ℝ → M := fun s => c (⟨u, hu⟩, s)
      let δ : Path u (fibre τ) :=
        { toFun := fun t => fibre (t * τ)
          continuous_toFun := hc.continuous.comp (by fun_prop)
          source' := by simp [fibre, hc₀]
          target' := by simp }
      have hfib : ∀ s, fibre s ∈ manifoldBoundary 3 M := fun s => (hCb _ _).2 hub
      have hend : fibre τ ∉ K := hτK _ _ (mul_self_pos.2 hτ)
      have hendS : fibre τ ∈ S.surfaceᶜ := fun h => hend (haK (hcS ⟨mem_range_self _, h⟩))
      have hδ : ∀ t, δ t ∈ (S.surface \ K)ᶜ ∧ δ t ∈ manifoldBoundary 3 M := fun t =>
        ⟨fun h => h.2 (haK (hcS ⟨mem_range_self _, h.1⟩)), hfib _⟩
      have hηδ : ∀ t, η.trans δ t ∈ (S.surface \ K)ᶜ ∧ η.trans δ t ∈ manifoldBoundary 3 M :=
        fun t => by
          have ht : η.trans δ t ∈ range (η.trans δ) := mem_range_self t
          rw [Path.trans_range] at ht
          rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
          · exact hs ▸ ⟨fun h => h.2 (hη s).1, (hη s).2⟩
          · exact hs ▸ hδ s
      rw [← L.map_path x (fibre τ) hx (fun h => hendS h.1) p (η.trans δ) fun t => (hηδ t).1,
        ← B.map_path x (fibre τ) hb (hfib τ) p (η.trans δ) fun t => (hηδ t).2,
        hL _ _ hendS hend]
      exact S.label_mem _ hendS (hfib τ) _
    · rw [hL x hx (fun h => hx ⟨h, hxK⟩) hxK]
      exact S.label_mem _ _ hb p
  obtain ⟨S', hS'eq⟩ := S.exists_diff hK hS' L hL fun x _ hb hx => hmem x hx hb
  exact hS.not_lt S' (by rw [hS'eq]; exact hlt)

end MirrorSurface

end LowDimensionalTopology.Chambers

end
