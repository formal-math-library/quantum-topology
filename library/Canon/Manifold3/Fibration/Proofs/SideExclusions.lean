/-
Spheres and discs in the rest of the boundary.
-/
import Canon.Manifold3.Fibration.Proofs.SideAnnuli
import Canon.Manifold3.Fibration.Proofs.SphereSurface
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Spheres and discs in the rest of the boundary

A component of positive Euler characteristic of the boundary between two ends is a sphere, or a
disc whose circle makes its end contractible.  An irreducible manifold has room for neither: the
disc and its end would make a boundary sphere too.

## Main results

* `Canon.IsIrreducible.false_of_boundary_sphere`
* `Canon.sphere_or_contractible_end`
* `Canon.IsIrreducible.eulerChar_nonpos_of_ends`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

omit [T2Space X] in
/-- An irreducible manifold has no boundary sphere next to other boundary. -/
theorem IsIrreducible.false_of_boundary_sphere (hirr : IsIrreducible X) {T : Set X}
    (hT : T ⊆ manifoldBoundary 3 X) (hTc : IsClosed T)
    (hTo : IsOpen (Subtype.val ⁻¹' T : Set (manifoldBoundary 3 X)))
    (hsph : Nonempty (T ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {z : X}
    (hz : z ∈ manifoldBoundary 3 X) (hzT : z ∉ T) : False := by
  obtain ⟨φ⟩ := hsph
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hsc : IsConnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace T :=
    have := isConnected_iff_connectedSpace.1 hsc
    φ.symm.surjective.connectedSpace φ.symm.continuous
  obtain ⟨⟨t, ht⟩⟩ := (inferInstance : Nonempty T)
  have hTconn : IsConnected T := isConnected_iff_connectedSpace.2 inferInstance
  -- the boundary of the ball is connected
  have hball : IsEmpty (X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun h => by
    have hpre : IsPreconnected (manifoldBoundary 3 X) := by
      rw [← h.isPreconnected_image, image_manifoldBoundary,
        IsInducing.subtypeVal.isPreconnected_image.symm]
      convert hsc.isPreconnected using 1
      ext v
      refine ⟨fun ⟨w, hw, hwv⟩ => ?_, fun hv => ⟨⟨v, sphere_subset_closedBall hv⟩, ?_, rfl⟩⟩
      · exact mem_sphere_zero_iff_norm.2 (hwv ▸ mem_manifoldBoundary_closedBall_iff.1 hw)
      · exact mem_manifoldBoundary_closedBall_iff.2 (mem_sphere_zero_iff_norm.1 hv)
    have := isPreconnected_iff_preconnectedSpace.1 hpre
    exact hzT ((IsClopen.eq_univ ⟨hTc.preimage continuous_subtype_val, hTo⟩
      ⟨⟨t, hT ht⟩, ht⟩).ge (mem_univ (⟨z, hz⟩ : manifoldBoundary 3 X)))⟩
  refine (hirr.isEmpty_boundaryComponent_homeomorph_sphere hball t (hT ht)).false
    ((Homeomorph.setCongr (Subset.antisymm ?_ ?_)).trans φ)
  · rw [connectedComponentIn_eq_image (hT ht)]
    rintro _ ⟨w, hw, rfl⟩
    exact IsClopen.connectedComponent_subset ⟨hTc.preimage continuous_subtype_val, hTo⟩ ht hw
  · exact hTconn.isPreconnected.subset_connectedComponentIn ht hT

variable {S₀ S₁ R : Set X}

omit [ConnectedSpace X] in
/-- **Positive components.**  A component of positive Euler characteristic of the rest of the
boundary of an orientable manifold is a sphere off the ends, or a disc with the circle of an end,
which is then contractible. -/
theorem sphere_or_contractible_end (hor : IsOrientableManifold 3 X)
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁)
    (hπ₀ : ∀ x : S₀, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    (hπ₁ : ∀ x : S₁, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x))
    {y : X} (hy : y ∈ R) {χ : ℤ} (hχ : HasEulerChar (connectedComponentIn R y) χ) (hpos : 0 < χ) :
    (Disjoint (connectedComponentIn R y) (S₀ ∪ S₁) ∧
      Nonempty (connectedComponentIn R y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∨
    ∃ S S' : Set X, ((S = S₀ ∧ S' = S₁) ∨ (S = S₁ ∧ S' = S₀)) ∧ χ = 1 ∧
      Disjoint (connectedComponentIn R y) S' ∧ (connectedComponentIn R y ∩ S).Nonempty ∧
      IsPreconnected (S ∩ R) ∧ ContractibleSpace S := by
  set B := manifoldBoundary 3 X
  obtain ⟨hBor, -⟩ := hor.manifoldBoundary_two
  set K := connectedComponentIn R y
  obtain ⟨hKc, hKo, hKm, hKb⟩ := component_facts hR hRm hy
  have hKR : K ⊆ R := connectedComponentIn_subset R y
  have hKconn : IsConnected K := isConnected_connectedComponentIn_iff.2 hy
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 hKconn
  have hKB : K ⊆ B := hKR.trans (hbd ▸ subset_union_right.trans subset_union_left)
  have hKor : IsOrientableManifold 2 K :=
    hBor.of_piece hKm (O := K ∩ (S₀ ∪ S₁)ᶜ) inter_subset_left (inter_subset_left.trans hKB) (by
        rw [preimage_inter, Subtype.coe_preimage_self, univ_inter]
        exact (h₀.union h₁).isOpen_compl.preimage continuous_subtype_val) (by
        set D := R \ K
        have hD : IsClosed D := by
          convert hR.isClosedEmbedding_subtypeVal.isClosedMap _ hKo.isClosed_compl using 1
          ext z
          simp [D]
          tauto
        convert ((h₀.union h₁).union hD).isOpen_compl.preimage
          (continuous_subtype_val (p := (· ∈ B))) using 1
        ext z
        refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
        · rintro (h'' | h'')
          exacts [h' h'', h''.2 h]
        · rcases hbd.le z.2 with (hz | hz) | hz
          exacts [absurd (Or.inl (Or.inl hz)) h,
            ⟨by_contra fun hzK => h (Or.inr ⟨hz, hzK⟩), fun h' => h (Or.inl h')⟩,
            absurd (Or.inl (Or.inr hz)) h])
      fun z hz => ⟨z.2, fun h => (hKb z).2 (hbR.ge h) hz⟩
  obtain ⟨g, b, ht, hχ', -, hb0⟩ := hKor.exists_type_eulerChar
  have he := hχ.unique hχ'
  simp only [surfaceEulerChar] at he
  obtain rfl : g = 0 := by omega
  have hb1 : b = 0 ∨ b = 1 := by omega
  rcases hb1 with rfl | rfl
  · refine Or.inl ⟨disjoint_left.2 fun z hzK hzS => (hb0.1 rfl).le
      ((hKb ⟨z, hzK⟩).2 (hbR.ge hzS)), ?_⟩
    exact hKor.1.nonempty_homeomorph_sphere_of_two_le (manifoldBoundary_eq_empty_iff.1 (hb0.1 rfl))
      hχ (by omega)
  refine Or.inr ?_
  obtain ⟨κ, _, ⟨C⟩⟩ := hKm.nonempty_circleBoundary
  have := hKm.t2Space
  obtain ⟨q⟩ := C.nonempty_connectedComponents_equiv
  obtain ⟨τ⟩ := ht.boundaryComponents
  let i : κ := q (τ.symm 0)
  have hκ : ∀ k, k = i := fun k => q.symm.injective (τ.injective (Subsingleton.elim _ _))
  have hrange : range (C.circle i) = manifoldBoundary 2 K := by
    rw [← C.iUnion_circle]
    exact Subset.antisymm (subset_iUnion (fun k => range (C.circle k)) i)
      (iUnion_subset fun k => by rw [hκ k])
  have hrange' : ∀ z : K, (z : X) ∈ S₀ ∪ S₁ ↔ z ∈ range (C.circle i) := fun z => by
    rw [hrange, hKb, hbR]
    rfl
  let c : C(Circle, X) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X)).comp (C.circle i)
  have hcS : range c ⊆ S₀ ∪ S₁ := range_subset_iff.2 fun u => (hrange' _).2 ⟨u, rfl⟩
  have : ContractibleSpace K :=
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    (ht.nonempty_homeomorph_disc).some.contractibleSpace
  have hnull : c.Nullhomotopic :=
    (nullhomotopic_of_simplyConnectedSpace (C.circle i)).comp_right _
  obtain ⟨S, S', hcase, hcS'⟩ : ∃ S S' : Set X,
      ((S = S₀ ∧ S' = S₁) ∨ (S = S₁ ∧ S' = S₀)) ∧ range c ⊆ S := by
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
      (isCompact_range c.continuous).isClosed).1 (isConnected_range c.continuous).isPreconnected
      _ _ h₀ h₁ hcS h01 with h | h
    · exact ⟨S₀, S₁, Or.inl ⟨rfl, rfl⟩, h⟩
    · exact ⟨S₁, S₀, Or.inr ⟨rfl, rfl⟩, h⟩
  obtain ⟨hSc, hSm, hbS, hSconn, hdis, hπ, hSor⟩ : IsClosed S ∧
      IsTopologicalManifoldWithBoundary 2 S ∧ manifoldBoundary 2 S = Subtype.val ⁻¹' R ∧
      IsConnected S ∧ Disjoint S S' ∧
      (∀ x : S, Injective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) x)) ∧
      IsOrientableManifold 2 S := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h₀, hS₀, hbS₀, hc₀, h01, hπ₀,
        isOrientableManifold_end hbd h₁ hR h01 hBor hS₀ hbS₀⟩
    · exact ⟨h₁, hS₁, hbS₁, hc₁, h01.symm, hπ₁,
        isOrientableManifold_end (hbd.trans (by ext; simp only [mem_union]; tauto)) h₀ hR h01.symm
          hBor hS₁ hbS₁⟩
  let j : C(Circle, S) := ⟨fun u => ⟨c u, hcS' ⟨u, rfl⟩⟩, c.continuous.subtype_mk _⟩
  have hjnull : j.Nullhomotopic :=
    nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ j (hπ _) hnull
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSconn
  have hj : range j = Subtype.val ⁻¹' K := by
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨u, rfl⟩
      exact (C.circle i u).2
    · obtain ⟨u, hu⟩ := (hrange' ⟨z, hz⟩).1 (by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl z.2, Or.inr z.2])
      exact ⟨u, Subtype.ext (congrArg (fun w : K => (w : X)) hu)⟩
  have hcontr := hSm.contractibleSpace_of_nullhomotopic_boundary j
    (fun u v h => C.circle_injective i (Subtype.ext (congrArg (fun w : S => (w : X)) h)))
    (fun u => hbS.ge (hKR (C.circle i u).2)) (by
      rw [hj]
      exact hKo.preimage (f := fun z : manifoldBoundary 2 S => (⟨z.1.1, hbS.le z.2⟩ : R))
        (by fun_prop))
    hjnull
  obtain ⟨gS, bS, htS, hχS, -, -⟩ := hSor.exists_type_eulerChar
  have hS1 := hχS.unique hasEulerChar_of_contractible
  simp only [surfaceEulerChar] at hS1
  obtain rfl : bS = 1 := by omega
  obtain ⟨τS⟩ := htS.boundaryComponents
  have : PreconnectedSpace (manifoldBoundary 2 S) := ⟨by
    rcases isEmpty_or_nonempty (manifoldBoundary 2 S) with h | ⟨⟨a₀⟩⟩
    · exact Set.subsingleton_of_subsingleton.isPreconnected
    · rw [← (Set.eq_univ_of_forall fun z => ?_ : connectedComponent a₀ = univ)]
      · exact isPreconnected_connectedComponent
      · exact ConnectedComponents.coe_eq_coe'.1 (τS.injective (Subsingleton.elim _ _))⟩
  refine ⟨S, S', hcase, by omega, disjoint_left.2 fun z hzK hzS' => ?_,
    ⟨c 1, (C.circle i 1).2, hcS' ⟨1, rfl⟩⟩, ?_, hcontr⟩
  · obtain ⟨u, hu⟩ := (hrange' ⟨z, hzK⟩).1 (by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr hzS', Or.inl hzS'])
    exact disjoint_left.1 hdis (hcS' ⟨u, congrArg (fun w : K => (w : X)) hu⟩) hzS'
  · rw [← Subtype.image_preimage_coe, ← hbS]
    exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).image _
      continuous_subtype_val.continuousOn

/-- **No positive component** in an irreducible orientable manifold. -/
theorem IsIrreducible.eulerChar_nonpos_of_ends (hirr : IsIrreducible X)
    (hor : IsOrientableManifold 3 X)
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁)
    (hπ₀ : ∀ x : S₀, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    (hπ₁ : ∀ x : S₁, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x))
    {y : X} (hy : y ∈ R) {χ : ℤ} (hχ : HasEulerChar (connectedComponentIn R y) χ) : χ ≤ 0 := by
  by_contra! hpos
  obtain ⟨hBor, hBb⟩ := hor.manifoldBoundary_two
  obtain ⟨hKc, hKo, hKm, hKb⟩ := component_facts hR hRm hy
  set K := connectedComponentIn R y
  set B := manifoldBoundary 3 X
  have hKR : K ⊆ R := connectedComponentIn_subset R y
  have hKB : K ⊆ B := hKR.trans (hbd ▸ subset_union_right.trans subset_union_left)
  have hD : IsClosed (R \ K) := by
    convert hR.isClosedEmbedding_subtypeVal.isClosedMap _ hKo.isClosed_compl using 1
    ext z
    simp
  rcases sphere_or_contractible_end hor hbd h₀ h₁ hR h01 hS₀ hS₁ hRm hbS₀ hbS₁ hbR hc₀ hc₁
    (fun x => (hπ₀ x).1) (fun x => (hπ₁ x).1) hy hχ hpos with ⟨hdis, hsph⟩ |
      ⟨S, S', hcase, h1, hKS', ⟨k, hkK, hkS⟩, hpre, hcontr⟩
  · obtain ⟨s, hs⟩ := hc₀.nonempty
    refine hirr.false_of_boundary_sphere hKB hKc ?_ hsph (z := s) (hbd.ge (Or.inl (Or.inl hs)))
      fun h => disjoint_left.1 hdis h (Or.inl hs)
    convert ((h₀.union h₁).union hD).isOpen_compl.preimage
      (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rintro (h' | h')
      exacts [disjoint_left.1 hdis h h', h'.2 h]
    · rcases hbd.le z.2 with (hz | hz) | hz
      exacts [absurd (Or.inl (Or.inl hz)) h, by_contra fun hzK => h (Or.inr ⟨hz, hzK⟩),
        absurd (Or.inl (Or.inr hz)) h]
  obtain ⟨hbd', hSc, hSm, hbS, hSconn, hS'c, hS'conn, hdisj, hbR'⟩ : B = S ∪ R ∪ S' ∧ IsClosed S ∧
      IsTopologicalManifoldWithBoundary 2 S ∧ manifoldBoundary 2 S = Subtype.val ⁻¹' R ∧
      IsConnected S ∧ IsClosed S' ∧ IsConnected S' ∧ Disjoint S S' ∧
      manifoldBoundary 2 R = Subtype.val ⁻¹' (S ∪ S') := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hbd, h₀, hS₀, hbS₀, hc₀, h₁, hc₁, h01, hbR⟩
    · exact ⟨by rw [hbd]; ext; simp only [mem_union]; tauto, h₁, hS₁, hbS₁, hc₁, h₀, hc₀, h01.symm,
        by rw [hbR, union_comm]⟩
  -- the only circle of the end is that of the disc
  have hSRK : ∀ z ∈ S, z ∈ R → z ∈ K := fun z hz hzR =>
    hpre.subset_connectedComponentIn (show k ∈ S ∩ R from ⟨hkS, hKR hkK⟩) inter_subset_right
      ⟨hz, hzR⟩ |> fun h => (connectedComponentIn_eq hkK).ge h
  set T := S ∪ K
  have hTB : T ⊆ B := union_subset (hbd' ▸ subset_union_left.trans subset_union_left) hKB
  have hTo : IsOpen (Subtype.val ⁻¹' T : Set B) := by
    convert (hS'c.union hD).isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ B))) using 1
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rintro (h' | h') <;> rcases h with h | h
      exacts [disjoint_left.1 hdisj h h', disjoint_left.1 hKS' h h',
        h'.2 (hSRK _ h h'.1), h'.2 h]
    · rcases hbd'.le z.2 with (hz | hz) | hz
      exacts [Or.inl hz, Or.inr (by_contra fun hzK => h (Or.inr ⟨hz, hzK⟩)),
        absurd (Or.inl hz) h]
  have hTc : IsClosed T := hSc.union hKc
  have hTe := IsOpenEmbedding.inclusion hTB hTo
  have hTm : IsTopologicalManifoldWithBoundary 2 T := hBor.1.of_isOpenEmbedding hTe
  have hTi : manifoldInterior 2 T = univ := manifoldBoundary_eq_empty_iff.1 <|
    eq_empty_of_forall_notMem fun z hz =>
      hBb.le ((mem_manifoldBoundary_iff_of_isOpenEmbedding hTe z).2 hz)
  have hχT : HasEulerChar T (1 + χ) :=
    (hasEulerChar_of_contractible (X := S)).union_sets hSc hKc isClosed_empty (disjoint_empty _)
      hSm hKm (fun z hz => hbS.ge (hKR hz))
      (fun z hz => Or.inl (hSRK _ z.2 (hbS.le hz)))
      (by
        ext z
        rw [hKb, hbR']
        exact ⟨fun h => h.resolve_right fun h' => disjoint_left.1 hKS' z.2 h', Or.inl⟩) hχ
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1
    (hSconn.union ⟨k, hkS, hkK⟩ (isConnected_connectedComponentIn_iff.2 hy))
  obtain ⟨s, hs⟩ := hS'conn.nonempty
  refine hirr.false_of_boundary_sphere hTB hTc hTo
    (hTm.nonempty_homeomorph_sphere_of_two_le hTi hχT (by omega)) (hbd'.ge (Or.inr hs)) ?_
  rintro (h | h)
  exacts [disjoint_left.1 hdisj h hs, disjoint_left.1 hKS' h hs]

end Canon
