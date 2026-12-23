/-
The rest of the boundary between two ends that carry the group is a product.
-/
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Topology.SideOfComponents
import Canon.Manifold3.Fibration.Proofs.SideCover

/-!
# The side of a band whose ends carry its group

Let the boundary of a compact connected irreducible 3-manifold, orientable or not, consist of two
disjoint connected surfaces, the ends, each bijective on fundamental groups into the manifold, and
a third surface that meets them in their circles, the group of an end not being of order two.
Then every component of the third surface is an annulus from one end to the other, so the third
surface is a product from the circles of the first end to those of the second.

## Main results

* `Manifold3.exists_side`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] {S₀ S₁ R : Set X}

open scoped unitInterval in
/-- A component of Euler characteristic zero that meets both ends is an annulus from the one to
the other. -/
theorem exists_homeomorph_annulus_of_ends [CompactSpace X] (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁)) {y : X} (hy : y ∈ R)
    (hχ : HasEulerChar (connectedComponentIn R y) 0)
    (hm₀ : (connectedComponentIn R y ∩ S₀).Nonempty)
    (hm₁ : (connectedComponentIn R y ∩ S₁).Nonempty) :
    ∃ Φ : Circle × I ≃ₜ ↥(connectedComponentIn R y),
      (∀ p, (Φ p : X) ∈ S₀ ↔ p.2 = 0) ∧ ∀ p, (Φ p : X) ∈ S₁ ↔ p.2 = 1 := by
  obtain ⟨hKc, -, hKm, hKb⟩ := component_facts hR hRm hy
  set K := connectedComponentIn R y
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have hb : ∀ z : K, z ∈ manifoldBoundary 2 K ↔ (z : X) ∈ S₀ ∪ S₁ := fun z => by
    rw [hKb, hbR]
    rfl
  obtain ⟨a, haK, ha⟩ := hm₀
  obtain ⟨b, hbK, hb'⟩ := hm₁
  obtain ⟨Φ⟩ := hKm.nonempty_homeomorph_annulus_of_hasEulerChar_zero hχ
    (a := ⟨⟨a, haK⟩, (hb _).2 (Or.inl ha)⟩) (b := ⟨⟨b, hbK⟩, (hb _).2 (Or.inr hb')⟩) fun h => by
    have hopen : IsClopen {z : manifoldBoundary 2 K | (z.1 : X) ∈ S₀} :=
      ⟨h₀.preimage (by fun_prop), by
        convert (h₁.preimage (continuous_subtype_val.comp
          (continuous_subtype_val (p := (· ∈ manifoldBoundary 2 K))))).isOpen_compl using 1
        ext z
        exact ⟨fun hz h' => disjoint_left.1 h01 hz h', fun hz => ((hb _).1 z.2).resolve_right hz⟩⟩
    exact disjoint_left.1 h01
      (hopen.connectedComponent_subset (show (⟨⟨a, haK⟩, _⟩ : manifoldBoundary 2 K) ∈ _ from ha)
        (ConnectedComponents.coe_eq_coe'.1 h.symm)) hb'
  have hΦ : ∀ p, (Φ p : X) ∈ S₀ ∪ S₁ ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by
    rw [← hb, mem_manifoldBoundary_iff_of_isOpenEmbedding Φ.isOpenEmbedding p,
      Annulus.mem_boundary_iff]
    simp only [Icc.coe_eq_zero, Icc.coe_eq_one]
  -- each end circle lies in one end
  have hcirc : ∀ t : I, t = 0 ∨ t = 1 →
      (∀ u, (Φ (u, t) : X) ∈ S₀) ∨ ∀ u, (Φ (u, t) : X) ∈ S₁ := fun t ht => by
    have hc : Continuous fun u : Circle => (Φ (u, t) : X) := by fun_prop
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
      (isCompact_range hc).isClosed).1 (isPreconnected_range hc) _ _ h₀ h₁
      (range_subset_iff.2 fun u => (hΦ _).2 ht) h01 with h | h
    exacts [Or.inl fun u => h ⟨u, rfl⟩, Or.inr fun u => h ⟨u, rfl⟩]
  obtain ⟨Ψ, hΨ, hlow⟩ : ∃ Ψ : Circle × I ≃ₜ K,
      (∀ p, (Ψ p : X) ∈ S₀ ∪ S₁ ↔ p.2 = 0 ∨ p.2 = 1) ∧ ∀ u, (Ψ (u, 0) : X) ∈ S₀ := by
    rcases hcirc 0 (Or.inl rfl) with h | h
    · exact ⟨Φ, hΦ, h⟩
    refine ⟨((Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph).trans Φ,
      fun p => (hΦ _).trans ?_, fun u => ?_⟩
    · show unitInterval.symm p.2 = 0 ∨ unitInterval.symm p.2 = 1 ↔ _
      rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one]
      exact or_comm
    · show (Φ (u, unitInterval.symm 0) : X) ∈ S₀
      rw [unitInterval.symm_zero]
      obtain ⟨q, hq⟩ := Φ.surjective ⟨a, haK⟩
      have hq' : (Φ q : X) = a := congrArg Subtype.val hq
      rcases (hΦ q).1 (hq'.symm ▸ Or.inl ha) with hq2 | hq2
      · exact absurd ha (disjoint_right.1 h01 (hq' ▸ (show q = (q.1, 0) from Prod.ext rfl hq2) ▸ h q.1))
      · rcases hcirc 1 (Or.inr rfl) with h' | h'
        · exact h' u
        · exact absurd ha (disjoint_right.1 h01
            (hq' ▸ (show q = (q.1, 1) from Prod.ext rfl hq2) ▸ h' q.1))
  have hup : ∀ u, (Ψ (u, 1) : X) ∈ S₁ := fun u => by
    have hc : Continuous fun u : Circle => (Ψ (u, 1) : X) := by fun_prop
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed
      (isCompact_range hc).isClosed).1 (isPreconnected_range hc) _ _ h₀ h₁
      (range_subset_iff.2 fun u => (hΨ _).2 (Or.inr rfl)) h01 with h | h
    · obtain ⟨⟨v, t⟩, hq⟩ := Ψ.surjective ⟨b, hbK⟩
      have hq' : (Ψ (v, t) : X) = b := congrArg Subtype.val hq
      rcases (hΨ (v, t)).1 (hq'.symm ▸ Or.inr hb') with hq2 | hq2 <;>
        obtain rfl : t = _ := hq2
      · exact absurd hb' (disjoint_left.1 h01 (hq' ▸ hlow v))
      · exact absurd hb' (disjoint_left.1 h01 (hq' ▸ h ⟨v, rfl⟩))
    · exact h ⟨u, rfl⟩
  refine ⟨Ψ, fun ⟨u, t⟩ => ⟨fun h => ((hΨ (u, t)).1 (Or.inl h)).resolve_right fun ht => ?_,
    fun ht => ?_⟩, fun ⟨u, t⟩ => ⟨fun h => ((hΨ (u, t)).1 (Or.inr h)).resolve_left fun ht => ?_,
    fun ht => ?_⟩⟩ <;> obtain rfl : t = _ := ht
  exacts [disjoint_left.1 h01 h (hup u), hlow u, disjoint_left.1 h01 (hlow u) h, hup u]

end Canon

open scoped unitInterval in
/-- **The side of a band whose ends carry its group.**  If the boundary of a compact connected
irreducible 3-manifold consists of two disjoint connected ends, each bijective on fundamental
groups into the manifold and with group not of order two, and a surface meeting them in their
circles, that surface is a product from the circles of the first end to those of the second. -/
theorem Manifold3.exists_side {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (hX : Manifold3.IsIrreducible X) {S₀ S₁ R : Set X}
    (hbd : (𝓡∂ 3).boundary X = S₀ ∪ R ∪ S₁)
    (h₀ : IsClosed S₀) (h₁ : IsClosed S₁) (hR : IsClosed R) (h01 : Disjoint S₀ S₁)
    (hS₀ : Canon.IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : Canon.IsTopologicalManifoldWithBoundary 2 S₁)
    (hRm : Canon.IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : Canon.manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : Canon.manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : Canon.manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁)
    (hπ₀ : ∀ x : S₀, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x))
    (hπ₁ : ∀ x : S₁, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x))
    (htwo : ∀ x : S₀, IsEmpty (FundamentalGroup S₀ x ≃* Multiplicative (ZMod 2))) :
    ∃ side : C(↥(S₀ ∩ R) × I, X), Injective side ∧ (∀ x, side (x, 0) = x) ∧ range side = R ∧
      range (fun x => side (x, 1)) = S₁ ∩ R := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hirr : Canon.IsIrreducible X :=
    hX.toOther (.ofOther (n := 3) Canon.isTopologicalManifoldWithBoundary_of_chartedSpace)
  rw [← Canon.manifoldBoundary_eq_boundary] at hbd
  have key : ∀ y ∈ R, Canon.HasEulerChar (connectedComponentIn R y) 0 ∧
      (connectedComponentIn R y ∩ S₀).Nonempty ∧ (connectedComponentIn R y ∩ S₁).Nonempty := by
    by_cases hor : Manifold.IsOrientableB (𝓡∂ 3) X
    · have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
      have hor' := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor
      exact Canon.hasEulerChar_zero_and_meets_of_ends hor' hbd h₀ h₁ hR h01 hS₀ hS₁ hRm hbS₀ hbS₁
        hbR hc₀ hc₁ hπ₀ hπ₁ fun y hy χ hχ => hirr.eulerChar_nonpos_of_ends hor' hbd h₀ h₁ hR h01
          hS₀ hS₁ hRm hbS₀ hbS₁ hbR hc₀ hc₁ hπ₀ hπ₁ hy hχ
    · exact hirr.hasEulerChar_zero_and_meets_of_not_isOrientableB hor hbd h₀ h₁ hR h01 hS₀ hS₁
        hRm hbS₀ hbS₁ hbR hc₀ hc₁ hπ₀ hπ₁ htwo
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  have := hRm.locallyPathConnectedSpace
  have := hRm.finite_connectedComponents
  have hfin : Finite {C : Set X // ∃ y ∈ R, connectedComponentIn R y = C} := by
    refine ((Set.finite_range fun c : ConnectedComponents R =>
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_).to_subtype
    rintro C ⟨y, hy, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨y, hy⟩, by
      simp only [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hy]⟩
  obtain ⟨side, hinj, hran, hid, hone⟩ := exists_side_of_components hR hfin fun y hy =>
    Canon.exists_homeomorph_annulus_of_ends h₀ h₁ hR h01 hRm hbR hy (key y hy).1 (key y hy).2.1
      (key y hy).2.2
  exact ⟨side, hinj, hid, hran, hone⟩
