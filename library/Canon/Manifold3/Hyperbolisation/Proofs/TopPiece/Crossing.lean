/-
The rest of the boundary crosses from an end carrying the group to a homeomorphic end.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.TopPiece.FirstIndex

/-!
# The rest of the boundary crosses to a homeomorphic end

Let one end of a compact connected orientable 3-manifold with non-empty rims carry the group and
let the other be homeomorphic to it.  Half lives leaves the rest of the boundary annuli, none with
both circles on the first end; as the ends have equally many circles, each annulus crosses.

## Main results

* `Canon.exists_side_of_bijective_end`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- Components of non-positive Euler characteristic with a non-negative sum have none. -/
theorem forall_component_eq_zero {R : Type} [TopologicalSpace R] [CompactSpace R]
    (hR : IsOrientableManifold 2 R)
    (hle : ∀ (y : R) (w : ℤ), HasEulerChar (connectedComponent y) w → w ≤ 0) :
    ∃ v, HasEulerChar R v ∧ v ≤ 0 ∧
      (0 ≤ v → ∀ y : R, HasEulerChar (connectedComponent y) 0) := by
  classical
  have := hR.1.locallyPathConnectedSpace
  have := hR.1.finite_connectedComponents
  have hex : ∀ y : R, ∃ w : ℤ, HasEulerChar (connectedComponent y) w := fun y => by
    have hC : IsClopen (connectedComponent y) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have : CompactSpace (connectedComponent y) := isCompact_iff_compactSpace.1 hC.1.isCompact
    have : ConnectedSpace (connectedComponent y) :=
      isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    obtain ⟨g, b, -, h, -⟩ := (hR.of_isLocalHomeomorph
      (hR.1.of_isOpenEmbedding hC.2.isOpenEmbedding_subtypeVal)
      hC.2.isOpenEmbedding_subtypeVal.isLocalHomeomorph).exists_type_eulerChar
    exact ⟨_, h⟩
  let w : Set R → ℤ := fun C => if h : ∃ v : ℤ, HasEulerChar C v then h.choose else 0
  have hw : ∀ y : R, HasEulerChar (connectedComponent y) (w (connectedComponent y)) := fun y => by
    simp only [w, dif_pos (hex y)]
    exact (hex y).choose_spec
  have hfin : (range (connectedComponent : R → Set R)).Finite :=
    (finite_range fun c : ConnectedComponents R => ConnectedComponents.mk ⁻¹' {c}).subset <|
      range_subset_iff.2 fun y => ⟨_, connectedComponents_preimage_singleton⟩
  have hw0 : ∀ C ∈ hfin.toFinset, w C ≤ 0 := fun C hC => by
    obtain ⟨y, rfl⟩ := hfin.mem_toFinset.1 hC
    exact hle y _ (hw y)
  refine ⟨_, hasEulerChar_of_components hfin w hw, Finset.sum_nonpos hw0, fun h y => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonpos hw0).1 (le_antisymm (Finset.sum_nonpos hw0) h) _
    (hfin.mem_toFinset.2 ⟨y, rfl⟩)
  exact this ▸ hw y

/-- A homeomorphism of surfaces matches the components of the boundaries. -/
theorem card_connectedComponents_boundary_eq {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) : Nat.card (ConnectedComponents (manifoldBoundary 2 S)) =
      Nat.card (ConnectedComponents (manifoldBoundary 2 T)) := by
  let b : manifoldBoundary 2 S ≃ₜ manifoldBoundary 2 T :=
    e.subtype fun z => (mem_manifoldBoundary_iff_of_isOpenEmbedding e.isOpenEmbedding z).symm
  have hl : ∀ z, b.symm.continuous.connectedComponentsMap
      (b.continuous.connectedComponentsMap z) = z := fun z => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
    exact congrArg ConnectedComponents.mk (b.symm_apply_apply z)
  have hr : ∀ z, b.continuous.connectedComponentsMap
      (b.symm.continuous.connectedComponentsMap z) = z := fun z => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
    exact congrArg ConnectedComponents.mk (b.apply_symm_apply z)
  exact Nat.card_congr ⟨_, _, hl, hr⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **The side of an end that carries the group.**  If one end with rims carries the group and the
other is homeomorphic to it, every component of the rest of the boundary is an annulus from the
one to the other. -/
theorem exists_side_of_bijective_end (hor : IsOrientableManifold 3 X) {S₀ S₁ R : Set X}
    (hbd : manifoldBoundary 3 X = S₀ ∪ R ∪ S₁) (h₀ : IsClosed S₀) (h₁ : IsClosed S₁)
    (hR : IsClosed R) (h01 : Disjoint S₀ S₁) (hS₀ : IsTopologicalManifoldWithBoundary 2 S₀)
    (hS₁ : IsTopologicalManifoldWithBoundary 2 S₁) (hRm : IsTopologicalManifoldWithBoundary 2 R)
    (hbS₀ : manifoldBoundary 2 S₀ = Subtype.val ⁻¹' R)
    (hbS₁ : manifoldBoundary 2 S₁ = Subtype.val ⁻¹' R)
    (hbR : manifoldBoundary 2 R = Subtype.val ⁻¹' (S₀ ∪ S₁))
    (hc₀ : IsConnected S₀) (hc₁ : IsConnected S₁) (e : S₀ ≃ₜ S₁) (hrim : (S₀ ∩ R).Nonempty)
    (hχR : ∀ y ∈ R, ∀ w : ℤ, HasEulerChar (connectedComponentIn R y) w → w ≤ 0)
    (hπ₀ : ∀ x : S₀, Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₀, X)) x)) :
    ∃ side : C(↥(S₀ ∩ R) × unitInterval, X), Injective side ∧ (∀ x, side (x, 0) = x) ∧
      range (fun x => side (x, 1)) = S₁ ∩ R := by
  classical
  obtain ⟨hBor, hBb⟩ := hor.manifoldBoundary_two
  obtain ⟨hfd, hlives⟩ := finrank_realFirstCohomology_boundary_le (M := X) hor
  have := hor.1.secondCountable
  have := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  set B := manifoldBoundary 3 X with hBdef
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hB10 : B = S₁ ∪ R ∪ S₀ := hbd.trans (by ext; simp only [mem_union]; tauto)
  have hor₀ := isOrientableManifold_end hbd h₁ hR h01 hBor hS₀ hbS₀
  have horR := isOrientableManifold_rest hbd h₀ h₁ hBor hRm hbR
  have : ConnectedSpace S₀ := isConnected_iff_connectedSpace.1 hc₀
  have : CompactSpace S₀ := isCompact_iff_compactSpace.1 h₀.isCompact
  have : CompactSpace S₁ := isCompact_iff_compactSpace.1 h₁.isCompact
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR.isCompact
  have := hS₀.locallyPathConnectedSpace
  have : PathConnectedSpace S₀ := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨g, b, -, hχ₀, hr₀, hb₀⟩ := hor₀.exists_type_eulerChar
  obtain ⟨z₀, hz₀, hz₀R⟩ := hrim
  have hb : b ≠ 0 := fun h =>
    (hb₀.1 h).le (hbS₀.ge (show ((⟨z₀, hz₀⟩ : S₀) : X) ∈ R from hz₀R))
  have hbij₀ := RealFirstCohomology.bijective_map_of_bijective _ _ (hπ₀ ⟨z₀, hz₀⟩)
  have hrank := (LinearEquiv.ofBijective _ hbij₀).finrank_eq
  -- the rest is annuli, the boundary connected
  have hcc : ∀ y : R, connectedComponent y ≃ₜ ↥(connectedComponentIn R (y : X)) := fun y =>
    (IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image y.2).symm)
  obtain ⟨v, hv, hv0, hvz⟩ := forall_component_eq_zero horR
    fun y w hw => hχR y y.2 w (hw.of_homeomorph (hcc y))
  obtain ⟨hUm, hUb, hUχ⟩ := union_surface_facts h₀ h₁ h01 hS₀ hS₁ hbS₀ hbS₁
  have hχB := ((hUχ hχ₀ (hχ₀.of_homeomorph e)).union_sets (h₀.union h₁) hR isClosed_empty
    (disjoint_empty _) hUm hRm hUb.ge (fun z hz => Or.inl (hUb.le hz)) hbR hv).of_homeomorph
    (Homeomorph.setCongr (show S₀ ∪ S₁ ∪ R = B by rw [hbd]; ext; simp only [mem_union]; tauto))
  have hcount := hBor.two_mul_card_sub_le_finrank hBb hχB
  have := hBor.1.locallyPathConnectedSpace
  have := hBor.1.finite_connectedComponents
  have hpos : 1 ≤ Nat.card (ConnectedComponents B) := Nat.card_pos_iff.2
    ⟨⟨ConnectedComponents.mk ⟨z₀, hbd ▸ Or.inl (Or.inl hz₀)⟩⟩, inferInstance⟩
  rw [← hrank.symm.trans rfl] at hlives
  simp only [surfaceEulerChar] at hcount
  rw [hr₀] at hlives
  have hzero : ∀ y ∈ R, HasEulerChar (connectedComponentIn R y) 0 := fun y hy =>
    (hvz (by omega) ⟨y, hy⟩).of_homeomorph (hcc ⟨y, hy⟩)
  have : Subsingleton (ConnectedComponents B) :=
    (Nat.card_eq_one_iff_unique.1 (by omega)).1
  have : PreconnectedSpace B := ⟨by
    rw [← (Set.eq_univ_of_forall fun z => ConnectedComponents.coe_eq_coe'.1
      (Subsingleton.elim _ _) : connectedComponent
        (⟨z₀, hbd ▸ Or.inl (Or.inl hz₀)⟩ : B) = univ)]
    exact isPreconnected_connectedComponent⟩
  have hmeet₁ : ∀ y ∈ R, (connectedComponentIn R y ∩ S₁).Nonempty := fun y hy =>
    meets_of_ends hbd h₀ h₁ hR h01 hBor hor₀ hRm hbS₀ hbR hc₀ hc₁.nonempty hbij₀ hy (hzero y hy)
  -- counting circles
  let ι₀ : manifoldBoundary 2 S₀ → R := fun z => ⟨(z : S₀), hbS₀.le z.2⟩
  let ι₁ : manifoldBoundary 2 S₁ → R := fun z => ⟨(z : S₁), hbS₁.le z.2⟩
  have hι₀ : Continuous ι₀ := by fun_prop
  have hι₁ : Continuous ι₁ := by fun_prop
  have := hS₀.finite_connectedComponents_boundary
  have := hS₁.finite_connectedComponents_boundary
  have hsurj : Surjective hι₁.connectedComponentsMap := fun c => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z, hzK, hzS⟩ := hmeet₁ y hy
    have hzR : z ∈ R := connectedComponentIn_subset R y hzK
    refine ⟨ConnectedComponents.mk ⟨⟨z, hzS⟩, hbS₁.ge hzR⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    rw [connectedComponentIn_eq_image hy] at hzK
    obtain ⟨w, hw, rfl⟩ := hzK
    exact hw
  have hinj : Injective hι₀.connectedComponentsMap := fun c c' h => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨z', rfl⟩ := ConnectedComponents.surjective_coe c'
    have h' := ConnectedComponents.coe_eq_coe'.1 h
    have hzK : ((z : S₀) : X) ∈ connectedComponentIn R ((z' : S₀) : X) := by
      have hz'R : ((z' : S₀) : X) ∈ R := hbS₀.le z'.2
      rw [connectedComponentIn_eq_image hz'R]
      exact ⟨_, h', rfl⟩
    have hzK' : ((z' : S₀) : X) ∈ connectedComponentIn R ((z' : S₀) : X) :=
      mem_connectedComponentIn (hbS₀.le z'.2)
    obtain ⟨Φ, hΦ₀, -⟩ := exists_homeomorph_annulus_of_ends h₀ h₁ hR h01 hRm hbR (hbS₀.le z'.2)
      (hzero _ (hbS₀.le z'.2)) ⟨_, hzK', (z' : S₀).2⟩ (hmeet₁ _ (hbS₀.le z'.2))
    let σ : Circle → manifoldBoundary 2 S₀ := fun u =>
      ⟨⟨Φ (u, 0), (hΦ₀ _).2 rfl⟩, hbS₀.ge (connectedComponentIn_subset R _ (Φ (u, 0)).2)⟩
    have hσ : Continuous σ := by fun_prop
    have hmemσ : ∀ w : manifoldBoundary 2 S₀,
        ((w : S₀) : X) ∈ connectedComponentIn R ((z' : S₀) : X) → w ∈ range σ := fun w hw => by
      obtain ⟨⟨u, t⟩, hp⟩ := Φ.surjective ⟨_, hw⟩
      have hp' : (Φ (u, t) : X) = ((w : S₀) : X) := congrArg Subtype.val hp
      obtain rfl : t = 0 := (hΦ₀ _).1 (hp' ▸ (w : S₀).2)
      exact ⟨u, Subtype.ext (Subtype.ext hp')⟩
    have : PreconnectedSpace Circle := inferInstance
    exact ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range hσ).subset_connectedComponent (hmemσ z' hzK') (hmemσ z hzK))
  have hle₁ := Nat.card_le_card_of_surjective _ hsurj
  have := horR.1.locallyPathConnectedSpace
  have := horR.1.finite_connectedComponents
  have hle₀ := Nat.card_le_card_of_injective _ hinj
  have hsurj₀ : Surjective hι₀.connectedComponentsMap :=
    (hinj.bijective_of_nat_card_le (by rw [card_connectedComponents_boundary_eq e]; exact hle₁)).2
  have key : ∀ y ∈ R, ∃ Φ : Circle × unitInterval ≃ₜ ↥(connectedComponentIn R y),
      (∀ p, (Φ p : X) ∈ S₀ ↔ p.2 = 0) ∧ ∀ p, (Φ p : X) ∈ S₁ ↔ p.2 = 1 := fun y hy => by
    obtain ⟨c, hc⟩ := hsurj₀ (ConnectedComponents.mk ⟨y, hy⟩)
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    have hz : ((z : S₀) : X) ∈ connectedComponentIn R y := by
      rw [connectedComponentIn_eq_image hy]
      exact ⟨_, ConnectedComponents.coe_eq_coe'.1 hc, rfl⟩
    exact exists_homeomorph_annulus_of_ends h₀ h₁ hR h01 hRm hbR hy (hzero y hy)
      ⟨_, hz, (z : S₀).2⟩ (hmeet₁ y hy)
  have hfin : Finite {C : Set X // ∃ y ∈ R, connectedComponentIn R y = C} := by
    refine ((Set.finite_range fun c : ConnectedComponents R =>
      Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})).subset ?_).to_subtype
    rintro C ⟨y, hy, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨y, hy⟩, by
      simp only [connectedComponents_preimage_singleton, connectedComponentIn_eq_image hy]⟩
  obtain ⟨side, hinj', -, hid, hone⟩ := exists_side_of_components hR hfin key
  exact ⟨side, hinj', hid, hone⟩

end Canon

end
