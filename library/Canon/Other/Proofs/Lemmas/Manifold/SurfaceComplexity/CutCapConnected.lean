import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapData
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# Cutting along a circle that does not separate

After cutting a connected surface along a collared circle and capping, every component contains
one of the two new points. If the result is connected, twice as many homomorphisms to `ℤ/2` live
on the old surface, as a loop crossing the circle can take either value.
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Circle × ℝ, X)}
  {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y}

/-- The limit towards the middle level along a side is not empty. -/
theorem towardWall_neBot {J : Set ℝ} (hJ : (0 : ℝ) ∈ closure J) : (towardWall J).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨s, hst, hsJ⟩ := mem_closure_iff_nhds.1 hJ t ht
  exact ⟨(1, ⟨s, hsJ⟩), hst⟩

/-- A connected side of a collar that runs into a point lies in the component of that point. -/
theorem mem_connectedComponent_of_tendsto {J : Set ℝ} (hJ : (0 : ℝ) ∈ closure J)
    (hJc : IsPreconnected J) (g : C(Circle × J, Y)) {p : Y} (hg : Tendsto g (towardWall J) (𝓝 p))
    (z : Circle × J) : g z ∈ connectedComponent p := by
  have : PreconnectedSpace J := Subtype.preconnectedSpace hJc
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have := towardWall_neBot hJ
  exact (isPreconnected_range g.continuous).closure.subset_connectedComponent
    (mem_closure_of_tendsto hg (Eventually.of_forall fun z => mem_range_self z))
    (subset_closure (mem_range_self z))

namespace IsCutAndCap

variable (h : IsCutAndCap he j p q)
include h

/-- The positive side lies in the component of the first new point. -/
theorem side_mem_left (u : Circle) {s : ℝ} (hs : 0 < s) :
    j ⟨e (u, s), Collar.apply_mem_rest he u hs.ne'⟩ ∈ connectedComponent p :=
  mem_connectedComponent_of_tendsto (by simp) isPreconnected_Ioi
    (j.comp (Collar.side he (J := Ioi 0) (by simp))) h.tendsto_left (u, ⟨s, hs⟩)

/-- The negative side lies in the component of the second new point. -/
theorem side_mem_right (u : Circle) {s : ℝ} (hs : s < 0) :
    j ⟨e (u, s), Collar.apply_mem_rest he u hs.ne⟩ ∈ connectedComponent q :=
  mem_connectedComponent_of_tendsto (by simp) isPreconnected_Iio
    (j.comp (Collar.side he (J := Iio 0) (by simp))) h.tendsto_right (u, ⟨s, hs⟩)

/-- After cutting a connected surface every point is in the component of a new point. -/
theorem mem_component_left_or_right [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace Y]
    (y : Y) : y ∈ connectedComponent p ∨ y ∈ connectedComponent q := by
  set Z := (connectedComponent p ∪ connectedComponent q)ᶜ with hZ
  have hclop : ∀ z : Y, IsClopen (connectedComponent z) := fun z =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hZc : IsClopen Z := ((hclop p).union (hclop q)).compl
  set A : Set X := Subtype.val '' (j ⁻¹' Z) with hA
  have hwall : ∀ x ∈ A, x ∈ Collar.rest e := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hAo : IsOpen A :=
    (isClosed_wall e).isOpen_compl.isOpenMap_subtype_val _ (hZc.2.preimage j.continuous)
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxR : x ∈ Collar.rest e
    · refine ⟨⟨x, hxR⟩, (hZc.1.preimage j.continuous).closure_subset ?_, rfl⟩
      exact closure_subtype.2 hx
    · rw [mem_compl_iff, not_not] at hxR
      obtain ⟨z, -, rfl⟩ := hxR
      obtain ⟨_, ⟨⟨u, s⟩, rfl⟩, ⟨⟨x, hxe⟩, hxZ, rfl⟩⟩ :=
        mem_closure_iff.1 hx _ he.isOpen_range ⟨z, rfl⟩
      refine absurd ?_ hxZ
      rcases lt_trichotomy s 0 with hs | hs | hs
      · exact Or.inr (h.side_mem_right u hs)
      · exact absurd ⟨(u, s), ⟨mem_univ _, hs⟩, rfl⟩ hxe
      · exact Or.inl (h.side_mem_left u hs)
  rcases isClopen_iff.1 (⟨hAc, hAo⟩ : IsClopen A) with hAe | hAu
  · by_contra hy
    have hyZ : y ∈ Z := hy
    have : y ∈ range j := by
      rw [h.range_eq]
      rintro (rfl | rfl)
      exacts [hy (Or.inl mem_connectedComponent), hy (Or.inr mem_connectedComponent)]
    obtain ⟨x, rfl⟩ := this
    exact (eq_empty_iff_forall_notMem.1 hAe) x ⟨x, hyZ, rfl⟩
  · exact absurd ⟨((1 : Circle), (0 : ℝ)), ⟨mem_univ _, rfl⟩, rfl⟩
      (hwall (e (1, 0)) (hAu ▸ mem_univ _))

/-- If cutting leaves the surface connected, twice as many homomorphisms to `ℤ/2` live on the old
surface. -/
theorem two_mul_homTwoCard_le [CompactSpace X] [PathConnectedSpace X] [PathConnectedSpace Y]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y) :
    2 * homTwoCard Y ≤ homTwoCard X := by
  have := hX.t2Space
  have := hX.locallyPathConnectedSpace
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have := hY.t2Space
  obtain ⟨hpc, hsurj⟩ := isPathConnected_compl_finite_and_surjective hY
    (P := {p, q}) (toFinite _)
    (by rintro _ (rfl | rfl); exacts [h.mem_interior_left, h.mem_interior_right])
  let jR : Collar.rest e ≃ₜ ({p, q}ᶜ : Set Y) :=
    h.isOpenEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.range_eq)
  have hR : IsPathConnected (Collar.rest e) := by
    rw [isPathConnected_iff_pathConnectedSpace] at hpc ⊢
    exact jR.symm.surjective.pathConnectedSpace jR.symm.continuous
  have := isPathConnected_iff_pathConnectedSpace.1 hR
  let P := Collar.level he one_ne_zero (1 : Circle)
  let β : Path (Collar.level he (neg_ne_zero.2 one_ne_zero) 1 : Collar.rest e) P :=
    PathConnectedSpace.somePath _ _
  have hjsurj : Surjective (FundamentalGroup.map j P) := by
    intro γ
    obtain ⟨δ, hδ⟩ := hsurj (jR P) γ
    obtain ⟨ε, hε⟩ := (bijective_fundamentalGroup_map_homeomorph jR P).2 δ
    refine ⟨ε, ?_⟩
    rw [← hδ, ← hε]
    exact fundamentalGroup_map_comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(({p, q}ᶜ : Set Y), Y)) (jR : C(_, _)) ε
  have hex : ∀ φt : (FundamentalGroup Y (j P) →* Multiplicative (ZMod 2)) × Multiplicative (ZMod 2),
      ∃ ρ : FundamentalGroup X (e (1, 1)) →* Multiplicative (ZMod 2),
        (∀ a, ρ (Collar.inclHom he 1 a) = φt.1 (FundamentalGroup.map j P a)) ∧
          ρ (Collar.crossing he 1 β) = φt.2 := fun φt =>
    Collar.exists_hom he 1 β (isClosed_wall e) hR hX.exists_nhds_loops_null
      (φt.1.comp (FundamentalGroup.map j P)) φt.2 fun c => by
        show φt.2 * φt.1 _ = φt.1 _ * φt.2
        rw [h.map_pushPlus, h.map_pushMinus, map_one, mul_one, one_mul]
  choose ρ hρ hρt using hex
  have hinj : Injective ρ := fun a b hab => by
    refine Prod.ext ((MonoidHom.cancel_right hjsurj).1 (MonoidHom.ext fun g => ?_)) ?_
    · show a.1 _ = b.1 _
      rw [← hρ a g, hab, hρ b g]
    · rw [← hρt a, hab, hρt b]
  have := hX.finite_hom (e (1, 1))
  have hle := Nat.card_le_card_of_injective ρ hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod 2)),
    Fintype.card_multiplicative, ZMod.card] at hle
  rw [homTwoCard_eq (j P), homTwoCard_eq (e (1, 1)), mul_comm]
  exact hle

end IsCutAndCap

end Canon
