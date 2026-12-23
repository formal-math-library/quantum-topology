import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.BoundsDisc
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Collapse
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cutting along a circle that separates

If cutting and capping disconnects a connected surface, the two collapses embed the pairs of
homomorphisms to `ℤ/2` of the pieces into those of the surface, the boundary components are shared
out, and a piece that is a sphere makes the circle bound a disc.
-/

noncomputable section

open Set Function Topology Filter Metric Module

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {e : C(Circle × ℝ, X)}
  {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y}

namespace IsCutAndCap

variable (h : IsCutAndCap he j p q)
include h

/-- Near the middle level the positive side maps near the first new point. -/
theorem exists_eps_left {V : Set Y} (hV : V ∈ 𝓝 p) :
    ∃ ε > (0 : ℝ), ∀ (u : Circle) (s : ℝ) (hs : 0 < s), s < ε →
      j ⟨e (u, s), Collar.apply_mem_rest he u hs.ne'⟩ ∈ V := by
  obtain ⟨A, hA, hAV⟩ := h.tendsto_left hV
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨ε, hε, fun u s hs hsε => hAV (show (u, (⟨s, hs⟩ : Ioi (0 : ℝ))) ∈ _ from
    hεA (by simpa [Real.dist_eq, abs_of_pos hs] using hsε))⟩

/-- Near the middle level the negative side maps near the second new point. -/
theorem exists_eps_right {V : Set Y} (hV : V ∈ 𝓝 q) :
    ∃ ε > (0 : ℝ), ∀ (u : Circle) (s : ℝ) (hs : s < 0), -ε < s →
      j ⟨e (u, s), Collar.apply_mem_rest he u hs.ne⟩ ∈ V := by
  obtain ⟨A, hA, hAV⟩ := h.tendsto_right hV
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  exact ⟨ε, hε, fun u s hs hsε => hAV (show (u, (⟨s, hs⟩ : Iio (0 : ℝ))) ∈ _ from
    hεA (by simpa [Real.dist_eq, abs_of_neg hs] using neg_lt.1 hsε))⟩

/-- When the two new points lie in different components, the pairs of homomorphisms of the two
components embed into the homomorphisms of the old surface. -/
theorem homTwoCard_mul_le [CompactSpace X] [CompactSpace Y] [PathConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hne : connectedComponent p ≠ connectedComponent q) :
    homTwoCard (connectedComponent p) * homTwoCard (connectedComponent q) ≤ homTwoCard X := by
  have := hX.t2Space
  have := hY.t2Space
  have := hY.locallyPathConnectedSpace
  have hdisj := connectedComponent_disjoint hne
  have hclop : ∀ z : Y, IsClopen (connectedComponent z) := fun z =>
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let pC : connectedComponent p := ⟨p, mem_connectedComponent⟩
  let qC : connectedComponent q := ⟨q, mem_connectedComponent⟩
  let f : C(X, connectedComponent p) := ⟨sideCollapse j _ pC,
    continuous_sideCollapse he (hclop p) pC fun V hV => by
      obtain ⟨ε, hε, hεV⟩ := h.exists_eps_left hV
      refine ⟨ε, hε, fun u s hs hsε hC => ?_⟩
      rcases lt_or_gt_of_ne hs with hs' | hs'
      · exact absurd (h.side_mem_right u hs') (disjoint_left.1 hdisj hC)
      · exact hεV u s hs' (abs_lt.1 hsε).2⟩
  let g : C(X, connectedComponent q) := ⟨sideCollapse j _ qC,
    continuous_sideCollapse he (hclop q) qC fun V hV => by
      obtain ⟨ε, hε, hεV⟩ := h.exists_eps_right hV
      refine ⟨ε, hε, fun u s hs hsε hC => ?_⟩
      rcases lt_or_gt_of_ne hs with hs' | hs'
      · exact hεV u s hs' (abs_lt.1 hsε).1
      · exact absurd hC (disjoint_left.1 hdisj (h.side_mem_left u hs'))⟩
  let x₁ : Collar.rest e := ⟨e (1, 1), Collar.apply_mem_rest he 1 one_ne_zero⟩
  let x₂ : Collar.rest e := ⟨e (1, -1), Collar.apply_mem_rest he 1 (neg_ne_zero.2 one_ne_zero)⟩
  have hx₁ : j x₁ ∈ connectedComponent p := h.side_mem_left 1 one_pos
  have hx₂ : j x₂ ∈ connectedComponent q := h.side_mem_right 1 (neg_neg_of_pos one_pos)
  have hnot : ∀ x, j x ∈ range j := fun x => mem_range_self x
  rw [h.range_eq] at hnot
  have hrp : ∀ y ∈ connectedComponent p, y ≠ (pC : Y) → y ∈ range j := fun y hy hyp => by
    rw [h.range_eq]
    rintro (rfl | rfl)
    exacts [hyp rfl, disjoint_left.1 hdisj hy mem_connectedComponent]
  have hrq : ∀ y ∈ connectedComponent q, y ≠ (qC : Y) → y ∈ range j := fun y hy hyp => by
    rw [h.range_eq]
    rintro (rfl | rfl)
    exacts [disjoint_left.1 hdisj mem_connectedComponent hy, hyp rfl]
  have hf := fun γ => exists_loop_sideCollapse hY h.isOpenEmbedding.isEmbedding (hclop p)
    isConnected_connectedComponent pC h.mem_interior_left hrp f (fun _ => rfl) hx₁
    (fun e' => hnot x₁ (Or.inl e')) γ
  have hg := fun γ => exists_loop_sideCollapse hY h.isOpenEmbedding.isEmbedding (hclop q)
    isConnected_connectedComponent qC h.mem_interior_right hrq g (fun _ => rfl) hx₂
    (fun e' => hnot x₂ (Or.inr e')) γ
  have : PathConnectedSpace (connectedComponent p) := isPathConnected_iff_pathConnectedSpace.1
    ((hclop p).isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
  have : PathConnectedSpace (connectedComponent q) := isPathConnected_iff_pathConnectedSpace.1
    ((hclop q).isOpen.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
  let α : Path (x₁ : X) x₂ := PathConnectedSpace.somePath _ _
  let E := FundamentalGroup.fundamentalGroupMulEquivOfPath α
  let Ψ : (FundamentalGroup _ (f x₁) →* Multiplicative (ZMod 2)) ×
      (FundamentalGroup _ (g x₂) →* Multiplicative (ZMod 2)) →
      (FundamentalGroup X (x₁ : X) →* Multiplicative (ZMod 2)) := fun φψ =>
    φψ.1.comp (FundamentalGroup.map f x₁) *
      φψ.2.comp ((FundamentalGroup.map g x₂).comp E.toMonoidHom)
  have hkill : ∀ (γ : FundamentalGroup _ (f x₁)), ∃ ω, FundamentalGroup.map f x₁ ω = γ ∧
      FundamentalGroup.map g x₂ (E ω) = 1 := fun γ => by
    obtain ⟨l, hl, hlγ⟩ := hf γ
    refine ⟨_, hlγ, ?_⟩
    rw [map_equivOfPath]
    refine (MulEquiv.map_eq_one_iff _).2 ?_
    have hconst : ∀ t, g (l t) = g x₁ := fun t => by
      obtain ⟨z, hz, hzC⟩ := hl t
      rw [← hz]
      exact (sideCollapse_of_notMem qC (disjoint_left.1 hdisj hzC)).trans
        (sideCollapse_of_notMem qC (disjoint_left.1 hdisj hx₁)).symm
    exact congrArg (Quotient.mk _) (Path.ext (funext fun t => hconst t))
  have hgs : Surjective ((FundamentalGroup.map g (x₂ : X)).comp E.toMonoidHom) := fun γ => by
    obtain ⟨l, -, hlγ⟩ := hg γ
    exact ⟨E.symm (FundamentalGroup.fromPath ⟦l⟧),
      (congrArg (FundamentalGroup.map g (x₂ : X)) (E.apply_symm_apply _)).trans hlγ⟩
  have hΨ : Injective Ψ := fun a b hab => by
    have h1 : a.1 = b.1 := MonoidHom.ext fun γ => by
      obtain ⟨ω, hω, hω'⟩ := hkill γ
      have h2 := DFunLike.congr_fun hab ω
      change a.1 (FundamentalGroup.map f x₁ ω) * a.2 (FundamentalGroup.map g x₂ (E ω)) =
        b.1 (FundamentalGroup.map f x₁ ω) * b.2 (FundamentalGroup.map g x₂ (E ω)) at h2
      rwa [hω, hω', map_one, map_one, mul_one, mul_one] at h2
    refine Prod.ext h1 ((MonoidHom.cancel_right hgs).1 ?_)
    simpa [Ψ, h1] using hab
  have := hX.finite_hom (x₁ : X)
  have hle := Nat.card_le_card_of_injective Ψ hΨ
  rwa [Nat.card_prod, ← homTwoCard_eq, ← homTwoCard_eq, ← homTwoCard_eq] at hle

end IsCutAndCap

/-- The boundary components of a space with two components are shared out between them. -/
theorem natCard_boundary_add [CompactSpace Y] (hY : IsTopologicalManifoldWithBoundary 2 Y)
    {C : Set Y} (hC : IsClopen C) :
    Nat.card (ConnectedComponents (manifoldBoundary 2 Y)) =
      Nat.card (ConnectedComponents (manifoldBoundary 2 C)) +
        Nat.card (ConnectedComponents (manifoldBoundary 2 (Cᶜ : Set Y))) := by
  have := hY.finite_connectedComponents_boundary
  have hE : ∀ {D : Set Y} (hD : IsOpen D),
      Nat.card (ConnectedComponents (manifoldBoundary 2 D)) =
        Nat.card (ConnectedComponents (Subtype.val ⁻¹' D : Set (manifoldBoundary 2 Y))) :=
    fun {D} hD => natCard_connectedComponents_congr
      { toFun := fun x => ⟨⟨x.1.1, (mem_manifoldBoundary_subtype_iff hD x.1).1 x.2⟩, x.1.2⟩
        invFun := fun x => ⟨⟨x.1.1, x.2⟩, (mem_manifoldBoundary_subtype_iff hD _).2 x.1.2⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  rw [hE hC.isOpen, hE hC.compl.isOpen,
    natCard_connectedComponents_eq_add (hC.preimage continuous_subtype_val)]
  rfl

/-- A capped side that is a sphere makes the circle bound a disc in the old surface. -/
theorem boundsDiscIn_of_sphere [T2Space X] [T2Space Y] {e' : Circle × ℝ → X}
    (he' : IsOpenEmbedding e') (hwall : ∀ u, e' (u, 0) ∉ Collar.rest e)
    (j : C(Collar.rest e, Y)) (hj : IsEmbedding j) {C : Set Y} (p : C)
    (hrange : ∀ y ∈ C, y ≠ (p : Y) → y ∈ range j) (hp : (p : Y) ∉ range j)
    (hpos : ∀ u s, 0 < s → ∃ hr : e' (u, s) ∈ Collar.rest e, j ⟨_, hr⟩ ∈ C)
    (htend : ∀ V ∈ 𝓝 (p : Y), ∃ ε > (0 : ℝ), ∀ (u : Circle) (s : ℝ), 0 < s → s < ε →
      ∀ hr : e' (u, s) ∈ Collar.rest e, j ⟨_, hr⟩ ∈ V)
    (hS : C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    BoundsDiscIn univ (e' '' (univ ×ˢ {0})) := by
  let W : Set X := Subtype.val '' (j ⁻¹' C)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let σ := stereographic' 2 (hS p)
  let h₁ : ({p}ᶜ : Set C) ≃ₜ ({hS p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    hS.subtype fun c => by simp
  let h₂ : ({hS p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ :=
    (Homeomorph.setCongr (stereographic'_source (hS p)).symm).trans
      ((σ.toHomeomorphSourceTarget.trans (Homeomorph.setCongr (stereographic'_target (hS p)))).trans
        ((Homeomorph.Set.univ _).trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm))
  have hjsymm : ∀ z, j (hj.toHomeomorph.symm z) = (z : Y) := fun z =>
    congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply z)
  let h₀ : (j ⁻¹' C) ≃ₜ ({p}ᶜ : Set C) :=
    { toFun := fun x => ⟨⟨j x.1, x.2⟩, fun hx => hp ⟨x.1, congrArg Subtype.val hx⟩⟩
      invFun := fun c => ⟨hj.toHomeomorph.symm
          ⟨c.1.1, hrange _ c.1.2 fun hc => c.2 (Subtype.ext hc)⟩, by
        show j _ ∈ C
        rw [hjsymm]
        exact c.1.2⟩
      left_inv := fun x => Subtype.ext (hj.injective
        (congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)))
      right_inv := fun c => Subtype.ext (Subtype.ext (hjsymm _))
      continuous_toFun := ((j.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (hj.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun c : ({p}ᶜ : Set C) => hrange _ c.1.2 fun hc => c.2 (Subtype.ext hc)))
        fun c => by
          show j _ ∈ C
          rw [comp_apply, hjsymm]
          exact c.1.2 }
  suffices BoundsDiscIn (W ∪ e' '' (univ ×ˢ {0})) (e' '' (univ ×ˢ {0})) from
    let ⟨f, hf, _, hrim⟩ := this
    ⟨f, hf, subset_univ _, hrim⟩
  refine boundsDiscIn_wall_of_plane he' (W := W) (fun u => ?_) (fun u s hs => ?_)
    ((IsEmbedding.subtypeVal.homeomorphImage (j ⁻¹' C)).symm.trans (h₀.trans (h₁.trans h₂)))
    fun K hKW hK => ?_
  · rintro ⟨x, -, hx⟩
    exact hwall u (hx ▸ x.2)
  · obtain ⟨hr, hC⟩ := hpos u s hs
    exact ⟨⟨_, hr⟩, hC, rfl⟩
  · by_contra! hall
    set L : Set (Collar.rest e) := Subtype.val ⁻¹' K
    have hL : IsCompact L := IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset fun x hx => by
        obtain ⟨z, -, rfl⟩ := hKW hx
        exact mem_range_self z])
    have hV : (j '' L)ᶜ ∈ 𝓝 (p : Y) := (hL.image j.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩
    obtain ⟨ε, hε, hεV⟩ := htend _ hV
    have hs0 : 0 < min (ε / 2) (1 / 2) := by positivity
    obtain ⟨hr, -⟩ := hpos 1 _ hs0
    exact hεV 1 _ hs0 ((min_le_left _ _).trans_lt (half_lt_self hε)) hr
      ⟨⟨_, hr⟩, hall 1 _ hs0 ((min_le_right _ _).trans_lt one_half_lt_one), rfl⟩

end Canon
