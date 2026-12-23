/-
Germs of homeomorphisms at the boundary of a compact manifold.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoundaryGerm
import Canon.Lemmas.TopManifold.Double

/-!
# Germs at the boundary extend

Let `U` be a neighbourhood of the boundary of a compact manifold `X` and `g` an injective map from
`U` to `X` which is the identity on the boundary. Then `g` is, near the boundary, a homeomorphism of
`X` isotopic to the identity relative to the boundary.

Route: by invariance of domain `g` carries a collar inside `U` to a second collar, and the identity
of `X` is moved to a homeomorphism which takes the one collar to the other.

## Main results

* `TopManifold.exists_homeomorph_eventuallyEq_boundary`.
-/

open Set Filter Function Topology
open Manifold (halfLineCoord halfLineMk)

namespace TopManifold

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The boundary of a compact manifold has an open collar in each of its neighbourhoods. -/
theorem exists_boundary_collar_subset (hX : IsTopologicalManifold n X) {U : Set X} (hU : IsOpen U)
    (hbU : boundary n X ⊆ U) :
    ∃ c : EuclideanHalfSpace 1 × boundary n X → X, IsOpenEmbedding c ∧ range c ⊆ U ∧
      ∀ y, c (halfLineMk 0, y) = y := by
  have hA : IsClosed (boundary n X) := isClosed_boundary_of_forall_exists_chart
    hX.exists_halfSpace_chart
  have := isCompact_iff_compactSpace.1 hA.isCompact
  have hcol := hX.toOther.exists_boundaryCollar
  rw [← hX.boundary_eq_other] at hcol
  obtain ⟨c, hc, hc0, -⟩ := hcol
  have h0 : ∀ᶠ r in 𝓝 (⟨0, left_mem_Ico.2 one_pos⟩ : Ico (0 : ℝ) 1),
      ∀ y ∈ (univ : Set (boundary n X)), c (y, r) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (hc.continuous.comp continuous_swap).continuousAt.eventually_mem
        (hU.mem_nhds (show c (y, _) ∈ U from (hc0 y).symm ▸ hbU y.2))
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h0
  obtain ⟨δ, hδ, hδη⟩ := exists_between (lt_min hη one_pos)
  have hp : ∀ r : EuclideanHalfSpace 1, 0 < 1 + halfLineCoord r := fun r => by
    linarith [Manifold.halfLineCoord_nonneg r]
  have hlt : ∀ r : EuclideanHalfSpace 1, δ * (halfLineCoord r / (1 + halfLineCoord r)) < δ :=
    fun r => mul_lt_of_lt_one_right hδ ((div_lt_one (hp r)).2 (by linarith))
  have hnn : ∀ r : EuclideanHalfSpace 1, 0 ≤ δ * (halfLineCoord r / (1 + halfLineCoord r)) :=
    fun r => mul_nonneg hδ.le (div_nonneg (Manifold.halfLineCoord_nonneg r) (hp r).le)
  let e : OpenPartialHomeomorph (EuclideanHalfSpace 1) (Ico (0 : ℝ) 1) :=
    { toFun := fun r => ⟨δ * (halfLineCoord r / (1 + halfLineCoord r)), hnn r,
        (hlt r).trans (hδη.trans_le (min_le_right _ _))⟩
      invFun := fun s => halfLineMk (s / (δ - s))
      source := univ
      target := {s | (s : ℝ) < δ}
      map_source' := fun r _ => hlt r
      map_target' := fun _ _ => trivial
      left_inv' := fun r _ => by
        have := hp r
        conv_rhs => rw [← Manifold.halfLineMk_coord r]
        congr 1
        field_simp
        ring
      right_inv' := fun s hs => by
        have hs' : (0 : ℝ) < δ - s := sub_pos.2 hs
        refine Subtype.ext ?_
        show δ * (halfLineCoord (halfLineMk _) / (1 + halfLineCoord (halfLineMk _))) = s
        rw [Manifold.halfLineCoord_mk_of_nonneg (div_nonneg s.2.1 hs'.le)]
        field_simp
        rw [sub_add_cancel, mul_div_cancel_left₀ _ hδ.ne']
      open_source := isOpen_univ
      open_target := isOpen_lt continuous_subtype_val continuous_const
      continuousOn_toFun := (Continuous.subtype_mk (continuous_const.mul
        (Manifold.continuous_halfLineCoord.div₀ (continuous_const.add
          Manifold.continuous_halfLineCoord) fun r => (hp r).ne')) _).continuousOn
      continuousOn_invFun := Manifold.continuous_halfLineMk.comp_continuousOn
        (continuous_subtype_val.continuousOn.div₀
          (continuous_const.sub continuous_subtype_val).continuousOn
          fun s hs => (sub_pos.2 hs).ne') }
  refine ⟨fun p => c (p.2, e p.1), hc.comp ((IsOpenEmbedding.id.prodMap
    (e.isOpenEmbedding rfl)).comp (Homeomorph.prodComm _ _).isOpenEmbedding), ?_, fun y => ?_⟩
  · rintro _ ⟨p, rfl⟩
    refine h ?_ p.2 trivial
    show |δ * (halfLineCoord p.1 / (1 + halfLineCoord p.1)) - 0| < η
    rw [sub_zero, abs_of_nonneg (hnn _)]
    exact (hlt _).trans (hδη.trans_le (min_le_left _ _))
  · rw [← hc0 y]
    refine congrArg c (Prod.ext rfl (Subtype.ext ?_))
    show δ * (halfLineCoord (halfLineMk 0) / _) = 0
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, zero_div, mul_zero]

/-- **Germs at the boundary extend.** An injective map of a neighbourhood of the boundary of a
compact manifold which is the identity on the boundary is, near the boundary, a homeomorphism of
the manifold isotopic to the identity relative to the boundary. -/
theorem exists_homeomorph_eventuallyEq_boundary (hX : IsTopologicalManifold n X) {U : Set X}
    (hU : IsOpen U) (hbU : boundary n X ⊆ U) {g : X → X} (hg : ContinuousOn g U) (hinj : InjOn g U)
    (hfix : ∀ x ∈ boundary n X, g x = x) :
    ∃ e : X ≃ₜ X, Canon.IsIsotopicToIdRel (boundary n X) e ∧ ∀ x ∈ boundary n X, e =ᶠ[𝓝 x] g := by
  have := hX.t2Space
  have hA : IsClosed (boundary n X) := isClosed_boundary_of_forall_exists_chart
    hX.exists_halfSpace_chart
  have := isCompact_iff_compactSpace.1 hA.isCompact
  obtain ⟨c, hc, hcU, hc0⟩ := exists_boundary_collar_subset hX hU hbU
  have hUX : Canon.IsTopologicalManifoldWithBoundary n U :=
    hX.toOther.of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
  have hgo : IsOpenMap (U.domRestrict g) :=
    Canon.isOpenMap_of_injective_boundary hUX hX.toOther
      (continuousOn_iff_continuous_domRestrict.1 hg) (injOn_iff_injective.1 hinj) fun x hx => by
        rw [← hX.boundary_eq_other]
        rw [← boundary_eq_other_of_other hUX, boundary_subtype_of_isOpen hU] at hx
        show g x ∈ _
        rw [hfix x hx]
        exact hx
  have hd : IsOpenEmbedding (g ∘ c) := by
    refine .of_continuous_injective_isOpenMap (hg.comp_continuous hc.continuous fun p =>
      hcU (mem_range_self p)) (fun p q h => hc.injective (hinj (hcU (mem_range_self p))
      (hcU (mem_range_self q)) h)) fun W hW => ?_
    have h := hgo _ ((hc.isOpenMap W hW).preimage continuous_subtype_val)
    rwa [image_domRestrict, inter_eq_left.2 ((image_subset_range _ _).trans hcU),
      ← image_comp] at h
  obtain ⟨T, hT, hTc⟩ := Published2.Links.SmoothPoints.exists_isIsotopicToIdRel_collar_eq hc hd
    (Homeomorph.refl X) fun y => by simp [hc0, hfix _ y.2]
  refine ⟨T, hT.mono fun x hx => .inl ⟨⟨x, hx⟩, hc0 _⟩, fun x hx => ?_⟩
  have hlt : IsOpen {p : EuclideanHalfSpace 1 × boundary n X | halfLineCoord p.1 < 1 / 2} :=
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  refine mem_of_superset ((hc.isOpenMap _ hlt).mem_nhds
    ⟨(halfLineMk 0, ⟨x, hx⟩), ?_, hc0 _⟩) ?_
  · show halfLineCoord (halfLineMk 0) < 1 / 2
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    norm_num
  · rintro _ ⟨p, hp, rfl⟩
    exact hTc p (le_of_lt hp)

end TopManifold
