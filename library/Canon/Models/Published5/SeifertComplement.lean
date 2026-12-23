import Canon.Knot.SeifertSurface.Sanity
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Published5.SeifertComplement

/-!
# Properties of the complement of a Seifert surface

The two parts `R₊` and `R₋` of the boundary of the sutured manifold complementary to a Seifert
surface `F` are copies of `F`, the manifold meets `F` in the link only, and it is balanced.
-/

open Manifold Set Sutured Topology
open scoped ContDiff

namespace Published5

section Surface

variable {Y : Type*} [TopologicalSpace Y]

/-- If a chart carries a set near one of its points onto a convex set, then the component of the
point is a neighbourhood of it in the set. -/
theorem connectedComponentIn_mem_nhdsWithin {F : Set Y} {P : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3))} {p : Y} (hp : p ∈ φ.source)
    (hpF : p ∈ F) (hP : Convex ℝ P) (hφ : φ '' (φ.source ∩ F) = φ.target ∩ P) :
    connectedComponentIn F p ∈ 𝓝[F] p := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hp)
  have hmem {y : Y} (hy : y ∈ φ.source) : y ∈ F ↔ φ y ∈ P := by
    refine ⟨fun h => (hφ ▸ mem_image_of_mem φ ⟨hy, h⟩ : φ y ∈ φ.target ∩ P).2, fun h => ?_⟩
    obtain ⟨z, hz, hzy⟩ : φ y ∈ φ '' (φ.source ∩ F) := hφ ▸ ⟨φ.map_source hy, h⟩
    exact φ.injOn hz.1 hy hzy ▸ hz.2
  have hsub : φ.symm '' (Metric.ball (φ p) r ∩ P) ⊆ connectedComponentIn F p := by
    refine IsPreconnected.subset_connectedComponentIn ?_ ⟨φ p, ⟨Metric.mem_ball_self hr,
      (hmem hp).1 hpF⟩, φ.left_inv hp⟩ ?_
    · exact ((convex_ball _ _).inter hP).isPreconnected.image _
        (φ.continuousOn_symm.mono (inter_subset_left.trans hball))
    · rintro _ ⟨v, hv, rfl⟩
      exact (hmem (φ.map_target (hball hv.1))).2 (by rw [φ.right_inv (hball hv.1)]; exact hv.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds (φ.continuousAt hp (Metric.ball_mem_nhds _ hr)),
    self_mem_nhdsWithin] with y hy hyr hyF
  exact hsub ⟨φ y, ⟨hyr, (hmem hy).1 hyF⟩, φ.left_inv hy⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ}

theorem convex_plane : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  intro x hx y hy a b _ _ _
  have hx : x 0 = 0 := hx
  have hy : y 0 = 0 := hy
  show (a • x + b • y) 0 = 0
  simp [hx, hy]

/-- Every component of a Seifert surface meets the link. -/
theorem nonempty_connectedComponentIn_inter {L : Knot.Link (𝓡 3) Y n} {F : Set Y}
    (h : L.IsSeifertSurface F) {p : Y} (hp : p ∈ F) :
    (connectedComponentIn F p ∩ L.carrier).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hcon
  obtain ⟨g, b, hb, hT⟩ := h.2.2.2 p hp
  have hsub := connectedComponentIn_subset F p
  have hsurf {x : Y} (hx : x ∈ connectedComponentIn F p) : Knot.IsSurfaceAt F x :=
    h.2.1 x ⟨hsub hx, disjoint_left.1 hcon hx⟩
  have hopen : IsOpenEmbedding (inclusion hsub) := by
    refine ⟨IsEmbedding.inclusion hsub, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨φ, -, hx, hφ⟩ := hsurf x.2
    rw [range_inclusion, mem_nhds_subtype_iff_nhdsWithin]
    have h1 := connectedComponentIn_mem_nhdsWithin hx (hsub x.2) convex_plane hφ
    rw [← connectedComponentIn_eq x.2] at h1
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyF using ⟨⟨y, hyF⟩, hy, rfl⟩
  have hplanar (x : connectedComponentIn F p) : Surface.IsPlanarAt x :=
    Surface.IsPlanarAt.comap hopen (hsurf x.2).isPlanarAt
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hT
  have key := Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph
    (M := Surface.standard g) D (P : Set (Surface.standard g))
    (fun x => Surface.StandardModel.exists_chart g x) (fun j => (hD j).continuous)
    (fun j => (hD j).injective) hdisj P.finite_toSet hDP e
  have : IsEmpty (ConnectedComponents {x : connectedComponentIn F p // ¬ Surface.IsPlanarAt x}) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => x.2 (hplanar x.1)⟩
  rw [Nat.card_of_isEmpty] at key
  exact hb.ne key

end Surface

namespace IsSeifertComplement

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {F : Set Y} {γ : SuturedManifold o}
  {j : M → Y}

/-- The manifold is embedded. -/
theorem isEmbedding (h : IsSeifertComplement oY L F γ j) : IsEmbedding j :=
  have := L.t2Space
  (h.contMDiff.continuous.isClosedEmbedding h.injective).isEmbedding

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- One end of a thickening is a copy of the surface. -/
theorem nonempty_homeomorph_end {θ : F × Icc (-1 : ℝ) 1 → Y} (hθ : IsEmbedding θ) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : Nonempty (↥(θ '' {p | (p.2 : ℝ) = σ}) ≃ₜ F) :=
  ⟨(hθ.homeomorphImage _).symm.trans
    { toFun p := p.1.1
      invFun x := ⟨(x, ⟨σ, hσ⟩), rfl⟩
      left_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext p.2.symm))
      right_inv _ := rfl }⟩

/-- The part `R₊` of the boundary is a copy of the surface. -/
theorem nonempty_homeomorph_rPlus (h : IsSeifertComplement oY L F γ j) :
    Nonempty (γ.rPlus ≃ₜ F) := by
  obtain ⟨θ, hθ, -, -, -, h1, -⟩ := h.exists_thickening
  obtain ⟨e⟩ := nonempty_homeomorph_end hθ (σ := -1) (by norm_num)
  exact ⟨((h.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h1)).trans e⟩

/-- The part `R₋` of the boundary is a copy of the surface. -/
theorem nonempty_homeomorph_rMinus (h : IsSeifertComplement oY L F γ j) :
    Nonempty (γ.rMinus ≃ₜ F) := by
  obtain ⟨θ, hθ, -, -, -, -, h1⟩ := h.exists_thickening
  obtain ⟨e⟩ := nonempty_homeomorph_end hθ (σ := 1) (by norm_num)
  exact ⟨((h.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr h1)).trans e⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A point of the surface off its boundary is inside the thickening. -/
theorem mem_interior {θ : F × Icc (-1 : ℝ) 1 → Y} (hθ : IsEmbedding θ)
    (h0 : ∀ x, θ (x, ⟨0, by norm_num⟩) = x) {x : Y} (hx : x ∈ F) (hF : Knot.IsSurfaceAt F x) :
    x ∈ interior (range θ) := by
  obtain ⟨φ, -, hxφ, hφ⟩ := hF
  have hmem {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ φ.target) (hv0 : v 0 = 0) : φ.symm v ∈ F := by
    obtain ⟨z, hz, rfl⟩ : v ∈ φ '' (φ.source ∩ F) := hφ ▸ ⟨hv, hv0⟩
    rw [φ.left_inv hz.1]
    exact hz.2
  let q (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[0, v 1, v 2]
  have hq : Continuous q := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {v | q v ∈ φ.target ∧ v 0 ∈ Ioo (-1 : ℝ) 1}
  have hU : IsOpen U := (φ.open_target.preimage hq).inter (isOpen_Ioo.preimage (by fun_prop))
  let g (v : U) : Y := θ (⟨φ.symm (q v), hmem v.2.1 rfl⟩, ⟨v.1 0, Ioo_subset_Icc_self v.2.2⟩)
  have hg : Continuous g := by
    refine hθ.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (Continuous.subtype_mk (by fun_prop) _))
    exact φ.continuousOn_symm.comp_continuous (hq.comp continuous_subtype_val) fun v => v.2.1
  have hinj : Function.Injective g := by
    intro v w hvw
    have h1 := hθ.injective hvw
    have h2 := φ.symm.injOn v.2.1 w.2.1 (congrArg (fun p => (p.1 : Y)) h1)
    have h3 (i : Fin 3) := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u i) h2
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [congrArg (fun p => (p.2 : ℝ)) h1, h3 1, h3 2]
  have hopen : IsOpenMap g := by
    refine TopManifold.isOpenMap_of_injective_of_euclidean_charts (n := 3) (fun v => ?_)
      (fun y => ⟨_, mem_chart_source (EuclideanSpace ℝ (Fin 3)) y⟩) hg hinj
    have : Nonempty U := ⟨v⟩
    exact ⟨hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩
  have hx0 : (φ x) 0 = 0 := (hφ.subset (mem_image_of_mem φ ⟨hxφ, hx⟩)).2
  have hqx : q (φ x) = φ x := PiLp.ext fun i => by fin_cases i <;> simp [q, hx0]
  have hxU : φ x ∈ U := ⟨hqx.symm ▸ φ.map_source hxφ, by simp [hx0]⟩
  refine interior_maximal (range_subset_iff.2 fun v => mem_range_self _) hopen.isOpen_range
    ⟨⟨φ x, hxU⟩, Eq.trans (congrArg θ (Prod.ext (Subtype.ext ?_) (Subtype.ext hx0))) (h0 ⟨x, hx⟩)⟩
  exact (congrArg φ.symm hqx).trans (φ.left_inv hxφ)

/-- The manifold meets the surface in the link. -/
theorem range_inter (h : IsSeifertComplement oY L F γ j) : range j ∩ F = L.carrier := by
  obtain ⟨θ, hθ, h0, hr, hA, -⟩ := h.exists_thickening
  refine subset_antisymm (fun y hy => ?_) fun y hy => ?_
  · by_contra hyL
    exact (hr ▸ hy.1 : y ∈ (interior (range θ))ᶜ)
      (mem_interior hθ h0 hy.2 (h.isSeifertSurface.2.1 y ⟨hy.2, hyL⟩))
  · have hyF := Knot.Link.subset_of_isSurfaceWithEdgeAt h.isSeifertSurface.2.2.1 hy
    exact ⟨image_subset_range _ _ (hA.superset ⟨(⟨y, hyF⟩, ⟨0, by norm_num⟩), hy, h0 ⟨y, hyF⟩⟩),
      hyF⟩

/-- A component of the manifold that misses the boundary has an open image. -/
theorem isOpen_image_connectedComponent (h : IsSeifertComplement oY L F γ j) {x : M}
    (hx : connectedComponent x ∩ (𝓡∂ 3).boundary M = ∅) : IsOpen (j '' connectedComponent x) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hloc : IsLocalDiffeomorphOn (𝓡∂ 3) (𝓡 3) ∞ j (connectedComponent x) := fun y => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ (.of_forall h.contMDiff) ?_
    · exact ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint y.1).resolve_right fun hy =>
        (hx.subset ⟨y.2, hy⟩).elim
    · obtain ⟨A, hA, -⟩ := h.preserves y
      exact (funext hA) ▸ A.bijective
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [← hloc.isLocalHomeomorphOn.map_nhds_eq hy]
  exact Filter.image_mem_map (isOpen_connectedComponent.mem_nhds hy)

/-- A copy of the surface in the boundary meets the annuli in each of its components. -/
theorem nonempty_connectedComponentIn_inter_annuli (h : IsSeifertComplement oY L F γ j)
    {θ : F × Icc (-1 : ℝ) 1 → Y} (hθ : Continuous θ)
    (hA : j '' γ.annuli = θ '' {p | (p.1 : Y) ∈ L.carrier}) {R : Set M} {σ : ℝ}
    (hR : R ⊆ (𝓡∂ 3).boundary M) (hσ : σ ∈ Icc (-1 : ℝ) 1)
    (hRσ : j '' R = θ '' {p | (p.2 : ℝ) = σ}) {x : M} (hx : x ∈ R) :
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty := by
  have hf (q : F) : ∃ y ∈ R, j y = θ (q, ⟨σ, hσ⟩) := hRσ.superset ⟨(q, ⟨σ, hσ⟩), rfl, rfl⟩
  choose f hfR hf using hf
  have hfc : Continuous f := by
    rw [h.isEmbedding.isInducing.continuous_iff,
      show j ∘ f = fun q => θ (q, ⟨σ, hσ⟩) from funext hf]
    fun_prop
  obtain ⟨⟨p, s⟩, hs, hp⟩ := hRσ.subset (mem_image_of_mem j hx)
  obtain rfl : s = ⟨σ, hσ⟩ := Subtype.ext hs
  obtain rfl : f p = x := h.injective ((hf p).trans hp)
  obtain ⟨q, hq, hqL⟩ := nonempty_connectedComponentIn_inter h.isSeifertSurface p.2
  rw [connectedComponentIn_eq_image p.2] at hq
  obtain ⟨q, hq, rfl⟩ := hq
  have hC := (isPreconnected_connectedComponent (x := p)).image f hfc.continuousOn
  refine ⟨f q, hC.subset_connectedComponentIn (mem_image_of_mem f mem_connectedComponent) ?_
    (mem_image_of_mem f hq), ?_⟩
  · rintro _ ⟨y, -, rfl⟩
    exact hR (hfR y)
  · obtain ⟨y, hy, hyq⟩ := hA.superset ⟨(q, ⟨σ, hσ⟩), hqL, rfl⟩
    exact h.injective (hyq.trans (hf q).symm) ▸ hy

/-- The complement of a non-empty Seifert surface in a connected manifold is balanced. -/
theorem isBalanced [ConnectedSpace Y] (h : IsSeifertComplement oY L F γ j) (hF : F.Nonempty) :
    γ.IsBalanced := by
  have := L.t2Space
  obtain ⟨θ, hθ, -, -, hA, h1, h2⟩ := h.exists_thickening
  have hP : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (.inl (.inl (.inl hx)))
  have hM : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (.inl (.inl (.inr hx)))
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · by_contra hx
    rw [not_nonempty_iff_eq_empty] at hx
    have huniv := IsClopen.eq_univ ⟨(isClosed_connectedComponent.isCompact.image
      h.contMDiff.continuous).isClosed, h.isOpen_image_connectedComponent hx⟩
      ⟨j x, mem_image_of_mem j mem_connectedComponent⟩
    obtain ⟨y, hy⟩ := hF
    obtain ⟨m, hm, -⟩ := h1.superset ⟨(⟨y, hy⟩, ⟨-1, by norm_num⟩), rfl, rfl⟩
    obtain ⟨m', hm', hmm⟩ := huniv.superset (mem_univ (j m))
    exact hx.subset ⟨hm', h.injective hmm ▸ hP hm⟩
  · obtain ⟨e⟩ := h.nonempty_homeomorph_rPlus
    obtain ⟨e'⟩ := h.nonempty_homeomorph_rMinus
    exact AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph (e.trans e'.symm)
  · have hx' := γ.boundary_eq.subset hx
    rw [h.tori_eq_empty, union_empty] at hx'
    obtain (hx' | hx') | hx' := hx'
    · exact h.nonempty_connectedComponentIn_inter_annuli hθ.continuous hA hP (by norm_num) h1 hx'
    · exact h.nonempty_connectedComponentIn_inter_annuli hθ.continuous hA hM (by norm_num) h2 hx'
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx'
      exact ⟨_, mem_connectedComponentIn hx, mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩⟩

/-- The orientation of the 3-manifold matters. -/
theorem not_neg [Nonempty M] (h : IsSeifertComplement oY L F γ j) :
    ¬ IsSeifertComplement (-oY) L F γ j := fun h' => by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨A, hA, hAo⟩ := h.preserves x
  obtain ⟨B, hB, hBo⟩ := h'.preserves x
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact Module.Ray.ne_neg_self _ (hAo.symm.trans hBo)

/-- The direction of the link matters. -/
theorem not_reverse (hn : n ≠ 0) (h : IsSeifertComplement oY L F γ j) :
    ¬ IsSeifertComplement oY L.reverse F γ j := fun h' => by
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := h'.exists_equiv
  obtain ⟨φ, hφ, hφm, hjφ⟩ := he (e.symm ⟨0, Nat.pos_of_ne_zero hn⟩)
  obtain ⟨ψ, hψ, hψm, hjψ⟩ := he' (e.symm ⟨0, Nat.pos_of_ne_zero hn⟩)
  have hint (t : ℝ) : ∃ k : ℤ, φ t - -ψ t = k * (2 * Real.pi) :=
    (L.injective ((hjφ t).symm.trans (hjψ t))).2
  obtain ⟨k, hk⟩ := hint 0
  obtain ⟨l, hl⟩ := hint 1
  have hkl : k + 1 ≤ l := by
    have := hφm one_pos
    have := hψm one_pos
    have h1 : (k : ℝ) * (2 * Real.pi) < l * (2 * Real.pi) := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  have hkl : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one (hφ.sub hψ.neg).continuousOn
    (show (k + 1 / 2 : ℝ) * (2 * Real.pi) ∈ Icc (φ 0 - -ψ 0) (φ 1 - -ψ 1) by
      rw [hk, hl]
      constructor <;> gcongr <;> linarith)
  obtain ⟨m, hm⟩ := hint t
  have h2 : (k + 1 / 2 : ℝ) = m := mul_right_cancel₀ Real.two_pi_pos.ne' (ht.symm.trans hm)
  have h3 : (2 * k + 1 : ℝ) = 2 * m := by linarith
  norm_cast at h3
  omega

/-- A diffeomorphism of the ambient manifold carries the complement along. -/
theorem mapDiffeo {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [T2Space Y'] [IsManifold (𝓡 3) ∞ Y'] {oY' : Manifold.Orientation (𝓡 3) Y'}
    (h : IsSeifertComplement oY L F γ j) (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : oY.Preserves oY' Φ) :
    IsSeifertComplement oY' (L.mapDiffeo Φ) (Φ '' F) γ (Φ ∘ j) where
  contMDiff := Φ.contMDiff.comp h.contMDiff
  injective := Φ.injective.comp h.injective
  preserves x := (hΦ _).comp (h.preserves x) (Φ.contMDiff.mdifferentiable (by simp) _)
    (h.contMDiff.mdifferentiable (by simp) x)
  exists_thickening := by
    obtain ⟨θ, hθ, h0, hr, hA, hP, hM⟩ := h.exists_thickening
    have hΦb : Function.Bijective Φ := Φ.bijective
    let e : ↥(Φ '' F) ≃ₜ F := (Φ.toHomeomorph.image F).symm
    have he (x : Φ '' F) : Φ (e x) = x := congrArg Subtype.val (e.symm_apply_apply x)
    let E := e.prodCongr (Homeomorph.refl (Icc (-1 : ℝ) 1))
    have hE (S : Set (F × Icc (-1 : ℝ) 1)) : (Φ ∘ θ ∘ E) '' (E ⁻¹' S) = Φ '' (θ '' S) := by
      rw [image_comp, image_comp, image_preimage_eq _ E.surjective]
    refine ⟨Φ ∘ θ ∘ E, Φ.toHomeomorph.isEmbedding.comp (hθ.comp E.isEmbedding), fun x => ?_, ?_, ?_,
      ?_, ?_⟩
    · exact (congrArg Φ (h0 (e x))).trans (he x)
    · rw [range_comp, range_comp Φ, E.surjective.range_comp, hr, image_compl_eq hΦb]
      exact congrArg compl (Φ.toHomeomorph.image_interior _)
    · rw [image_comp, hA, Knot.Link.carrier_mapDiffeo, ← hE]
      refine congrArg _ (Set.ext fun p => ?_)
      show ((e p.1 : F) : Y) ∈ L.carrier ↔ (p.1 : Y') ∈ Φ '' L.carrier
      rw [← he p.1, hΦb.injective.mem_set_image]
    · rw [image_comp, hP]
      exact (hE _).symm
    · rw [image_comp, hM]
      exact (hE _).symm
  exists_equiv := by
    obtain ⟨e, he⟩ := h.exists_equiv
    refine ⟨e, fun i => ?_⟩
    obtain ⟨φ, h1, h2, h3⟩ := he i
    exact ⟨φ, h1, h2, fun t => congrArg Φ (h3 t)⟩
  tori_eq_empty := h.tori_eq_empty
  isSeifertSurface := Knot.SeifertSurfaceSanity.isSeifertSurface_mapDiffeo L Φ h.isSeifertSurface

end IsSeifertComplement

end Published5
