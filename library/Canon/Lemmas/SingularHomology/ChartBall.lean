import Canon.Lemmas.SingularHomology.LocalMap
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Locally consistent families on balls of charts

A locally consistent family of generators of the local homology modules of a Hausdorff space is
carried, on a small ball of any chart about any point, by one generator of the homology along the
ball.  This is the form of local consistency used in the definition of an orientation by balls
of charts.

## Main results

* `AlgebraicTopology.homologyAlong.isIso_restrict_singleton_of_mem_symm_image`: along a convex
  piece of a chart with compact closure in the chart, for instance an open ball, the restrictions
  to the points of the piece are isomorphisms.
* `AlgebraicTopology.exists_chart_target_eq_univ`: a point of the domain of a chart in a normed
  space `E` has a neighbourhood which a chart identifies with all of `E`.
* `AlgebraicTopology.homologyAlong.exists_ball_of_isLocallyConsistent`: the classes of a locally
  consistent family of generators at the points of a small ball of a chart are the restrictions
  of one generator of the homology along the ball.
* `AlgebraicTopology.homologyAlong.exists_isLocallyConsistent_of_isOpenEmbedding`: a space with
  an open embedding into `ℝⁿ` has a locally consistent family of free generators in degree `n`;
  `AlgebraicTopology.homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank`: its local
  homology vanishes in the other degrees.
-/

open CategoryTheory Limits Set Metric Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Square

variable {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]

/-- The maps of the homology along subsets induced by a continuous map commute with the
restrictions. -/
theorem homologyAlong.restrict_comp_map (g : C(W, X)) {S S' : Set W} {T T' : Set X}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (h : MapsTo g Sᶜ Tᶜ) (h' : MapsTo g S'ᶜ T'ᶜ) (i : ℕ) :
    homologyAlong.restrict R hS i ≫ relativeHomology.map R g (subset_univ S'ᶜ)
        (subset_univ T'ᶜ) (mapsTo_univ g univ) h' i =
      relativeHomology.map R g (subset_univ Sᶜ) (subset_univ Tᶜ) (mapsTo_univ g univ) h i ≫
        homologyAlong.restrict R hT i := by
  have e1 := relativeHomology.map_comp R (ContinuousMap.id W) g (subset_univ Sᶜ)
    (subset_univ S'ᶜ) (subset_univ T'ᶜ) (mapsTo_univ _ _)
    (fun _ hx => compl_subset_compl.2 hS hx) (mapsTo_univ g univ) h' i
  have e2 := relativeHomology.map_comp R g (ContinuousMap.id X) (subset_univ Sᶜ)
    (subset_univ Tᶜ) (subset_univ T'ᶜ) (mapsTo_univ g univ) h (mapsTo_univ _ _)
    (fun _ hx => compl_subset_compl.2 hT hx) i
  unfold homologyAlong.restrict
  rw [← e1, ← e2]
  exact relativeHomology.map_congr R rfl _ _ _ _ _ _ i

end Square

section Chart

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology of a convex piece of a chart.**  Let `g₁ : W → X` and `g₂ : W → E` be open
embeddings, with `X` Hausdorff and `E` a real normed space: a chart of `X` in `E`.  Let `C` be a
convex subset of a compact subset `K` of the range of `g₂`, and `A = g₁(g₂⁻¹(C))` the
corresponding subset of `X`.  Then for every point `w` of `W` with `g₂ w ∈ C` the restriction
`H_i(X | A; R) → H_i(X | g₁ w; R)` is an isomorphism. -/
theorem homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex_subset [T2Space X]
    (g₁ : C(W, X)) (hg₁ : Topology.IsOpenEmbedding g₁) (g₂ : C(W, E))
    (hg₂ : Topology.IsOpenEmbedding g₂) {K C : Set E} (hK : IsCompact K) (hKg : K ⊆ range g₂)
    (hC : Convex ℝ C) (hCK : C ⊆ K) {w : W} (hw : g₂ w ∈ C) (i : ℕ) :
    IsIso (homologyAlong.restrict R
      (singleton_subset_iff.2 (mem_image_of_mem g₁ hw : g₁ w ∈ g₁ '' (g₂ ⁻¹' C))) i) := by
  have hwS : w ∈ g₂ ⁻¹' C := hw
  have hm₁ : MapsTo g₁ {w}ᶜ {g₁ w}ᶜ := fun _ hv hgv => hv (hg₁.injective hgv)
  have hm₂ : MapsTo g₂ {w}ᶜ {g₂ w}ᶜ := fun _ hv hgv => hv (hg₂.injective hgv)
  have hS₂ : MapsTo g₂ (g₂ ⁻¹' C)ᶜ Cᶜ := fun _ hv => hv
  have hS₁ : MapsTo g₁ (g₂ ⁻¹' C)ᶜ (g₁ '' (g₂ ⁻¹' C))ᶜ := by
    rintro v hv ⟨v', hv', hvv'⟩
    exact hv (hg₁.injective hvv' ▸ hv')
  have hpt : ∀ (Z : Type u) [TopologicalSpace Z] [T1Space Z] (g : C(W, Z))
      (_ : Topology.IsOpenEmbedding g) (hm : MapsTo g {w}ᶜ {g w}ᶜ),
      IsIso (relativeHomology.map R g (subset_univ ({w}ᶜ : Set W))
        (subset_univ ({g w}ᶜ : Set Z)) (mapsTo_univ g univ) hm i) := fun Z _ _ g hg hm =>
    relativeHomology.isIso_map_of_isOpenEmbedding R g hg isClosed_singleton
      (singleton_subset_iff.2 (mem_range_self w))
      (by ext v; simp [hg.injective.eq_iff]) hm i
  -- the restriction in `W` is an isomorphism, because the one in `E` is
  have iW : IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hwS) i) := by
    have i1 := relativeHomology.isIso_map_of_isOpenEmbedding_of_closure_subset R g₂ hg₂
      ((closure_minimal hCK hK.isClosed).trans hKg) rfl hS₂ i
    have i2 := hpt E g₂ hg₂ hm₂
    have i3 : IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hw) i) :=
      relativeHomology.isIso_map_compl_of_convex R hC (hK.isBounded.subset hCK) hw _ i
    have hsq := homologyAlong.restrict_comp_map R g₂ (singleton_subset_iff.2 hwS)
      (singleton_subset_iff.2 hw) hS₂ hm₂ i
    have hcomp : IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hwS) i ≫
        relativeHomology.map R g₂ (subset_univ ({w}ᶜ : Set W)) (subset_univ ({g₂ w}ᶜ : Set E))
          (mapsTo_univ g₂ univ) hm₂ i) := by
      rw [hsq]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (relativeHomology.map R g₂ (subset_univ ({w}ᶜ : Set W))
      (subset_univ ({g₂ w}ᶜ : Set E)) (mapsTo_univ g₂ univ) hm₂ i)
  -- the restriction in `X` is an isomorphism, because the one in `W` is
  have hcl : closure (g₁ '' (g₂ ⁻¹' C)) ⊆ range g₁ := by
    have hcompact : IsCompact (g₂ ⁻¹' K) := (hg₂.isInducing.isCompact_preimage_iff hKg).2 hK
    exact (closure_minimal (image_mono (preimage_mono hCK))
      (hcompact.image g₁.continuous).isClosed).trans (image_subset_range _ _)
  have j1 := relativeHomology.isIso_map_of_isOpenEmbedding_of_closure_subset R g₁ hg₁ hcl
    (congrArg compl (hg₁.injective.preimage_image _).symm) hS₁ i
  have j2 := hpt X g₁ hg₁ hm₁
  have hsq := homologyAlong.restrict_comp_map R g₁ (singleton_subset_iff.2 hwS)
    (singleton_subset_iff.2 (mem_image_of_mem g₁ hw)) hS₁ hm₁ i
  have hcomp : IsIso (relativeHomology.map R g₁ (subset_univ (g₂ ⁻¹' C)ᶜ)
      (subset_univ (g₁ '' (g₂ ⁻¹' C))ᶜ) (mapsTo_univ g₁ univ) hS₁ i ≫
      homologyAlong.restrict R (singleton_subset_iff.2 (mem_image_of_mem g₁ hw)) i) := by
    rw [← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_left (relativeHomology.map R g₁ (subset_univ (g₂ ⁻¹' C)ᶜ)
    (subset_univ (g₁ '' (g₂ ⁻¹' C))ᶜ) (mapsTo_univ g₁ univ) hS₁ i) _

variable {M : Type u} [TopologicalSpace M]

/-- **Convex pieces of a chart.**  Let `e` be a chart of a Hausdorff space `M` in a real normed
space, and `C` a convex subset of a compact subset `K` of the target of `e`, for instance an open
ball whose closed ball lies in the target.  For every point `y` of the piece `e.symm '' C` of `M`
the restriction `H_i(M | e.symm '' C; R) → H_i(M | y; R)` is an isomorphism. -/
theorem homologyAlong.isIso_restrict_singleton_of_mem_symm_image [T2Space M]
    (e : OpenPartialHomeomorph M E) {K C : Set E} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hC : Convex ℝ C) (hCK : C ⊆ K) {y : M} (hy : y ∈ e.symm '' C) (i : ℕ) :
    IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) := by
  let g₁ : C(e.source, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g₂ : C(e.source, E) := ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hg₁ : Topology.IsOpenEmbedding g₁ := e.open_source.isOpenEmbedding_subtypeVal
  have hg₂ : Topology.IsOpenEmbedding g₂ := e.isOpenEmbedding_restrict
  have hKg : K ⊆ range g₂ := fun p hp =>
    ⟨⟨e.symm p, e.map_target (hKt hp)⟩, e.right_inv (hKt hp)⟩
  have hA : e.symm '' C = g₁ '' (g₂ ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨e.symm p, e.map_target (hKt (hCK hp))⟩, ?_, rfl⟩
      change e (e.symm p) ∈ C
      rw [e.right_inv (hKt (hCK hp))]
      exact hp
    · rintro ⟨⟨v, hv⟩, hvC, rfl⟩
      exact ⟨e v, hvC, e.left_inv hv⟩
  have key : ∀ (A : Set M) (_ : A = g₁ '' (g₂ ⁻¹' C)) (hy : y ∈ A),
      IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) := by
    rintro _ rfl ⟨v, hv, rfl⟩
    exact homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex_subset R g₁ hg₁
      g₂ hg₂ hK hKg hC hCK hv i
  exact key _ hA hy

/-- A point in the domain of a chart with values in a real normed space `E` has a neighbourhood
which a chart identifies with all of `E`: the part of the chart over a small ball, followed by
a homeomorphism of the ball onto `E`. -/
theorem exists_chart_target_eq_univ (e : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ e.source) : ∃ e' : OpenPartialHomeomorph M E, x ∈ e'.source ∧ e'.target = univ := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  refine ⟨e.trans (OpenPartialHomeomorph.univBall (e x) ρ).symm, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hx, ?_⟩
    change e x ∈ (OpenPartialHomeomorph.univBall (e x) ρ).symm.source
    rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.univBall_target _ hρ]
    exact mem_ball_self hρ
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.univBall_source, univ_inter, OpenPartialHomeomorph.symm_symm]
    refine eq_univ_of_forall fun v => hball ?_
    rw [← OpenPartialHomeomorph.univBall_target _ hρ]
    exact (OpenPartialHomeomorph.univBall (e x) ρ).map_source
      (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ v)

/-- **A locally consistent family on a ball of a chart.**  Let `μ` be a locally consistent family
of generators of the local homology modules of a Hausdorff space `M`, and `x` a point of the
domain of a chart `e` in a finite-dimensional real normed space.  For some `r > 0` the homology
of `M` along the part `B` of the chart over the open ball of radius `r` about `e x` has a
generator whose restriction at every point `y` of `B` is `μ_y`. -/
theorem homologyAlong.exists_ball_of_isLocallyConsistent [T2Space M] [FiniteDimensional ℝ E]
    {i : ℕ} {μ : ∀ x : M, homologyAlong R ({x} : Set M) i} (hμ : IsLocallyConsistent R i μ)
    (hgen : ∀ x, Submodule.span R {μ x} = ⊤) (e : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ e.source) :
    ∃ r : ℝ, 0 < r ∧ ∃ μB : homologyAlong R (e.symm '' ball (e x) r) i,
      Submodule.span R {μB} = ⊤ ∧ ∀ y (hy : y ∈ e.symm '' ball (e x) r),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom μB = μ y := by
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  have hO : IsOpen (e '' (e.source ∩ U)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hU) inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds (mem_image_of_mem e ⟨hx, hxU⟩))
  have hKt : closedBall (e x) r ⊆ e.target := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := hball hp
    exact e.map_source hy.1
  have hBU : e.symm '' ball (e x) r ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hball (ball_subset_closedBall hp)
    rw [e.left_inv hy.1]
    exact hy.2
  have hxB : x ∈ e.symm '' ball (e x) r := ⟨e x, mem_ball_self hr, e.left_inv hx⟩
  have hinj : Function.Injective (homologyAlong.restrict R (singleton_subset_iff.2 hxB) i).hom :=
    have := homologyAlong.isIso_restrict_singleton_of_mem_symm_image R e
      (isCompact_closedBall (e x) r) hKt (convex_ball (e x) r) ball_subset_closedBall hxB i
    (ConcreteCategory.bijective_of_isIso _).1
  have hres : ∀ y (hy : y ∈ e.symm '' ball (e x) r),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom
        ((homologyAlong.restrict R hBU i).hom z) = μ y := fun y hy => by
    rw [homologyAlong.restrict_restrict]
    exact hz y (hBU hy)
  refine ⟨r, hr, (homologyAlong.restrict R hBU i).hom z, eq_top_iff.2 fun α _ => ?_, hres⟩
  -- a class along the ball is the multiple of the restriction of `z` with the same value at `x`
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (show (homologyAlong.restrict R (singleton_subset_iff.2 hxB) i).hom α ∈
      Submodule.span R {μ x} from hgen x ▸ Submodule.mem_top)
  refine Submodule.mem_span_singleton.2 ⟨c, hinj ?_⟩
  rw [map_smul, hres x hxB, hc]

/-- **Local homology of an open piece of a normed space off the dimension.**  A space with an
open embedding into a finite-dimensional real normed space `E` has no local homology at its
points in the degrees other than the dimension of `E`. -/
theorem homologyAlong.isZero_singleton_of_isOpenEmbedding_of_ne_finrank
    [FiniteDimensional ℝ E] (g : M → E) (hg : IsOpenEmbedding g) (x : M) {i : ℕ}
    (hi : i ≠ Module.finrank ℝ E) : IsZero (homologyAlong R ({x} : Set M) i) := by
  have := ModuleCat.isZero_iff_subsingleton.1
    (homologyAlong.isZero_singleton_of_ne_finrank R (g x) hi)
  have := (homologyAlong.bijective_map R g hg x i).1.subsingleton
  exact ModuleCat.isZero_iff_subsingleton.2 this

end Chart

/-- **The constant family of an open piece of Euclidean space.**  A space with an open embedding
into `ℝⁿ` has a locally consistent family of free generators of its local homology modules in
degree `n`: the pull-back of the constant family of `ℝⁿ`. -/
theorem homologyAlong.exists_isLocallyConsistent_of_isOpenEmbedding {X : Type}
    [TopologicalSpace X] {n : ℕ} (g : X → EuclideanSpace ℝ (Fin n)) (hg : IsOpenEmbedding g) :
    ∃ μ : ∀ x : X, homologyAlong R ({x} : Set X) n,
      (∀ x, Function.Bijective fun r : R => r • μ x) ∧ IsLocallyConsistent R n μ := by
  obtain ⟨ν, hb, hν⟩ := homologyAlong.exists_isLocallyConsistent_euclideanSpace R n
  obtain ⟨μ, hμν⟩ := homologyAlong.exists_map_eq (R := R) g hg ν
  refine ⟨μ, fun x => ?_, hν.of_map_eq g hg hμν⟩
  have h := (homologyAlong.bijective_smul_map_iff g hg x (μ x)).1
  rw [hμν x] at h
  exact h (hb (g x))

end AlgebraicTopology
