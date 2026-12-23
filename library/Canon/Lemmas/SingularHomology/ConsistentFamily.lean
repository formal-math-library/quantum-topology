import Canon.Lemmas.SingularHomology.DetectionGenerator

/-!
# Locally consistent families of local homology classes

A family of classes `μ_x ∈ H_i(Y | x; R)`, one for each point `x` of a space `Y`, is locally
consistent when every point has an open neighbourhood `U` and a class of `H_i(Y | U; R)` which
restricts to `μ_y` at every point `y` of `U`.  This file gives the two facts about such families
on which orientations of manifolds rest.

## Main results

* `AlgebraicTopology.homologyAlong.exists_isLocallyConsistent_of_singleton`: in a real normed
  space every class at a point `a` is the value at `a` of a locally consistent family; if the
  class is a free generator, so are all the values of the family.
* `AlgebraicTopology.homologyAlong.exists_mem_nhds_subset_isIso_restrict`: a point of a chart
  domain of a Hausdorff space has arbitrarily small neighbourhoods `A` such that the restrictions
  `H_i(Y | A; R) → H_i(Y | y; R)`, `y ∈ A`, are isomorphisms.
* `AlgebraicTopology.homologyAlong.eventually_restrict_eq_iff`: two classes along neighbourhoods
  of a chart point `x` have the same restriction at the points near `x` exactly when they have the
  same restriction at `x`.
* `AlgebraicTopology.IsLocallyConsistent.eq_of_eq`: on a connected Hausdorff space with charts,
  two locally consistent families which agree at one point agree everywhere.
-/

open CategoryTheory Limits Set Metric Topology

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Family

variable {Y : Type u} [TopologicalSpace Y]

/-- A family of classes `μ_x ∈ H_i(Y | x; R)` is **locally consistent** when every point `x` has
an open neighbourhood `U` and a class of `H_i(Y | U; R)` whose restriction to `H_i(Y | y; R)` is
`μ_y` for every point `y` of `U`. -/
def IsLocallyConsistent (i : ℕ) (μ : ∀ x : Y, homologyAlong R ({x} : Set Y) i) : Prop :=
  ∀ x : Y, ∃ U : Set Y, IsOpen U ∧ x ∈ U ∧ ∃ z : homologyAlong R U i,
    ∀ y (hy : y ∈ U), (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom z = μ y

variable {R}

/-- The multiples of a locally consistent family by a scalar form a locally consistent family. -/
theorem IsLocallyConsistent.smul {i : ℕ} {μ : ∀ x : Y, homologyAlong R ({x} : Set Y) i}
    (hμ : IsLocallyConsistent R i μ) (r : R) : IsLocallyConsistent R i fun x => r • μ x := by
  intro x
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  refine ⟨U, hU, hxU, r • z, fun y hy => ?_⟩
  rw [map_smul, hz y hy]

/-- The negatives of a locally consistent family form a locally consistent family. -/
theorem IsLocallyConsistent.neg {i : ℕ} {μ : ∀ x : Y, homologyAlong R ({x} : Set Y) i}
    (hμ : IsLocallyConsistent R i μ) : IsLocallyConsistent R i fun x => -μ x := by
  intro x
  obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
  refine ⟨U, hU, hxU, -z, fun y hy => ?_⟩
  rw [map_neg, hz y hy]

end Family

section Linear

variable {R} {H H' : Type*} [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']

/-- A bijective linear map carries free generators to free generators, and back. -/
theorem bijective_smul_apply_iff (f : H →ₗ[R] H') (hf : Function.Bijective f) (z : H) :
    (Function.Bijective fun r : R => r • f z) ↔ Function.Bijective fun r : R => r • z := by
  have h : (fun r : R => r • f z) = f ∘ fun r : R => r • z := by
    funext r
    exact (map_smul f r z).symm
  rw [h]
  exact Function.Bijective.of_comp_iff' hf _

/-- Over a ring in which `-1 ≠ 1`, for instance over the integers, a free generator differs from
its negative. -/
theorem neg_ne_self_of_bijective_smul {μ : H} (h : Function.Bijective fun r : R => r • μ)
    (h2 : (-1 : R) ≠ 1) : -μ ≠ μ := by
  intro hneg
  refine h2 (h.1 ?_)
  change (-1 : R) • μ = (1 : R) • μ
  rw [neg_smul, one_smul, hneg]

end Linear

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, the restriction `H_i(E | B; R) → H_i(E | y; R)` from a closed ball
`B` to a point `y` of it is an isomorphism. -/
theorem homologyAlong.isIso_restrict_closedBall_singleton (a : E) {r : ℝ} {y : E}
    (hy : y ∈ closedBall a r) (i : ℕ) :
    IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) :=
  relativeHomology.isIso_map_compl_of_convex R (convex_closedBall a r) isBounded_closedBall hy _ i

/-- **Classes of a normed space spread from a point.**  In a real normed space `E`, every class
`μ₀` of `H_i(E | a; R)` is the value at `a` of a family of classes `μ_x ∈ H_i(E | x; R)` such that
every closed ball about `a` carries a class restricting to `μ_y` at each of its points `y`. -/
theorem homologyAlong.exists_family_of_singleton (a : E) (i : ℕ)
    (μ₀ : homologyAlong R ({a} : Set E) i) :
    ∃ μ : ∀ x : E, homologyAlong R ({x} : Set E) i, μ a = μ₀ ∧
      ∀ r : ℝ, ∃ z : homologyAlong R (closedBall a r) i, ∀ y (hy : y ∈ closedBall a r),
        (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom z = μ y := by
  have hbij : ∀ {r : ℝ} {y : E} (hy : y ∈ closedBall a r),
      Function.Bijective (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom :=
    fun hy =>
      have := homologyAlong.isIso_restrict_closedBall_singleton R a hy i
      ConcreteCategory.bijective_of_isIso _
  have ha : ∀ x : E, a ∈ closedBall a (dist x a) := fun x => mem_closedBall_self dist_nonneg
  have hx : ∀ x : E, x ∈ closedBall a (dist x a) := fun x => mem_closedBall.2 le_rfl
  choose ζ hζ using fun x : E => (hbij (ha x)).2 μ₀
  refine ⟨fun x => (homologyAlong.restrict R (singleton_subset_iff.2 (hx x)) i).hom (ζ x),
    hζ a, fun r => ?_⟩
  by_cases hr : 0 ≤ r
  · obtain ⟨z, hz⟩ := (hbij (mem_closedBall_self hr)).2 μ₀
    refine ⟨z, fun y hy => ?_⟩
    have hsub : closedBall a (dist y a) ⊆ closedBall a r :=
      closedBall_subset_closedBall (mem_closedBall.1 hy)
    have h1 : (homologyAlong.restrict R hsub i).hom z = ζ y := by
      apply (hbij (ha y)).1
      rw [homologyAlong.restrict_restrict, hζ y]
      exact hz
    change _ = (homologyAlong.restrict R (singleton_subset_iff.2 (hx y)) i).hom (ζ y)
    rw [← h1, homologyAlong.restrict_restrict]
  · exact ⟨0, fun y hy => absurd (dist_nonneg.trans (mem_closedBall.1 hy)) hr⟩

/-- **The constant family of a normed space.**  In a real normed space `E`, every class `μ₀` of
`H_i(E | a; R)` is the value at `a` of a locally consistent family of classes; if `μ₀` is a free
generator, then so is every class of the family. -/
theorem homologyAlong.exists_isLocallyConsistent_of_singleton (a : E) (i : ℕ)
    (μ₀ : homologyAlong R ({a} : Set E) i) :
    ∃ μ : ∀ x : E, homologyAlong R ({x} : Set E) i, μ a = μ₀ ∧ IsLocallyConsistent R i μ ∧
      ((Function.Bijective fun r : R => r • μ₀) →
        ∀ x, Function.Bijective fun r : R => r • μ x) := by
  obtain ⟨μ, hμa, hμ⟩ := homologyAlong.exists_family_of_singleton R a i μ₀
  refine ⟨μ, hμa, fun x => ?_, fun h₀ x => ?_⟩
  · obtain ⟨z, hz⟩ := hμ (dist x a + 1)
    refine ⟨ball a (dist x a + 1), isOpen_ball, mem_ball.2 (lt_add_one _),
      (homologyAlong.restrict R ball_subset_closedBall i).hom z, fun y hy => ?_⟩
    rw [homologyAlong.restrict_restrict]
    exact hz y (ball_subset_closedBall hy)
  · obtain ⟨z, hz⟩ := hμ (dist x a)
    have hxa : x ∈ closedBall a (dist x a) := mem_closedBall.2 le_rfl
    have haa : a ∈ closedBall a (dist x a) := mem_closedBall_self dist_nonneg
    have i1 := homologyAlong.isIso_restrict_closedBall_singleton R a hxa i
    have i2 := homologyAlong.isIso_restrict_closedBall_singleton R a haa i
    have b1 := bijective_smul_apply_iff
      (homologyAlong.restrict R (singleton_subset_iff.2 hxa) i).hom
      (ConcreteCategory.bijective_of_isIso _) z
    have b2 := bijective_smul_apply_iff
      (homologyAlong.restrict R (singleton_subset_iff.2 haa) i).hom
      (ConcreteCategory.bijective_of_isIso _) z
    rw [hz x hxa] at b1
    rw [hz a haa, hμa] at b2
    exact b1.2 (b2.1 h₀)

/-- **The constant family of Euclidean space.**  Euclidean space `ℝⁿ` has a locally consistent
family of free generators of its local homology modules in degree `n`. -/
theorem homologyAlong.exists_isLocallyConsistent_euclideanSpace (n : ℕ) :
    ∃ μ : ∀ x : EuclideanSpace ℝ (Fin n),
        homologyAlong R ({x} : Set (EuclideanSpace ℝ (Fin n))) n,
      (∀ x, Function.Bijective fun r : R => r • μ x) ∧ IsLocallyConsistent R n μ := by
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (mem_univ 0)
    finrank_euclideanSpace_fin
  obtain ⟨μ, -, hμ, hb⟩ := homologyAlong.exists_isLocallyConsistent_of_singleton R
    (0 : EuclideanSpace ℝ (Fin n)) n μ₀
  exact ⟨μ, hb h₀, hμ⟩

end Normed

section Chart

variable {X W : Type u} [TopologicalSpace X] [TopologicalSpace W]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology of a convex piece of a chart.**  Let `g₁ : W → X` and `g₂ : W → E` be open
embeddings, with `X` Hausdorff and `E` a real normed space: a chart of `X` in `E`.  Let `K` be a
compact convex subset of the range of `g₂` and `A = g₁(g₂⁻¹(K))` the corresponding subset of `X`.
Then for every point `w` of `W` with `g₂ w ∈ K` the restriction
`H_i(X | A; R) → H_i(X | g₁ w; R)` is an isomorphism. -/
theorem homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex [T2Space X]
    (g₁ : C(W, X)) (hg₁ : Topology.IsOpenEmbedding g₁) (g₂ : C(W, E))
    (hg₂ : Topology.IsOpenEmbedding g₂) {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hKg : K ⊆ range g₂) {w : W} (hw : g₂ w ∈ K) (i : ℕ) :
    IsIso (homologyAlong.restrict R
      (singleton_subset_iff.2 (mem_image_of_mem g₁ hw : g₁ w ∈ g₁ '' (g₂ ⁻¹' K))) i) := by
  have hcompact : IsCompact (g₂ ⁻¹' K) := (hg₂.isInducing.isCompact_preimage_iff hKg).2 hK
  have hA₁ : IsClosed (g₁ '' (g₂ ⁻¹' K)) := (hcompact.image g₁.continuous).isClosed
  have hpre : g₂ ⁻¹' K = g₁ ⁻¹' (g₁ '' (g₂ ⁻¹' K)) := (hg₁.injective.preimage_image _).symm
  have hpt : g₂ ⁻¹' {g₂ w} = g₁ ⁻¹' {g₁ w} := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, hg₁.injective.eq_iff, hg₂.injective.eq_iff]
  have hmE : MapsTo (ContinuousMap.id E) Kᶜ {g₂ w}ᶜ := fun z hz hza =>
    hz ((show z = g₂ w from hza) ▸ hw)
  have hE := relativeHomology.isIso_map_compl_of_convex R hKc hK.isBounded hw hmE i
  have hmW : MapsTo (ContinuousMap.id W) (g₂ ⁻¹' K)ᶜ (g₂ ⁻¹' {g₂ w})ᶜ := fun v hv hva =>
    hv (show g₂ v ∈ K by
      rw [show g₂ v = g₂ w from hva]
      exact hw)
  have hW := relativeHomology.isIso_map_id_compl_preimage_of_isOpenEmbedding R g₂ hg₂
    hK.isClosed isClosed_singleton hKg (singleton_subset_iff.2 hw) hmE hmW i hE
  have conv : ∀ (S S' T T' : Set W) (_ : S = S') (_ : T = T')
      (hm : MapsTo (ContinuousMap.id W) Sᶜ Tᶜ) (hm' : MapsTo (ContinuousMap.id W) S'ᶜ T'ᶜ),
      IsIso (relativeHomology.map R (ContinuousMap.id W) (subset_univ Sᶜ) (subset_univ Tᶜ)
        (mapsTo_univ _ _) hm i) →
      IsIso (relativeHomology.map R (ContinuousMap.id W) (subset_univ S'ᶜ) (subset_univ T'ᶜ)
        (mapsTo_univ _ _) hm' i) := by
    rintro _ _ _ _ rfl rfl _ _ h
    exact h
  have hy : g₁ w ∈ g₁ '' (g₂ ⁻¹' K) := mem_image_of_mem g₁ hw
  have hmX : MapsTo (ContinuousMap.id X) (g₁ '' (g₂ ⁻¹' K))ᶜ {g₁ w}ᶜ := fun z hz hzy =>
    hz ((show z = g₁ w from hzy) ▸ hy)
  have hmW' : MapsTo (ContinuousMap.id W) (g₁ ⁻¹' (g₁ '' (g₂ ⁻¹' K)))ᶜ (g₁ ⁻¹' {g₁ w})ᶜ :=
    fun v hv hvy => hv (show g₁ v ∈ g₁ '' (g₂ ⁻¹' K) by
      rw [show g₁ v = g₁ w from hvy]
      exact hy)
  exact relativeHomology.isIso_map_id_compl_of_isOpenEmbedding R g₁ hg₁ hA₁ isClosed_singleton
    (image_subset_range _ _) (singleton_subset_iff.2 hy) hmX hmW' i
    (conv _ _ _ _ hpre hpt hmW hmW' hW)

variable {M : Type u} [TopologicalSpace M] [T2Space M] [FiniteDimensional ℝ E]

/-- **Small neighbourhoods of a chart point.**  Let `x` be a point of the domain of a chart `e`
of a Hausdorff space `M` in a finite-dimensional real normed space.  Every neighbourhood `W` of
`x` contains a neighbourhood `A` of `x` such that for every point `y` of `A` the restriction
`H_i(M | A; R) → H_i(M | y; R)` is an isomorphism in every degree: the part of the chart domain
over a small closed ball about `e x`. -/
theorem homologyAlong.exists_mem_nhds_subset_isIso_restrict (e : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ e.source) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ A ∈ 𝓝 x, A ⊆ W ∧ ∀ (y : M) (hy : y ∈ A) (i : ℕ),
      IsIso (homologyAlong.restrict R (singleton_subset_iff.2 hy) i) := by
  -- a closed ball inside the image of the part of the chart domain in `W`
  have hO : IsOpen (e.source ∩ interior W) := e.open_source.inter isOpen_interior
  have hxO : x ∈ e.source ∩ interior W := ⟨hx, mem_interior_iff_mem_nhds.2 hW⟩
  have hOe : IsOpen (e '' (e.source ∩ interior W)) :=
    e.isOpen_image_of_subset_source hO inter_subset_left
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hOe.mem_nhds (mem_image_of_mem e hxO))
  let g₁ : C(e.source, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g₂ : C(e.source, E) := ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hg₁ : Topology.IsOpenEmbedding g₁ := e.open_source.isOpenEmbedding_subtypeVal
  have hg₂ : Topology.IsOpenEmbedding g₂ := e.isOpenEmbedding_restrict
  have hKg : closedBall (e x) ε ⊆ range g₂ := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hball hp
    exact ⟨⟨y, hy.1⟩, rfl⟩
  refine ⟨g₁ '' (g₂ ⁻¹' closedBall (e x) ε), ?_, ?_, ?_⟩
  · refine Filter.mem_of_superset ((e.isOpen_inter_preimage isOpen_ball).mem_nhds
      (⟨hx, mem_ball_self hε⟩ : x ∈ e.source ∩ e ⁻¹' ball (e x) ε)) ?_
    rintro y ⟨hy, hyb⟩
    exact ⟨⟨y, hy⟩, ball_subset_closedBall hyb, rfl⟩
  · rintro _ ⟨⟨y, hy⟩, hyK, rfl⟩
    obtain ⟨y', hy', hyy'⟩ := hball hyK
    have : y' = y := e.injOn hy'.1 hy hyy'
    exact interior_subset (this ▸ hy'.2)
  · rintro _ ⟨v, hv, rfl⟩ i
    exact homologyAlong.isIso_restrict_singleton_of_isOpenEmbedding_of_convex R g₁ hg₁ g₂ hg₂
      (isCompact_closedBall _ _) (convex_closedBall _ _) hKg hv i

/-- **Local constancy of restrictions.**  Let `x` be a point of a chart domain of a Hausdorff
space `M`, and let `z₁`, `z₂` be classes of `H_i(M | U₁; R)` and `H_i(M | U₂; R)` for two
neighbourhoods `U₁`, `U₂` of `x`.  For every point `y` near `x`, the restrictions of `z₁` and
`z₂` at `y` are equal exactly when their restrictions at `x` are equal. -/
theorem homologyAlong.eventually_restrict_eq_iff (e : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ e.source) {U₁ U₂ : Set M} (h₁ : U₁ ∈ 𝓝 x) (h₂ : U₂ ∈ 𝓝 x) {i : ℕ}
    (z₁ : homologyAlong R U₁ i) (z₂ : homologyAlong R U₂ i) :
    ∀ᶠ y in 𝓝 x, ∀ (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy₁) i).hom z₁ =
          (homologyAlong.restrict R (singleton_subset_iff.2 hy₂) i).hom z₂ ↔
        (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds h₁)) i).hom z₁ =
          (homologyAlong.restrict R (singleton_subset_iff.2 (mem_of_mem_nhds h₂)) i).hom z₂ := by
  obtain ⟨A, hA, hAW, hiso⟩ := homologyAlong.exists_mem_nhds_subset_isIso_restrict R e hx
    (Filter.inter_mem h₁ h₂)
  have key : ∀ (y : M) (hy : y ∈ A) (hy₁ : y ∈ U₁) (hy₂ : y ∈ U₂),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy₁) i).hom z₁ =
          (homologyAlong.restrict R (singleton_subset_iff.2 hy₂) i).hom z₂ ↔
        (homologyAlong.restrict R (hAW.trans inter_subset_left) i).hom z₁ =
          (homologyAlong.restrict R (hAW.trans inter_subset_right) i).hom z₂ := by
    intro y hy hy₁ hy₂
    have := hiso y hy i
    have hinj : Function.Injective (homologyAlong.restrict R (singleton_subset_iff.2 hy) i).hom :=
      (ConcreteCategory.bijective_of_isIso _).1
    rw [← hinj.eq_iff, homologyAlong.restrict_restrict, homologyAlong.restrict_restrict]
  filter_upwards [hA] with y hy hy₁ hy₂
  rw [key y hy hy₁ hy₂, key x (mem_of_mem_nhds hA) (mem_of_mem_nhds h₁) (mem_of_mem_nhds h₂)]

variable {R}

/-- **Uniqueness of a locally consistent family on a connected manifold.**  On a connected
Hausdorff space in which every point lies in the domain of a chart with values in a
finite-dimensional real normed space, two locally consistent families of local homology classes
which agree at one point agree at every point. -/
theorem IsLocallyConsistent.eq_of_eq [PreconnectedSpace M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source) {i : ℕ}
    {μ ν : ∀ x : M, homologyAlong R ({x} : Set M) i} (hμ : IsLocallyConsistent R i μ)
    (hν : IsLocallyConsistent R i ν) {x₀ : M} (h : μ x₀ = ν x₀) (x : M) : μ x = ν x := by
  have hloc : ∀ y : M, ∀ᶠ y' in 𝓝 y, (μ y' = ν y' ↔ μ y = ν y) := by
    intro y
    obtain ⟨e, he⟩ := hchart y
    obtain ⟨U₁, hU₁, hy₁, z₁, hz₁⟩ := hμ y
    obtain ⟨U₂, hU₂, hy₂, z₂, hz₂⟩ := hν y
    filter_upwards [homologyAlong.eventually_restrict_eq_iff R e he (hU₁.mem_nhds hy₁)
      (hU₂.mem_nhds hy₂) z₁ z₂, hU₁.mem_nhds hy₁, hU₂.mem_nhds hy₂] with y' hy' h1 h2
    rw [← hz₁ y' h1, ← hz₂ y' h2, ← hz₁ y hy₁, ← hz₂ y hy₂]
    exact hy' h1 h2
  have hopen : IsOpen {y | μ y = ν y} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y] with y' hy'
    exact hy'.2 hy
  have hclosed : IsClosed {y | μ y = ν y} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hloc y] with y' hy'
    exact fun h' => hy (hy'.1 h')
  have huniv : {y | μ y = ν y} = univ :=
    (isClopen_iff.1 ⟨hclosed, hopen⟩).resolve_left (Set.Nonempty.ne_empty ⟨x₀, h⟩)
  have hmem : x ∈ {y | μ y = ν y} := huniv ▸ mem_univ x
  exact hmem

end Chart

end AlgebraicTopology
