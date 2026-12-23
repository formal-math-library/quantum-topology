/-
The first Betti number of a three-manifold with a handle.
-/
import Canon.Lemmas.Manifold.FrameHodge.Betti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Gluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.FillingBetti
import Canon.Lemmas.FurtherProofs.PropertyP.Count.BallPartition
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.BruschlinskySurgery

/-!
# The first Betti number of a manifold with a handle

A handle on a closed three-manifold raises the first Betti number by one.  The proof counts classes
of maps to the circle.

## Main definition

* `Supplements.Handle.rest b`: the manifold without the two balls.

## Main results

* `Supplements.nonempty_addEquiv_H1`: the classes of maps to the circle are the homomorphisms from
  the first homology to the integers.
* `Supplements.Handle.finrank_H1`: a handle adds one class.
-/

open AlgebraicTopology Bruschlinsky Function Manifold Metric Module Set SingularHomology Topology
open FurtherProofs.InstantonKnot.Handle (IsHandle outside)
open scoped ContDiff

noncomputable section

namespace Supplements

/-- **The classes of maps to the circle** on a closed manifold are the homomorphisms from the first
homology to the integers. -/
theorem nonempty_addEquiv_H1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] : Nonempty (H1 M ≃+ (integralH1 M →+ ℤ)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have huniq {F : M → ℂ} {α β : integralH1 M →+ ℤ} (h : IsWindingHom F α)
      (h' : IsWindingHom F β) : α = β := by
    refine sub_eq_zero.1 ((isWindingHom_div h h').eq_zero_of_forall_eq fun x y => ?_)
    have h1 (x) : F x ≠ 0 := norm_ne_zero_iff.1 (by rw [h.2.1]; exact one_ne_zero)
    rw [div_self (h1 x), div_self (h1 y)]
  choose α hα using fun u : C(M, Circle) => exists_isWindingHom (F := fun x => (u x : ℂ))
    (by fun_prop) fun x => Circle.norm_coe _
  let f : Additive C(M, Circle) →+ (integralH1 M →+ ℤ) :=
    AddMonoidHom.mk' (fun u => α u.toMul) fun u v => huniq (hα _) (isWindingHom_mul (hα _) (hα _))
  have hs : Surjective f := fun β => by
    obtain ⟨F, hF, hFβ⟩ := exists_contMDiff_isWindingHom I β
    exact ⟨Additive.ofMul ⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (hFβ.2.1 x)⟩,
      hFβ.1.subtype_mk _⟩, huniq (hα _) hFβ⟩
  have hk : f.ker = (nullSubgroup M).toAddSubgroup := by
    ext u
    constructor
    · intro (hu : α u.toMul = 0)
      obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_zero (hu ▸ hα u.toMul)
      refine ⟨(2 * Real.pi) • g, fun x => Circle.ext ?_⟩
      rw [hg, Circle.coe_exp]
      simp
    · rintro ⟨g, hg⟩
      refine huniq (hα u.toMul) ?_
      convert FrameHodge.isWindingHom_turn (f := fun x => g x / (2 * Real.pi)) (by fun_prop)
        using 2 with x
      rw [hg, Circle.coe_exp, CircleLattice.turn]
      congr 1
      push_cast
      field_simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)⟩

/-- Maps from the sphere to the circle have logarithms. -/
theorem isNull_sphere (u : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle)) : IsNull u := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨x⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  exact isNull_of_loopDegree_eq_one x (MonoidHom.ext fun γ => by
    rw [Subsingleton.elim γ 1, map_one, map_one])

namespace Handle

variable {Y K : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  {b : Bool → EuclideanSpace ℝ (Fin 3) → Y} {q : Y → K} {x y : Y} {s s' : Bool}
  {z z' : EuclideanSpace ℝ (Fin 3)}

/-- The outside of the two open unit balls. -/
def rest (b : Bool → EuclideanSpace ℝ (Fin 3) → Y) : Set Y := (⋃ s, b s '' ball 0 1)ᶜ

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem rest_subset (b : Bool → EuclideanSpace ℝ (Fin 3) → Y) : rest b ⊆ outside b :=
  compl_subset_compl.2 (iUnion_mono fun _ => image_mono (closedBall_subset_ball (by norm_num)))

theorem eq_of_chart_eq (h : IsHandle b q) (hz : b s z = b s' z') : s = s' ∧ z = z' := by
  have h1 : s = s' := by
    by_contra hs
    obtain rfl := Bool.eq_not_iff.2 hs
    have h2 := h.disjoint
    cases s'
    · exact disjoint_left.1 h2 (hz ▸ mem_range_self z') (mem_range_self z)
    · exact disjoint_left.1 h2 (mem_range_self z) (hz ▸ mem_range_self z')
  subst h1
  exact ⟨rfl, (h.isOpenEmbedding s).injective hz⟩

theorem chart_mem_rest_iff (h : IsHandle b q) : b s z ∈ rest b ↔ 1 ≤ ‖z‖ := by
  refine ⟨fun h1 => not_lt.1 fun h2 => h1 (mem_iUnion.2 ⟨s, z, mem_ball_zero_iff.2 h2, rfl⟩),
    fun h1 h2 => ?_⟩
  obtain ⟨s', z', hz', h2⟩ := mem_iUnion.1 h2
  rw [(eq_of_chart_eq h h2).2, mem_ball_zero_iff] at hz'
  exact h1.not_gt hz'

theorem isClosed_rest (h : IsHandle b q) : IsClosed (rest b) :=
  (isOpen_iUnion fun s => (h.isOpenEmbedding s).isOpenMap _ isOpen_ball).isClosed_compl

/-- The outside of the balls is connected. -/
theorem isPreconnected_rest [T2Space Y] [PreconnectedSpace Y] (h : IsHandle b q) :
    IsPreconnected (rest b) := by
  let i (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : Y := b s ((2 : ℝ) • z)
  have h1 : IsPreconnected (⋃ s, i s '' closedBall 0 (1 / 2))ᶜ := by
    refine FurtherProofs.PropertyP.isPreconnected_compl_iUnion_image_closedBall ?_
      (fun s => (h.isOpenEmbedding s).comp (Homeomorph.smulOfNeZero (2 : ℝ)
        two_ne_zero).isOpenEmbedding) (fun s s' hs => disjoint_left.2 ?_) (by norm_num)
        (by norm_num)
    · rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    · rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz⟩
      exact hs (eq_of_chart_eq h hz).1.symm
  have h2 (s) (z : EuclideanSpace ℝ (Fin 3)) :
      b s z ∈ ⋃ s, i s '' closedBall 0 (1 / 2) ↔ ‖z‖ ≤ 1 := by
    constructor
    · intro h2
      obtain ⟨s', w, hw, h3⟩ := mem_iUnion.1 h2
      rw [← (eq_of_chart_eq h h3).2, norm_smul, Real.norm_two]
      linarith [mem_closedBall_zero_iff.1 hw]
    · intro hz
      refine mem_iUnion.2 ⟨s, (2 : ℝ)⁻¹ • z, ?_, congrArg (b s) (smul_inv_smul₀ two_ne_zero z)⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_two]
      linarith
  refine h1.subset_closure (compl_subset_compl.2 (iUnion_subset fun s => ?_)) fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (h2 s z).2 (mem_ball_zero_iff.1 hz).le
  · by_cases hx' : x ∈ ⋃ s, i s '' closedBall 0 (1 / 2)
    · obtain ⟨s, z, -, rfl⟩ := mem_iUnion.1 hx'
      have hz := (chart_mem_rest_iff h).1 hx
      have h3 : Filter.Tendsto (fun r : ℝ => b s (r • (2 : ℝ) • z)) (𝓝[>] 1)
          (𝓝 (b s ((2 : ℝ) • z))) := by
        refine ((h.isOpenEmbedding s).continuous.tendsto' _ _ rfl).comp
          (Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds)
        exact (continuous_id.smul continuous_const).tendsto' _ _ (one_smul ℝ _)
      refine mem_closure_of_tendsto h3 (eventually_mem_nhdsWithin.mono fun r (hr : 1 < r) h4 => ?_)
      rw [h2, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hr.le)] at h4
      nlinarith
    · exact subset_closure hx'

theorem norm_inversion (z : EuclideanSpace ℝ (Fin 3)) :
    ‖EuclideanGeometry.inversion 0 1 z‖ = ‖z‖⁻¹ := by
  rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right, one_pow, one_div]

/-- The handle is covered by the outside of the unit balls. -/
theorem image_rest (h : IsHandle b q) : q '' rest b = univ := by
  refine eq_univ_of_forall fun k => ?_
  obtain ⟨x, hx, rfl⟩ := h.image_outside.ge (mem_univ k)
  by_cases h1 : x ∈ rest b
  · exact mem_image_of_mem q h1
  · obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 h1)
    rw [mem_ball_zero_iff] at hz
    have h2 : 1 / 2 < ‖z‖ := not_le.1 fun h2 =>
      hx (mem_iUnion.2 ⟨s, z, mem_closedBall_zero_iff.2 h2, rfl⟩)
    have h3 : b (!s) (EuclideanGeometry.inversion 0 1 z) ∈ rest b := by
      rw [chart_mem_rest_iff h, norm_inversion]
      exact (one_le_inv₀ (by linarith)).2 hz.le
    exact ⟨_, h3, ((h.eq_iff _ hx _ (rest_subset b h3)).2
      (.inr ⟨s, z, ⟨h2, by linarith⟩, rfl, rfl⟩)).symm⟩

/-- Only points of the two spheres are identified. -/
theorem eq_iff (h : IsHandle b q) (hx : x ∈ rest b) (hy : y ∈ rest b) :
    q x = q y ↔ x = y ∨ ∃ s z, ‖z‖ = 1 ∧ x = b s z ∧ y = b (!s) z := by
  rw [h.eq_iff _ (rest_subset b hx) _ (rest_subset b hy)]
  refine or_congr_right (exists_congr fun s => exists_congr fun z => ?_)
  constructor
  · rintro ⟨hz, rfl, rfl⟩
    rw [chart_mem_rest_iff h] at hx
    rw [chart_mem_rest_iff h, norm_inversion, one_le_inv₀ (by linarith)] at hy
    have h1 := hy.antisymm hx
    exact ⟨h1, rfl, by rw [EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 h1)]⟩
  · rintro ⟨hz, rfl, rfl⟩
    exact ⟨by rw [hz]; norm_num, rfl,
      by rw [EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hz)]⟩

/-- The two spheres. -/
def foot (h : IsHandle b q) (s : Bool) : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, rest b) :=
  ⟨fun z => ⟨b s z, (chart_mem_rest_iff h).2 (mem_sphere_zero_iff_norm.1 z.2).ge⟩,
    ((h.isOpenEmbedding s).continuous.comp continuous_subtype_val).subtype_mk _⟩

section Compact

variable [T2Space Y] [CompactSpace Y]

/-- Functions on the two spheres extend. -/
theorem exists_extension (h : IsHandle b q)
    (g : Bool → C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ)) :
    ∃ G : C(rest b, ℝ), ∀ s z, G (foot h s z) = g s z := by
  have := isCompact_iff_compactSpace.1 (isClosed_rest h).isCompact
  have h1 : IsClosedEmbedding fun p : Bool × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      foot h p.1 p.2 := by
    refine Continuous.isClosedEmbedding
      (continuous_prod_of_discrete_left.2 fun s => (foot h s).continuous) fun p p' hp => ?_
    obtain ⟨h1, h2⟩ := eq_of_chart_eq h (congrArg Subtype.val hp)
    exact Prod.ext h1 (Subtype.ext h2)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' h1
    ⟨fun p => g p.1 p.2, continuous_prod_of_discrete_left.2 fun s => (g s).continuous⟩
  exact ⟨G, fun s z => congrFun hG (s, z)⟩

variable [T2Space K]

/-- The quotient map. -/
def glue (h : IsHandle b q) : C(rest b, K) :=
  ⟨fun x => q x, continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := q)
    (h.isLocalDiffeomorphOn ⟨x, rest_subset b x.2⟩).contMDiffAt.continuousAt
      continuousAt_subtype_val⟩

omit [T2Space Y] [CompactSpace Y] [T2Space K] in
theorem glue_surjective (h : IsHandle b q) : Surjective (glue h) := fun k => by
  obtain ⟨x, hx, rfl⟩ := (image_rest h).ge (mem_univ k)
  exact ⟨⟨x, hx⟩, rfl⟩

omit [T2Space Y] [CompactSpace Y] [T2Space K] in
theorem glue_foot (h : IsHandle b q) (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    glue h (foot h true z) = glue h (foot h false z) :=
  (eq_iff h (foot h true z).2 (foot h false z).2).2
    (.inr ⟨true, z, mem_sphere_zero_iff_norm.1 z.2, rfl, rfl⟩)

omit [T2Space Y] in
/-- Maps which agree on the two spheres come from the manifold with the handle. -/
theorem exists_lift {Z : Type*} [TopologicalSpace Z] (h : IsHandle b q) {G : C(rest b, Z)}
    (hG : ∀ z, G (foot h true z) = G (foot h false z)) :
    ∃ G' : C(K, Z), ∀ x, G' (glue h x) = G x := by
  have := isCompact_iff_compactSpace.1 (isClosed_rest h).isCompact
  have h1 : IsQuotientMap (glue h) :=
    (glue h).continuous.isClosedMap.isQuotientMap (glue h).continuous (glue_surjective h)
  have h2 : FactorsThrough G (glue h) := fun x y hxy => by
    obtain h2 | ⟨s, z, hz, hx, hy⟩ := (eq_iff h x.2 y.2).1 hxy
    · rw [Subtype.ext h2]
    · let z' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      rw [show x = foot h s z' from Subtype.ext hx, show y = foot h (!s) z' from Subtype.ext hy]
      cases s
      exacts [(hG z').symm, hG z']
  exact ⟨h1.lift G h2, fun x => DFunLike.congr_fun (h1.lift_comp G h2) x⟩

omit [T2Space K] in
/-- Restriction to the outside of the balls keeps the classes of maps to the circle. -/
theorem bijective_pullback (h : IsHandle b q) : Bijective
    (pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(rest b, Y))) := by
  have hP : IsCompact (rest b) := (isClosed_rest h).isCompact
  have hD (s) : IsCompact (b s '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (h.isOpenEmbedding s).continuous
  have hS (s) : IsCompact (b s '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (h.isOpenEmbedding s).continuous
  have hDP (s) : b s '' closedBall 0 1 ∩ rest b = b s '' sphere 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).antisymm
        ((chart_mem_rest_iff h).1 hx)), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz, rfl⟩,
        (chart_mem_rest_iff h).2 (mem_sphere_zero_iff_norm.1 hz).ge⟩
  have hdisj : Disjoint (range (b true)) (range (b false)) := h.disjoint.symm
  have hcov : univ ⊆ rest b ∪ (b true '' closedBall 0 1 ∪ b false '' closedBall 0 1) :=
    fun x _ => by
      by_cases hx : x ∈ rest b
      · exact .inl hx
      · obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
        cases s
        exacts [.inr (.inr ⟨z, ball_subset_closedBall hz, rfl⟩),
          .inr (.inl ⟨z, ball_subset_closedBall hz, rfl⟩)]
  have hnull {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ u : C(S, Circle), IsNull u) (s)
      (u : C(b s '' S, Circle)) : IsNull u := by
    let e := (h.isOpenEmbedding s).isEmbedding.homeomorphImage S
    have h1 : (u.comp e).comp (e.symm : C(b s '' S, S)) = u :=
      ContinuousMap.ext fun y => congrArg u (e.apply_symm_apply y)
    exact h1 ▸ (hS (u.comp e)).comp _
  have hball (u : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, Circle)) : IsNull u := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      (nonempty_closedBall.2 zero_le_one)
    exact isNull_of_contractibleSpace u
  have hconn (s) : IsPreconnected (b s '' closedBall 0 1 ∩ rest b) := by
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    rw [hDP]
    exact (isPreconnected_iff_preconnectedSpace.2 inferInstance).image _
      (h.isOpenEmbedding s).continuous.continuousOn
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨u, rfl⟩ := cls_surjective a
    rw [pullback_cls, cls_eq_zero_iff] at ha
    have h1 := isNull_of_isNull_inter_of_caps hP isCompact_univ (hD true) (hD false) hcov
      (subset_univ _) (hdisj.mono (image_subset_range _ _) (image_subset_range _ _))
      (hnull hball true) (hnull hball false) (hconn true) (hconn false)
      (u.comp ⟨Subtype.val, continuous_subtype_val⟩)
      (ha.comp ⟨inclusion inter_subset_left, continuous_inclusion _⟩)
    exact cls_eq_zero_iff.2 (h1.comp ⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩)
  · intro a
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨v, hv⟩ := exists_eq_of_surgery isCompact_univ hP ((hD true).union (hD false))
      (hS true) (hS false) hcov (union_subset ((hDP true).ge.trans inter_subset_right)
        ((hDP false).ge.trans inter_subset_right)) (by rw [union_inter_distrib_right, hDP, hDP])
      (hdisj.mono (image_subset_range _ _) (image_subset_range _ _)) (hnull isNull_sphere true)
      (hnull isNull_sphere false) u
    exact ⟨cls (v.comp ⟨fun y => ⟨y, trivial⟩, continuous_id.subtype_mk _⟩),
      congrArg cls (ContinuousMap.ext fun x => hv x trivial x.2)⟩

/-- A function with values in the periods is constant. -/
theorem exists_eq_mul_two_pi {X : Type*} [TopologicalSpace X] [ConnectedSpace X] (F : C(X, ℝ))
    (hF : ∀ x, Circle.exp (F x) = 1) : ∃ n : ℤ, ∀ x, F x = n * (2 * Real.pi) := by
  obtain ⟨g, hg, hFg⟩ := exists_isLocallyConstant_of_exp_eq_one F hF
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  exact ⟨g x₀, fun x => by rw [hFg, hg.apply_eq_of_preconnectedSpace x x₀]⟩

variable [ConnectedSpace Y]

/-- **A handle adds one class of maps to the circle.** -/
theorem finrank_H1 (h : IsHandle b q) [Module.Finite ℤ (H1 Y)] :
    finrank ℤ (H1 K) = finrank ℤ (H1 Y) + 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have : ConnectedSpace (rest b) := isConnected_iff_connectedSpace.1
    ⟨⟨_, (foot h true z₀).2⟩, isPreconnected_rest h⟩
  let e := LinearEquiv.ofBijective _ (bijective_pullback h)
  have := Module.Finite.equiv e
  obtain ⟨F, hF⟩ := exists_extension h fun s => .const _ (if s then 2 * Real.pi else 0)
  obtain ⟨t, ht⟩ := exists_lift h (G := Circle.exp.comp F) fun z => by simp [hF]
  have ht0 : pullback (glue h) (cls t) = 0 := cls_eq_zero_iff.2 ⟨F, ht⟩
  have hker : LinearMap.ker (pullback (glue h)) = ℤ ∙ cls t := by
    refine le_antisymm (fun a ha => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ht0)
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨G, hG⟩ := cls_eq_zero_iff.1 ha
    replace hG (x) : u (glue h x) = Circle.exp (G x) := hG x
    obtain ⟨n, hn⟩ := exists_eq_mul_two_pi (G.comp (foot h true) - G.comp (foot h false))
      fun z => by
        show Circle.exp (G (foot h true z) - G (foot h false z)) = 1
        rw [Circle.exp_sub, ← hG, ← hG, glue_foot, div_self']
    obtain ⟨G', hG'⟩ := exists_lift h (G := G - n • F) fun z => by
      have h1 : G (foot h true z) - G (foot h false z) = n * (2 * Real.pi) := hn z
      simp [hF]
      linarith
    refine Submodule.mem_span_singleton.2 ⟨n, ?_⟩
    rw [← cls_zsmul]
    refine (cls_eq_cls_iff.2 ⟨G', fun k => ?_⟩).symm
    obtain ⟨x, rfl⟩ := glue_surjective h k
    rw [hG', ContinuousMap.div_apply, hG, ContinuousMap.zpow_apply, ht]
    simp [Circle.exp_sub]
  have hsurj : Surjective (pullback (glue h)) := fun a => by
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨g, hg⟩ := isNull_sphere (u.comp (foot h true) / u.comp (foot h false))
    obtain ⟨G, hG⟩ := exists_extension h fun s => if s then g else 0
    obtain ⟨v, hv⟩ := exists_lift h (G := u / Circle.exp.comp G) fun z => by
      have h1 : u (foot h true z) / u (foot h false z) = Circle.exp (g z) := hg z
      simp [hG, ← h1]
    refine ⟨cls v, ?_⟩
    have h1 : v.comp (glue h) = u / Circle.exp.comp G := ContinuousMap.ext hv
    rw [pullback_cls, h1, cls_div, cls_eq_zero_iff (u := Circle.exp.comp G).2 ⟨G, fun _ => rfl⟩,
      sub_zero]
  have h0 (k : ℤ) (hk : k • cls t = 0) : k = 0 := by
    rw [← cls_zsmul, cls_eq_zero_iff] at hk
    obtain ⟨G, hG⟩ := hk
    obtain ⟨n, hn⟩ := exists_eq_mul_two_pi (k • F - G.comp (glue h)) fun x => by
      have h1 : t (glue h x) ^ k = Circle.exp (G (glue h x)) := hG _
      rw [ht] at h1
      simp [Circle.exp_sub, ← h1]
    have h1 := (hn (foot h true z₀)).trans (hn (foot h false z₀)).symm
    simp [hF, glue_foot] at h1
    exact h1
  rw [← FurtherProofs.InstantonKnot.finrank_add_finrank_span hsurj hker, e.finrank_eq,
    FurtherProofs.InstantonKnot.finrank_span_eq_one h0]

end Compact

end Handle

end Supplements
