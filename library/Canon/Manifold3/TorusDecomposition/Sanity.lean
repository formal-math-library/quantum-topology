/-
Tests for incompressible tori and torus decompositions.
-/
import Canon.Manifold3.TorusDecomposition
import Canon.Manifold3.Atoroidal.Sanity
import Canon.Manifold3.CutAlong.Sanity
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold.Models.ClosedBall
import Canon.Manifold3.SeifertFibred.Sanity
import Canon.Lemmas.Manifold.PointTubularMaps
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.CreasedTorus
import Canon.Lemmas.Manifold3.TorusDecompositionBall
import Canon.Lemmas.Manifold3.TorusDecompositionCut
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests for incompressible tori and torus decompositions

Examples.  A coordinate torus of the three-torus is an incompressible torus, and alone it is a
torus decomposition: it cuts the three-torus into a thickened torus.  The empty family is a torus
decomposition of the thickened torus.  The fibre torus is a torus decomposition of the torus bundle
of a reflection, which needs one.  Non-examples.  No torus of a simply connected manifold is
incompressible, nor is a point or a creased torus.  A boundary torus of the thickened torus is
incompressible, but it is no torus decomposition.  The closed ball needs no torus, its piece being
atoroidal and not Seifert fibred, and the pieces do not depend on the cut.  The empty family is no
torus decomposition of the torus bundle of a reflection, which is neither Seifert fibred nor
atoroidal, nor of a torus next to a plane, one component being bad.  An infinite family of levels
is never a torus decomposition.
-/

namespace Manifold3.TorusDecompositionSanity

open Set Topology Manifold
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- The chart at a point of the circle sends it to the origin. -/
theorem chartAt_circle_self (z : Circle) : chartAt (EuclideanSpace ℝ (Fin 1)) z z = 0 :=
  Manifold.PointTubularMaps.stereographic'_neg_self (n := 1) z

/-- A coordinate torus of the three-torus. -/
def coordinateTorus : Set ((Circle × Circle) × Circle) := {p | p.2 = 1}

/-- The model of the three-torus. -/
noncomputable abbrev threeTorusModel :=
  ((𝓡 1).prod (𝓡 1)).prod (𝓡 1)

/-- A coordinate slice of the three-torus is a smooth embedding. -/
theorem isSmoothEmbedding_slice (z : Circle) :
    Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) threeTorusModel ∞
      (fun x : Circle × Circle => (x, z)) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x =>
    Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
      (ContinuousLinearEquiv.refl ℝ _) (chartAt _ x) (chartAt _ (x, z)) (mem_chart_source _ _)
      (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas _) ?_, isEmbedding_prodMkLeft z⟩
  intro u hu
  exact Prod.ext (((chartAt _ x).extend ((𝓡 1).prod (𝓡 1))).right_inv hu) (chartAt_circle_self z)

/-- Example: a coordinate torus of the three-torus is an incompressible torus. -/
theorem isIncompressibleTorus_coordinateTorus :
    IsIncompressibleTorus threeTorusModel coordinateTorus := by
  refine ⟨⟨fun x => (x, 1), isSmoothEmbedding_slice 1, ?_⟩, ?_⟩
  · ext ⟨x, z⟩
    simp [coordinateTorus, eq_comm]
  · exact isPi1Injective_of_retraction (fun p => (p.1, 1)) (by fun_prop) (fun _ => rfl)
      fun p hp => Prod.ext rfl (Eq.symm hp)

/-- An open arc around `1`, as the image of the line. -/
noncomputable def arc (t : ℝ) : Circle := Circle.exp (Real.arctan t)

/-- The closed arc left on removing the middle part of the open arc. -/
noncomputable def closedArc (s : unitInterval) : Circle :=
  Circle.exp (Real.pi / 4 + s * (3 * Real.pi / 2))

/-- The closed arc and the removed open arc fill the circle and are disjoint. -/
theorem range_closedArc : range closedArc = (arc '' Ioo (-1 : ℝ) 1)ᶜ := by
  have hpi := Real.pi_pos
  have harc : arc '' Ioo (-1 : ℝ) 1 = Circle.exp '' Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
    ext z
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨Real.arctan t, ⟨?_, ?_⟩, rfl⟩
      · rw [← Real.arctan_one, ← Real.arctan_neg]
        exact Real.arctan_strictMono h1
      · rw [← Real.arctan_one]
        exact Real.arctan_strictMono h2
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      refine ⟨Real.tan a, ⟨?_, ?_⟩, by rw [arc, Real.arctan_tan (by linarith) (by linarith)]⟩
      · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h1
      · rw [← Real.tan_pi_div_four]
        exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) h2
  rw [harc]
  ext z
  constructor
  · rintro ⟨s, rfl⟩ ⟨a, ⟨h1, h2⟩, ha⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ha
    have hs0 := s.2.1
    have hs1 := s.2.2
    rcases le_or_gt 0 n with h | h
    · have h' : (0 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg h' hpi.le]
    · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right h' hpi.le]
  · intro hz
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = z := ⟨_, Circle.exp_arg z⟩
    obtain ⟨a, ha, hab⟩ := Circle.periodic_exp.exists_mem_Ioc (a := -(Real.pi / 4))
      Real.two_pi_pos b
    have h1 : Real.pi / 4 ≤ a := by
      by_contra hlt
      exact hz ⟨a, ⟨ha.1, not_le.1 hlt⟩, hab.symm⟩
    refine ⟨⟨(a - Real.pi / 4) / (3 * Real.pi / 2), ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith [ha.2]
    · rw [hab, closedArc]
      congr 1
      field_simp
      ring

/-- The cut three-torus is a copy of the thickened torus. -/
theorem nonempty_homeomorph_cut :
    Nonempty ((Circle × Circle) × unitInterval ≃ₜ
      (((univ : Set (Circle × Circle)) ×ˢ (arc '' Ioo (-1 : ℝ) 1))ᶜ : Set _)) := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective closedArc := by
    intro s s' h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have h1 := s.2.1
    have h2 := s.2.2
    have h3 := s'.2.1
    have h4 := s'.2.2
    have hn0 : n = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_right h' hpi.le]
      · have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith [mul_le_mul_of_nonneg_right h' hpi.le]
    subst hn0
    apply Subtype.ext
    push_cast at hn
    nlinarith
  have hc : Continuous closedArc := by
    unfold closedArc
    fun_prop
  have hrange : range (Prod.map (id : Circle × Circle → _) closedArc) =
      ((univ : Set (Circle × Circle)) ×ˢ (arc '' Ioo (-1 : ℝ) 1))ᶜ := by
    rw [range_prodMap, range_id, range_closedArc]
    ext ⟨x, z⟩
    simp
  exact ⟨((IsEmbedding.id.prodMap (hc.isClosedEmbedding hinj).isEmbedding).toHomeomorph).trans
    (Homeomorph.setCongr hrange)⟩

/-- Example: a single coordinate torus is a torus decomposition of the three-torus. -/
theorem isTorusDecomposition_coordinateTorus :
    IsTorusDecomposition threeTorusModel ({coordinateTorus} : Set (Set _)) := by
  have harc : IsOpenEmbedding arc := TorusSlice.isOpenEmbedding_circle_exp_arctan
  have hcut := CutAlongSanity.isCutAlong_level (F := Circle × Circle) arc harc
  have hlevel : {p : (Circle × Circle) × Circle | p.2 = arc 0} = coordinateTorus := by
    simp [coordinateTorus, arc]
  rw [hlevel] at hcut
  refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun T hT => hT ▸ isIncompressibleTorus_coordinateTorus,
    (((univ : Set (Circle × Circle)) ×ˢ (arc '' Ioo (-1 : ℝ) 1))ᶜ : Set _), ?_,
    fun x hx => Or.inr ?_⟩
  · rw [sUnion_singleton]
    exact hcut
  · obtain ⟨e⟩ := nonempty_homeomorph_cut
    have hconn : IsPreconnected
        ((((univ : Set (Circle × Circle)) ×ˢ (arc '' Ioo (-1 : ℝ) 1))ᶜ : Set _)) := by
      have := isPreconnected_range (continuous_subtype_val.comp e.continuous)
      rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe] at this
    rw [hconn.connectedComponentIn hx]
    exact AtoroidalSanity.isAtoroidal_of_homeomorph e AtoroidalSanity.isAtoroidal_thickened

/-- The empty family is a torus decomposition of a connected manifold exactly when the manifold
is Seifert fibred or atoroidal. -/
theorem isTorusDecomposition_empty_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [ConnectedSpace M] :
    IsTorusDecomposition I (∅ : Set (Set M)) ↔ Nonempty (SeifertFibration M) ∨ IsAtoroidal M := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have huniv : connectedComponentIn (univ : Set M) x = univ :=
    isPreconnected_univ.connectedComponentIn (mem_univ x)
  constructor
  · rintro ⟨-, -, -, X, hX, h⟩
    rw [sUnion_empty, CutAlongSanity.isCutAlong_empty_iff] at hX
    subst hX
    have hx := h x (mem_univ x)
    rw [huniv] at hx
    exact hx.imp (fun ⟨S⟩ => ⟨S.map (Homeomorph.Set.univ M)⟩)
      (AtoroidalSanity.isAtoroidal_of_homeomorph (Homeomorph.Set.univ M))
  · intro h
    refine ⟨finite_empty, pairwiseDisjoint_empty, fun T hT => absurd hT (notMem_empty T), univ,
      ?_, fun y _ => ?_⟩
    · rw [sUnion_empty, CutAlongSanity.isCutAlong_empty_iff]
    · rw [isPreconnected_univ.connectedComponentIn (mem_univ y)]
      exact h.imp (fun ⟨S⟩ => ⟨S.map (Homeomorph.Set.univ M).symm⟩)
        (AtoroidalSanity.isAtoroidal_of_homeomorph (Homeomorph.Set.univ M).symm)

/-- Example: the thickened torus needs no torus. -/
theorem isTorusDecomposition_empty_thickened :
    IsTorusDecomposition (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      (∅ : Set (Set ((Circle × Circle) × unitInterval))) :=
  (isTorusDecomposition_empty_iff _).2 (Or.inr AtoroidalSanity.isAtoroidal_thickened)

/-- Example: the closed ball needs no torus, its piece being atoroidal. -/
theorem isTorusDecomposition_empty_ball :
    IsTorusDecomposition (𝓡∂ 3) (∅ : Set (Set (Manifold.ClosedBall 3))) :=
  @isTorusDecomposition_empty_of_ball (Manifold.ClosedBall 3) _ (Homeomorph.refl _) _ _ _ _ _
    (𝓡∂ 3) Manifold.ClosedBall.instChartedSpace

/-- A single point, as a manifold over any model, needs no torus: it has no circle, so it too
qualifies as atoroidal alone. -/
theorem isTorusDecomposition_empty_point :
    IsTorusDecomposition (𝓡 0) (∅ : Set (Set (EuclideanSpace ℝ (Fin 0)))) :=
  have := (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 0))).contractibleSpace
  (isTorusDecomposition_empty_iff _).2 (Or.inr (IsAtoroidal.of_simplyConnectedSpace _))

/-- The piece of the ball has no Seifert fibration, so it qualifies as atoroidal alone. -/
theorem isEmpty_seifertFibration_ball_piece (x : Manifold.ClosedBall 3) :
    IsEmpty (SeifertFibration
      ↥(connectedComponentIn (univ : Set (Manifold.ClosedBall 3)) x)) :=
  isEmpty_seifertFibration_piece_of_ball (M := Manifold.ClosedBall 3) (Homeomorph.refl _) x

/-- The choice of the cut is harmless: in a compact Hausdorff manifold every cut along the tori
of a torus decomposition has Seifert fibred or atoroidal components. -/
theorem pieces_of_isCutAlong {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace H M] {𝒯 : Set (Set M)}
    (h : IsTorusDecomposition I 𝒯) {X : Set M} (hX : IsCutAlong (⋃₀ 𝒯) X) {x : M} (hx : x ∈ X) :
    Nonempty (SeifertFibration ↥(connectedComponentIn X x)) ∨
      IsAtoroidal ↥(connectedComponentIn X x) :=
  h.pieces hX hx

/-- Non-example: the torus bundle of the reflection cannot do without tori. -/
theorem not_isTorusDecomposition_empty_bundle :
    ¬ IsTorusDecomposition (𝓡∂ 3) (∅ : Set (Set ReflectionTorusBundle)) := by
  have := ReflectionTorusBundle.connectedSpace
  rw [isTorusDecomposition_empty_iff]
  rintro (⟨⟨S⟩⟩ | h)
  · exact SeifertFibredSanity.isEmpty_seifertFibration_reflectionTorusBundle.2.2.2.2.false S
  · let slice : C(TorusOverHalfSpace, TorusOverHalfSpace × ℝ) := ⟨fun x => (x, 0), by fun_prop⟩
    let torus : C(Circle × Circle, TorusOverHalfSpace) :=
      TorusOverHalfSpace.ofProd.toHomeomorph
    let p : C(TorusOverHalfSpace × ℝ, ReflectionTorusBundle) :=
      ⟨ReflectionTorusBundle.proj, ReflectionTorusBundle.isCoveringMap_proj.continuous⟩
    obtain ⟨g, -, hg⟩ := h (p.comp (slice.comp torus)) fun x => by
      have h1 := FundamentalGroup.map_injective_of_leftInverse (slice.comp torus)
        ((TorusOverHalfSpace.ofProd.toHomeomorph.symm : C(TorusOverHalfSpace, Circle × Circle)).comp
          ⟨Prod.fst, continuous_fst⟩)
        (fun y => TorusOverHalfSpace.ofProd.toHomeomorph.symm_apply_apply y) x
      have h2 := (AlgebraicTopology.injective_fundamentalGroup_map_of_isCoveringMap
        ReflectionTorusBundle.isCoveringMap_proj (slice (torus x))).comp h1
      intro a b hab
      induction a using Quotient.inductionOn with
      | _ q =>
        induction b using Quotient.inductionOn with
        | _ q' => exact h2 hab
    simpa [ReflectionTorusBundle.topBoundary_eq_empty] using hg (1, 1)

/-- Non-example: the two-dimensional torus cannot do without tori either, as it is neither
Seifert fibred nor atoroidal, having the wrong dimension. -/
theorem not_isTorusDecomposition_empty_torus :
    ¬ IsTorusDecomposition ((𝓡 1).prod (𝓡 1)) (∅ : Set (Set (Circle × Circle))) := by
  rw [isTorusDecomposition_empty_iff]
  have hdim : ∀ (Φ : OpenPartialHomeomorph (Circle × Circle) (EuclideanHalfSpace 3))
      (x : Circle × Circle), x ∉ Φ.source := fun Φ x hx => by
    have h := Brouwer.finrank_eq_of_mem_source ((𝓡 1).prod (𝓡 1)) (𝓡∂ 3) (chartAt _ x) Φ
      (mem_chart_source _ x) hx
    simp at h
  rintro (⟨⟨S⟩⟩ | h)
  · obtain ⟨-, -, hchart, -⟩ := S.isOrientableManifold
    exact hdim (chartAt (EuclideanHalfSpace 3) (1, 1)) (1, 1) (mem_chart_source _ _)
  · obtain ⟨g, -, hg⟩ := h (ContinuousMap.id _) fun p =>
      FundamentalGroup.map_injective_of_leftInverse _ (ContinuousMap.id _) (fun _ => rfl) p
    obtain ⟨Φ, hx, -⟩ := hg (1, 1)
    exact hdim Φ _ hx

/-- Non-example: no torus in a simply connected manifold is incompressible. -/
theorem not_isIncompressibleTorus_of_simplyConnectedSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [SimplyConnectedSpace M] (T : Set M) :
    ¬ IsIncompressibleTorus I T := by
  rintro ⟨⟨f, hf, rfl⟩, hinj⟩
  let e : Circle × Circle ≃ₜ range f := hf.isEmbedding.toHomeomorph
  let loop : Path (e (1, 1)) (e (1, 1)) :=
    { toFun := fun t => e (1, Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine FundamentalGroup.not_injective_map_of_path _ loop ?_
    (SimplyConnectedSpace.paths_homotopic _ _) (hinj (e (1, 1)))
  exact Path.not_homotopic_refl_of_circle_exp loop
    ⟨fun y => (e.symm y).2, by fun_prop⟩ fun t => by simp [loop]

/-- The members of a torus decomposition are tori, so the empty set is not among them. -/
theorem empty_notMem_of_isTorusDecomposition {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (𝒯 : Set (Set M)) (h : IsTorusDecomposition I 𝒯) :
    (∅ : Set M) ∉ 𝒯 := fun hmem => by
  obtain ⟨⟨f, -, hf⟩, -⟩ := h.2.2.1 _ hmem
  exact (range_nonempty f).ne_empty hf

/-- Non-example: the product of two unit circles in the space `ℂ × ℂ` is not an incompressible
torus, although it is a smoothly embedded torus. -/
theorem not_isIncompressibleTorus_circles :
    ¬ IsIncompressibleTorus (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (range (Prod.map (Subtype.val : Circle → ℂ) (Subtype.val : Circle → ℂ))) :=
  not_isIncompressibleTorus_of_simplyConnectedSpace _ _

/-- Example: a boundary torus of the thickened torus is an incompressible torus. -/
theorem isIncompressibleTorus_boundary :
    IsIncompressibleTorus (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      {p : (Circle × Circle) × unitInterval | p.2 = 0} := by
  have ht : (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1) ⊥ = 0 := by
    rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
    exact IccLeftChart_extend_bot
  refine ⟨⟨fun x => (x, ⊥),
    ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x =>
      Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
        (ContinuousLinearEquiv.refl ℝ _) (chartAt _ x) (chartAt _ (x, (⊥ : Icc (0 : ℝ) 1)))
        (mem_chart_source _ _) (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
        (IsManifold.chart_mem_maximalAtlas _)
        (fun u hu => Prod.ext (((chartAt _ x).extend ((𝓡 1).prod (𝓡 1))).right_inv hu) ht),
      isEmbedding_prodMkLeft _⟩, ?_⟩, ?_⟩
  · ext ⟨x, t⟩
    simp [eq_comm]
    rfl
  · exact isPi1Injective_of_retraction (fun p => (p.1, 0)) (by fun_prop) (fun _ => rfl)
      fun p hp => Prod.ext rfl (Eq.symm hp)

/-- Non-example: that boundary torus is no torus decomposition, since it cannot be cut along. -/
theorem not_isTorusDecomposition_boundary :
    ¬ IsTorusDecomposition (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1))
      ({{p : (Circle × Circle) × unitInterval | p.2 = 0}} : Set (Set _)) := by
  rintro ⟨-, -, -, X, hX, -⟩
  rw [sUnion_singleton] at hX
  exact CutAlongSanity.not_isCutAlong_boundaryLevel X hX

/-- Non-example: a point is no incompressible torus, although its inclusion is injective on
fundamental groups. -/
theorem not_isIncompressibleTorus_point :
    ¬ IsIncompressibleTorus threeTorusModel
      ({((1, 1), 1)} : Set ((Circle × Circle) × Circle)) := by
  rintro ⟨⟨f, hf, hr⟩, -⟩
  have h : f (1, 1) = f (1, -1) :=
    (hr.le ⟨(1, 1), rfl⟩ : f (1, 1) = _).trans (hr.le ⟨(1, -1), rfl⟩ : f (1, -1) = _).symm
  have h1 := congrArg (fun z : Circle × Circle => (z.2 : ℂ)) (hf.isEmbedding.injective h)
  norm_num at h1

/-- Non-example: the creased torus is topologically embedded and injective on fundamental groups,
but is not smooth. -/
theorem not_isIncompressibleTorus_crease :
    ¬ IsIncompressibleTorus threeTorusModel
      {p : (Circle × Circle) × Circle | p.2 = Circle.exp |(p.1.1 : ℂ).im|} :=
  fun ⟨⟨_, hf, hr⟩, _⟩ => CreasedTorus.range_ne_of_isSmoothEmbedding hf hr

/-- A local diffeomorphism of a product with the line is an immersion on the zero slice. -/
theorem isImmersion_comp_slice {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S N : Type} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold J ∞ S] [TopologicalSpace N] [ChartedSpace (ModelProd H ℝ) N]
    [IsManifold (J.prod 𝓘(ℝ, ℝ)) ∞ N] {q : S × ℝ → N}
    (hq : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ q) :
    IsImmersion J (J.prod 𝓘(ℝ, ℝ)) ∞ fun x => q (x, 0) := by
  refine IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
  obtain ⟨Φ, hx, hΦ⟩ := hq (x, (0 : ℝ))
  let P : OpenPartialHomeomorph (S × ℝ) N :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      continuousOn_toFun := Φ.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := Φ.contMDiffOn_invFun.continuousOn }
  have hU : IsOpen {y : S | (y, (0 : ℝ)) ∈ P.source} :=
    P.open_source.preimage (continuous_id.prodMk continuous_const)
  let φ := chartAt H x
  let d := φ.restr {y : S | (y, (0 : ℝ)) ∈ P.source}
  let c := P.symm.trans (chartAt (ModelProd H ℝ) (x, (0 : ℝ)))
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((hq.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt)
    (ContinuousLinearEquiv.refl ℝ _) d c ?_ ?_ ?_ ?_ ?_
  · exact ⟨mem_chart_source H x, hU.interior_eq.symm ▸ hx⟩
  · have h0 : q (x, 0) = P (x, 0) := hΦ hx
    refine ⟨h0 ▸ P.map_source hx, ?_⟩
    rw [mem_preimage, h0]
    exact (P.left_inv hx).symm ▸ mem_chart_source (ModelProd H ℝ) (x, (0 : ℝ))
  · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hU
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_chart.comp (Φ.contMDiffOn_invFun.mono fun y hy => hy.1)
        fun y hy => hy.2)
    · exact (Φ.contMDiffOn_toFun.comp (contMDiffOn_chart_symm.mono fun y hy => hy.1)
        fun y hy => hy.2)
  · intro u hu
    rw [OpenPartialHomeomorph.extend_target'] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    have hz' : z ∈ φ.target ∧ (φ.symm z, (0 : ℝ)) ∈ P.source := by
      simpa [d, hU.interior_eq] using hz
    have h0 : q (φ.symm z, 0) = P (φ.symm z, 0) := hΦ hz'.2
    simp only [c, d, Function.comp_apply, mfld_simps]
    rw [h0, P.left_inv hz'.2]
    simp [φ, φ.right_inv hz'.1, chartAt_self_eq]

/-- The bundle of the reflection of the torus, with its structure of a product with the line. -/
abbrev reflectionBundle : Type := MappingTorusB torusReflection.toHomeomorph

/-- The projection onto the bundle of the reflection. -/
noncomputable abbrev bundleMk : (Circle × Circle) × ℝ → reflectionBundle :=
  MappingTorusB.mk torusReflection.toHomeomorph

/-- The fibre torus of the bundle of the reflection. -/
def fibreTorus : Set reflectionBundle := range fun x => bundleMk (x, 0)

/-- The model of the bundle of the reflection. -/
noncomputable abbrev bundleModel := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)

/-- The projection presents the bundle as a mapping torus. -/
theorem isPresentation_bundleMk :
    MappingTorusB.IsPresentation torusReflection.toHomeomorph bundleMk :=
  MappingTorusB.isPresentation_mk _

/-- Example: the fibre torus is an incompressible torus of the bundle of the reflection. -/
theorem isIncompressibleTorus_fibreTorus : IsIncompressibleTorus bundleModel fibreTorus := by
  have hemb := isPresentation_bundleMk.isEmbedding_slice 0
  refine ⟨⟨fun x => bundleMk (x, 0), ⟨?_, hemb⟩,
    rfl⟩, fun y => ?_⟩
  · exact isImmersion_comp_slice (MappingTorusB.isLocalDiffeomorph_mk torusReflection)
  · let e : Circle × Circle ≃ₜ fibreTorus := hemb.toHomeomorph
    obtain ⟨x, rfl⟩ := e.surjective y
    have hp := (AlgebraicTopology.injective_fundamentalGroup_map_of_isCoveringMap
      isPresentation_bundleMk.isCoveringMap (x, (0 : ℝ))).comp
        (FundamentalGroup.map_injective_of_leftInverse (⟨fun z => (z, (0 : ℝ)), by fun_prop⟩ :
          C(Circle × Circle, (Circle × Circle) × ℝ)) ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) x)
    intro a b hab
    have hsurj := (FundamentalGroup.map_homeomorph_bijective e x).surjective
    obtain ⟨a', rfl⟩ := hsurj a
    obtain ⟨b', rfl⟩ := hsurj b
    refine congrArg _ (hp ?_)
    induction a' using Quotient.inductionOn with
    | _ p =>
      induction b' using Quotient.inductionOn with
      | _ q => exact hab

/-- The middle band of the bundle of the reflection. -/
def band : Set reflectionBundle :=
  (fun a : (Circle × Circle) × ℝ => bundleMk (a.1, Real.arctan a.2 / Real.pi)) '' {a | a.2 ∈ Ioo (-1 : ℝ) 1}

/-- Removing the middle band cuts the bundle along its fibre. -/
theorem isCutAlong_fibreTorus : IsCutAlong fibreTorus bandᶜ := by
  let e : Circle × Circle ≃ₜ fibreTorus := (isPresentation_bundleMk.isEmbedding_slice 0).toHomeomorph
  have hc := MappingTorusFibre.isOpenEmbedding_collar isPresentation_bundleMk
  have he : ∀ A : Set ℝ, (fun p : fibreTorus × ℝ => bundleMk (e.symm p.1, Real.arctan p.2 / Real.pi)) ''
      {p | p.2 ∈ A} = (fun a : (Circle × Circle) × ℝ => bundleMk (a.1, Real.arctan a.2 / Real.pi)) ''
      {a | a.2 ∈ A} := by
    intro A
    ext m
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(e.symm p.1, p.2), hp, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(e a.1, a.2), ha, by simp⟩
  refine ⟨fun p => bundleMk (e.symm p.1, Real.arctan p.2 / Real.pi),
    hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding, fun y => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    simp
    rfl
  · rw [he]
    refine (IsCompact.image ?_ hc.continuous).isClosed
    convert (isCompact_univ (X := Circle × Circle)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ext ⟨x, t⟩
    simp
  · rw [he]
    rfl

/-- The bundle cut along the fibre is a connected atoroidal space, a thickened torus. -/
theorem isAtoroidal_compl_band : IsAtoroidal ↥bandᶜ ∧ IsPreconnected (bandᶜ : Set reflectionBundle) := by
  have hpi := Real.pi_pos
  let u : (Circle × Circle) × unitInterval → reflectionBundle :=
    fun a => bundleMk (a.1, 1 / 4 + (a.2 : ℝ) / 2)
  have hu : Continuous u := isPresentation_bundleMk.continuous.comp (by fun_prop)
  have hinj : Function.Injective u := fun a b h => by
    have h1 := a.2.2.1; have h2 := a.2.2.2; have h3 := b.2.2.1; have h4 := b.2.2.2
    have := isPresentation_bundleMk.injOn_Ico 0 (x₁ := (a.1, 1 / 4 + (a.2 : ℝ) / 2))
      (x₂ := (b.1, 1 / 4 + (b.2 : ℝ) / 2)) ⟨by simp; linarith, by simp; linarith⟩
      ⟨by simp; linarith, by simp; linarith⟩ h
    rw [Prod.ext_iff] at this
    exact Prod.ext this.1 (Subtype.ext (by linarith [this.2]))
  have h4 : Real.arctan 1 / Real.pi = 1 / 4 := by
    rw [Real.arctan_one]; field_simp
  have hrange : range u = bandᶜ := by
    ext m
    obtain ⟨⟨x, t⟩, ht, rfl⟩ : ∃ a ∈ {a : (Circle × Circle) × ℝ | a.2 ∈ Ico (-(1 / 4) : ℝ) (-(1 / 4) + 1)}, bundleMk a = m := by
      simpa using (isPresentation_bundleMk.image_Ico (-(1 / 4))).ge (mem_univ m)
    simp only [mem_ofPred_eq, mem_Ico] at ht
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb, hbm⟩
      have hlo := Real.arctan_strictMono hb.1
      have hhi := Real.arctan_strictMono hb.2
      rw [Real.arctan_neg] at hlo
      rw [← div_lt_div_iff_of_pos_right hpi] at hlo hhi
      rw [neg_div, h4] at hlo
      rw [h4] at hhi
      have h1 := a.2.2.1; have h2 := a.2.2.2
      have := isPresentation_bundleMk.injOn_Ico (Real.arctan b.2 / Real.pi)
        (x₁ := (a.1, 1 / 4 + (a.2 : ℝ) / 2))
        (x₂ := (b.1, Real.arctan b.2 / Real.pi)) ⟨by simp; linarith, by simp; linarith⟩
        ⟨le_rfl, by linarith⟩ (ha.trans hbm.symm)
      rw [Prod.ext_iff] at this
      linarith [this.2]
    · intro hm
      rcases lt_or_ge t (1 / 4) with hlt | hge
      · rcases eq_or_lt_of_le ht.1 with heq | hgt
        · refine ⟨(torusReflection x, 1), ?_⟩
          change bundleMk (torusReflection x, 1 / 4 + (1 : ℝ) / 2) = bundleMk (x, t)
          rw [← isPresentation_bundleMk.apply_apply_add_one x t, ← heq]
          congr 2
          norm_num
        · refine absurd ⟨(x, Real.tan (Real.pi * t)), ⟨?_, ?_⟩, ?_⟩ hm
          · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
            exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by nlinarith) (by nlinarith)
          · rw [← Real.tan_pi_div_four]
            exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
          · change bundleMk (x, Real.arctan (Real.tan (Real.pi * t)) / Real.pi) = _
            rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
            congr 2
            field_simp
      · exact ⟨(x, ⟨2 * t - 1 / 2, by linarith, by linarith⟩), congrArg bundleMk (Prod.ext rfl (by simp; ring))⟩
  refine ⟨AtoroidalSanity.isAtoroidal_of_homeomorph
    ((hu.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange))
    AtoroidalSanity.isAtoroidal_thickened, ?_⟩
  rw [← hrange]
  exact isPreconnected_range hu

/-- Example: the fibre torus decomposes the bundle of the reflection. -/
theorem isTorusDecomposition_fibreTorus :
    IsTorusDecomposition (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      ({range fun x => MappingTorusB.mk ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle)) (x, (0 : ℝ))} :
        Set (Set (MappingTorusB ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))))) := by
  change IsTorusDecomposition bundleModel ({fibreTorus} : Set (Set reflectionBundle))
  refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _,
    fun T hT => hT ▸ isIncompressibleTorus_fibreTorus, bandᶜ, ?_, fun x hx => Or.inr ?_⟩
  · rw [sUnion_singleton]
    exact isCutAlong_fibreTorus
  · rw [isAtoroidal_compl_band.2.connectedComponentIn hx]
    exact isAtoroidal_compl_band.1

/-- Non-example: every component has to qualify. -/
theorem not_isTorusDecomposition_empty_torusAndPlane :
    ¬ IsTorusDecomposition ((𝓡 1).prod (𝓡 1)) (∅ : Set (Set ((Circle × Circle) ⊕ ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))) := by
  rintro ⟨-, -, -, X, hX, h⟩
  rw [sUnion_empty, CutAlongSanity.isCutAlong_empty_iff] at hX
  subst hX
  let e : Circle × Circle ≃ₜ (range Sum.inl : Set ((Circle × Circle) ⊕ ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) :=
    IsEmbedding.inl.toHomeomorph
  have hcomp : connectedComponentIn (univ : Set ((Circle × Circle) ⊕ ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))) (Sum.inl (1, 1)) = range Sum.inl := by
    rw [connectedComponentIn_univ]
    refine subset_antisymm ?_ ((isConnected_range continuous_inl).subset_connectedComponent ⟨_, rfl⟩)
    exact IsClopen.connectedComponent_subset ⟨isClosed_range_inl, isOpen_range_inl⟩ ⟨_, rfl⟩
  have := h (Sum.inl (1, 1)) (mem_univ _)
  rw [hcomp] at this
  refine not_isTorusDecomposition_empty_torus ((isTorusDecomposition_empty_iff _).2 ?_)
  exact this.imp (fun ⟨S⟩ => ⟨S.map e.symm⟩) (AtoroidalSanity.isAtoroidal_of_homeomorph e.symm)

/-- Non-example: the infinitely many levels over the integers are no torus decomposition of the
product of the torus and the line, a decomposition having finitely many tori. -/
theorem not_isTorusDecomposition_integerLevels :
    ¬ IsTorusDecomposition (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (range fun n : ℤ => {p : (Circle × Circle) × ℝ | p.2 = n}) := fun h => by
  refine Set.infinite_range_of_injective (fun m n hmn => ?_) h.1
  simpa using (Set.ext_iff.1 hmn (((1 : Circle), (1 : Circle)), (m : ℝ))).1 rfl

end Manifold3.TorusDecompositionSanity
