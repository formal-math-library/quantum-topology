/-
A closure of the exterior of the great circle on the reglued three-torus.
-/
import Canon.Models.GaugeAnalysis.PreferredClosure.TwistedLift

/-!
# The twisted closure

The two pieces in the reglued three-torus make a closure of the exterior of the great circle.  It
has genus one, its auxiliary surface is an annulus with a non-separating middle circle, and the
longitude is dual to the capped hemisphere.

## Main definitions and results

* `GaugeAnalysis.PreferredClosure.twistedClosure`: the closure.
* `GaugeAnalysis.PreferredClosure.genus_twistedClosure`,
  `GaugeAnalysis.PreferredClosure.hasNonseparatingCurve_twistedClosure`,
  `GaugeAnalysis.PreferredClosure.isSeifertCapping_twistedLongitude`: its properties.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured Module

noncomputable section

namespace GaugeAnalysis.PreferredClosure

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

/-- The dual of the straight surface is kept by the twist. -/
theorem dual_twist (x : Torus) : straight.dual (twist x) = straight.dual x := by
  have h : ∀ y : Torus, straight.dual y = -((co y).1 : ℂ) := fun y => rfl
  rw [h, h, co_twist]

/-- The longitude is kept by the twist. -/
theorem longitudeDual_twist (x : Torus) :
    EuclideanTorus.longitudeDual (twist x) = EuclideanTorus.longitudeDual x := by
  have h : ∀ y : Torus, EuclideanTorus.longitudeDual y = ((co y).2.2 : ℂ) := fun y => rfl
  rw [h, h, co_twist]

/-- Off the corners the map of the solid torus is locally a change of part after the old one. -/
theorem exists_model_inclM (p : Sutured.SolidTorus) :
    ∃ j : Torus → Twisted, ContMDiffAt (𝓡 3) (𝓡 3) ∞ j (straight.inclM p) ∧
      torusOrientation.PreservesAt orientation j (straight.inclM p) ∧
      inclM =ᶠ[𝓝 p] j ∘ straight.inclM := by
  obtain ⟨j, hj, ho, ε, hε, he⟩ := exists_local_model _ (isOver_inclM p)
  refine ⟨j, hj, ho, ?_⟩
  filter_upwards [SolidTorus.continuous_height.continuousAt.eventually
    (Metric.ball_mem_nhds (SolidTorus.height p) hε)] with q hq
  exact he _ _ (isOver_inclM q) (by simpa [Real.dist_eq] using hq)

/-- A regular circle function stays regular on the reglued torus. -/
theorem angularForm_glueFun_ne_zero {g : Torus → ℂ} (hg : ∀ x, g (twist x) = g x)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (y : Twisted) (hy : glueFun g y = 1)
    (hr : ∀ x, g x = 1 → Manifold.angularForm (𝓡 3) g x ≠ 0) :
    Manifold.angularForm (𝓡 3) (glueFun g) y ≠ 0 := by
  have key : ∀ (U : TopologicalSpace.Opens Torus) (k : U → Twisted),
      ContMDiff (𝓡 3) (𝓡 3) ∞ k → (∀ z, glueFun g (k z) = g z.1) →
      ∀ z : U, glueFun g (k z) = 1 → Manifold.angularForm (𝓡 3) (glueFun g) (k z) ≠ 0 := by
    intro U k hk hgk z hz h0
    refine hr z.1 (by rw [← hgk z]; exact hz) ?_
    ext v
    have hv : v = fun _ => v 0 := funext fun j => by rw [Subsingleton.elim j 0]
    have e1 := SuturedManifold.Closure.angularForm_comp (J := 𝓡 3) (J' := 𝓡 3)
      (g := (Subtype.val : U → Torus)) (θ := g) (x := z) ((hs _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (v 0)
    have e2 := SuturedManifold.Closure.angularForm_comp (J := 𝓡 3) (J' := 𝓡 3) (g := k)
      (θ := glueFun g) (x := z) (((contMDiff_glueFun hg hs) _).mdifferentiableAt (by simp))
      ((hk z).mdifferentiableAt (by simp)) (v 0)
    rw [show glueFun g ∘ k = g ∘ Subtype.val from funext hgk, e1,
      Manifold.mfderiv_opens_subtype_val, h0] at e2
    rw [hv]
    exact e2
  obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
  · exact key _ _ (gluing.contMDiff_inl isSmooth_gluing) (glueFun_inl g) x hy
  · exact key _ _ (gluing.contMDiff_inr isSmooth_gluing) (glueFun_inr hg) z hy

/-- A map that preserves orientation carries positive bases to positive bases, read on a map that
agrees near the point with the composite. -/
theorem exists_positive_comp {N P Q : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) 1 P] [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) 1 Q]
    {oP : Manifold.Orientation (𝓡 3) P}
    {oQ : Manifold.Orientation (𝓡 3) Q} {f : N → P} {j : P → Q} {g : N → Q} {p : N}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p)}
    {b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (f p))}
    (hb' : b'.orientation = oP.toFun (f p)) (hd : ∀ i, b' i = mfderiv (𝓡∂ 3) (𝓡 3) f p (b i))
    (hf : MDifferentiableAt (𝓡∂ 3) (𝓡 3) f p) (hj : MDifferentiableAt (𝓡 3) (𝓡 3) j (f p))
    (ho : oP.PreservesAt oQ j (f p)) (he : g =ᶠ[𝓝 p] j ∘ f) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (g p)),
      c.orientation = oQ.toFun (g p) ∧ ∀ i, c i = mfderiv (𝓡∂ 3) (𝓡 3) g p (b i) := by
  obtain ⟨A, hA, hAo⟩ := ho
  suffices key : ∀ (y : Q) (_ : j (f p) = y)
      (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (_ : mfderiv (𝓡∂ 3) (𝓡 3) (j ∘ f) p = D),
      ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y),
        c.orientation = oQ.toFun y ∧ ∀ i, c i = D (b i) from
    key _ he.self_of_nhds.symm _ he.mfderiv_eq.symm
  rintro y rfl D rfl
  refine ⟨b'.map A, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map, hb']
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  · rw [Basis.map_apply, hA, hd]
    exact (DFunLike.congr_fun (mfderiv_comp p hj hf) (b i)).symm

/-- Off the corners the map of the solid torus carries positive bases to positive bases. -/
theorem positive_inclM (p : Sutured.SolidTorus) (hp : p ∉ SolidTorus.sutures.corners) :
    ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p))
      (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡 3) (inclM p))),
      b.orientation = SolidTorus.orientation.toFun p ∧
        b'.orientation = orientation.toFun (inclM p) ∧
          ∀ i, b' i = mfderiv (𝓡∂ 3) (𝓡 3) inclM p (b i) := by
  obtain ⟨j, hj, ho, he⟩ := exists_model_inclM p
  have hf : MDifferentiableAt (𝓡∂ 3) (𝓡 3) straight.inclM p :=
    ((straight.contMDiffOn_inclM p hp).contMDiffAt
      ((SuturedManifold.Closure.isClosed_corners _).isOpen_compl.mem_nhds hp)).mdifferentiableAt
        (by simp)
  obtain ⟨b, b', hb, hb', hd⟩ := straight.positive p hp
  obtain ⟨c, hc, hcd⟩ := exists_positive_comp (oP := torusOrientation) (oQ := orientation)
    (f := straight.inclM) (g := inclM) hb' hd hf (hj.mdifferentiableAt (by simp)) ho he
  exact ⟨b, c, hb, hc, hcd⟩

/-- The closure on the reglued torus. -/
def twistedClosure : SolidTorus.sutures.Closure orientation where
  T := Circle × unitInterval
  genusT := 0
  isOfType := Surface.isOfType_cylinder
  edge := SolidTorus.edge
  edge_isEmbedding := straight.edge_isEmbedding
  edge_disjoint := straight.edge_disjoint
  boundary_eq := straight.boundary_eq
  inclM := ⟨inclM, continuous_inclM⟩
  inclT := ⟨inclT, continuous_inclT⟩
  glue i z t := by
    show lift (t : ℝ) (straight.inclT (t, straight.edge i z)) =
      lift (SolidTorus.height (SolidTorus.collar i (z, t))) _
    rw [(SolidTorus.coords_collar i z (abs_le.2 t.2)).1]
    exact congrArg (lift _) (straight.glue i z t)
  cover := range_union
  injOn_inclM_plus x hx x' hx' e := straight.injOn_inclM_plus hx hx' <|
    eq_of_lift_eq (s := -1) (by norm_num) (isOver_inclM x) (isOver_inclM x')
      (fun h => hx ((SolidTorus.height_eq_neg_one_iff x).1 h))
      (fun h => hx' ((SolidTorus.height_eq_neg_one_iff x').1 h)) e
  injOn_inclM_minus x hx x' hx' e := straight.injOn_inclM_minus hx hx' <|
    eq_of_lift_eq (s := 1) (one_pow 2) (isOver_inclM x) (isOver_inclM x')
      (fun h => hx ((SolidTorus.height_eq_one_iff x).1 h))
      (fun h => hx' ((SolidTorus.height_eq_one_iff x').1 h)) e
  injOn_inclT_plus x hx x' hx' e := straight.injOn_inclT_plus hx hx' <|
    eq_of_lift_eq (s := -1) (by norm_num) (isOver_inclT x) (isOver_inclT x') hx hx' e
  injOn_inclT_minus x hx x' hx' e := straight.injOn_inclT_minus hx hx' <|
    eq_of_lift_eq (s := 1) (one_pow 2) (isOver_inclT x) (isOver_inclT x') hx hx' e
  meet_plus x hx t ht y e := straight.meet_plus x hx t ht y <|
    eq_of_lift_eq (s := -1) (by norm_num) (isOver_inclM x) (isOver_inclT (t, y))
      (fun h => hx ((SolidTorus.height_eq_neg_one_iff x).1 h)) ht e
  meet_minus x hx t ht y e := straight.meet_minus x hx t ht y <|
    eq_of_lift_eq (s := 1) (one_pow 2) (isOver_inclM x) (isOver_inclT (t, y))
      (fun h => hx ((SolidTorus.height_eq_one_iff x).1 h)) ht e
  top_eq_bottom := image_top.trans image_bottom.symm
  contMDiffOn_inclM p hp := by
    obtain ⟨j, hj, -, he⟩ := exists_model_inclM p
    exact ((hj.comp p ((straight.contMDiffOn_inclM p hp).contMDiffAt
      ((SuturedManifold.Closure.isClosed_corners _).isOpen_compl.mem_nhds hp))
      ).congr_of_eventuallyEq he).contMDiffWithinAt
  positive := positive_inclM
  dual := glueFun straight.dual
  contMDiff_dual := contMDiff_glueFun dual_twist straight.contMDiff_dual
  norm_dual y := by
    obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
    · exact straight.norm_dual x.1
    · exact (congrArg norm (glueFun_inr dual_twist z)).trans (straight.norm_dual z.1)
  dual_eq_one y := by
    show _ ↔ y ∈ inclM '' SolidTorus.sutures.rPlus ∪ inclT '' {q | (q.1 : ℝ) = 1}
    rw [image_top]
    have hiff : ∀ x, straight.dual x = 1 ↔ heightAngle x = -1 := fun x =>
      (straight.dual_eq_one x).trans (mem_surface_iff x)
    constructor
    · intro hy
      obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
      · exact absurd ((hiff x.1).1 hy) x.2
      · refine ⟨z.1,
          (mem_surface_iff _).2 ((hiff z.1).1 ((glueFun_inr dual_twist z).symm.trans hy)),
          congrArg _ (Subtype.ext (coe_toZero z.2))⟩
    · rintro ⟨x, hx, rfl⟩
      rw [surfaceMap, glueFun_inr dual_twist,
        coe_toZero (mem_awayZero_of_surface ((mem_surface_iff x).1 hx))]
      exact (straight.dual_eq_one x).2 hx
  dual_regular y hy := angularForm_glueFun_ne_zero dual_twist straight.contMDiff_dual y hy
    straight.dual_regular
  dual_outward p hp ν hν := by
    have hc : p ∈ SolidTorus.sutures.cornersᶜ := fun h => hp.2 <| by
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, q, ?_, rfl⟩
      rcases hq with h | h <;> simp [h]
    have hO :=
      (SuturedManifold.Closure.isClosed_corners SolidTorus.sutures).isOpen_compl.mem_nhds hc
    have hd : MDifferentiableAt (𝓡∂ 3) (𝓡 3) straight.inclM p :=
      ((straight.contMDiffOn_inclM p hc).contMDiffAt hO).mdifferentiableAt (by simp)
    obtain ⟨j, hj, -, he⟩ := exists_model_inclM p
    have hd' : MDifferentiableAt (𝓡∂ 3) (𝓡 3) inclM p :=
      ((hj.mdifferentiableAt (by simp)).comp p hd).congr_of_eventuallyEq he
    have h := straight.dual_outward p hp ν hν
    rw [← SuturedManifold.Closure.angularForm_comp
      ((straight.contMDiff_dual _).mdifferentiableAt (by simp)) hd ν] at h
    show 0 < Manifold.angularForm (𝓡 3) (glueFun straight.dual) (inclM p)
      fun _ => mfderiv (𝓡∂ 3) (𝓡 3) inclM p ν
    rw [← SuturedManifold.Closure.angularForm_comp
      ((contMDiff_glueFun dual_twist straight.contMDiff_dual _).mdifferentiableAt (by simp)) hd' ν,
      show glueFun straight.dual ∘ inclM = straight.dual ∘ straight.inclM from
        funext fun q => glueFun_lift dual_twist (isOver_inclM q)]
    exact h

/-- Its surface. -/
theorem surface_twistedClosure : twistedClosure.surface = surfaceMap '' straight.surface :=
  image_top

/-- The surface of the straight closure is compact. -/
theorem isCompact_surface : IsCompact straight.surface := by
  rw [show straight.surface = heightAngle ⁻¹' {-1} from Set.ext mem_surface_iff]
  exact (isClosed_singleton.preimage continuous_heightAngle).isCompact

/-- The map of the surface into the reglued torus is continuous. -/
theorem continuousOn_surfaceMap : ContinuousOn surfaceMap straight.surface := by
  intro x hx
  have hz := mem_awayZero_of_surface ((mem_surface_iff x).1 hx)
  refine ((gluing.continuous_inr.continuousAt).comp
    (IsInducing.subtypeVal.continuousAt_iff.2 ?_)).continuousWithinAt
  refine continuousAt_id.congr ?_
  filter_upwards [awayZero.isOpen.mem_nhds hz] with z h
  exact (coe_toZero h).symm

/-- The surface, as a space, is that of the straight closure. -/
def surfaceHomeomorph : ↥straight.surface ≃ₜ ↥twistedClosure.surface :=
  have : CompactSpace ↥straight.surface := isCompact_iff_compactSpace.1 isCompact_surface
  ((continuousOn_iff_continuous_domRestrict.1 continuousOn_surfaceMap).isClosedEmbedding
    (injOn_iff_injective.1 injOn_surfaceMap)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_domRestrict, surface_twistedClosure]))

/-- The reglued closure has genus one. -/
theorem genus_twistedClosure : twistedClosure.genus = 1 := by
  rw [← EuclideanTorus.genus_torusClosure]
  unfold SuturedManifold.Closure.genus
  rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    surfaceHomeomorph]

/-- The middle circle of the annulus does not separate the surface of the reglued closure. -/
theorem hasNonseparatingCurve_twistedClosure : twistedClosure.HasNonseparatingCurve := by
  obtain ⟨c, hc, hd, h1, h2⟩ := EuclideanTorus.hasNonseparatingCurve_torusClosure
  refine ⟨c, hc, hd, (congrArg IsConnected ?_).mpr (h1.image _
    (continuousOn_surfaceMap.mono sdiff_subset)), (congrArg IsConnected ?_).mpr
    (h2.image (fun x => surfaceMap (twist x))
      (continuousOn_surfaceMap.comp twist.continuous.continuousOn fun x hx =>
        image_twist_surface.subset (mem_image_of_mem _ hx.1)))⟩
  · rw [injOn_surfaceMap.image_sdiff_subset]
    · exact congrArg₂ (· \ ·) surface_twistedClosure
        ((image_congr fun q hq => inclT_of_top hq.1).trans (image_image ..).symm)
    · rintro _ ⟨q, hq, rfl⟩
      exact Or.inr ⟨q, hq.1, rfl⟩
  · rw [← image_image surfaceMap twist, image_sdiff (f := twist) twist.injective,
      (injOn_surfaceMap.mono image_twist_surface.subset).image_sdiff_subset]
    · refine congrArg₂ (· \ ·) (surface_twistedClosure.trans
        (congrArg (surfaceMap '' ·) image_twist_surface.symm)) ?_
      exact (image_congr fun q hq => inclT_of_bottom hq.1).trans
        ((image_image ..).symm.trans (congrArg (surfaceMap '' ·) (image_image ..).symm))
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine mem_image_of_mem _ ?_
      rw [SuturedManifold.Closure.surface, straight.top_eq_bottom]
      exact Or.inr ⟨q, hq.1, rfl⟩

/-- The longitude on the reglued torus. -/
def twistedLongitude : Twisted → ℂ := glueFun EuclideanTorus.longitudeDual

/-- The longitude is dual to the capped hemisphere in the reglued closure. -/
theorem isSeifertCapping_twistedLongitude :
    twistedClosure.IsSeifertCapping Knot.SphereTube.greatCircle SolidTorus.val
      KnotExteriorSanity.hemisphere twistedLongitude := by
  obtain ⟨T, a, h1, h2, h3, ⟨hs, hn, hfib, hreg⟩, ht⟩ :=
    EuclideanTorus.isSeifertCapping_longitudeDual
  refine ⟨T, a, h1, h2, h3, ⟨contMDiff_glueFun longitudeDual_twist hs, fun y => ?_, fun y => ?_,
    fun y hy => angularForm_glueFun_ne_zero longitudeDual_twist hs y hy hreg⟩, ?_⟩
  · obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
    · exact hn x.1
    · exact (congrArg norm (glueFun_inr longitudeDual_twist z)).trans (hn z.1)
  · constructor
    · intro hy
      have fix : ∀ (u : ℝ) (x : Torus), IsOver u x → EuclideanTorus.longitudeDual x = 1 →
          x ∈ awayZero → lift u x = gluing.inr (toZero x) ∨ |u| < 1 := fun u x hu hx _ => by
        rcases lt_trichotomy u 0 with h0 | h0 | h0
        · refine Or.inl ?_
          rw [(hu.lift_of_neg h0).1, twist_eq_self]
          exact Circle.ext hx
        · exact Or.inr (by simp [h0])
        · exact Or.inl (hu.lift_of_pos h0).1
      have main : ∀ (y : Twisted) (x : Torus), EuclideanTorus.longitudeDual x = 1 →
          (∀ u, IsOver u x → lift u x = y) →
          y ∈ inclM '' (SolidTorus.val ⁻¹' KnotExteriorSanity.hemisphere) ∪
            inclT '' {p | p.2 ∈ range a} := fun y x hx hu => by
        rcases (hfib x).1 hx with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
        · exact Or.inl ⟨p, hp, hu _ (isOver_inclM p)⟩
        · exact Or.inr ⟨q, hq, hu _ (isOver_inclT q)⟩
      obtain ⟨x | z, rfl⟩ := gluing.surjective_proj y
      · refine main _ x.1 hy fun u hu => ?_
        have hl : |u| < 1 := hu.1.lt_of_ne fun e => x.2 (hu.heightAngle_eq_neg_one_iff.2 e)
        rw [lift, if_pos hl]
        exact congrArg _ (Subtype.ext (coe_toTop x.2))
      · have hy' := (glueFun_inr longitudeDual_twist z).symm.trans hy
        show gluing.inr z ∈ _
        refine main _ z.1 hy' fun u hu => ?_
        rcases fix u z.1 hu hy' z.2 with e | hl
        · rw [e]
          exact congrArg _ (Subtype.ext (coe_toZero z.2))
        · have hU : (toTop z.1 : awayTop) ∈ gluing.U := by
            show (heightAngle (toTop z.1 : Torus)).im ≠ 0
            rw [coe_toTop (hu.mem_awayTop hl)]
            intro e
            rcases (im_eq_zero_iff z.1).1 e with e | e
            exacts [z.2 e, hu.mem_awayTop hl e]
          rw [lift, if_pos hl, ← gluing.inr_σ hU]
          refine congrArg _ (Subtype.ext ?_)
          rw [coe_σ hU, coe_toTop (hu.mem_awayTop hl), seamMap]
          split_ifs
          · rfl
          · exact twist_eq_self (Circle.ext hy')
    · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact (glueFun_lift longitudeDual_twist (isOver_inclM p)).trans
          ((hfib _).2 (Or.inl ⟨p, hp, rfl⟩))
      · exact (glueFun_lift longitudeDual_twist (isOver_inclT q)).trans
          ((hfib _).2 (Or.inr ⟨q, hq, rfl⟩))
  · rw [show (fun x => twistedLongitude (twistedClosure.inclM x)) =
      fun x => EuclideanTorus.longitudeDual (straight.inclM x) from
      funext fun p => glueFun_lift longitudeDual_twist (isOver_inclM p)]
    exact ht

end GaugeAnalysis.PreferredClosure

end
