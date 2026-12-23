/-
Diagrams over a surface with the same figure give the same morphism of the skein category, and
the figure of a diagram over the points of its bottom and of its top.
-/
import Canon.Lemmas.RibbonGraph.Surface.SkeinAlgebra
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# Diagrams with the same figure

Two diagrams over a surface with the same figure, up to the parameters of the coupons, are isotopic,
by the isotopy that does not move; its 3-ball is a small ball in a chart of the surface. So they
give the same morphism of the skein category. Over the empty surface there is no 3-ball, and every
diagram is the empty one.

The figure of a diagram has, over each point of its bottom, a point at height `0` whose framing
vector is the framing of the boundary point and whose tangent vector is not zero. Over each
point of its top it has a point at a height below `1`, since a ribbon is vertical near a free
end.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace FurtherNotions.CouponTurn
open scoped ContDiff Topology Manifold

universe w v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

/-- The differential of the identity of `M × ℝ` is the identity. -/
theorem spaceMapDeriv_id (q : M × ℝ) (v : ℝ × ℝ × ℝ) :
    spaceMapDeriv (fun y : M × ℝ => y) q v = v := by
  have h1 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) (fun y : M × ℝ => y.1) q =
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
    (hasMFDerivAt_fst q).mfderiv
  have h2 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y : M × ℝ => y.2) q =
      ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ :=
    (hasMFDerivAt_snd q).mfderiv
  unfold spaceMapDeriv
  rw [h1, h2]
  rfl

/-- The image of a figure under the identity of `M × ℝ` is the figure. -/
theorem SurfaceFigure.mapSpace_id (T : SurfaceFigure M C) :
    T.mapSpace (fun y : M × ℝ => y) = T := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceFigure.mapSpace, mem_image, spaceMapDeriv_id]
    constructor
    · rintro ⟨z', hz', rfl⟩
      exact hz'
    · intro hz
      exact ⟨z, hz, rfl⟩
  · ext w
    simp only [SurfaceFigure.mapSpace, mem_image]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact hw'
    · intro hw
      exact ⟨w, hw, rfl⟩

/-- Over every non-empty open subset of a Hausdorff surface there is a 3-ball: the image of a
small ball of space under a chart of the surface times the identity of the line. -/
theorem exists_threeBall_of_mem [T2Space M] {V : Opens M} {p : M} (hp : p ∈ V) :
    ∃ K : Set (M × ℝ), Nonempty (K ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      K ⊆ closure (V : Set M) ×ˢ Icc (0 : ℝ) 1 := by
  set e := chartAt (ℝ × ℝ) p with he
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' (V : Set M)) := e.isOpen_inter_preimage_symm V.isOpen
  have hmem : e p ∈ e.target ∩ e.symm ⁻¹' (V : Set M) :=
    ⟨e.map_source (mem_chart_source _ p), by
      rw [mem_preimage, e.left_inv (mem_chart_source _ p)]
      exact hp⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hmem)
  set c : ℝ × ℝ × ℝ := ((e p).1, (e p).2, 1 / 2) with hc
  set ρ : ℝ := min r (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min hr (by norm_num)
  have hball : ∀ x ∈ Metric.closedBall c ρ,
      (x.1, x.2.1) ∈ Metric.closedBall (e p) r ∧ x.2.2 ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hx
    have h1 : dist x.1 (e p).1 ≤ ρ := (le_max_left _ _).trans hx
    have h2 : dist x.2.1 (e p).2 ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have h3 : dist x.2.2 (1 / 2 : ℝ) ≤ ρ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _))
    · rw [Real.dist_eq] at h3
      have h4 := abs_le.1 (h3.trans (min_le_right _ _))
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  set Φ : ℝ × ℝ × ℝ → M × ℝ := fun x => (e.symm (x.1, x.2.1), x.2.2) with hΦ
  have hcont : ContinuousOn Φ (Metric.closedBall c ρ) := by
    refine ContinuousOn.prodMk ?_ (continuous_snd.comp continuous_snd).continuousOn
    refine e.continuousOn_symm.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn fun x hx => ?_
    exact (hsub (hball x hx).1).1
  have hinj : InjOn Φ (Metric.closedBall c ρ) := by
    intro x hx y hy hxy
    have h1 : (x.1, x.2.1) = (y.1, y.2.1) :=
      e.symm.injOn (hsub (hball x hx).1).1 (hsub (hball y hy).1).1
        (congrArg (fun z : M × ℝ => z.1) hxy)
    exact Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) h1)
      (Prod.ext (congrArg (fun z : ℝ × ℝ => z.2) h1) (congrArg (fun z : M × ℝ => z.2) hxy))
  have hcs : CompactSpace (Metric.closedBall c ρ) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall c ρ)
  have e' : Metric.closedBall c ρ ≃ₜ Φ '' Metric.closedBall c ρ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn Φ _ hinj)
      (hcont.domRestrict.subtype_mk _)
  obtain ⟨b⟩ : IsThreeBall (Metric.closedBall c ρ) :=
    isThreeBall_of_convex (convex_closedBall c ρ) (isCompact_closedBall c ρ)
      ⟨c, by
        rw [interior_closedBall c hρ0.ne']
        exact Metric.mem_ball_self hρ0⟩
  refine ⟨Φ '' Metric.closedBall c ρ, ⟨e'.symm.trans b⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨subset_closure (hsub (hball x hx).1).2, (hball x hx).2⟩

variable [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Over a non-empty open subset of a Hausdorff surface, two diagrams with the same ribbons and the
same coupons, up to the parameters of the coupons, are isotopic, by the isotopy that does not
move. -/
theorem SurfaceDiagram.isotopicB_of_forgetParameters_eq [T2Space M] {S S' : SurfaceDiagram U A B}
    (h : forgetParameters S.figure = forgetParameters S'.figure) {p : M} (hp : p ∈ U) :
    S.IsotopicB S' := by
  obtain ⟨K, hK, hKU⟩ := exists_threeBall_of_mem hp
  exact ⟨fun _ q => q, contMDiff_snd, fun _ => rfl, ⟨K, hK, hKU, fun _ _ _ => rfl⟩,
    fun _ _ => ⟨injOn_id _, S, (SurfaceFigure.mapSpace_id _).symm⟩,
    h.symm.trans (congrArg _ (SurfaceFigure.mapSpace_id _).symm)⟩

/-- Over a non-empty open subset of a Hausdorff surface, two diagrams with the same figure are
isotopic, by the isotopy that does not move. So a diagram is isotopic to every diagram obtained
from it by renumbering its ribbons and coupons or by changing the parametrisation of its
ribbons. -/
theorem SurfaceDiagram.isotopicB_of_figure_eq [T2Space M] {S S' : SurfaceDiagram U A B}
    (h : S'.figure = S.figure) {p : M} (hp : p ∈ U) : S.IsotopicB S' :=
  isotopicB_of_forgetParameters_eq (congrArg forgetParameters h.symm) hp

/-- Every diagram has, over each point of its bottom, a point of its figure at height `0` whose
framing vector is the framing of the boundary point, with no component along the line, whose
colour is the colour of the boundary point, and whose tangent vector is not zero. -/
theorem SurfaceDiagram.exists_mem_figure_bottom (S : SurfaceDiagram U A B)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (ha : a ∈ A.pts) :
    ∃ τ : ℝ × ℝ × ℝ, τ ≠ 0 ∧
      ((a.1.proj, (0 : ℝ)), τ, ((a.1.snd : ℝ × ℝ).1, (a.1.snd : ℝ × ℝ).2, (0 : ℝ)), a.2.1) ∈
        S.figure.1 := by
  obtain ⟨b, hb, hs⟩ := S.boundary_covered false a ha
  obtain ⟨top, a', ha', hcol, -, h1, h2, -⟩ := S.free_end b hb
  have htop : top = false := by
    have h3 : level top = level false := by
      have := h1.symm.trans hs
      exact congrArg Prod.snd this
    exact Diagram.level_inj h3
  subst htop
  have haa : a' = a :=
    A.position_injective a' ha' a ha (congrArg Prod.fst (h1.symm.trans hs))
  subst haa
  have hne : spaceDeriv (S.strand b.1) (level b.2) 1 ≠ 0 := by
    have := (S.framing_independent b.1 (level b.2) (Diagram.level_mem b.2)).ne_zero 0
    simpa using this
  have ho : (1 : ℝ) * outward (S.graph.dir b.1) ≠ 0 := by
    cases S.graph.dir b.1 <;> norm_num [outward]
  refine ⟨((1 : ℝ) * outward (S.graph.dir b.1)) • spaceDeriv (S.strand b.1) (level b.2) 1,
    smul_ne_zero ho hne, ?_⟩
  refine ⟨b.1, level b.2, Diagram.level_mem b.2, 1, one_pos, 1, one_pos, 0, ?_⟩
  rw [one_smul, zero_smul, add_zero, h2, hcol, hs]
  rfl

/-- Every diagram has, over each point of its top, a point of its figure at a height below `1`:
the ribbon that ends at the point is vertical near its end. -/
theorem SurfaceDiagram.exists_mem_figure_below_top (S : SurfaceDiagram U A B)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (ha : a ∈ B.pts) :
    ∃ h < (1 : ℝ), ∃ (τ ν : ℝ × ℝ × ℝ) (X : C), ((a.1.proj, h), τ, ν, X) ∈ S.figure.1 := by
  obtain ⟨b, hb, hs⟩ := S.boundary_covered true a ha
  obtain ⟨top, a', ha', -, -, h1, -, h3⟩ := S.free_end b hb
  have htop : top = true :=
    Diagram.level_inj (congrArg Prod.snd (h1.symm.trans hs))
  subst htop
  have haa : a' = a :=
    B.position_injective a' ha' a ha (congrArg Prod.fst (h1.symm.trans hs))
  subst haa
  -- a parameter strictly inside `[0, 1]` at which the ribbon is still over the point
  have hcl : level b.2 ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact Diagram.level_mem b.2
  have : (𝓝[Ioo (0 : ℝ) 1] (level b.2)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  obtain ⟨s, hs01, hsP⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ Ioo_subset_Icc_self h3))
  have hne : ∀ e, S.graph.IsFree (b.1, e) → s ≠ level e := by
    intro e _ he
    cases e
    · exact hs01.1.ne' (he.trans (if_neg Bool.false_ne_true))
    · exact hs01.2.ne (he.trans (if_pos rfl))
  have hsm := S.strand_mem b.1 s ⟨hs01.1.le, hs01.2.le⟩ hne
  refine ⟨(S.strand b.1 s).2, hsm.2.2,
    ((1 : ℝ) * outward (S.graph.dir b.1)) • spaceDeriv (S.strand b.1) s 1,
    (1 : ℝ) • S.framing b.1 s + (0 : ℝ) • spaceDeriv (S.strand b.1) s 1,
    S.colouring.ribbon b.1, ?_⟩
  refine ⟨b.1, s, ⟨hs01.1.le, hs01.2.le⟩, 1, one_pos, 1, one_pos, 0, ?_⟩
  rw [← hsP.1]

namespace SurfaceRibbonCat

/-- Two diagrams over an open subset of a Hausdorff surface with the same ribbons and the same
coupons, up to the parameters of the coupons, give the same morphism of the category of ribbon
diagrams. -/
theorem toHom_eq_of_forgetParameters_eq (k : Type w) [CommRing k] [T2Space M]
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y}
    (h : forgetParameters T.figure = forgetParameters T'.figure) : T.toHom k = T'.toHom k := by
  by_cases hU : ∃ p, p ∈ U
  · obtain ⟨p, hp⟩ := hU
    exact toHom_eq_of_isomorphic k
      (Relation.EqvGen.rel _ _ (.inl (SurfaceDiagram.isotopicB_of_forgetParameters_eq h hp)))
  · have hbot : U = ⊥ := by
      ext p
      simp only [SetLike.mem_coe, Opens.coe_bot, mem_empty_iff_false, iff_false]
      exact fun hp => hU ⟨p, hp⟩
    subst hbot
    have hX := X.eq_empty_of_bot
    have hY := Y.eq_empty_of_bot
    subst hX
    subst hY
    rw [toHom_eq_id k T.isVertical_of_bot, toHom_eq_id k T'.isVertical_of_bot]

/-- Two diagrams over an open subset of a Hausdorff surface with the same figure give the same
morphism of the category of ribbon diagrams. -/
theorem toHom_eq_of_figure_eq (k : Type w) [CommRing k] [T2Space M]
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {T T' : SurfaceDiagram U X Y}
    (h : T'.figure = T.figure) : T.toHom k = T'.toHom k :=
  toHom_eq_of_forgetParameters_eq k (congrArg forgetParameters h.symm)

end SurfaceRibbonCat

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Two diagrams over an open subset of a Hausdorff surface with the same ribbons and the same
coupons, up to the parameters of the coupons, give the same morphism of the skein category. -/
theorem homMk_eq_of_forgetParameters_eq [T2Space M] {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T T' : SurfaceDiagram U X Y} (h : forgetParameters T.figure = forgetParameters T'.figure) :
    homMk k θ T = homMk k θ T' :=
  congrArg (proj k θ U).map (SurfaceRibbonCat.toHom_eq_of_forgetParameters_eq k h)

/-- Two diagrams over an open subset of a Hausdorff surface with the same figure give the same
morphism of the skein category. -/
theorem homMk_eq_of_figure_eq [T2Space M] {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {T T' : SurfaceDiagram U X Y} (h : T'.figure = T.figure) : homMk k θ T = homMk k θ T' :=
  homMk_eq_of_forgetParameters_eq k θ (congrArg forgetParameters h.symm)

end SkeinCat

end RibbonGraphB
