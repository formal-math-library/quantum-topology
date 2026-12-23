/-
Regular and straight levels of a ribbon diagram over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap

/-!
# Levels of ribbon diagrams over a surface

A height is a regular level of a diagram when no coupon reaches it and every ribbon crosses it
with a non-zero vertical speed. It is a straight level when, besides, near each crossing the
ribbon is vertical and the horizontal part of its framing is constant. The points at which the
ribbons cross a straight level, with these horizontal framings, their colours and their
directions, form a boundary over the surface; the bottom and the top of a diagram are the
boundaries of its straight levels `0` and `1`.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.speed`: the vertical speed of a ribbon.
* `RibbonGraphB.SurfaceDiagram.IsRegularLevel`, `RibbonGraphB.SurfaceDiagram.IsStraightLevel`.
* `RibbonGraphB.SurfaceDiagram.levelBoundary`: the boundary at a straight level.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsRegularLevel.finite_crossings`: finitely many crossings.
* `RibbonGraphB.SurfaceDiagram.isStraightLevel_level`: the heights `0` and `1` are straight.
* `RibbonGraphB.SurfaceDiagram.levelBoundary_pts_level`: their boundaries are the bottom and top.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- The two levels do not lie strictly between `0` and `1`. -/
theorem level_notMem_openUnit (top : Bool) : level top ∉ Ioo (0 : ℝ) 1 := by
  cases top <;> simp [level]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A curve in `M × ℝ` that stays over one point of `M` near a parameter of `[0, 1]`, within
that interval, has a velocity with no component along `M` there. -/
theorem spaceDeriv_horizontal_eq_zero {γ : ℝ → M × ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) s)
    (h : ∀ᶠ y in 𝓝[Icc 0 1] s, (γ y).1 = (γ s).1) :
    (spaceDeriv γ s 1).1 = 0 ∧ (spaceDeriv γ s 1).2.1 = 0 := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs)
  have h0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y => (γ y).1) (Icc 0 1) s 0 :=
    (hasMFDerivWithinAt_const (γ s).1 (Icc (0 : ℝ) 1) s).congr_of_eventuallyEq h rfl
  have key := hu.eq hγ.hasMFDerivAt.hasMFDerivWithinAt h0
  unfold spaceDeriv
  rw [key]
  exact ⟨rfl, rfl⟩

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B)

/-- The derivative of the height along a ribbon. -/
def speed (r : Fin S.graph.ribbons) (s : ℝ) : ℝ :=
  deriv (fun y => (S.strand r y).2) s

/-- The vertical component of the velocity of a ribbon is its speed. -/
theorem spaceDeriv_snd_snd (r : Fin S.graph.ribbons) (s : ℝ) :
    (spaceDeriv (S.strand r) s 1).2.2 = S.speed r s :=
  fderiv_apply_one_eq_deriv

/-- The height along a ribbon is differentiable with the speed as derivative. -/
theorem hasDerivAt_height (r : Fin S.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun y => (S.strand r y).2) (S.speed r s) s :=
  ((S.strand_contMDiff r).2.differentiable (by simp)).differentiableAt.hasDerivAt

/-- The speed along a ribbon is continuous. -/
theorem continuous_speed (r : Fin S.graph.ribbons) : Continuous (S.speed r) :=
  (S.strand_contMDiff r).2.continuous_deriv (by simp)

/-- The speed along an annulus has period one. -/
theorem speed_periodic (r : Fin S.graph.ribbons) (hr : S.graph.annular r = true) :
    Function.Periodic (S.speed r) 1 := by
  intro s
  have e : (fun y => (S.strand r (y + 1)).2) = fun y => (S.strand r y).2 :=
    funext fun y => congrArg Prod.snd ((S.annular_periodic r hr).1 y)
  unfold speed
  rw [← deriv_comp_add_const (f := fun y => (S.strand r y).2), e]

/-- The points of a ribbon at the heights `0` and `1` are its free bases, over the points of the
bottom and of the top. -/
theorem exists_free_of_height_eq_level (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} (h : (S.strand r s).2 = level top) :
    ∃ e, s = level e ∧ ∃ a ∈ (if top then B else A).pts,
      S.colouring.ribbon r = a.2.1 ∧ a.2.2 = S.graph.upward (r, e) top ∧
        IsSurfaceVerticalEnd (S.strand r) (S.framing r) e top a.1 := by
  by_cases hfree : ∀ e, S.graph.IsFree (r, e) → s ≠ level e
  · exact absurd (h ▸ (S.strand_mem r s hs hfree).2) (level_notMem_openUnit top)
  · push Not at hfree
    obtain ⟨e, he, rfl⟩ := hfree
    obtain ⟨top', a, ha, h1, h2, h3⟩ := S.free_end (r, e) he
    have e1 : level top = level top' := by rw [← h]; exact congrArg Prod.snd h3.1
    obtain rfl := level_injective e1
    exact ⟨e, rfl, a, ha, h1, h2, h3⟩

/-- The height `t` is a regular level of the diagram: no coupon reaches it, and where a ribbon
reaches it its height changes at a non-zero speed. -/
structure IsRegularLevel (t : ℝ) : Prop where
  avoid : ∀ c, ∀ q ∈ unitSquare, (S.plaque c q).2 ≠ t
  speed_ne : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t → S.speed r s ≠ 0

/-- The height `t` is a straight level of the diagram: it is regular and, near each of its
crossings with a ribbon, the ribbon stays over one point of the surface and the horizontal part
of its framing is constant. -/
structure IsStraightLevel (t : ℝ) : Prop extends S.IsRegularLevel t where
  straight : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t →
    ∀ᶠ y in 𝓝[Icc 0 1] s, (S.strand r y).1 = (S.strand r s).1 ∧
      (S.framing r y).1 = (S.framing r s).1 ∧ (S.framing r y).2.1 = (S.framing r s).2.1

variable {S}

/-- A ribbon crosses a regular level finitely many times. -/
theorem IsRegularLevel.finite_crossings {t : ℝ} (h : S.IsRegularLevel t)
    (r : Fin S.graph.ribbons) : {s ∈ Icc (0 : ℝ) 1 | (S.strand r s).2 = t}.Finite := by
  have hc : IsCompact {s ∈ Icc (0 : ℝ) 1 | (S.strand r s).2 = t} :=
    isCompact_Icc.inter_right
      (isClosed_eq (S.strand_contMDiff r).2.continuous continuous_const)
  refine hc.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro s hs
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [(S.hasDerivAt_height r s).eventually_ne (c := t) (h.speed_ne r s hs.1 hs.2)]
    with y hy hy' using hy hy'.2

/-- At a straight crossing a ribbon moves vertically. -/
theorem IsStraightLevel.spaceDeriv_eq {t : ℝ} (h : S.IsStraightLevel t)
    (r : Fin S.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hst : (S.strand r s).2 = t) :
    spaceDeriv (S.strand r) s 1 = (0, 0, S.speed r s) := by
  obtain ⟨h1, h2⟩ := spaceDeriv_horizontal_eq_zero hs
    ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
    ((h.straight r s hs hst).mono fun y hy => hy.1)
  exact Prod.ext h1 (Prod.ext h2 (S.spaceDeriv_snd_snd r s))

/-- At a straight crossing the horizontal part of the framing is not zero. -/
theorem IsStraightLevel.framing_ne_zero {t : ℝ} (h : S.IsStraightLevel t)
    (r : Fin S.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hst : (S.strand r s).2 = t) :
    ((S.framing r s).1, (S.framing r s).2.1) ≠ (0 : ℝ × ℝ) := by
  intro h0
  obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h0
  have hi := S.framing_independent r s hs
  rw [h.spaceDeriv_eq r hs hst, LinearIndependent.pair_iff] at hi
  exact h.speed_ne r s hs hst (neg_eq_zero.1 (hi (S.framing r s).2.2 (-S.speed r s)
    (by ext <;> simp [h1, h2, mul_comm])).2)

variable (S)

/-- The framed, coloured and directed point at which a ribbon crosses a level: the point of the
surface, the horizontal part of the framing, the colour, and the direction `+` exactly when the
ribbon is directed upwards there. -/
def crossingPoint (r : Fin S.graph.ribbons) (s : ℝ) :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool :=
  (⟨(S.strand r s).1, ((S.framing r s).1, (S.framing r s).2.1)⟩, S.colouring.ribbon r,
    if 0 < S.speed r s then S.graph.dir r else !S.graph.dir r)

variable {S}

/-- Two crossings of a regular level over one point of the surface give one framed point. -/
theorem crossingPoint_eq_of_strand_eq (r r' : Fin S.graph.ribbons) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : S.strand r s = S.strand r' s') :
    S.crossingPoint r s = S.crossingPoint r' s' := by
  obtain ⟨rfl, rfl | ⟨hr, h1⟩⟩ := S.strand_injective r r' s s' hs hs' h
  · rfl
  · have key : ∀ x : ℝ, S.crossingPoint r (x + 1) = S.crossingPoint r x := by
      intro x
      unfold crossingPoint
      rw [(S.annular_periodic r hr).1 x, (S.annular_periodic r hr).2 x, S.speed_periodic r hr x]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1 with h2 | h2
    · rw [show s = s' + 1 by linarith, key]
    · rw [show s' = s + 1 by linarith, key]

variable (S)

/-- The boundary at a straight level: the points at which ribbons cross it. -/
def levelBoundary {t : ℝ} (h : S.IsStraightLevel t) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := {a | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t ∧ a = S.crossingPoint r s}
  finite := by
    refine (Set.finite_iUnion fun r =>
      (h.finite_crossings r).image (S.crossingPoint r)).subset ?_
    rintro _ ⟨r, s, hs, hst, rfl⟩
    exact mem_iUnion.2 ⟨r, s, ⟨hs, hst⟩, rfl⟩
  mem_surface := by
    rintro _ ⟨r, s, hs, -, rfl⟩
    exact S.strand_fst_mem r hs
  framing_ne_zero := by
    rintro _ ⟨r, s, hs, hst, rfl⟩
    exact h.framing_ne_zero r hs hst
  position_injective := by
    rintro _ ⟨r, s, hs, hst, rfl⟩ _ ⟨r', s', hs', hst', rfl⟩ hp
    exact crossingPoint_eq_of_strand_eq r r' hs hs' (Prod.ext hp (hst.trans hst'.symm))

/-- The points of the boundary at a straight level are the crossings. -/
theorem mem_levelBoundary_pts {t : ℝ} (h : S.IsStraightLevel t)
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} :
    a ∈ (S.levelBoundary h).pts ↔
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = t ∧ a = S.crossingPoint r s :=
  Iff.rfl

/-- At the height of the bottom or of the top a ribbon moves vertically at a non-zero speed,
upwards exactly when it enters there at the bottom or leaves there at the top. -/
theorem speed_ne_of_verticalEnd (r : Fin S.graph.ribbons) {e top : Bool}
    {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    (h : IsSurfaceVerticalEnd (S.strand r) (S.framing r) e top ξ) :
    S.speed r (level e) ≠ 0 ∧ (0 < S.speed r (level e) ↔ e = top) := by
  have hs := level_mem_Icc e
  obtain ⟨h1, h2⟩ := spaceDeriv_horizontal_eq_zero hs
    ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
    (h.2.2.mono fun y hy => hy.1.trans (congrArg Prod.fst h.1).symm)
  have hne : S.speed r (level e) ≠ 0 := by
    intro h0
    refine (S.framing_independent r (level e) hs).ne_zero 0 ?_
    show spaceDeriv (S.strand r) (level e) 1 = 0
    exact Prod.ext h1 (Prod.ext h2 ((S.spaceDeriv_snd_snd r _).trans h0))
  have hh : (S.strand r (level e)).2 = level top := congrArg Prod.snd h.1
  have hd := S.hasDerivAt_height r (level e)
  have hrange : ∀ y ∈ Icc (0 : ℝ) 1, (S.strand r y).2 ∈ Icc (0 : ℝ) 1 := by
    intro y hy
    by_cases hfree : ∀ e, S.graph.IsFree (r, e) → y ≠ level e
    · exact Ioo_subset_Icc_self (S.strand_mem r y hy hfree).2
    · push Not at hfree
      obtain ⟨e', he', rfl⟩ := hfree
      obtain ⟨top', a, -, -, -, h3⟩ := S.free_end (r, e') he'
      exact (congrArg Prod.snd h3.1).symm ▸ level_mem_Icc top'
  -- the sign of the speed at an end of `[0, 1]` where the height has an extreme value
  have hext : ∀ y ∈ Icc (0 : ℝ) 1, if top then (S.strand r y).2 ≤ (S.strand r (level e)).2
      else (S.strand r (level e)).2 ≤ (S.strand r y).2 := by
    intro y hy
    rw [hh]
    cases top
    exacts [(hrange y hy).1, (hrange y hy).2]
  refine ⟨hne, ?_⟩
  have hcone : level (!e) - level e ∈ posTangentConeAt (Icc (0 : ℝ) 1) (level e) :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) 1).segment_subset hs (level_mem_Icc (!e)))
  have key : if top then (level (!e) - level e) * S.speed r (level e) ≤ 0
      else 0 ≤ (level (!e) - level e) * S.speed r (level e) := by
    cases top
    · have hmin : IsLocalMinOn (fun y => (S.strand r y).2) (Icc 0 1) (level e) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by simpa using hext y hy
      simpa [mul_comm] using
        hmin.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt hcone
    · have hmax : IsLocalMaxOn (fun y => (S.strand r y).2) (Icc 0 1) (level e) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => by simpa using hext y hy
      simpa [mul_comm] using
        hmax.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt hcone
  rcases lt_or_gt_of_ne hne with h' | h' <;> cases top <;> cases e <;>
    simp [level] at key h' ⊢ <;> linarith

/-- The heights `0` and `1` are straight levels. -/
theorem isStraightLevel_level (top : Bool) : S.IsStraightLevel (level top) where
  avoid c q hq h := level_notMem_openUnit top (h ▸ (S.plaque_mem c q hq).2)
  speed_ne r s hs h := by
    obtain ⟨e, rfl, a, -, -, -, h3⟩ := S.exists_free_of_height_eq_level r hs h
    exact (S.speed_ne_of_verticalEnd r h3).1
  straight r s hs h := by
    obtain ⟨e, rfl, a, -, -, -, h3⟩ := S.exists_free_of_height_eq_level r hs h
    refine h3.2.2.mono fun y hy => ⟨hy.1.trans (congrArg Prod.fst h3.1).symm, ?_, ?_⟩
    · rw [hy.2]
    · rw [hy.2]

/-- The boundaries at the levels `0` and `1` are the bottom and the top. -/
theorem levelBoundary_pts_level (top : Bool) :
    (S.levelBoundary (S.isStraightLevel_level top)).pts = (if top then B else A).pts := by
  have key : ∀ (r : Fin S.graph.ribbons) (e : Bool),
      ∀ a ∈ (if top then B else A).pts, S.colouring.ribbon r = a.2.1 →
      a.2.2 = S.graph.upward (r, e) top →
      IsSurfaceVerticalEnd (S.strand r) (S.framing r) e top a.1 →
      S.crossingPoint r (level e) = a := by
    intro r e a _ h1 h2 h3
    refine Prod.ext ?_ (Prod.ext h1 ?_)
    · show (⟨(S.strand r (level e)).1, _⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) = a.1
      rw [h3.1, h3.2.1]
      rfl
    · show (if 0 < S.speed r (level e) then S.graph.dir r else !S.graph.dir r) = a.2.2
      rw [h2, if_congr (S.speed_ne_of_verticalEnd r h3).2 rfl rfl]
      unfold RibbonGraphB.upward
      cases e <;> cases top <;> cases S.graph.dir r <;> rfl
  ext a
  constructor
  · rintro ⟨r, s, hs, h, rfl⟩
    obtain ⟨e, rfl, a', ha', h1, h2, h3⟩ := S.exists_free_of_height_eq_level r hs h
    rw [key r e a' ha' h1 h2 h3]
    exact ha'
  · intro ha
    obtain ⟨⟨r, e⟩, he, hpos⟩ := S.boundary_covered top a ha
    obtain ⟨e', he', a', ha', h1, h2, h3⟩ :=
      S.exists_free_of_height_eq_level r (level_mem_Icc e) (top := top) (congrArg Prod.snd hpos)
    obtain rfl := level_injective he'
    refine ⟨r, level e, level_mem_Icc e, congrArg Prod.snd hpos, ?_⟩
    rw [key r e a' ha' h1 h2 h3]
    refine (if top then B else A).position_injective a ha a' ha' ?_
    exact (congrArg Prod.fst hpos).symm.trans (congrArg Prod.fst h3.1)

end SurfaceDiagram

end RibbonGraphB

end
