/-
The strip without a point of its right edge and the strip: shears which put the ends on the upper
right edge above the ends on the lower right edge, and the linear map of stated skein modules.
-/
import Canon.Lemmas.Skein.ShearEmbedding
import Canon.Lemmas.Skein.BigonTrianglePush
import Canon.Lemmas.Skein.EndGaugeBoundary
import Canon.Lemmas.Skein.TwoPunctures

/-!
# From the strip without a point of its right edge to the strip

The surface `Skein.BigonTriangle.surface` is the strip `[0, 1] × ℝ` without the point `(1, 1/2)`.
Its right edge has two parts, the upper one `y > 1/2` and the lower one `y < 1/2`, which are two
boundary edges; in the strip they lie on one boundary edge.  A stated tangle of the surface is a
stated tangle of the strip only if its ends over the right edge have different heights.

A *gauge* of weight `c` is a smooth function on the surface which is `c` on the upper right edge
and `0` on the lower right edge and on the left edge.  The shear `(z, h) ↦ (z, h + g z)` by a
gauge of large weight lifts the ends on the upper right edge above the ends on the lower right
edge and keeps the order of the ends on each of the three edges, so it carries a stated tangle
of the surface to a stated tangle of the strip.  The class of the image does not depend on the
gauge, and the pictures of the defining relations go to pictures of the same relations, for a
gauge which is constant on the half-disc of the picture.  This gives a linear map of stated
skein modules which sends the class of a tangle whose ends on the upper right edge are higher
than its ends on the lower right edge to the class of the same tangle of the strip.

## Main definitions and statements

* `Skein.BigonTriangle.IsGauge g c`, `Skein.BigonTriangle.exists_isGauge`,
  `Skein.BigonTriangle.exists_isGauge_const`: gauges, their existence, and gauges which are
  constant on the half-disc of a chart at a boundary point.
* `Skein.BigonTriangle.isotopicB_shear_of_isGauge`: the class of the sheared tangle does not
  depend on the gauge.
* `Skein.BigonTriangle.exists_isotopicB_shear`, `exists_isTrivialArcUnion_shear`,
  `exists_isStateExchange_shear`: isotopies and the pictures of the boundary relations go to
  isotopies and pictures of the strip.
* `Skein.BigonTriangle.exists_linearMap_shear`: the linear map of stated skein modules, with its
  values on all stated tangles.
* `Skein.BigonTriangle.exists_linearMap_fill`: it sends the class of a separated tangle to the
  class of its filling.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-! ### The two right edges -/

/-- A point of the right edge of the surface lies on its upper or on its lower part. -/
theorem mem_upperEdge_or_mem_lowerEdge {z : surface}
    (h : ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1) : z ∈ upperEdge ∨ z ∈ lowerEdge := by
  rcases lt_or_gt_of_ne ((mem_surface_iff _).1 z.2 h) with h' | h'
  · exact Or.inr ⟨h, h'⟩
  · exact Or.inl ⟨h, h'⟩

/-- Two boundary points of the surface on one boundary edge lie both on the upper right edge or
both off it. -/
theorem mem_upperEdge_iff_of_connectedComponentIn_eq {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y) :
    x ∈ upperEdge ↔ y ∈ upperEdge := by
  obtain ⟨h1, h2⟩ := ends_of_connectedComponentIn_eq hx hy h
  constructor
  · rintro ⟨a, b⟩
    exact ⟨h1 ▸ a, (h2 a).1 b⟩
  · rintro ⟨a, b⟩
    exact ⟨h1.trans a, (h2 (h1.trans a)).2 b⟩

/-- Two boundary points of the surface on one boundary edge lie both on the lower right edge or
both off it. -/
theorem mem_lowerEdge_iff_of_connectedComponentIn_eq {x y : surface}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y) :
    x ∈ lowerEdge ↔ y ∈ lowerEdge := by
  have hu := mem_upperEdge_iff_of_connectedComponentIn_eq hx hy h
  have h1 := (ends_of_connectedComponentIn_eq hx hy h).1
  constructor
  · intro hxl
    have hy1 : ((y : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := h1.symm.trans hxl.1
    exact (mem_upperEdge_or_mem_lowerEdge hy1).resolve_left fun hyu =>
      absurd (hu.2 hyu).2 (not_lt.2 hxl.2.le)
  · intro hyl
    have hx1 : ((x : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := h1.trans hyl.1
    exact (mem_upperEdge_or_mem_lowerEdge hx1).resolve_left fun hxu =>
      absurd (hu.1 hxu).2 (not_lt.2 hyl.2.le)

/-! ### Gauges -/

/-- The function `g` on the surface is a *gauge* of weight `c`: it is smooth, it is `c` on the
upper right edge, and it is `0` on the lower right edge and on the left edge.  The multiples of
a push function (`Skein.BigonTriangle.IsPush`) are gauges. -/
structure IsGauge (g : surface → ℝ) (c : ℝ) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ g
  upper : ∀ z ∈ upperEdge, g z = c
  lower : ∀ z ∈ lowerEdge, g z = 0
  left : ∀ z : surface, ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 → g z = 0

/-- The multiple by `c` of a push function is a gauge of weight `c`. -/
theorem IsPush.isGauge {g : surface → ℝ} (hg : IsPush g) (c : ℝ) :
    IsGauge (fun z => c * g z) c where
  contMDiff := hg.contMDiff_mul c
  upper := fun z hz => by rw [hg.apply_upper z hz.1 hz.2, mul_one]
  lower := fun z hz => by rw [hg.apply_lower z hz.1 hz.2, mul_zero]
  left := fun z hz => by rw [hg.apply_left z hz, mul_zero]

/-- A gauge is constant on each boundary edge of the surface. -/
theorem IsGauge.eq_of_connectedComponentIn_eq {g : surface → ℝ} {c : ℝ} (hg : IsGauge g c)
    {x y : surface} (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hy : y ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (h : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) x =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) y) : g x = g y := by
  have hu := mem_upperEdge_iff_of_connectedComponentIn_eq hx hy h
  by_cases hxu : x ∈ upperEdge
  · rw [hg.upper x hxu, hg.upper y (hu.1 hxu)]
  · have hyu : y ∉ upperEdge := fun hy' => hxu (hu.2 hy')
    have key : ∀ z : surface, z ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface → z ∉ upperEdge →
        g z = 0 := by
      intro z hz hzu
      rcases (mem_boundary_iff z).1 hz with h0 | h1
      · exact hg.left z h0
      · exact hg.lower z ((mem_upperEdge_or_mem_lowerEdge h1).resolve_left hzu)
    rw [key x hx hxu, key y hy hyu]

/-- There is a gauge of every weight. -/
theorem exists_isGauge (c : ℝ) : ∃ g : surface → ℝ, IsGauge g c := by
  obtain ⟨g, hg, -, -⟩ := exists_isPush (K₀ := ∅) (K₁ := ∅) isClosed_empty isClosed_empty
    (disjoint_empty _) (fun z hz => hz.elim) fun z hz => hz.elim
  exact ⟨_, hg.isGauge c⟩

/-- **A gauge which is constant on the half-disc of a chart at a boundary point.**  For every
orientation-preserving chart `ψ` of the surface at a boundary point there is a gauge of weight
`c` which is constant on the image of the standard half-disc. -/
theorem exists_isGauge_const (c : ℝ) {ψ : EuclideanHalfSpace 2 → surface}
    (hψ : IsOrientedHalfDisc orientation ψ) :
    ∃ (g : surface → ℝ) (c₀ : ℝ), IsGauge g c ∧ ∀ x ∈ standardHalfDisc, g (ψ x) = c₀ := by
  have hK : IsClosed (ψ '' standardHalfDisc) :=
    (TwoPunctures.isCompact_standardHalfDisc.image hψ.1.continuous).isClosed
  have h0b : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (hψ.2.2.2 0).2 rfl
  -- the boundary points of the half-disc lie on the boundary edge of `ψ 0`
  have hside : ∀ x, ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface →
      (ψ x ∈ upperEdge ↔ ψ 0 ∈ upperEdge) := by
    intro x hx
    have hx0 : x.1 0 = 0 := (hψ.2.2.2 x).1 hx
    have e : x = halfPlanePt 0 (x.1 1) := eq_halfPlanePt_zero hx0 rfl
    refine mem_upperEdge_iff_of_connectedComponentIn_eq hx h0b ?_
    rw [e]
    exact hψ.connectedComponentIn_eq _
  by_cases hu : ψ 0 ∈ upperEdge
  · obtain ⟨g, hg, -, hg1⟩ := exists_isPush (K₀ := ∅) (K₁ := ψ '' standardHalfDisc)
      isClosed_empty hK (disjoint_empty _).symm (fun z hz => hz.elim) (by
        rintro _ ⟨x, -, rfl⟩
        refine ⟨fun h0 => ?_, fun h1 => ?_⟩
        · have hxu := (hside x ((mem_boundary_iff _).2 (Or.inl h0))).2 hu
          rw [hxu.1] at h0
          exact one_ne_zero h0
        · exact ((hside x ((mem_boundary_iff _).2 (Or.inr h1))).2 hu).2)
    exact ⟨_, c, hg.isGauge c, fun x hx => by rw [hg1 _ ⟨x, hx, rfl⟩, mul_one]⟩
  · obtain ⟨g, hg, hg0, -⟩ := exists_isPush (K₀ := ψ '' standardHalfDisc) (K₁ := ∅) hK
      isClosed_empty (disjoint_empty _) (by
        rintro _ ⟨x, -, rfl⟩ h1
        exact ((mem_upperEdge_or_mem_lowerEdge h1).resolve_left fun hxu =>
          hu ((hside x ((mem_boundary_iff _).2 (Or.inr h1))).1 hxu)).2) fun z hz => hz.elim
    exact ⟨_, 0, hg.isGauge c, fun x hx => by rw [hg0 _ ⟨x, hx, rfl⟩, mul_zero]⟩

/-! ### Separated ends -/

/-- In a set which is separated with the margin `c`, a point over the lower right edge is lower
than a point over the upper right edge raised by `c`. -/
theorem IsSeparatedBy.lt {B : Set (surface × ℝ)} {c : ℝ} (h : IsSeparatedBy B c)
    {p q : surface × ℝ} (hp : p ∈ B) (hq : q ∈ B) (hpu : p.1 ∈ upperEdge)
    (hql : q.1 ∈ lowerEdge) : q.2 < p.2 + c :=
  h q hq p hp hql.1 hpu.1 hql.2 hpu.2

/-- Being separated is convex in the margin. -/
theorem IsSeparatedBy.segment {c c' : ℝ} {B : Set (surface × ℝ)} (h : IsSeparatedBy B c)
    (h' : IsSeparatedBy B c') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsSeparatedBy B ((1 - u) * c + u * c') := by
  intro q hq p hp hq1 hp1 hql hpu
  have h1 := h q hq p hp hq1 hp1 hql hpu
  have h2 := h' q hq p hp hq1 hp1 hql hpu
  have e : p.2 + ((1 - u) * c + u * c') = (1 - u) * (p.2 + c) + u * (p.2 + c') := by ring
  have e' : q.2 = (1 - u) * q.2 + u * q.2 := by ring
  rw [e, e']
  rcases hu.1.eq_or_lt with rfl | hu0
  · simpa using h1
  · have h3 : (1 - u) * q.2 ≤ (1 - u) * (p.2 + c) :=
      mul_le_mul_of_nonneg_left h1.le (by linarith [hu.2])
    have h4 : u * q.2 < u * (p.2 + c') := mul_lt_mul_of_pos_left h2 hu0
    linarith

variable {L : Type*}

/-- The ends of a stated tangle of the surface are points of its bands. -/
theorem ends_subset_bands (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) (l : L) : T.1.2 l ⊆ T.1.1 := by
  intro p hp
  have h : p ∈ {p | ∃ l, p ∈ T.1.2 l} := ⟨l, hp⟩
  rw [T.iUnion_ends_eq_inter_boundary] at h
  exact h.1

/-- A point of the bands of a stated tangle of the surface over a boundary point is a point of
an end. -/
theorem exists_mem_ends (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) {p : surface × ℝ} (hp : p ∈ T.1.1)
    (hb : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) : ∃ l, p ∈ T.1.2 l := by
  have h : p ∈ T.1.1 ∩ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary (surface × ℝ) :=
    ⟨hp, TangleStack.mem_boundary_prod_real_iff.2 hb⟩
  rw [← T.iUnion_ends_eq_inter_boundary] at h
  exact h

/-- A stated tangle all of whose ends are ends of a separated stated tangle is separated. -/
theorem IsSeparatedBy.of_ends {c : ℝ} {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L} (h : IsSeparatedBy T.1.1 c)
    (he : ∀ p, (∃ l, p ∈ T'.1.2 l) → ∃ l, p ∈ T.1.2 l) : IsSeparatedBy T'.1.1 c := by
  have key : ∀ p ∈ T'.1.1, ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 → p ∈ T.1.1 := by
    intro p hp h1
    obtain ⟨l, hl⟩ := he p (exists_mem_ends T' hp ((mem_boundary_iff _).2 (Or.inr h1)))
    exact ends_subset_bands T l hl
  intro q hq p hp hq1 hp1 hql hpu
  exact h q (key q hq hq1) p (key p hp hp1) hq1 hp1 hql hpu

/-- Every stated tangle of the surface is separated with some margin. -/
theorem exists_isSeparatedBy (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) : ∃ c : ℝ, IsSeparatedBy T.1.1 c := by
  obtain ⟨M, hM⟩ := T.isCompact.exists_bound_of_continuousOn
    (f := fun p : surface × ℝ => p.2) continuous_snd.continuousOn
  exact ⟨2 * M + 1, isSeparatedBy_of_forall_abs_le hM⟩

/-! ### Shears by gauges -/

/-- **The shear by a gauge keeps the ends of a separated tangle apart.**  Let `g` be a gauge of
weight `c` and let the bands `c₀`, `a₀` of a boundary tangle of the surface be separated after a
lift by `c`.  Then two boundary points of the bands whose images in the strip lie on one
boundary edge and which have the same height after the shear by `g` are equal. -/
theorem IsGauge.eq_of_shear_eq {g : surface → ℝ} {c : ℝ} (hg : IsGauge g c) {n m : ℕ}
    {c₀ : Fin n → ℝ × ℝ → surface × ℝ} {a₀ : Fin m → ℝ × ℝ → surface × ℝ}
    (hc : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) c₀ a₀)
    (hs : IsSeparatedBy (bandSystemSet c₀ a₀) c) (p : surface × ℝ) (hp : p ∈ bandSystemSet c₀ a₀)
    (q : surface × ℝ) (hq : q ∈ bandSystemSet c₀ a₀)
    (hpb : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hqb : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
    (hpq : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (p.1 : Icc (0 : ℝ) 1 × ℝ) =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (q.1 : Icc (0 : ℝ) 1 × ℝ))
    (hh : p.2 + g p.1 = q.2 + g q.1) : p = q := by
  have hpb' : (p.1 : Icc (0 : ℝ) 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 ((mem_boundary_iff _).1 hpb)
  have hqb' : (q.1 : Icc (0 : ℝ) 1 × ℝ) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
    (mem_boundary_strip_iff _).2 ((mem_boundary_iff _).1 hqb)
  have e1 : ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
    have hmem : (q.1 : Icc (0 : ℝ) 1 × ℝ) ∈ connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (p.1 : Icc (0 : ℝ) 1 × ℝ) := by
      rw [hpq]
      exact mem_connectedComponentIn hqb'
    rw [connectedComponentIn_boundary_strip hpb'] at hmem
    exact hmem
  by_cases hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) p.1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) q.1
  · have hgg := hg.eq_of_connectedComponentIn_eq hpb hqb hcc
    rw [hgg] at hh
    exact hc.2.2.2 p hp q hq (TangleStack.mem_boundary_prod_real_iff.2 hpb)
      (TangleStack.mem_boundary_prod_real_iff.2 hqb) hcc (add_right_cancel hh)
  · exfalso
    have hp1 : ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
      by_contra hne
      exact hcc ((connectedComponentIn_eq_iff hpb hqb).2 ⟨e1.symm, fun h => absurd h hne⟩)
    have hq1 : ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := e1.trans hp1
    rcases mem_upperEdge_or_mem_lowerEdge hp1 with hpu | hpl <;>
      rcases mem_upperEdge_or_mem_lowerEdge hq1 with hqu | hql
    · exact hcc ((connectedComponentIn_eq_iff hpb hqb).2
        ⟨e1.symm, fun _ => ⟨fun _ => hqu.2, fun _ => hpu.2⟩⟩)
    · have h1 := hs.lt hp hq hpu hql
      rw [hg.upper _ hpu, hg.lower _ hql] at hh
      linarith
    · have h1 := hs.lt hq hp hqu hpl
      rw [hg.upper _ hqu, hg.lower _ hpl] at hh
      linarith
    · exact hcc ((connectedComponentIn_eq_iff hpb hqb).2
        ⟨e1.symm, fun _ => ⟨fun h => absurd h (not_lt.2 hpl.2.le),
          fun h => absurd h (not_lt.2 hql.2.le)⟩⟩)

/-- A stated tangle of the surface which is separated after a lift by `c` is shearable into the
strip by every gauge of weight `c`. -/
theorem IsGauge.isShearable {g : surface → ℝ} {c : ℝ} (hg : IsGauge g c)
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L}
    (hs : IsSeparatedBy T.1.1 c) :
    T.IsShearable ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) g := by
  obtain ⟨n, m, c₀, a₀, σ, hc, hB, he⟩ := T.2
  have key : ∀ x : surface × ℝ, (∃ l, x ∈ T.1.2 l) →
      x ∈ bandSystemSet c₀ a₀ ∧ x.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    intro x hx
    have h : x ∈ {p | ∃ l, p ∈ T.1.2 l} := hx
    rw [T.iUnion_ends_eq_inter_boundary] at h
    exact ⟨hB ▸ h.1, TangleStack.mem_boundary_prod_real_iff.1 h.2⟩
  intro p q hp hq hpq hh
  exact hg.eq_of_shear_eq hc (hB ▸ hs) p (key p hp).1 q (key q hq).1 (key p hp).2 (key q hq).2
    hpq hh

/-- The convex combinations of two gauges are gauges. -/
theorem IsGauge.segment {g g' : surface → ℝ} {c c' : ℝ} (hg : IsGauge g c) (hg' : IsGauge g' c')
    (u : ℝ) : IsGauge (fun z => (1 - u) * g z + u * g' z) ((1 - u) * c + u * c') where
  contMDiff := (contMDiff_const.mul hg.contMDiff).add (contMDiff_const.mul hg'.contMDiff)
  upper := fun z hz => by rw [hg.upper z hz, hg'.upper z hz]
  lower := fun z hz => by rw [hg.lower z hz, hg'.lower z hz]; ring
  left := fun z hz => by rw [hg.left z hz, hg'.left z hz]; ring

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **The class of the sheared tangle does not depend on the gauge.**  Two gauges after whose
lifts a stated tangle of the surface is separated carry it to isotopic stated tangles of the
strip: the straight path between the two gauges is a path of such gauges. -/
theorem isotopicB_shear_of_isGauge {g g' : surface → ℝ} {c c' : ℝ} (hg : IsGauge g c)
    (hg' : IsGauge g' c')
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L}
    (hs : IsSeparatedBy T.1.1 c) (hs' : IsSeparatedBy T.1.1 c') :
    (T.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)).IsotopicB
      (T.shear isMarkedEmbedding_val hg'.contMDiff (hg'.isShearable hs')) := by
  obtain ⟨n, m, c₀, a₀, σ, hc, hB, he⟩ := T.2
  have hγ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × surface => (1 - p.1) * g p.2 + p.1 * g' p.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (hg.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hg'.contMDiff.comp contMDiff_snd))
  have h01 : T.1 = (bandSystemSet c₀ a₀, bandEnds a₀ σ) := Prod.ext hB he
  refine StatedTangle.isotopicB_shear isMarkedEmbedding_val
    (γ := fun u z => (1 - u) * g z + u * g' z) hγ (g₀ := g) (g₁ := g') hg.contMDiff hg'.contMDiff
    (funext fun z => by simp) (funext fun z => by simp) (hg.isShearable hs) (hg'.isShearable hs')
    (c := fun _ => c₀) (a := fun _ => a₀) (σ := σ) (TangleStack.isSmoothBandDeformation_const hc.1)
    (fun _ _ => hc) h01 h01 fun u hu => ?_
  exact (hg.segment hg' u).eq_of_shear_eq hc (hB ▸ hs.segment hs' hu)

/-! ### Isotopies -/

/-- The stages of a smooth deformation of boundary tangles of the surface are all separated
with one margin: the heights of their points are bounded. -/
theorem exists_isSeparatedBy_deformation {n m : ℕ} {c : ℝ → Fin n → ℝ × ℝ → surface × ℝ}
    {a : ℝ → Fin m → ℝ × ℝ → surface × ℝ}
    (hsm : IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) c a)
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (c u) (a u)) :
    ∃ c₁ : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, IsSeparatedBy (bandSystemSet (c u) (a u)) c₁ := by
  obtain ⟨M, hM⟩ := hsm.exists_forall_abs_snd_le hpar
  exact ⟨2 * M + 1, fun u hu => isSeparatedBy_of_forall_abs_le (hM u hu)⟩

/-- **Isotopic tangles of the surface have isotopic images in the strip**, under the shear by a
gauge of large weight. -/
theorem exists_isotopicB_shear
    {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L}
    (h : T.IsotopicB T') :
    ∃ (g : surface → ℝ) (c : ℝ) (hg : IsGauge g c) (hs : IsSeparatedBy T.1.1 c)
      (hs' : IsSeparatedBy T'.1.1 c),
      (T.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)).IsotopicB
        (T'.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs')) := by
  obtain ⟨n, m, c, a, σ, hsm, hpar, h0, h1⟩ := h
  obtain ⟨c₁, hc₁⟩ := exists_isSeparatedBy_deformation hsm hpar
  obtain ⟨g, hg⟩ := exists_isGauge c₁
  have hs : IsSeparatedBy T.1.1 c₁ := by
    rw [congrArg Prod.fst h0]
    exact hc₁ 0 (left_mem_Icc.2 zero_le_one)
  have hs' : IsSeparatedBy T'.1.1 c₁ := by
    rw [congrArg Prod.fst h1]
    exact hc₁ 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨g, c₁, hg, hs, hs', StatedTangle.isotopicB_shear isMarkedEmbedding_val
    (γ := fun _ => g) (hg.contMDiff.comp contMDiff_snd) hg.contMDiff hg.contMDiff rfl rfl
    (hg.isShearable hs) (hg.isShearable hs') hsm hpar h0 h1
    fun u hu => hg.eq_of_shear_eq (hpar u hu) (hc₁ u hu)⟩

/-! ### The pictures of the boundary relations -/

/-- **Consecutive ends stay consecutive under the shear by a gauge.**  Let `g` be a gauge of
weight `c` with the constant value `c₀` on the half-disc of the chart `ψ`, let no point of `B`
over the boundary edge of the chart lie at a height between the two ends of a picture in the
chart, and let the boundary points of `B` and the two ends lie in a set `B'` which is separated
after a lift by `c`.  Then in the strip no point of the image of `B` lies between the images of
the two ends: the points of `B` over the other part of the right edge are all above or all
below them. -/
theorem noEndBetween_shear {g : surface → ℝ} {c c₀ : ℝ} (hg : IsGauge g c)
    {ψ : EuclideanHalfSpace 2 → surface} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc orientation ψ)
    (hconst : ∀ x ∈ standardHalfDisc, g (ψ x) = c₀) {B B' : Set (surface × ℝ)}
    (hno : NoEndBetween ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) B (ψ 0) (Prod.map ψ f '' lowerEnd)
      (Prod.map ψ f '' upperEnd))
    (hs : IsSeparatedBy B' c)
    (hBB' : ∀ p ∈ B, p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface → p ∈ B')
    (hV : Prod.map ψ f '' lowerEnd ⊆ B') (hU : Prod.map ψ f '' upperEnd ⊆ B') :
    NoEndBetween ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (shearMap (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) g '' B)
      ((ψ 0 : surface) : Icc (0 : ℝ) 1 × ℝ)
      (Prod.map ((Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) ∘ ψ) (fun t => f t + c₀) '' lowerEnd)
      (Prod.map ((Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) ∘ ψ) (fun t => f t + c₀) ''
        upperEnd) := by
  rintro _ ⟨p, hp, rfl⟩ hpb hcomp _ ⟨⟨x, t⟩, hxt, rfl⟩ _ ⟨⟨x', t'⟩, hxt', rfl⟩ hmem
  have hpM : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface :=
    (mem_boundary_iff _).2 ((mem_boundary_strip_iff _).1 hpb)
  have h0b : ψ 0 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (hψ.2.2.2 0).2 rfl
  have hx0 : x.1 0 = 0 := hxt.1
  have hx0' : x'.1 0 = 0 := hxt'.1
  have hxb : ψ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (hψ.2.2.2 x).2 hx0
  have hxb' : ψ x' ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := (hψ.2.2.2 x').2 hx0'
  have hxc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (ψ x) =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (ψ 0) := by
    rw [eq_halfPlanePt_zero (x := x) hx0 rfl]
    exact hψ.connectedComponentIn_eq _
  have hxc' : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (ψ x') =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (ψ 0) := by
    rw [eq_halfPlanePt_zero (x := x') hx0' rfl]
    exact hψ.connectedComponentIn_eq _
  have hgx : g (ψ x) = c₀ := hconst x (lowerEnd_subset_standardHalfBall hxt).1
  have hg0 : g (ψ 0) = c₀ := (hg.eq_of_connectedComponentIn_eq hxb h0b hxc).symm.trans hgx
  have hm1 : f t + c₀ ≤ p.2 + g p.1 := hmem.1
  have hm2 : p.2 + g p.1 ≤ f t' + c₀ := hmem.2
  by_cases hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) p.1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) (ψ 0)
  · have hgp : g p.1 = c₀ := (hg.eq_of_connectedComponentIn_eq hpM h0b hcc).trans hg0
    exact hno p hp hpM hcc (ψ x, f t) ⟨(x, t), hxt, rfl⟩ (ψ x', f t') ⟨(x', t'), hxt', rfl⟩
      ⟨by linarith, by linarith⟩
  · have e1 : (((ψ 0 : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) =
        ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
      have hmem' : ((ψ 0 : surface) : Icc (0 : ℝ) 1 × ℝ) ∈ connectedComponentIn
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (p.1 : Icc (0 : ℝ) 1 × ℝ) := by
        have hc' : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
            (p.1 : Icc (0 : ℝ) 1 × ℝ) = connectedComponentIn
              (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
              ((ψ 0 : surface) : Icc (0 : ℝ) 1 × ℝ) := hcomp
        rw [hc']
        exact mem_connectedComponentIn ((mem_boundary_strip_iff _).2 ((mem_boundary_iff _).1 h0b))
      have hpb' : (p.1 : Icc (0 : ℝ) 1 × ℝ) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := hpb
      rw [connectedComponentIn_boundary_strip hpb'] at hmem'
      exact hmem'
    have hp1 : ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
      by_contra hne
      exact hcc ((connectedComponentIn_eq_iff hpM h0b).2 ⟨e1.symm, fun h => absurd h hne⟩)
    have h01 : (((ψ 0 : surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := e1.trans hp1
    have hpe : p ∈ B' := hBB' p hp hpM
    have hxe : (ψ x, f t) ∈ B' := hV ⟨(x, t), hxt, rfl⟩
    have hxe' : (ψ x', f t') ∈ B' := hU ⟨(x', t'), hxt', rfl⟩
    rcases mem_upperEdge_or_mem_lowerEdge hp1 with hpu | hpl <;>
      rcases mem_upperEdge_or_mem_lowerEdge h01 with h0u | h0l
    · exact hcc ((connectedComponentIn_eq_iff hpM h0b).2
        ⟨e1.symm, fun _ => ⟨fun _ => h0u.2, fun _ => hpu.2⟩⟩)
    · have hxl' : ψ x' ∈ lowerEdge :=
        (mem_lowerEdge_iff_of_connectedComponentIn_eq hxb' h0b hxc').2 h0l
      have h1 := hs.lt hpe hxe' hpu hxl'
      have h2 : f t' < p.2 + c := h1
      rw [hg.upper _ hpu] at hm2
      rw [hg.lower _ h0l] at hg0
      linarith
    · have hxu : ψ x ∈ upperEdge :=
        (mem_upperEdge_iff_of_connectedComponentIn_eq hxb h0b hxc).2 h0u
      have h1 := hs.lt hxe hpe hxu hpl
      have h2 : p.2 < f t + c := h1
      rw [hg.lower _ hpl] at hm1
      rw [hg.upper _ h0u] at hg0
      linarith
    · exact hcc ((connectedComponentIn_eq_iff hpM h0b).2
        ⟨e1.symm, fun _ => ⟨fun h => absurd h (not_lt.2 hpl.2.le),
          fun h => absurd h (not_lt.2 h0l.2.le)⟩⟩)

/-- **The image of a trivial arc at the boundary.**  If `T'` is the union of the stated tangle
`T` of the surface with a trivial arc at the boundary, then under the shear by a suitable gauge
the image of `T'` is the union of the image of `T` with a trivial arc at the boundary of the
strip, with the same states. -/
theorem exists_isTrivialArcUnion_shear {μ ν : L}
    {T T' : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L}
    (hT : StatedTangle.IsTrivialArcUnion orientation μ ν T T') :
    ∃ (g : surface → ℝ) (c : ℝ) (hg : IsGauge g c) (hs : IsSeparatedBy T.1.1 c)
      (hs' : IsSeparatedBy T'.1.1 c),
      StatedTangle.IsTrivialArcUnion Bigon.orientation μ ν
        (T.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs))
        (T'.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs')) := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩ := hT
  obtain ⟨c, hc⟩ := exists_isSeparatedBy T'
  obtain ⟨g, c₀, hg, hconst⟩ := exists_isGauge_const c hψ
  have hs : IsSeparatedBy T.1.1 c := hc.of_ends fun p hp => by
    obtain ⟨l, hl⟩ := hp
    exact ⟨l, by rw [he]; exact Or.inl (Or.inl hl)⟩
  have hU : Prod.map ψ f '' upperEnd ⊆ T'.1.1 := fun q hq =>
    ends_subset_bands T' μ (by rw [he]; exact Or.inl (Or.inr ⟨hq, rfl⟩))
  have hV : Prod.map ψ f '' lowerEnd ⊆ T'.1.1 := fun q hq =>
    ends_subset_bands T' ν (by rw [he]; exact Or.inr ⟨hq, rfl⟩)
  exact ⟨g, c, hg, hs, hc, StatedTangle.isTrivialArcUnion_shear isMarkedEmbedding_val
    hg.contMDiff (hg.isShearable hs) (hg.isShearable hc) hψ hf hdisj hB he hconst
    (noEndBetween_shear hg hψ hconst hno hc (fun p hp _ => by rw [hB]; exact Or.inl hp) hV hU)⟩

/-- **The image of an exchange of states at the boundary.**  If three stated tangles of the
surface are related by an exchange of states at the boundary, then under the shear by a suitable
gauge their images are related by an exchange of states at the boundary of the strip, with the
same states. -/
theorem exists_isStateExchange_shear {μ ν : L}
    {T₁ T₂ T₃ : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L}
    (hT : StatedTangle.IsStateExchange orientation μ ν T₁ T₂ T₃) :
    ∃ (g : surface → ℝ) (c : ℝ) (hg : IsGauge g c) (hs₁ : IsSeparatedBy T₁.1.1 c)
      (hs₂ : IsSeparatedBy T₂.1.1 c) (hs₃ : IsSeparatedBy T₃.1.1 c),
      StatedTangle.IsStateExchange Bigon.orientation μ ν
        (T₁.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs₁))
        (T₂.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs₂))
        (T₃.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs₃)) := by
  obtain ⟨ψ, f, hψ, hf, h1, h3, h13, h21, hno, he1, he2⟩ := hT
  obtain ⟨c, hc⟩ := exists_isSeparatedBy T₁
  obtain ⟨g, c₀, hg, hconst⟩ := exists_isGauge_const c hψ
  have h31 : ∀ p, (∃ l, p ∈ T₃.1.2 l) → ∃ l, p ∈ T₁.1.2 l := fun p hp => by
    obtain ⟨l, hl⟩ := hp
    exact ⟨l, by rw [he1]; exact Or.inl (Or.inl hl)⟩
  have hU : ∀ q ∈ Prod.map ψ f '' upperEnd, q ∈ T₁.1.2 μ := fun q hq => by
    rw [he1]
    exact Or.inl (Or.inr ⟨hq, rfl⟩)
  have hV : ∀ q ∈ Prod.map ψ f '' lowerEnd, q ∈ T₁.1.2 ν := fun q hq => by
    rw [he1]
    exact Or.inr ⟨hq, rfl⟩
  have hs₂ : IsSeparatedBy T₂.1.1 c := hc.of_ends fun p hp => by
    obtain ⟨l, hl⟩ := hp
    rw [he2] at hl
    rcases hl with (hl | ⟨hl, -⟩) | ⟨hl, -⟩
    · exact h31 p ⟨l, hl⟩
    · exact ⟨μ, hU p hl⟩
    · exact ⟨ν, hV p hl⟩
  have hs₃ : IsSeparatedBy T₃.1.1 c := hc.of_ends h31
  refine ⟨g, c, hg, hc, hs₂, hs₃, StatedTangle.isStateExchange_shear isMarkedEmbedding_val
    hg.contMDiff (hg.isShearable hc) (hg.isShearable hs₂) (hg.isShearable hs₃) hψ hf h1 h3 h13
    h21 he1 he2 hconst
    (noEndBetween_shear hg hψ hconst hno hc (fun p hp hb => ?_)
      (fun q hq => ends_subset_bands T₁ ν (hV q hq))
      (fun q hq => ends_subset_bands T₁ μ (hU q hq)))⟩
  obtain ⟨l, hl⟩ := h31 p (exists_mem_ends T₃ hp hb)
  exact ends_subset_bands T₁ l hl

/-! ### The linear map -/

/-- Every stated tangle of the surface is separated after the lift by the weight of some
gauge. -/
theorem exists_isGauge_isSeparated (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) L) :
    ∃ (g : surface → ℝ) (c : ℝ), IsGauge g c ∧ IsSeparatedBy T.1.1 c := by
  obtain ⟨c, hc⟩ := exists_isSeparatedBy T
  obtain ⟨g, hg⟩ := exists_isGauge c
  exact ⟨g, c, hg, hc⟩

/-- The class in the stated skein module of the strip of the image of a stated tangle of the
surface under the shear by a gauge after whose lift the tangle is separated.  It does not depend
on the gauge (`Skein.BigonTriangle.gaugeClass_eq`). -/
def gaugeClass (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ) : StatedSkein Bigon.orientation R r :=
  StatedSkein.mk Bigon.orientation R r
    (T.shear isMarkedEmbedding_val
      (exists_isGauge_isSeparated T).choose_spec.choose_spec.1.contMDiff
      ((exists_isGauge_isSeparated T).choose_spec.choose_spec.1.isShearable
        (exists_isGauge_isSeparated T).choose_spec.choose_spec.2))

/-- The class of the sheared tangle, for any gauge after whose lift the tangle is separated. -/
theorem gaugeClass_eq {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ} {g : surface → ℝ} {c : ℝ} (hg : IsGauge g c)
    (hs : IsSeparatedBy T.1.1 c) :
    gaugeClass R r T = StatedSkein.mk Bigon.orientation R r
      (T.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)) :=
  StatedSkein.mk_eq_of_isotopic
    (isotopicB_shear_of_isGauge (exists_isGauge_isSeparated T).choose_spec.choose_spec.1 hg
      (exists_isGauge_isSeparated T).choose_spec.choose_spec.2 hs)

/-- **The shear by a gauge on stated skein modules.**  There is a linear map from the stated
skein module of the strip without the point `(1, 1/2)` to the stated skein module of the strip
which sends the class of every stated tangle `T` to the class of its image under the shear by
`g`, for every gauge `g` after the lift by whose weight `T` is separated. -/
theorem exists_linearMap_shear :
    ∃ G : StatedSkein orientation R r →ₗ[R] StatedSkein Bigon.orientation R r,
      ∀ (T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface) ℤˣ)
        (g : surface → ℝ) (c : ℝ) (hg : IsGauge g c) (hs : IsSeparatedBy T.1.1 c),
        G (StatedSkein.mk orientation R r T) = StatedSkein.mk Bigon.orientation R r
          (T.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)) := by
  refine (StatedSkein.exists_lift orientation R r (gaugeClass R r) ?_ ?_ ?_ ?_ ?_ ?_).imp
    fun G hG T g c hg hs => (hG T).trans (gaugeClass_eq R r hg hs)
  · intro T T' h
    obtain ⟨g, c, hg, hs, hs', hiso⟩ := exists_isotopicB_shear h
    rw [gaugeClass_eq R r hg hs, gaugeClass_eq R r hg hs']
    exact StatedSkein.mk_eq_of_isotopic hiso
  · intro Tp T0 Ti h
    obtain ⟨g, c, hg, hs⟩ := exists_isGauge_isSeparated Tp
    have he0 : Tp.1.2 = T0.1.2 := h.choose_spec.2.2.2.2.2.2.2.1
    have hei : Tp.1.2 = Ti.1.2 := h.choose_spec.2.2.2.2.2.2.2.2
    have hs0 : IsSeparatedBy T0.1.1 c := hs.of_ends fun p hp => by rwa [he0]
    have hsi : IsSeparatedBy Ti.1.1 c := hs.of_ends fun p hp => by rwa [hei]
    rw [gaugeClass_eq R r hg hs, gaugeClass_eq R r hg hs0, gaugeClass_eq R r hg hsi]
    exact StatedSkein.mk_skein (h.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)
      (hg.isShearable hs0) (hg.isShearable hsi))
  · intro T T' h
    obtain ⟨g, c, hg, hs⟩ := exists_isGauge_isSeparated T
    have he : T'.1.2 = T.1.2 := h.choose_spec.2.2.2
    have hs' : IsSeparatedBy T'.1.1 c := hs.of_ends fun p hp => by rwa [← he]
    rw [gaugeClass_eq R r hg hs, gaugeClass_eq R r hg hs']
    exact StatedSkein.mk_loop (h.shear isMarkedEmbedding_val hg.contMDiff (hg.isShearable hs)
      (hg.isShearable hs'))
  · intro T T' h
    obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear h
    rw [gaugeClass_eq R r hg hs, gaugeClass_eq R r hg hs']
    exact StatedSkein.mk_trivialArc hT
  · intro T T' h
    rcases h with h | h
    · obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear h
      rw [gaugeClass_eq R r hg hs']
      exact StatedSkein.mk_trivialArc_eq_zero (Or.inl hT)
    · obtain ⟨g, c, hg, hs, hs', hT⟩ := exists_isTrivialArcUnion_shear h
      rw [gaugeClass_eq R r hg hs']
      exact StatedSkein.mk_trivialArc_eq_zero (Or.inr hT)
  · intro T₁ T₂ T₃ h
    obtain ⟨g, c, hg, hs₁, hs₂, hs₃, hT⟩ := exists_isStateExchange_shear h
    rw [gaugeClass_eq R r hg hs₁, gaugeClass_eq R r hg hs₂, gaugeClass_eq R r hg hs₃]
    exact StatedSkein.mk_stateExchange hT

/-- **The filling map.**  There is a linear map from the stated skein module of the strip
without the point `(1, 1/2)` to the stated skein module of the strip which sends the class of
every separated stated tangle (`Skein.BigonTriangle.IsSeparated`: its ends on the upper right
edge are higher than its ends on the lower right edge) to the class of its filling
(`Skein.BigonTriangle.IsFill`: the same tangle, read in the strip). -/
theorem exists_linearMap_fill :
    ∃ Θ : StatedSkein orientation R r →ₗ[R] StatedSkein Bigon.orientation R r,
      ∀ T T', IsSeparated T → IsFill T T' →
        Θ (StatedSkein.mk orientation R r T) = StatedSkein.mk Bigon.orientation R r T' := by
  obtain ⟨G, hG⟩ := exists_linearMap_shear R r
  refine ⟨G, fun T T' hT hfill => ?_⟩
  have hg : IsGauge (fun _ : surface => (0 : ℝ)) 0 :=
    ⟨contMDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have himg : ∀ A : Set (surface × ℝ),
      shearMap (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) (fun _ => (0 : ℝ)) '' A = incl '' A :=
    fun A => image_congr fun q _ => Prod.ext rfl (add_zero q.2)
  rw [hG T _ 0 hg ((isSeparated_iff T).1 hT)]
  congr 1
  refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
  · rw [StatedTangle.shear_fst, himg, hfill.1]
  · rw [StatedTangle.shear_snd, himg, hfill.2 l]

end BigonTriangle

end Skein
