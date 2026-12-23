/-
The triple-point event of a moving polygon: three projected edges pass through a common point.
-/
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# The triple-point event

For three edges `a`, `b`, `c` of a polygonal configuration, seen through a projection onto the
plane, `Reidemeister.edgeTripleDet` is the concurrency determinant of the three projected lines.
On each of the three edges it decides the order of the crossings with the other two
(`Reidemeister.xParam_lt_iff`), so when it changes sign in a family of configurations all three
orders are reversed together.

`Reidemeister.eventually_projRegular_of_triple` is the global statement for a continuous family:
near a configuration in which all pairs of edges are regular pairs and the only points of the
plane that lie on three projected edges lie on three given edges `e`, `f`, `g`, every
configuration with nonzero concurrency determinant of `e`, `f`, `g` is regular.

`Reidemeister.tripleFlip_of_sign_change` is the resulting statement for polygons in space: when
the concurrency determinant changes sign at the time `τ₀`, the crossing patterns shortly before
and shortly after `τ₀` differ by `Reidemeister.Pattern.TripleFlip`.
-/

open Set Filter Topology Diagram

namespace Reidemeister

/-- For nonzero real numbers, a product is positive exactly when the factors have the same
sign. -/
theorem mul_pos_iff_of_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases ha.lt_or_gt with ha' | ha' <;> rcases hb.lt_or_gt with hb' | hb'
  · exact iff_of_true (mul_pos_of_neg_of_neg ha' hb')
      (iff_of_false (not_lt.mpr ha'.le) (not_lt.mpr hb'.le))
  · exact iff_of_false (not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le)
      (fun h => not_lt.mpr ha'.le (h.2 hb'))
  · exact iff_of_false (not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le)
      (fun h => not_lt.mpr hb'.le (h.1 ha'))
  · exact iff_of_true (mul_pos ha' hb') (iff_of_true ha' hb')

/-- For a nonzero real number, the opposite is positive exactly when the number is not. -/
theorem neg_pos_iff_of_ne_zero {a : ℝ} (ha : a ≠ 0) : 0 < -a ↔ ¬ 0 < a := by
  rcases ha.lt_or_gt with ha' | ha'
  · exact iff_of_true (neg_pos.mpr ha') (not_lt.mpr ha'.le)
  · exact iff_of_false (not_lt.mpr (neg_neg_of_pos ha').le) (not_not.mpr ha')

/-- A quotient by a nonzero real number is negative exactly when the product is. -/
theorem div_neg_iff_mul_neg {a b : ℝ} (hb : b ≠ 0) : a / b < 0 ↔ a * b < 0 := by
  have h2 : 0 < b ^ 2 := by positivity
  have e : a * b = a / b * b ^ 2 := by field_simp
  rw [e]
  constructor
  · intro h; exact mul_neg_of_neg_of_pos h h2
  · intro h
    by_contra hcon
    exact absurd h (not_lt.mpr (mul_nonneg (not_lt.mp hcon) h2.le))

/-- The propositional core of `xParam_lt_iff_of_edgeTripleDet_mul_neg`. -/
theorem flip_prop {X Y Tw Tv Tv' Dwb Dwc Dvb Dvc : Prop} (e1 : X ↔ (Tw ↔ (Dwb ↔ Dwc)))
    (e2 : Y ↔ (Tv' ↔ (Dvc ↔ Dvb))) (e3 : Tv' ↔ ¬ Tv) (key : Tw ↔ ¬ Tv) (hb : Dvb ↔ Dwb)
    (hc : Dvc ↔ Dwc) : X ↔ Y := by
  tauto

/-- The propositional core of `triangle_sides`. -/
theorem side_prop (T α β γ : Prop) :
    (((¬ T ↔ (¬ α ↔ γ)) ↔ α) ↔ ((T ↔ (¬ β ↔ ¬ γ)) ↔ β)) ∧
    (((T ↔ (α ↔ β)) ↔ ¬ α) ↔ ((¬ T ↔ (¬ γ ↔ ¬ β)) ↔ γ)) ∧
    (((¬ T ↔ (β ↔ α)) ↔ ¬ β) ↔ ((T ↔ (γ ↔ ¬ α)) ↔ ¬ γ)) := by
  tauto

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)) (z : E →L[ℝ] ℝ)

/-- The concurrency determinant of the projected lines of the edges `a`, `b`, `c`. -/
def edgeTripleDet (next : ι → ι) (v : ι → E) (a b c : ι) : ℝ :=
  tripleDet (π (v a)) (pdir π next v a) (π (v b)) (pdir π next v b) (π (v c)) (pdir π next v c)

variable {π z} {next : ι → ι}

theorem edgeTripleDet_rotate (v : ι → E) (a b c : ι) :
    edgeTripleDet π next v b c a = edgeTripleDet π next v a b c :=
  tripleDet_rotate _ _ _ _ _ _

theorem edgeTripleDet_swap (v : ι → E) (a b c : ι) :
    edgeTripleDet π next v a c b = -edgeTripleDet π next v a b c :=
  tripleDet_swap _ _ _ _ _ _

theorem edgeTripleDet_rotate' (v : ι → E) (a b c : ι) :
    edgeTripleDet π next v c a b = edgeTripleDet π next v a b c := by
  rw [edgeTripleDet_rotate v b c a, edgeTripleDet_rotate v a b c]

theorem edgeTripleDet_swap_left (v : ι → E) (a b c : ι) :
    edgeTripleDet π next v b a c = -edgeTripleDet π next v a b c := by
  rw [edgeTripleDet_swap v b c a, edgeTripleDet_rotate v a b c]

theorem edgeTripleDet_swap_ends (v : ι → E) (a b c : ι) :
    edgeTripleDet π next v c b a = -edgeTripleDet π next v a b c := by
  rw [edgeTripleDet_swap v c a b, edgeTripleDet_rotate' v a b c]

/-- The difference of the parameters, on the edge `a`, of the common points of its projected line
with the projected lines of the edges `b` and `c`. -/
theorem xParam_sub_xParam {v : ι → E} {a b c : ι}
    (hb : planeDet (pdir π next v a) (pdir π next v b) ≠ 0)
    (hc : planeDet (pdir π next v a) (pdir π next v c) ≠ 0) :
    xParam π next v a b - xParam π next v a c =
      -edgeTripleDet π next v a b c /
        (planeDet (pdir π next v a) (pdir π next v b) *
          planeDet (pdir π next v a) (pdir π next v c)) :=
  lineParam_sub_lineParam hb hc

/-- The order of two crossings on an edge in terms of the concurrency determinant. -/
theorem xParam_lt_iff {v : ι → E} {a b c : ι}
    (hb : planeDet (pdir π next v a) (pdir π next v b) ≠ 0)
    (hc : planeDet (pdir π next v a) (pdir π next v c) ≠ 0) :
    xParam π next v a b < xParam π next v a c ↔
      0 < edgeTripleDet π next v a b c *
        (planeDet (pdir π next v a) (pdir π next v b) *
          planeDet (pdir π next v a) (pdir π next v c)) := by
  rw [← sub_neg, xParam_sub_xParam hb hc, div_neg_iff_mul_neg (mul_ne_zero hb hc), neg_mul,
    neg_lt_zero]

/-- The two crossings on an edge lie at the same point exactly when the concurrency determinant
vanishes. -/
theorem xParam_eq_iff {v : ι → E} {a b c : ι}
    (hb : planeDet (pdir π next v a) (pdir π next v b) ≠ 0)
    (hc : planeDet (pdir π next v a) (pdir π next v c) ≠ 0) :
    xParam π next v a b = xParam π next v a c ↔ edgeTripleDet π next v a b c = 0 := by
  rw [← sub_eq_zero, xParam_sub_xParam hb hc, div_eq_zero_iff, neg_eq_zero,
    or_iff_left (mul_ne_zero hb hc)]

/-- The order of two crossings on an edge, when the concurrency determinant does not vanish, in
terms of signs. -/
theorem xParam_lt_iff_sign {v : ι → E} {a b c : ι}
    (hb : planeDet (pdir π next v a) (pdir π next v b) ≠ 0)
    (hc : planeDet (pdir π next v a) (pdir π next v c) ≠ 0)
    (hT : edgeTripleDet π next v a b c ≠ 0) :
    xParam π next v a b < xParam π next v a c ↔
      (0 < edgeTripleDet π next v a b c ↔
        (0 < planeDet (pdir π next v a) (pdir π next v b) ↔
          0 < planeDet (pdir π next v a) (pdir π next v c))) := by
  rw [xParam_lt_iff hb hc, mul_pos_iff_of_ne_zero hT (mul_ne_zero hb hc),
    mul_pos_iff_of_ne_zero hb hc]

/-- If `a`, `b`, `c` are the three edges `e`, `f`, `g` in some order, their concurrency
determinant is that of `e`, `f`, `g` up to sign. -/
theorem edgeTripleDet_ne_zero_of_perm {v : ι → E} {e f g a b c : ι}
    (hT : edgeTripleDet π next v e f g ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a = e ∨ a = f ∨ a = g) (hb : b = e ∨ b = f ∨ b = g) (hc : c = e ∨ c = f ∨ c = g) :
    edgeTripleDet π next v a b c ≠ 0 := by
  have r1 : edgeTripleDet π next v f g e = edgeTripleDet π next v e f g :=
    edgeTripleDet_rotate _ _ _ _
  have r2 : edgeTripleDet π next v g e f = edgeTripleDet π next v e f g :=
    edgeTripleDet_rotate' _ _ _ _
  have s0 : edgeTripleDet π next v e g f = -edgeTripleDet π next v e f g :=
    edgeTripleDet_swap _ _ _ _
  have s1 : edgeTripleDet π next v f e g = -edgeTripleDet π next v e f g :=
    edgeTripleDet_swap_left _ _ _ _
  have s2 : edgeTripleDet π next v g f e = -edgeTripleDet π next v e f g :=
    edgeTripleDet_swap_ends _ _ _ _
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | exact hT
    | (rw [r1]; exact hT)
    | (rw [r2]; exact hT)
    | (rw [s0]; exact neg_ne_zero.mpr hT)
    | (rw [s1]; exact neg_ne_zero.mpr hT)
    | (rw [s2]; exact neg_ne_zero.mpr hT)

/-- **Regularity around a triple point.**  In a continuous family of configurations, consider a
configuration in which all pairs of edges are regular pairs and in which two crossings on one
edge lie at the same point only if the three edges involved are `e`, `f`, `g`.  Then every
nearby configuration in which the concurrency determinant of `e`, `f`, `g` does not vanish is
regular. -/
theorem eventually_projRegular_of_triple [Finite ι] {X : Type*} [TopologicalSpace X]
    {v : X → ι → E} {x₀ : X} (hnext : Function.Injective next)
    (hv : ∀ a, ContinuousAt (fun x => v x a) x₀)
    (hpair : ∀ a b, PairRegular π next (v x₀) a b) {e f g : ι}
    (honly : ∀ a b c, Crosses π next (v x₀) a b → Crosses π next (v x₀) a c → b ≠ c →
      xParam π next (v x₀) a b = xParam π next (v x₀) a c →
        (a = e ∨ a = f ∨ a = g) ∧ (b = e ∨ b = f ∨ b = g) ∧ (c = e ∨ c = f ∨ c = g)) :
    ∀ᶠ x in 𝓝 x₀, edgeTripleDet π next (v x) e f g ≠ 0 → ProjRegular π next (v x) := by
  filter_upwards [eventually_of_pairRegular (z := (0 : E →L[ℝ] ℝ)) hnext hv hpair]
    with x hx hT
  obtain ⟨h0, h1, -, -, h4⟩ := hx
  refine ⟨h0, fun a b c hb hc hbc heq => ?_⟩
  have hb0 := (h1 a b).1 hb
  have hc0 := (h1 a c).1 hc
  by_cases h00 : xParam π next (v x₀) a b = xParam π next (v x₀) a c
  · obtain ⟨ha', hb', hc'⟩ := honly a b c hb0 hc0 hbc h00
    have hab : a ≠ b := fun h => not_crosses_self _ _ (h ▸ hb)
    have hac : a ≠ c := fun h => not_crosses_self _ _ (h ▸ hc)
    exact edgeTripleDet_ne_zero_of_perm hT hab hac hbc ha' hb' hc'
      ((xParam_eq_iff hb.1 hc.1).1 heq)
  · have i1 := h4 a b c hb0 hc0 h00
    have i2 := h4 a c b hc0 hb0 (Ne.symm h00)
    rw [heq] at i1 i2
    rcases Ne.lt_or_gt h00 with hlt | hgt
    · exact lt_irrefl _ (i1.2 hlt)
    · exact lt_irrefl _ (i2.2 hgt)

/-- If the concurrency determinant of three pairwise crossing edges has opposite signs in two
configurations in which the crossings have the same signs, then the order of the two crossings
on the first edge is opposite in the two configurations. -/
theorem xParam_lt_iff_of_edgeTripleDet_mul_neg {v w : ι → E} {a b c : ι}
    (hvb : Crosses π next v a b) (hvc : Crosses π next v a c)
    (hwb : Crosses π next w a b) (hwc : Crosses π next w a c)
    (hb : 0 < planeDet (pdir π next v a) (pdir π next v b) ↔
      0 < planeDet (pdir π next w a) (pdir π next w b))
    (hc : 0 < planeDet (pdir π next v a) (pdir π next v c) ↔
      0 < planeDet (pdir π next w a) (pdir π next w c))
    (hT : edgeTripleDet π next v a b c * edgeTripleDet π next w a b c < 0) :
    xParam π next w a b < xParam π next w a c ↔ xParam π next v a c < xParam π next v a b := by
  have hTv : edgeTripleDet π next v a b c ≠ 0 := fun h => by
    rw [h, zero_mul] at hT; exact lt_irrefl _ hT
  have hTw : edgeTripleDet π next w a b c ≠ 0 := fun h => by
    rw [h, mul_zero] at hT; exact lt_irrefl _ hT
  have hTv' : edgeTripleDet π next v a c b ≠ 0 := by
    rw [edgeTripleDet_swap]; exact neg_ne_zero.mpr hTv
  have e1 := xParam_lt_iff_sign hwb.1 hwc.1 hTw
  have e2 := xParam_lt_iff_sign hvc.1 hvb.1 hTv'
  have e3 : 0 < edgeTripleDet π next v a c b ↔ ¬ 0 < edgeTripleDet π next v a b c := by
    rw [edgeTripleDet_swap v a b c]; exact neg_pos_iff_of_ne_zero hTv
  have key : 0 < edgeTripleDet π next w a b c ↔ ¬ 0 < edgeTripleDet π next v a b c := by
    constructor
    · intro h1 h2
      exact absurd hT (not_lt.mpr (mul_pos h2 h1).le)
    · intro h1
      rcases hTw.lt_or_gt with h2 | h2
      · exfalso
        have h3 : edgeTripleDet π next v a b c < 0 :=
          lt_of_le_of_ne (not_lt.mp h1) hTv
        exact absurd hT (not_lt.mpr (mul_pos_of_neg_of_neg h3 h2).le)
      · exact h2
  exact flip_prop e1 e2 e3 key hb hc

/-- Three pairwise crossing edges whose projected lines do not pass through one point bound a
triangle: from each of the three edges, the two other edges are seen on sides that fit. -/
theorem triangle_sides {v : ι → E} {e f g : ι} (hef : Crosses π next v e f)
    (heg : Crosses π next v e g) (hfg : Crosses π next v f g)
    (hT : edgeTripleDet π next v e f g ≠ 0) :
    ((xParam π next v f e < xParam π next v f g ↔
        0 < planeDet (pdir π next v e) (pdir π next v f)) ↔
      (xParam π next v g e < xParam π next v g f ↔
        0 < planeDet (pdir π next v e) (pdir π next v g))) ∧
    ((xParam π next v e f < xParam π next v e g ↔
        0 < planeDet (pdir π next v f) (pdir π next v e)) ↔
      (xParam π next v g f < xParam π next v g e ↔
        0 < planeDet (pdir π next v f) (pdir π next v g))) ∧
    ((xParam π next v e g < xParam π next v e f ↔
        0 < planeDet (pdir π next v g) (pdir π next v e)) ↔
      (xParam π next v f g < xParam π next v f e ↔
        0 < planeDet (pdir π next v g) (pdir π next v f))) := by
  have hfe := hef.symm
  have hge := heg.symm
  have hgf := hfg.symm
  have n1 : edgeTripleDet π next v f e g ≠ 0 := by
    rw [edgeTripleDet_swap_left]; exact neg_ne_zero.mpr hT
  have n2 : edgeTripleDet π next v g e f ≠ 0 := by rw [edgeTripleDet_rotate']; exact hT
  have n3 : edgeTripleDet π next v g f e ≠ 0 := by
    rw [edgeTripleDet_swap_ends]; exact neg_ne_zero.mpr hT
  have n4 : edgeTripleDet π next v e g f ≠ 0 := by
    rw [edgeTripleDet_swap]; exact neg_ne_zero.mpr hT
  have n5 : edgeTripleDet π next v f g e ≠ 0 := by rw [edgeTripleDet_rotate]; exact hT
  have o1 := xParam_lt_iff_sign hfe.1 hfg.1 n1
  have o2 := xParam_lt_iff_sign hge.1 hgf.1 n2
  have o3 := xParam_lt_iff_sign hef.1 heg.1 hT
  have o4 := xParam_lt_iff_sign hgf.1 hge.1 n3
  have o5 := xParam_lt_iff_sign heg.1 hef.1 n4
  have o6 := xParam_lt_iff_sign hfg.1 hfe.1 n5
  have t1 : 0 < edgeTripleDet π next v f e g ↔ ¬ 0 < edgeTripleDet π next v e f g := by
    rw [edgeTripleDet_swap_left v e f g]; exact neg_pos_iff_of_ne_zero hT
  have t2 : 0 < edgeTripleDet π next v g e f ↔ 0 < edgeTripleDet π next v e f g := by
    rw [edgeTripleDet_rotate' v e f g]
  have t3 : 0 < edgeTripleDet π next v g f e ↔ ¬ 0 < edgeTripleDet π next v e f g := by
    rw [edgeTripleDet_swap_ends v e f g]; exact neg_pos_iff_of_ne_zero hT
  have t4 : 0 < edgeTripleDet π next v e g f ↔ ¬ 0 < edgeTripleDet π next v e f g := by
    rw [edgeTripleDet_swap v e f g]; exact neg_pos_iff_of_ne_zero hT
  have t5 : 0 < edgeTripleDet π next v f g e ↔ 0 < edgeTripleDet π next v e f g := by
    rw [edgeTripleDet_rotate v e f g]
  have d1 : 0 < planeDet (pdir π next v f) (pdir π next v e) ↔
      ¬ 0 < planeDet (pdir π next v e) (pdir π next v f) := by
    rw [planeDet_swap (pdir π next v e) (pdir π next v f)]; exact neg_pos_iff_of_ne_zero hef.1
  have d2 : 0 < planeDet (pdir π next v g) (pdir π next v e) ↔
      ¬ 0 < planeDet (pdir π next v e) (pdir π next v g) := by
    rw [planeDet_swap (pdir π next v e) (pdir π next v g)]; exact neg_pos_iff_of_ne_zero heg.1
  have d3 : 0 < planeDet (pdir π next v g) (pdir π next v f) ↔
      ¬ 0 < planeDet (pdir π next v f) (pdir π next v g) := by
    rw [planeDet_swap (pdir π next v f) (pdir π next v g)]; exact neg_pos_iff_of_ne_zero hfg.1
  rw [o1, o2, o3, o4, o5, o6, t1, t2, t3, t4, t5, d1, d2, d3]
  exact side_prop _ _ _ _

/-! ### The change of the crossing pattern -/

/-- **The triple-point event.**  Let `v τ` be a continuous family of polygonal configurations in
space and `τ₀` a time at which the configuration is embedded, all pairs of edges are regular
pairs, and the pairwise crossing edges `e`, `f`, `g` pass through one point of the shadow, while
no other three edges do.  If the concurrency determinant of `e`, `f`, `g` has opposite signs
shortly before and shortly after `τ₀`, then shortly before and shortly after `τ₀` the
configurations are in regular position, and their crossing patterns differ by the triple flip of
`e`, `f`, `g`. -/
theorem tripleFlip_of_sign_change [Finite ι] {next : ι → ι}
    {v : ℝ → ι → EuclideanSpace ℝ (Fin 3)} {τ₀ : ℝ}
    (hnext : Function.Injective next) (hv : ∀ a, ContinuousAt (fun τ => v τ a) τ₀)
    (hemb : IsEmbedded next (v τ₀))
    (hpair : ∀ a b, PairRegular shadowL next (v τ₀) a b) {e f g : ι}
    (hef : Crosses shadowL next (v τ₀) e f) (heg : Crosses shadowL next (v τ₀) e g)
    (hfg : Crosses shadowL next (v τ₀) f g)
    (hT0 : edgeTripleDet shadowL next (v τ₀) e f g = 0)
    (honly : ∀ a b c, Crosses shadowL next (v τ₀) a b → Crosses shadowL next (v τ₀) a c → b ≠ c →
      xParam shadowL next (v τ₀) a b = xParam shadowL next (v τ₀) a c →
        (a = e ∨ a = f ∨ a = g) ∧ (b = e ∨ b = f ∨ b = g) ∧ (c = e ∨ c = f ∨ c = g))
    (hsign : ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      edgeTripleDet shadowL next (v s) e f g * edgeTripleDet shadowL next (v t) e f g < 0) :
    ∃ δ > 0, ∀ s t, τ₀ - δ < s → s < τ₀ → τ₀ < t → t < τ₀ + δ →
      Regular next (v s) ∧ Regular next (v t) ∧
        (pattern next (v s)).TripleFlip (pattern next (v t)) e f g := by
  have E1 := eventually_of_pairRegular (z := heightL) hnext hv hpair
  have E2 := eventually_projRegular_of_triple hnext hv hpair honly
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (E1.and E2)
  obtain ⟨δ₀, hδ₀, hsgn⟩ := hsign
  refine ⟨min ε δ₀, lt_min hε hδ₀, fun s t hs1 hs2 ht1 ht2 => ?_⟩
  have hm1 := min_le_left ε δ₀
  have hm2 := min_le_right ε δ₀
  have hsd : dist s τ₀ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have htd : dist t τ₀ < ε := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨⟨-, hsc, hsl, hso, hsb⟩, hsR⟩ := hball hsd
  obtain ⟨⟨-, htc, htl, hto, htb⟩, htR⟩ := hball htd
  have hTT := hsgn s t (by linarith) hs2 ht1 (by linarith)
  have hTs : edgeTripleDet shadowL next (v s) e f g ≠ 0 := fun h => by
    rw [h, zero_mul] at hTT; exact lt_irrefl _ hTT
  have hTt : edgeTripleDet shadowL next (v t) e f g ≠ 0 := fun h => by
    rw [h, mul_zero] at hTT; exact lt_irrefl _ hTT
  have hgap : ∀ a b, Crosses shadowL next (v τ₀) a b →
      gap shadowL heightL next (v τ₀) a b ≠ 0 := fun a b hc =>
    hc.gap_ne_zero (fun _ _ => eq_of_shadowL_eq_of_heightL_eq) hemb
  -- the three crossings lie at the same point at time `τ₀`
  have q_e : xParam shadowL next (v τ₀) e f = xParam shadowL next (v τ₀) e g :=
    (xParam_eq_iff hef.1 heg.1).2 hT0
  have q_f : xParam shadowL next (v τ₀) f e = xParam shadowL next (v τ₀) f g :=
    (xParam_eq_iff hef.symm.1 hfg.1).2 (by rw [edgeTripleDet_swap_left, hT0, neg_zero])
  have q_g : xParam shadowL next (v τ₀) g e = xParam shadowL next (v τ₀) g f :=
    (xParam_eq_iff heg.symm.1 hfg.symm.1).2 (by rw [edgeTripleDet_rotate', hT0])
  -- dictionary for the two patterns
  have cs : ∀ a b, (pattern next (v s)).cross a b ↔ Crosses shadowL next (v τ₀) a b :=
    fun a b => cross_iff_crosses.trans (hsc a b)
  have ct : ∀ a b, (pattern next (v t)).cross a b ↔ Crosses shadowL next (v τ₀) a b :=
    fun a b => cross_iff_crosses.trans (htc a b)
  have bs : ∀ a b c, (pattern next (v s)).before a b c ↔
      xParam shadowL next (v s) a b < xParam shadowL next (v s) a c := by
    intro a b c
    show crossParam next (v s) a b < crossParam next (v s) a c ↔ _
    rw [crossParam_eq_xParam, crossParam_eq_xParam]
  have bt : ∀ a b c, (pattern next (v t)).before a b c ↔
      xParam shadowL next (v t) a b < xParam shadowL next (v t) a c := by
    intro a b c
    show crossParam next (v t) a b < crossParam next (v t) a c ↔ _
    rw [crossParam_eq_xParam, crossParam_eq_xParam]
  have os : ∀ a b, Crosses shadowL next (v τ₀) a b →
      ((pattern next (v s)).over a b ↔ 0 < gap shadowL heightL next (v τ₀) a b) :=
    fun a b hc => isOver_iff_gap_pos.trans (hso a b hc (hgap a b hc))
  have ot : ∀ a b, Crosses shadowL next (v τ₀) a b →
      ((pattern next (v t)).over a b ↔ 0 < gap shadowL heightL next (v τ₀) a b) :=
    fun a b hc => isOver_iff_gap_pos.trans (hto a b hc (hgap a b hc))
  have ls : ∀ a b, (pattern next (v s)).left a b ↔
      0 < planeDet (pdir shadowL next (v s) a) (pdir shadowL next (v s) b) :=
    fun a b => isLeft_iff_planeDet_pos
  have lt' : ∀ a b, (pattern next (v t)).left a b ↔
      0 < planeDet (pdir shadowL next (v t) a) (pdir shadowL next (v t) b) :=
    fun a b => isLeft_iff_planeDet_pos
  -- the crossings at the two times
  have sef := (hsc e f).2 hef
  have seg := (hsc e g).2 heg
  have sfg := (hsc f g).2 hfg
  have tef := (htc e f).2 hef
  have teg := (htc e g).2 heg
  have tfg := (htc f g).2 hfg
  have dd : ∀ a b, Crosses shadowL next (v τ₀) a b →
      (0 < planeDet (pdir shadowL next (v s) a) (pdir shadowL next (v s) b) ↔
        0 < planeDet (pdir shadowL next (v t) a) (pdir shadowL next (v t) b)) :=
    fun a b hc => (hsl a b hc).trans (htl a b hc).symm
  have hsum : gap shadowL heightL next (v τ₀) e f + gap shadowL heightL next (v τ₀) f g +
      gap shadowL heightL next (v τ₀) g e = 0 := by
    simp only [gap]
    rw [q_e, q_f, q_g]
    ring
  have sides := triangle_sides sef seg sfg hTs
  refine ⟨regular_iff_projRegular.2 (hsR hTs), regular_iff_projRegular.2 (htR hTt), ?_⟩
  refine
    { ne := ⟨fun h => not_crosses_self (v τ₀) e (by rw [← h] at hef; exact hef),
        fun h => not_crosses_self (v τ₀) e (by rw [← h] at heg; exact heg),
        fun h => not_crosses_self (v τ₀) f (by rw [← h] at hfg; exact hfg)⟩
      cross_ef := (cs e f).2 hef
      cross_eg := (cs e g).2 heg
      cross_fg := (cs f g).2 hfg
      cross := fun a b => (cs a b).trans (ct a b).symm
      over := fun a b hc => (os a b ((cs a b).1 hc)).trans (ot a b ((cs a b).1 hc)).symm
      left := fun a b hc => ((ls a b).trans (dd a b ((cs a b).1 hc))).trans (lt' a b).symm
      flip_e := ?_
      flip_f := ?_
      flip_g := ?_
      before := ?_
      adj_e := ?_
      adj_f := ?_
      adj_g := ?_
      acyclic := ?_
      side_e := ?_
      side_f := ?_
      side_g := ?_ }
  · rw [bt, bs]
    exact xParam_lt_iff_of_edgeTripleDet_mul_neg sef seg tef teg (dd e f hef) (dd e g heg) hTT
  · rw [bt, bs]
    refine xParam_lt_iff_of_edgeTripleDet_mul_neg sef.symm sfg tef.symm tfg (dd f e hef.symm)
      (dd f g hfg) ?_
    rw [edgeTripleDet_swap_left (v s) e f g, edgeTripleDet_swap_left (v t) e f g, neg_mul_neg]
    exact hTT
  · rw [bt, bs]
    refine xParam_lt_iff_of_edgeTripleDet_mul_neg seg.symm sfg.symm teg.symm tfg.symm
      (dd g e heg.symm) (dd g f hfg.symm) ?_
    rw [edgeTripleDet_rotate' (v s) e f g, edgeTripleDet_rotate' (v t) e f g]
    exact hTT
  · intro a b c hb hc hnot
    have hb0 := (cs a b).1 hb
    have hc0 := (cs a c).1 hc
    rw [bs, bt]
    by_cases hbc : b = c
    · subst hbc
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · have hne : xParam shadowL next (v τ₀) a b ≠ xParam shadowL next (v τ₀) a c :=
        fun heq => hnot (honly a b c hb0 hc0 hbc heq)
      exact (hsb a b c hb0 hc0 hne).trans (htb a b c hb0 hc0 hne).symm
  · intro d hd hdf hdg
    have hd0 := (cs e d).1 hd
    have hde : d ≠ e := fun h => not_crosses_self (v τ₀) e (by rw [h] at hd0; exact hd0)
    have n1 : xParam shadowL next (v τ₀) e d ≠ xParam shadowL next (v τ₀) e f := fun heq => by
      obtain ⟨-, h2, -⟩ := honly e d f hd0 hef hdf heq
      rcases h2 with h | h | h
      · exact hde h
      · exact hdf h
      · exact hdg h
    have n2 : xParam shadowL next (v τ₀) e d ≠ xParam shadowL next (v τ₀) e g := by
      rw [← q_e]; exact n1
    rw [bs, bs]
    have i1 := hsb e d f hd0 hef n1
    have i2 := hsb e d g hd0 heg n2
    rw [q_e] at i1
    exact i1.trans i2.symm
  · intro d hd hde hdg
    have hd0 := (cs f d).1 hd
    have hdf : d ≠ f := fun h => not_crosses_self (v τ₀) f (by rw [h] at hd0; exact hd0)
    have n1 : xParam shadowL next (v τ₀) f d ≠ xParam shadowL next (v τ₀) f e := fun heq => by
      obtain ⟨-, h2, -⟩ := honly f d e hd0 hef.symm hde heq
      rcases h2 with h | h | h
      · exact hde h
      · exact hdf h
      · exact hdg h
    have n2 : xParam shadowL next (v τ₀) f d ≠ xParam shadowL next (v τ₀) f g := by
      rw [← q_f]; exact n1
    rw [bs, bs]
    have i1 := hsb f d e hd0 hef.symm n1
    have i2 := hsb f d g hd0 hfg n2
    rw [q_f] at i1
    exact i1.trans i2.symm
  · intro d hd hde hdf
    have hd0 := (cs g d).1 hd
    have hdg : d ≠ g := fun h => not_crosses_self (v τ₀) g (by rw [h] at hd0; exact hd0)
    have n1 : xParam shadowL next (v τ₀) g d ≠ xParam shadowL next (v τ₀) g e := fun heq => by
      obtain ⟨-, h2, -⟩ := honly g d e hd0 heg.symm hde heq
      rcases h2 with h | h | h
      · exact hde h
      · exact hdf h
      · exact hdg h
    have n2 : xParam shadowL next (v τ₀) g d ≠ xParam shadowL next (v τ₀) g f := by
      rw [← q_g]; exact n1
    rw [bs, bs]
    have i1 := hsb g d e hd0 heg.symm n1
    have i2 := hsb g d f hd0 hfg.symm n2
    rw [q_g] at i1
    exact i1.trans i2.symm
  · constructor
    · rintro ⟨h1, h2, h3⟩
      have a1 := (os e f hef).1 h1
      have a2 := (os f g hfg).1 h2
      have a3 := (os g e heg.symm).1 h3
      linarith
    · rintro ⟨h1, h2, h3⟩
      have a1 := (os f e hef.symm).1 h1
      have a2 := (os g f hfg.symm).1 h2
      have a3 := (os e g heg).1 h3
      rw [gap_swap] at a1 a2 a3
      linarith
  · rw [bs, bs, ls, ls]
    exact sides.1
  · rw [bs, bs, ls, ls]
    exact sides.2.1
  · rw [bs, bs, ls, ls]
    exact sides.2.2

end Reidemeister
