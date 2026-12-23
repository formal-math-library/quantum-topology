/-
Two parallel circles and an oval in the ring, crossing its two cuts in the points of a cable.
-/
import Canon.Lemmas.Skein.RingGraph

/-!
# Two strands in the ring

The ring of `Canon.Lemmas.Skein.RingGraph` is cut into two halves along two segments.  Two
concentric circles cross each segment at the heights `±1/2`, and so does an oval which goes round
neither hole.  In the right half both consist of two arcs across; in the left half the circles
consist of two arcs across and the oval of two arcs that turn back.

## Main results

* `Skein.RingGraph.circles_right`, `Skein.RingGraph.circles_left`,
  `Skein.RingGraph.oval_right`, `Skein.RingGraph.oval_left`: the arcs and their ends.
* `Skein.RingGraph.circles_inter_cut`, `Skein.RingGraph.oval_inter_cut`: the crossings.
* `Skein.RingGraph.exists_framedLink_circles`, `Skein.RingGraph.exists_framedLink_oval`: the
  vertical bands over them are framed links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RingGraph

/-- The ring unrolled: the point with the radius of `p.2` and the angle `π p.1`. -/
def unroll (p : ℝ × ℝ) : region := half true p

/-- The left half ring is the ring unrolled backwards. -/
theorem half_false_eq (q : ℝ × ℝ) : half false q = unroll (-q.1, q.2) := by
  apply Subtype.ext
  show halfPlane false q = halfPlane true (-q.1, q.2)
  simp [halfPlane, sign, mul_neg]

/-- The unrolled ring has period `2`. -/
theorem unroll_add_two_int (u s : ℝ) (k : ℤ) : unroll (u + 2 * k, s) = unroll (u, s) := by
  apply Subtype.ext
  show halfPlane true (u + 2 * k, s) = halfPlane true (u, s)
  simp only [halfPlane]
  rw [show Real.pi * (u + 2 * k) = Real.pi * u + k * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Points of the unrolled ring are equal only with equal radii and angles. -/
theorem unroll_eq {p p' : ℝ × ℝ} (h : unroll p = unroll p') :
    p.2 = p'.2 ∧ ∃ k : ℤ, p'.1 = p.1 + 2 * k := by
  have hv : halfPlane true p = halfPlane true p' := congrArg Subtype.val h
  have hr : radius p.2 = radius p'.2 := by rw [← norm_halfPlane true p, hv, norm_halfPlane]
  have hrpos : radius p'.2 ≠ 0 := (zero_lt_one.trans (radius_mem_Ioo _).1).ne'
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hv
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hv
  simp [halfPlane_apply_zero, halfPlane_apply_one, hr, sign, hrpos] at h0 h1
  have hc : Real.cos (Real.pi * p'.1 - Real.pi * p.1) = 1 := by
    rw [Real.cos_sub, h0, h1]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * p'.1)]
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  exact ⟨radius_strictMono.injective hr, n, mul_left_cancel₀ Real.pi_pos.ne' (by linarith)⟩

/-- An integer of absolute value less than one is zero. -/
theorem int_eq_zero {k : ℤ} (h₁ : (-1 : ℝ) < k) (h₂ : (k : ℝ) < 1) : k = 0 := by
  have : -1 < k := by exact_mod_cast h₁
  have : k < 1 := by exact_mod_cast h₂
  omega

/-- The height `-1/2` or `1/2` of one of the two strands. -/
def height (k : Bool) : ℝ := if k then 1 / 2 else -1 / 2

/-- The point of the strand `k` on the cut `b`. -/
def cutPoint (q : Bool × Bool) : region := unroll (if q.1 then 1 else 0, height q.2)

/-- The two concentric circles. -/
def circles : Set region := unroll '' (univ ×ˢ range height)

/-- The oval, unrolled: an ellipse through the points at the heights `±1/2` over `0` and `1`. -/
def ellipse : Set (ℝ × ℝ) := {p | ((p.1 - 1 / 2) / (5 / 6)) ^ 2 + (p.2 / (5 / 8)) ^ 2 = 1}

/-- The oval. -/
def oval : Set region := unroll '' ellipse

/-- The extent of the unrolled oval. -/
theorem ellipse_bounds {p : ℝ × ℝ} (hp : p ∈ ellipse) :
    p.1 ∈ Icc (-1 / 3 : ℝ) (4 / 3) ∧ p.2 ∈ Icc (-5 / 8 : ℝ) (5 / 8) := by
  have h : ((p.1 - 1 / 2) / (5 / 6)) ^ 2 + (p.2 / (5 / 8)) ^ 2 = 1 := hp
  have h1 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
    (by linarith [sq_nonneg (p.2 / (5 / 8))] : ((p.1 - 1 / 2) / (5 / 6)) ^ 2 ≤ 1))
  have h2 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1
    (by linarith [sq_nonneg ((p.1 - 1 / 2) / (5 / 6))] : (p.2 / (5 / 8)) ^ 2 ≤ 1))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The circles and the oval lie in the ring. -/
theorem subset_image_union :
    circles ⊆ half true '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ half false '' (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      oval ⊆ half true '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ half false '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have h : ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → unroll p ∈
      half true '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ half false '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    intro p hp
    rw [image_union]
    exact show ‖halfPlane true p‖ ∈ _ from
      (norm_halfPlane true p).symm ▸ image_radius ▸ mem_image_of_mem _ hp
  constructor
  · rintro _ ⟨p, ⟨-, k, hk⟩, rfl⟩
    exact h p (by rw [← hk]; cases k <;> norm_num [height])
  · rintro _ ⟨p, hp, rfl⟩
    have := (ellipse_bounds hp).2
    exact h p ⟨by linarith [this.1], by linarith [this.2]⟩

/-- In two disjoint compact preconnected pieces the component of a point is its piece. -/
theorem connectedComponentIn_union {X : Type*} [TopologicalSpace X] [T2Space X] {P Q : Set X}
    (hP : IsCompact P) (hQ : IsCompact Q) (hPc : IsPreconnected P) (hd : Disjoint P Q)
    {x : X} (hx : x ∈ P) : connectedComponentIn (P ∪ Q) x = P := by
  refine Subset.antisymm (fun y hy => ?_) (hPc.subset_connectedComponentIn hx subset_union_left)
  rcases connectedComponentIn_subset _ _ hy with h | h
  · exact h
  · obtain ⟨z, -, hzP, hzQ⟩ := isPreconnected_closed_iff.1
      (isPreconnected_connectedComponentIn (F := P ∪ Q) (x := x)) P Q hP.isClosed hQ.isClosed
      (connectedComponentIn_subset _ _)
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩ ⟨y, hy, h⟩
    exact absurd hzQ (disjoint_left.1 hd hzP)

/-- The set `S` consists of two arcs, the arc `i` having the two ends `cutPoint (f i b)`. -/
def IsTwoArcs (S : Set region) (f : Bool → Bool → Bool × Bool) : Prop :=
  ∀ x ∈ S, ∃ i, connectedComponentIn S x ∩ range cutPoint =
    {cutPoint (f i false), cutPoint (f i true)}

/-- Two compact preconnected pieces, each with its own ends, are two arcs. -/
theorem isTwoArcs_of_pieces {S : Set region} {f : Bool → Bool → Bool × Bool}
    (P : Bool → Set (ℝ × ℝ)) (hS : S = unroll '' P false ∪ unroll '' P true)
    (hc : ∀ i, IsCompact (P i)) (hp : ∀ i, IsPreconnected (P i))
    (hd : Disjoint (unroll '' P false) (unroll '' P true))
    (hmem : ∀ i b, cutPoint (f i b) ∈ unroll '' P i)
    (hend : ∀ i q, cutPoint q ∈ unroll '' P i → ∃ b, q = f i b) : IsTwoArcs S f := by
  have hcont : Continuous unroll := (contMDiff_half true).continuous
  have hcc : ∀ i, IsCompact (unroll '' P i) := fun i => (hc i).image hcont
  have hpc : ∀ i, IsPreconnected (unroll '' P i) := fun i => (hp i).image _ hcont.continuousOn
  have hi : ∀ i, unroll '' P i ∩ range cutPoint = {cutPoint (f i false), cutPoint (f i true)} := by
    intro i
    ext y
    constructor
    · rintro ⟨hy, q, rfl⟩
      obtain ⟨b, rfl⟩ := hend i q hy
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> exact ⟨hmem i _, mem_range_self _⟩
  intro x hx
  rw [hS] at hx ⊢
  rcases hx with h | h
  · exact ⟨false, by rw [connectedComponentIn_union (hcc _) (hcc _) (hpc _) hd h, hi]⟩
  · refine ⟨true, ?_⟩
    rw [union_comm, connectedComponentIn_union (hcc _) (hcc _) (hpc _) hd.symm h, hi]

/-- Two pieces of horizontal segments at the two heights are two arcs across. -/
theorem isTwoArcs_segments {a : ℝ} (ha : a = 0 ∨ a = -1) :
    IsTwoArcs (unroll '' (Icc a (a + 1) ×ˢ range height)) fun k b => (b, k) := by
  refine isTwoArcs_of_pieces (fun k => Icc a (a + 1) ×ˢ {height k}) ?_
    (fun _ => isCompact_Icc.prod isCompact_singleton)
    (fun _ => isPreconnected_Icc.prod isPreconnected_singleton) ?_ ?_ ?_
  · rw [← Set.image_union]
    congr 1
    ext p
    simp only [mem_prod, mem_range, mem_union, mem_singleton_iff, Bool.exists_bool]
    tauto
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    have h2 := (unroll_eq h).1
    rw [show p.2 = _ from hp.2, show p'.2 = _ from hp'.2] at h2
    norm_num [height] at h2
  · intro k b
    rcases ha with rfl | rfl <;> cases b
    · exact ⟨(0, height k), ⟨by norm_num, rfl⟩, rfl⟩
    · exact ⟨(1, height k), ⟨by norm_num, rfl⟩, rfl⟩
    · exact ⟨(0, height k), ⟨by norm_num, rfl⟩, rfl⟩
    · refine ⟨(-1, height k), ⟨by norm_num, rfl⟩, ?_⟩
      have := unroll_add_two_int (-1) (height k) 1
      norm_num at this ⊢
      exact this.symm
  · rintro k ⟨b, k'⟩ ⟨p, hp, h⟩
    have h2 := (unroll_eq h).1
    rw [show p.2 = _ from hp.2] at h2
    exact ⟨b, by cases k <;> cases k' <;> norm_num [height] at h2 <;> rfl⟩

/-- The two circles meet a half ring in two arcs across. -/
theorem circles_inter (a : ℝ) :
    circles ∩ unroll '' (Icc a (a + 1) ×ˢ Icc (-1) 1) =
      unroll '' (Icc a (a + 1) ×ˢ range height) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, q, hq, h⟩
    exact ⟨q, ⟨hq.1, by rw [(unroll_eq h).1]; exact hp.2⟩, h⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨k, hk⟩ := hq.2
    exact ⟨⟨q, ⟨trivial, hq.2⟩, rfl⟩, ⟨q, ⟨hq.1, by rw [← hk]; cases k <;> norm_num [height]⟩,
      rfl⟩⟩

/-- The left half ring, unrolled. -/
theorem image_half_false :
    half false '' (Icc 0 1 ×ˢ Icc (-1) 1) = unroll '' (Icc (-1) (-1 + 1) ×ˢ Icc (-1) 1) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(-q.1, q.2), ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩,
      (half_false_eq q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(-q.1, q.2), ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩, by
      rw [half_false_eq]; simp⟩

/-- In the right half the circles are two arcs across. -/
theorem circles_right :
    IsTwoArcs (circles ∩ half true '' (Icc 0 1 ×ˢ Icc (-1) 1)) fun k b => (b, k) := by
  have h := circles_inter 0
  rw [zero_add] at h
  have := isTwoArcs_segments (a := 0) (Or.inl rfl)
  rw [zero_add] at this
  exact h.symm ▸ this

/-- In the left half the circles are two arcs across. -/
theorem circles_left :
    IsTwoArcs (circles ∩ half false '' (Icc 0 1 ×ˢ Icc (-1) 1)) fun k b => (b, k) := by
  rw [image_half_false, circles_inter]
  exact isTwoArcs_segments (Or.inr rfl)

/-- The upper or the lower arc of the unrolled oval over a point between `0` and `1`. -/
def bulge (k : Bool) (u : ℝ) : ℝ :=
  2 * height k * (5 / 8 * Real.sqrt (1 - ((u - 1 / 2) / (5 / 6)) ^ 2))

/-- The right or the left cap of the unrolled oval over a height between `-1/2` and `1/2`. -/
def cap (b : Bool) (s : ℝ) : ℝ :=
  1 / 2 + 2 * height b * (5 / 6 * Real.sqrt (1 - (s / (5 / 8)) ^ 2))

/-- The square root in `bulge` and in `cap` at an end. -/
theorem sqrt_sixteen : Real.sqrt (16 / 25) = 4 / 5 := by
  rw [show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The square root in `cap` at an end. -/
theorem sqrt_nine : Real.sqrt (9 / 25) = 3 / 5 := by
  rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The ends of the bulges. -/
theorem bulge_end (k b : Bool) : bulge k (if b then 1 else 0) = height k := by
  have e : 1 - (((if b then 1 else 0 : ℝ) - 1 / 2) / (5 / 6)) ^ 2 = 16 / 25 := by
    cases b <;> norm_num
  rw [bulge, e, sqrt_sixteen]; ring

/-- The ends of the caps. -/
theorem cap_end (b k : Bool) : cap b (height k) = if b then 1 else 0 := by
  have e : 1 - (height k / (5 / 8)) ^ 2 = 9 / 25 := by cases k <;> norm_num [height]
  rw [cap, e, sqrt_nine]
  cases b <;> norm_num [height]

/-- Between `0` and `1` the bulges are beyond the heights `±1/2`. -/
theorem half_le_bulge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ bulge true u ∧ bulge false u ≤ -(1 / 2) ∧ bulge true u ≤ 1 := by
  have h : (16 / 25 : ℝ) ≤ 1 - ((u - 1 / 2) / (5 / 6)) ^ 2 := by nlinarith [hu.1, hu.2]
  have h45 := Real.sqrt_le_sqrt h
  rw [sqrt_sixteen] at h45
  have h1 : Real.sqrt (1 - ((u - 1 / 2) / (5 / 6)) ^ 2) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ((u - 1 / 2) / (5 / 6))])
  refine ⟨?_, ?_, ?_⟩ <;> simp only [bulge, height] <;> norm_num <;> linarith

/-- Between the heights `±1/2` the caps lie outside `[0, 1]`. -/
theorem cap_bounds {s : ℝ} (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    cap false s ∈ Icc (-1 / 3 : ℝ) 0 ∧ cap true s ∈ Icc (1 : ℝ) (4 / 3) := by
  have h : (9 / 25 : ℝ) ≤ 1 - (s / (5 / 8)) ^ 2 := by nlinarith [hs.1, hs.2]
  have h35 := Real.sqrt_le_sqrt h
  rw [sqrt_nine] at h35
  have h1 : Real.sqrt (1 - (s / (5 / 8)) ^ 2) ≤ 1 :=
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (s / (5 / 8))])
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [cap, height] <;>
    simp only [Bool.false_eq_true, if_false, if_true] <;> linarith

/-- Over `[0, 1]` the unrolled oval is its two bulges. -/
theorem mem_ellipse_bulge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (u, s) ∈ ellipse ↔ ∃ k, s = bulge k u := by
  have h0 : 0 ≤ 1 - ((u - 1 / 2) / (5 / 6)) ^ 2 := by nlinarith [hu.1, hu.2]
  have hb : ∀ k, bulge k u ^ 2 = (5 / 8) ^ 2 * (1 - ((u - 1 / 2) / (5 / 6)) ^ 2) := fun k => by
    rw [bulge, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h0]
    cases k <;> norm_num [height]
  constructor
  · intro h
    have h' : s ^ 2 = bulge true u ^ 2 := by
      have h'' : ((u - 1 / 2) / (5 / 6)) ^ 2 + (s / (5 / 8)) ^ 2 = 1 := h
      rw [hb]; linear_combination (5 / 8 : ℝ) ^ 2 * h''
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h'' | h''
    · exact ⟨true, h''⟩
    · exact ⟨false, by rw [h'']; simp [bulge, height]; ring⟩
  · rintro ⟨k, rfl⟩
    show ((u - 1 / 2) / (5 / 6)) ^ 2 + (bulge k u / (5 / 8)) ^ 2 = 1
    rw [div_pow (bulge k u), hb]; ring

/-- Outside `[0, 1]` the unrolled oval is its two caps. -/
theorem mem_ellipse_cap {u s : ℝ} :
    ((u, s) ∈ ellipse ∧ (u ≤ 0 ∨ 1 ≤ u)) ↔ ∃ b, s ∈ Icc (-1 / 2 : ℝ) (1 / 2) ∧ u = cap b s := by
  have hc : ∀ b, s ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      (cap b s - 1 / 2) ^ 2 = (5 / 6) ^ 2 * (1 - (s / (5 / 8)) ^ 2) := fun b hs => by
    rw [cap, add_sub_cancel_left, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by nlinarith [hs.1, hs.2])]
    cases b <;> norm_num [height]
  constructor
  · rintro ⟨h, hu⟩
    have h' : ((u - 1 / 2) / (5 / 6)) ^ 2 + (s / (5 / 8)) ^ 2 = 1 := h
    have hu4 : 1 / 4 ≤ (u - 1 / 2) ^ 2 := by rcases hu with h₀ | h₁ <;> nlinarith
    have hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      have hs2 : s ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith
      have := abs_le.1 (abs_le_of_sq_le_sq hs2 (by norm_num))
      exact ⟨by linarith [this.1], this.2⟩
    have h2 : (u - 1 / 2) ^ 2 = (cap true s - 1 / 2) ^ 2 := by
      rw [hc true hs]; linear_combination (5 / 6 : ℝ) ^ 2 * h'
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h'' | h''
    · exact ⟨true, hs, by linarith⟩
    · refine ⟨false, hs, ?_⟩
      simp [cap, height] at h'' ⊢; linarith
  · rintro ⟨b, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · show ((cap b s - 1 / 2) / (5 / 6)) ^ 2 + (s / (5 / 8)) ^ 2 = 1
      rw [div_pow (cap b s - 1 / 2), hc b hs]; ring
    · cases b
      · exact Or.inl (cap_bounds hs).1.2
      · exact Or.inr (cap_bounds hs).2.1

/-- In the right half the oval is two arcs across. -/
theorem oval_right :
    IsTwoArcs (oval ∩ half true '' (Icc 0 1 ×ˢ Icc (-1) 1)) fun k b => (b, k) := by
  refine isTwoArcs_of_pieces (fun k => (fun u => (u, bulge k u)) '' Icc 0 1) ?_
    (fun k => isCompact_Icc.image (by unfold bulge; fun_prop))
    (fun k => isPreconnected_Icc.image _ (by unfold bulge; fun_prop)) ?_ ?_ ?_
  · rw [← Set.image_union]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, q, hq, h⟩
      obtain ⟨h2, k, hk⟩ := unroll_eq (show unroll q = unroll p from h)
      have hb := (ellipse_bounds hp).1
      have hk0 : k = 0 := int_eq_zero (by linarith [hb.1, hq.1.2]) (by linarith [hb.2, hq.1.1])
      have hpq : p = q := Prod.ext (by simp [hk, hk0]) h2.symm
      subst hpq
      obtain ⟨j, hj⟩ := (mem_ellipse_bulge hq.1 p.2).1 hp
      refine ⟨p, ?_, rfl⟩
      cases j
      · exact Or.inl ⟨p.1, hq.1, Prod.ext rfl hj.symm⟩
      · exact Or.inr ⟨p.1, hq.1, Prod.ext rfl hj.symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩
      all_goals
        refine ⟨⟨_, (mem_ellipse_bulge hu _).2 ⟨_, rfl⟩, rfl⟩, _, ⟨hu, ?_⟩, rfl⟩
        obtain ⟨h1, h2, h3⟩ := half_le_bulge hu
      · have : bulge false u = -bulge true u := by simp [bulge, height]; ring
        constructor <;> linarith
      · constructor <;> linarith
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨u', hu', rfl⟩, h⟩
    have h2 : bulge true u' = bulge false u := (unroll_eq h).1
    linarith [(half_le_bulge hu).2.1, (half_le_bulge hu').1]
  · intro k b
    exact ⟨(if b then 1 else 0, bulge k (if b then 1 else 0)),
      ⟨_, by cases b <;> norm_num, rfl⟩, by rw [bulge_end]; rfl⟩
  · rintro k ⟨b, k'⟩ ⟨_, ⟨u, hu, rfl⟩, h⟩
    have h2 : bulge k u = height k' := (unroll_eq h).1
    obtain ⟨h1, h3, -⟩ := half_le_bulge hu
    refine ⟨b, ?_⟩
    cases k <;> cases k' <;> simp [height] at h2 ⊢ <;> linarith

/-- In the left half the oval is two arcs that turn back. -/
theorem oval_left :
    IsTwoArcs (oval ∩ half false '' (Icc 0 1 ×ˢ Icc (-1) 1)) fun b k => (b, k) := by
  refine isTwoArcs_of_pieces (fun b => (fun s => (cap b s, s)) '' Icc (-1 / 2 : ℝ) (1 / 2)) ?_
    (fun b => isCompact_Icc.image (by unfold cap; fun_prop))
    (fun b => isPreconnected_Icc.image _ (by unfold cap; fun_prop)) ?_ ?_ ?_
  · rw [image_half_false, ← Set.image_union]
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, q, hq, h⟩
      obtain ⟨h2, k, hk⟩ := unroll_eq (show unroll q = unroll p from h)
      have hb := (ellipse_bounds hp).1
      have hk' : (k : ℝ) ≤ 1 / 2 * (4 / 3 + 1) := by linarith [hb.2, hq.1.1]
      have hu : p.1 ≤ 0 ∨ 1 ≤ p.1 := by
        rcases le_or_gt k 0 with h0 | h0
        · exact Or.inl (by
            have : (k : ℝ) ≤ 0 := by exact_mod_cast h0
            linarith [hq.1.2])
        · exact Or.inr (by
            have : (1 : ℝ) ≤ k := by exact_mod_cast h0
            linarith [hq.1.1])
      obtain ⟨b, hs, hpb⟩ := mem_ellipse_cap.1 ⟨(Prod.mk.eta (p := p)).symm ▸ hp, hu⟩
      refine ⟨p, ?_, rfl⟩
      cases b
      · exact Or.inl ⟨p.2, hs, Prod.ext hpb.symm rfl⟩
      · exact Or.inr ⟨p.2, hs, Prod.ext hpb.symm rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, rfl⟩
      · refine ⟨⟨_, (mem_ellipse_cap.2 ⟨false, hs, rfl⟩).1, rfl⟩, (cap false s, s),
          ⟨⟨?_, ?_⟩, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩ <;>
          linarith [(cap_bounds hs).1.1, (cap_bounds hs).1.2]
      · refine ⟨⟨_, (mem_ellipse_cap.2 ⟨true, hs, rfl⟩).1, rfl⟩,
          (cap true s + 2 * ((-1 : ℤ) : ℝ), s),
          ⟨⟨?_, ?_⟩, by linarith [hs.1], by linarith [hs.2]⟩, unroll_add_two_int _ _ _⟩ <;>
          push_cast <;> linarith [(cap_bounds hs).2.1, (cap_bounds hs).2.2]
  · rw [disjoint_left]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨s', hs', rfl⟩, h⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, cap false s = cap true s' + 2 * k := (unroll_eq h).2
    have h1 := (cap_bounds hs).1
    have h2 := (cap_bounds hs').2
    have hk0 : k = 0 := int_eq_zero (by linarith [h1.1, h2.2]) (by linarith [h1.2, h2.1])
    rw [hk0] at hk
    push_cast at hk
    linarith [h1.2, h2.1]
  · intro b k
    exact ⟨(cap b (height k), height k), ⟨_, by cases k <;> norm_num [height], rfl⟩,
      by rw [cap_end]; rfl⟩
  · rintro b ⟨b', k⟩ ⟨_, ⟨s, hs, rfl⟩, h⟩
    obtain ⟨j, hj⟩ : ∃ j : ℤ, (if b' then 1 else 0 : ℝ) = cap b s + 2 * j := (unroll_eq h).2
    have h1 := cap_bounds hs
    refine ⟨k, ?_⟩
    have hj0 : j = 0 := by
      refine int_eq_zero ?_ ?_ <;> cases b <;> cases b' <;> simp at hj <;>
        linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]
    rw [hj0] at hj
    cases b <;> cases b' <;> simp at hj ⊢ <;> linarith [h1.1.1, h1.1.2, h1.2.1, h1.2.2]

/-- The circles cross each cut in the points of the two strands. -/
theorem circles_inter_cut (b : Bool) :
    circles ∩ (fun s => half false (if b then 1 else 0, s)) '' Icc (-1) 1 =
      range fun k => cutPoint (b, k) := by
  ext x
  constructor
  · rintro ⟨⟨p, ⟨-, k, hk⟩, rfl⟩, s, -, h⟩
    refine ⟨k, ?_⟩
    simp only [half_end false true b] at h
    have hs : s = p.2 := (unroll_eq h).1
    show unroll (if b then 1 else 0, height k) = unroll p
    rw [hk, ← hs]; exact h
  · rintro ⟨k, rfl⟩
    exact ⟨⟨_, ⟨trivial, k, rfl⟩, rfl⟩,
      ⟨height k, by cases k <;> norm_num [height], half_end false true b _⟩⟩

/-- The oval crosses each cut in the points of the two strands. -/
theorem oval_inter_cut (b : Bool) :
    oval ∩ (fun s => half false (if b then 1 else 0, s)) '' Icc (-1) 1 =
      range fun k => cutPoint (b, k) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, s, -, h⟩
    simp only [half_end false true b] at h
    obtain ⟨hs, j, hj⟩ := unroll_eq (show unroll p = unroll (if b then 1 else 0, s) from h.symm)
    have hb := (ellipse_bounds hp).1
    have hj0 : j = 0 := by
      refine int_eq_zero ?_ ?_ <;> cases b <;> simp at hj <;> linarith [hb.1, hb.2]
    subst hj0
    have hmem : ((if b then 1 else 0 : ℝ), p.2) ∈ ellipse := by
      rw [show (if b then 1 else 0 : ℝ) = p.1 by simpa using hj]; exact hp
    obtain ⟨k, hk⟩ := (mem_ellipse_bulge (by cases b <;> norm_num) _).1 hmem
    rw [bulge_end] at hk
    exact ⟨k, congrArg unroll (Prod.ext (by simpa using hj) hk.symm)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨_, (mem_ellipse_bulge (u := if b then 1 else 0) (by cases b <;> norm_num) _).2
        ⟨k, (bulge_end k b).symm⟩, rfl⟩,
      ⟨height k, by cases k <;> norm_num [height], half_end false true b _⟩⟩

/-- Closed curves of period one in the unrolled ring, embedded and apart, carry a framed link. -/
theorem exists_framedLink_unroll {n : ℕ} (c : Fin n → ℝ → ℝ × ℝ)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hp : ∀ i t, unroll (c i (t + 1)) = unroll (c i t))
    (hd : ∀ i t, deriv (c i) t ≠ 0)
    (hinj : ∀ i j t t', unroll (c i t) = unroll (c j t') → i = j ∧ ∃ k : ℤ, t' = t + k) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (region × ℝ),
      (L : Set (region × ℝ)) = (⋃ i, range fun t => unroll (c i t)) ×ˢ Icc (-1) 1 := by
  let γ : Fin n → ℝ → region := fun i t => unroll (c i t)
  have hs : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (γ i) := fun i =>
    (contMDiff_half true).comp (hc i).contMDiff
  have himm : ∀ i t, mfderiv 𝓘(ℝ) (𝓡 2) (γ i) t ≠ 0 := fun i t h => by
    have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (γ i) t := (hs i t).mdifferentiableAt (by simp)
    have hcomp : fderiv ℝ (fun u => halfPlane true (c i u)) t 1 = 0 := by
      rw [← mfderiv_eq_fderiv]
      have := mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero :
        MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (γ i t)) hγ
      rw [show (fun u : ℝ => halfPlane true (c i u)) = Subtype.val ∘ γ i from rfl, this, h,
        ContinuousLinearMap.comp_zero]
      rfl
    have hf : fderiv ℝ (fun u => halfPlane true (c i u)) t =
        (fderiv ℝ (halfPlane true) (c i t)).comp (fderiv ℝ (c i) t) :=
      fderiv_comp t ((contMDiff_halfPlane true).contDiff.differentiable (by simp) _)
        ((hc i).differentiable (by simp) t)
    rw [hf, ContinuousLinearMap.comp_apply] at hcomp
    exact hd i t (by
      rw [← fderiv_apply_one_eq_deriv]
      exact fderiv_halfPlane_injective true (c i t) (hcomp.trans (map_zero _).symm))
  obtain ⟨k, β, hβ, hb⟩ := exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2) (γ := γ)
    (a := fun _ => -1) (b := fun _ => 1) (fun _ => by norm_num) hs hp himm
    (fun i t t' h => (hinj i i t t' h).2)
    (fun i j hij ⟨t, t', h⟩ => absurd (hinj i j t t' h).1 hij)
    (fun i t => BoundarylessManifold.isInteriorPoint (x := γ i t))
  refine ⟨⟨(⋃ i, range (γ i)) ×ˢ Icc (-1) 1, k, β, hβ, ?_⟩, rfl⟩
  rw [← hb, iUnion_prod_const]

/-- Vertical bands over the two circles are a framed link. -/
theorem exists_framedLink_circles :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (region × ℝ),
      (L : Set (region × ℝ)) = circles ×ˢ Icc (-1) 1 := by
  obtain ⟨L, hL⟩ := exists_framedLink_unroll
    (fun (i : Fin 2) t => (2 * t, height (decide (i = 1))))
    (fun i => (contDiff_const.mul contDiff_id).prodMk contDiff_const)
    (fun i t => by
      rw [show 2 * (t + 1) = 2 * t + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, unroll_add_two_int])
    (fun i t h => by
      have hd : HasDerivAt (fun u : ℝ => (2 * u, height (decide (i = 1)))) (2 * 1, 0) t :=
        ((hasDerivAt_id' t).const_mul 2).prodMk (hasDerivAt_const t _)
      rw [hd.deriv] at h
      simp at h)
    fun i j t t' h => by
      obtain ⟨h2, k, hk⟩ := unroll_eq h
      refine ⟨?_, k, by simp at hk; linarith⟩
      fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [height] at h2)
  refine ⟨L, hL.trans ?_⟩
  congr 1
  ext x
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨trivial, _, rfl⟩, rfl⟩
  · rintro ⟨⟨u, s⟩, ⟨-, k, rfl⟩, rfl⟩
    refine ⟨if k then 1 else 0, u / 2, ?_⟩
    cases k <;> simp [mul_div_cancel₀]

/-- Vertical bands over the oval are a framed link. -/
theorem exists_framedLink_oval :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (region × ℝ),
      (L : Set (region × ℝ)) = oval ×ˢ Icc (-1) 1 := by
  let c : ℝ → ℝ × ℝ := fun t =>
    (1 / 2 + 5 / 6 * Real.cos (2 * Real.pi * t), 5 / 8 * Real.sin (2 * Real.pi * t))
  have hc : ∀ t, c t ∈ ellipse := fun t => by
    show ((1 / 2 + 5 / 6 * Real.cos (2 * Real.pi * t) - 1 / 2) / (5 / 6)) ^ 2 +
      (5 / 8 * Real.sin (2 * Real.pi * t) / (5 / 8)) ^ 2 = 1
    linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  obtain ⟨L, hL⟩ := exists_framedLink_unroll (fun _ : Fin 1 => c)
    (fun _ => (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)))).prodMk
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))
    (fun _ t => by
      simp [c, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun _ t h => by
      have hl : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hd : HasDerivAt c
          (5 / 6 * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)),
            5 / 8 * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
        ((hl.cos.const_mul (5 / 6)).const_add (1 / 2)).prodMk (hl.sin.const_mul (5 / 8))
      rw [hd.deriv] at h
      simp [Real.pi_ne_zero] at h
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t), h.1, h.2])
    fun i j t t' h => by
      obtain ⟨h2, k, hk⟩ := unroll_eq h
      have hb := (ellipse_bounds (hc t)).1
      have hb' := (ellipse_bounds (hc t')).1
      have hk0 : k = 0 := int_eq_zero (by linarith [hb.2, hb'.1]) (by linarith [hb.1, hb'.2])
      simp [c, hk0] at h2 hk
      have hcos : Real.cos (2 * Real.pi * t' - 2 * Real.pi * t) = 1 := by
        rw [Real.cos_sub, hk, h2]
        linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * t') +
          (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * t')) * (-1 : ℝ) * hk
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos
      exact ⟨Subsingleton.elim i j, n,
        mul_left_cancel₀ (mul_pos two_pos Real.pi_pos).ne' (by linarith)⟩
  refine ⟨L, hL.trans ?_⟩
  rw [iUnion_const]
  congr 1
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨c t, hc t, rfl⟩
  · rintro ⟨⟨u, s⟩, hp, rfl⟩
    have hp' : ((u - 1 / 2) / (5 / 6)) ^ 2 + (s / (5 / 8)) ^ 2 = 1 := hp
    let z : ℂ := ⟨(u - 1 / 2) / (5 / 6), s / (5 / 8)⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hp', Real.sqrt_one]
    refine ⟨Complex.arg z / (2 * Real.pi), congrArg unroll ?_⟩
    have harg : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
      field_simp
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    simp only [c, harg, Complex.cos_arg hz0, Complex.sin_arg, hz, div_one]
    refine Prod.ext ?_ ?_ <;> simp [z] <;> ring

end Skein.RingGraph
