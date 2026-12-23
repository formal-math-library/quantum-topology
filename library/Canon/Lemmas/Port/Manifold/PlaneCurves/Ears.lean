import Canon.Lemmas.Port.Manifold.PlaneCurves.Polygon
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Prod.Lex

/-!
# Two ears of a simple polygon

A corner of a simple polygon is an ear when its triangle meets the polygon in the two edges of the
corner only and the polygon winds round the inside of the triangle. A simple polygon with at least
four vertices has two ears that are not adjacent. No separation theorem is used: the outside is
known by winding zero.
-/

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace Port.PlanePolygon

/-- The triangle at the corner `i`. -/
def cornerTriangle (P : ℤ → ℂ) (i : ℤ) : Set ℂ := triangle (P (i - 1)) (P i) (P (i + 1))

/-- The inside of the triangle at the corner `i`. -/
def cornerInside (P : ℤ → ℂ) (i : ℤ) : Set ℂ := openTriangle (P (i - 1)) (P i) (P (i + 1))

/-- The corner `i` of the polygon is an ear. -/
structure IsEar (n : ℕ) (P : ℤ → ℂ) (i : ℤ) : Prop where
  cross_ne : cross (P (i - 1) - P i) (P (i + 1) - P i) ≠ 0
  triangle_inter : ∀ q ∈ cornerTriangle P i, q ∈ boundary n P → q ∈ edge P (i - 1) ∪ edge P i
  winding_ne : ∀ q ∈ cornerInside P i, winding n P q ≠ 0

/-- Exchanging the outer corners turns the first coordinate into the second. -/
lemma coordU_swap (u v w q : ℂ) : coordU w v u q = coordW u v w q := by
  rw [coordU, coordW, ← neg_div_neg_eq, ← cross_swap, ← cross_swap]

/-- Exchanging the outer corners turns the second coordinate into the first. -/
lemma coordW_swap (u v w q : ℂ) : coordW w v u q = coordU u v w q := (coordU_swap w v u q).symm

/-- The first side of a corner has no component along the second. -/
lemma coordW_eq_zero_of_mem {u v w q : ℂ} (h : cross (u - v) (w - v) ≠ 0)
    (hq : q ∈ segment ℝ u v) : coordW u v w q = 0 := by
  rw [segment_eq_image'] at hq
  obtain ⟨s, -, rfl⟩ := hq
  simp only [Complex.real_smul]
  rw [coordW_combo, (coord_corner_u h).2.1,
    (coord_corner_v (u := u) (v := v) (w := w)).2.1]
  ring

/-- The second side of a corner has no component along the first. -/
lemma coordU_eq_zero_of_mem {u v w q : ℂ} (h : cross (u - v) (w - v) ≠ 0)
    (hq : q ∈ segment ℝ v w) : coordU u v w q = 0 := by
  rw [segment_eq_image'] at hq
  obtain ⟨s, -, rfl⟩ := hq
  simp only [Complex.real_smul]
  rw [coordU_combo, (coord_corner_w h).1,
    (coord_corner_v (u := u) (v := v) (w := w)).1]
  ring

/-- The inside of a corner misses the two sides at the corner. -/
lemma cornerInside_disjoint {P : ℤ → ℂ} {i : ℤ}
    (h : cross (P (i - 1) - P i) (P (i + 1) - P i) ≠ 0) {q : ℂ} (hq : q ∈ cornerInside P i) :
    q ∉ edge P (i - 1) ∪ edge P i := by
  rintro (hm | hm) <;> rw [edge_eq_segment] at hm
  · rw [sub_add_cancel] at hm
    exact hq.2.1.ne' (coordW_eq_zero_of_mem h hm)
  · exact hq.1.ne' (coordU_eq_zero_of_mem h hm)

/-- A winding that is zero nowhere in a connected open piece is nonzero at the points off the
polygon that border on it. -/
lemma winding_ne_zero_of_mem_closure {n : ℕ} {P : ℤ → ℂ} (hP : P n = P 0) {S : Set ℂ}
    (hS : ∀ q ∈ S, winding n P q ≠ 0) (hd : Disjoint S (boundary n P)) {p : ℂ}
    (hp : p ∈ closure S) (hpb : p ∉ boundary n P) : winding n P p ≠ 0 := by
  intro h0
  have hc := ((continuousOn_winding n P).continuousAt
    ((isClosed_boundary n P).isOpen_compl.mem_nhds hpb)).eventually
    (Metric.ball_mem_nhds _ Real.pi_pos)
  obtain ⟨q, hq, hqS⟩ := mem_closure_iff_nhds.1 hp _ hc
  have hq' : |winding n P q| < π := by
    simpa [h0] using hq
  obtain ⟨k, hk⟩ := exists_int_winding hP (disjoint_left.1 hd hqS)
  have hk0 : k ≠ 0 := fun e => hS q hqS (by simp [hk, e])
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hq'
  nlinarith [Real.pi_pos]

namespace IsSimple

variable {n : ℕ} {P : ℤ → ℂ} {a : ℤ} {k : ℕ}

/-- Two complementary arcs meet only in their common ends. -/
lemma arc_inter (h : IsSimple n P) (hkn : k < n) {q : ℂ} (h₁ : q ∈ arc P a k)
    (h₂ : q ∈ arc P (a + k) (n - k)) : q = P a ∨ q = P (a + k) := by
  obtain ⟨i, ⟨hi0, hik⟩, hi⟩ := mem_arc.1 h₁
  obtain ⟨j, ⟨hj0, hjk⟩, hj⟩ := mem_arc.1 h₂
  have hc : ((n - k : ℕ) : ℤ) = n - k := by omega
  rw [hc] at hjk
  rcases h.edge_inter hi hj with ⟨d, hd⟩ | ⟨⟨d, hd⟩, rfl⟩ | ⟨⟨d, hd⟩, rfl⟩
  · have h1 : 0 < d := by nlinarith
    nlinarith
  · have h1 : -1 < d := by nlinarith
    have h2 : d < 1 := by nlinarith
    obtain rfl : d = 0 := by omega
    exact .inr (congrArg P (by linarith))
  · have h1 : 0 < d := by nlinarith
    have h2 : d < 2 := by nlinarith
    obtain rfl : d = 1 := by omega
    exact .inl (congrArg P (by linarith))

/-- The points of the other arc off a cut polygon avoid it but at the ends. -/
lemma notMem_boundary_cut (h : IsSimple n P) (hk : k < n)
    (hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ boundary n P) {q : ℂ}
    (hq : q ∈ arc P (a + k) (n - k)) (h1 : q ≠ P a) (h2 : q ≠ P (a + k)) :
    q ∉ boundary (k + 1) (PlanePolygon.cut P a k) := by
  rw [boundary_cut]
  rintro (hm | hm)
  · exact (h.arc_inter hk hm hq).elim h1 h2
  · rw [segment_eq_image'] at hm
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hm
    rcases hs0.eq_or_lt with rfl | hs0
    · simp at h2
    rcases hs1.eq_or_lt with rfl | hs1
    · simp at h1
    refine hfree s ⟨hs0, hs1⟩ ?_
    rw [h.boundary_eq_union hk.le, ← Complex.real_smul]
    exact .inr hq

/-- If a closed polygon winds zero times round a point of an arc it misses, it winds zero times
round all the inner points of the arc. -/
lemma winding_eq_zero_on_arc (h : IsSimple n P) {m : ℕ} {Q : ℤ → ℂ} {l : ℕ} (hQ : Q l = Q 0)
    {b : ℤ} (hmn : m < n) (hmiss : ∀ q ∈ arc P b m, q ≠ P b → q ≠ P (b + m) → q ∉ boundary l Q)
    {q₀ : ℂ} (hq₀ : q₀ ∈ arc P b m) (hq₀b : q₀ ≠ P b) (hq₀m : q₀ ≠ P (b + m))
    (h0 : winding l Q q₀ = 0) {q : ℂ} (hq : q ∈ arc P b m) (hqb : q ≠ P b) (hqm : q ≠ P (b + m)) :
    winding l Q q = 0 := by
  have hm : ∀ j : ℕ, j < m → ∀ s ∈ Icc (0 : ℝ) 1, ¬(j = 0 ∧ s = 0) → ¬(j + 1 = m ∧ s = 1) →
      pt P (b + j) s ∉ boundary l Q := by
    intro j hj s hs h0' h1'
    refine hmiss _ (mem_arc.2 ⟨j, ⟨by positivity, by exact_mod_cast hj⟩,
      pt_mem_edge P _ hs⟩) ?_ ?_
    all_goals intro e
    · rcases hs.2.eq_or_lt with rfl | hs1
      · have e' : P (b + j + 1) = P b := by simpa [pt] using e
        obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e'
        have h2 : d < 0 := by nlinarith
        nlinarith
      · have e' : pt P b 0 = pt P (b + j) s := by rw [e]; simp [pt]
        obtain ⟨⟨d, hd⟩, rfl⟩ := h.pt_inj (by simp) ⟨hs.1, hs1⟩ e'
        have h2 : d < 1 := by nlinarith
        have h3 : -1 < d := by nlinarith
        obtain rfl : d = 0 := by omega
        exact h0' ⟨by omega, rfl⟩
    · rcases hs.2.eq_or_lt with rfl | hs1
      · have e' : P (b + j + 1) = P (b + m) := by simpa [pt] using e
        obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e'
        have h2 : d < 1 := by nlinarith
        have h3 : -1 < d := by nlinarith
        obtain rfl : d = 0 := by omega
        exact h1' ⟨by omega, rfl⟩
      · have e' : pt P (b + m) 0 = pt P (b + j) s := by rw [e]; simp [pt]
        obtain ⟨⟨d, hd⟩, rfl⟩ := h.pt_inj (by simp) ⟨hs.1, hs1⟩ e'
        have h2 : d < 0 := by nlinarith
        nlinarith
  have hedge : ∀ j : ℕ, j < m → ∀ s ∈ Icc (0 : ℝ) 1, ¬(j = 0 ∧ s = 0) →
      ¬(j + 1 = m ∧ s = 1) → winding l Q (pt P (b + j) s) = winding l Q (pt P (b + j) (1 / 2)) := by
    intro j hj s hs h0' h1'
    refine winding_eq_of_isPreconnected hQ (S := pt P (b + j) '' uIcc s (1 / 2))
      (isPreconnected_uIcc.image _ (Continuous.continuousOn (by unfold pt; fun_prop))) ?_
      ⟨s, left_mem_uIcc, rfl⟩ ⟨1 / 2, right_mem_uIcc, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total s (1 / 2) with hle | hle
    · rw [uIcc_of_le hle] at hr
      refine hm j hj r ⟨hs.1.trans hr.1, by linarith [hr.2]⟩ ?_ fun e => by linarith [hr.2, e.2]
      rintro ⟨e, rfl⟩
      exact h0' ⟨e, le_antisymm hr.1 hs.1⟩
    · rw [uIcc_of_ge hle] at hr
      refine hm j hj r ⟨by linarith [hr.1], hr.2.trans hs.2⟩ (fun e => by linarith [hr.1, e.2]) ?_
      rintro ⟨e, rfl⟩
      exact h1' ⟨e, le_antisymm hs.2 hr.2⟩
  have hall : ∀ j : ℕ, j < m →
      winding l Q (pt P (b + j) (1 / 2)) = winding l Q (pt P b (1 / 2)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [← ih (by omega), ← hedge j (by omega) 1 (by simp) (by simp) (by omega),
        ← hedge (j + 1) hj 0 (by simp) (by simp) (by simp)]
      simp [pt, add_assoc]
  have key : ∀ q ∈ arc P b m, q ≠ P b → q ≠ P (b + m) →
      winding l Q q = winding l Q (pt P b (1 / 2)) := by
    intro q hq hqb hqm
    obtain ⟨j, ⟨hj0, hjm⟩, s, hs, rfl⟩ := mem_arc.1 hq
    lift j to ℕ using hj0
    rw [hedge j (by exact_mod_cast hjm) s hs, hall j (by exact_mod_cast hjm)]
    · rintro ⟨rfl, rfl⟩
      simp [pt] at hqb
    · rintro ⟨rfl, rfl⟩
      simp [pt, add_assoc] at hqm
  rw [key q hq hqb hqm, ← key q₀ hq₀ hq₀b hq₀m, h0]

/-- A corner of one piece of a cut. -/
structure IsInnerEar (P : ℤ → ℂ) (a : ℤ) (k : ℕ) (j : ℤ) : Prop where
  pos : 0 < j
  lt : j < k
  cross_ne : cross (P (a + j - 1) - P (a + j)) (P (a + j + 1) - P (a + j)) ≠ 0
  disjoint : Disjoint (cornerInside P (a + j)) (boundary (k + 1) (PlanePolygon.cut P a k))
  triangle_inter : ∀ q ∈ cornerTriangle P (a + j),
    q ∈ boundary (k + 1) (PlanePolygon.cut P a k) →
      q ∈ edge P (a + j - 1) ∪ edge P (a + j) ∨ q ∈ segment ℝ (P (a + k)) (P a) ∧ k = 2
  winding_ne : ∀ q ∈ cornerInside P (a + j), winding (k + 1) (PlanePolygon.cut P a k) q ≠ 0

/-- An inner ear of one piece is an ear, when each piece winds zero times round the other. -/
lemma isEar_of_innerEar (h : IsSimple n P) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ boundary n P)
    (hz₁ : ∀ q ∈ arc P (a + k) (n - k), q ≠ P a → q ≠ P (a + k) →
      winding (k + 1) (PlanePolygon.cut P a k) q = 0)
    (hz₂ : ∀ q ∈ arc P a k, q ≠ P a → q ≠ P (a + k) →
      winding (n - k + 1) (PlanePolygon.cut P (a + k) (n - k)) q = 0) {j : ℤ}
    (hj : IsInnerEar P a k j) : IsEar n P (a + j) := by
  have hc2 : P (a + k + ((n - k : ℕ) : ℤ)) = P a := by
    rw [show a + (k : ℤ) + ((n - k : ℕ) : ℤ) = a + n by omega, h.periodic]
  have hsub : ∀ q ∈ cornerTriangle P (a + j), q ∈ boundary n P →
      q ∈ edge P (a + j - 1) ∪ edge P (a + j) := by
    intro q hqT hq
    by_cases hQ : q ∈ boundary (k + 1) (PlanePolygon.cut P a k)
    · rcases hj.triangle_inter q hqT hQ with h' | ⟨hc, rfl⟩
      · exact h'
      obtain rfl : j = 1 := by have := hj.pos; have := hj.lt; push_cast at *; omega
      rw [segment_eq_image'] at hc
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hc
      rcases hs0.eq_or_lt with rfl | hs0
      · simp only [zero_smul, add_zero]
        exact .inr (by simpa [add_assoc] using right_mem_edge P (a + 1))
      rcases hs1.eq_or_lt with rfl | hs1
      · simp only [one_smul, add_sub_cancel]
        exact .inl (by simpa using left_mem_edge P a)
      exact absurd (by simpa [Complex.real_smul] using hq) (hfree s ⟨hs0, hs1⟩)
    · exfalso
      rw [h.boundary_eq_union (k := k) (a := a) (by omega)] at hq
      rcases hq with hq | hq
      · exact hQ (by rw [boundary_cut]; exact .inl hq)
      refine winding_ne_zero_of_mem_closure cut_closes hj.winding_ne hj.disjoint
        (triangle_subset_closure hj.cross_ne hqT) hQ (hz₁ q hq ?_ ?_)
      · exact fun e => hQ (e ▸ by rw [boundary_cut]; exact .inr (right_mem_segment ℝ _ _))
      · exact fun e => hQ (e ▸ by rw [boundary_cut]; exact .inr (left_mem_segment ℝ _ _))
  refine ⟨hj.cross_ne, hsub, fun q hq => ?_⟩
  have hqP : q ∉ boundary n P := fun hm =>
    cornerInside_disjoint hj.cross_ne hq (hsub q (openTriangle_subset hq) hm)
  have hqc : q ∉ segment ℝ (P (a + k)) (P a) := fun hm =>
    disjoint_left.1 hj.disjoint hq (by rw [boundary_cut]; exact .inr hm)
  rw [h.winding_eq_add (by omega) hqc]
  suffices winding (n - k + 1) (PlanePolygon.cut P (a + k) (n - k)) q = 0 by
    rw [this, add_zero]; exact hj.winding_ne q hq
  set q₀ := pt P (a + j) (1 / 2) with hq₀
  have hq₀arc : q₀ ∈ arc P a k :=
    mem_arc.2 ⟨j, ⟨hj.pos.le, hj.lt⟩, pt_mem_edge P _ ⟨by norm_num, by norm_num⟩⟩
  have hvert : ∀ c : ℤ, q₀ ≠ P c := fun c e => by
    have := (h.pt_inj (s := 1 / 2) (t := 0) (i := a + j) (j := c) ⟨by norm_num, by norm_num⟩
      (by simp) (by simpa [hq₀, pt] using e)).2
    norm_num at this
  have h0 := hz₂ q₀ hq₀arc (hvert _) (hvert _)
  have hmiss : ∀ p ∈ cornerInside P (a + j) ∪ {q₀},
      p ∉ boundary (n - k + 1) (PlanePolygon.cut P (a + k) (n - k)) := by
    intro p hp hm
    rw [boundary_cut, hc2] at hm
    rcases hp with hp | rfl
    · rcases hm with hm | hm
      · refine cornerInside_disjoint hj.cross_ne hp (hsub p (openTriangle_subset hp) ?_)
        rw [h.boundary_eq_union (k := k) (a := a) (by omega)]
        exact .inr hm
      · refine disjoint_left.1 hj.disjoint hp ?_
        rw [boundary_cut, segment_symm]
        exact .inr hm
    · rcases hm with hm | hm
      · exact (h.arc_inter (by omega) hq₀arc hm).elim (hvert _) (hvert _)
      · rw [segment_symm, segment_eq_image'] at hm
        obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hm
        rcases hs0.eq_or_lt with rfl | hs0
        · exact hvert (a + k) (by simpa using hs.symm)
        rcases hs1.eq_or_lt with rfl | hs1
        · exact hvert a (by simpa using hs.symm)
        refine hfree s ⟨hs0, hs1⟩ ?_
        rw [← Complex.real_smul, show P (a + k) + s • (P a - P (a + k)) = q₀ from hs]
        exact h.mem_boundary_iff.2 ⟨_, pt_mem_edge P _ ⟨by norm_num, by norm_num⟩⟩
  have hclos : q₀ ∈ closure (cornerInside P (a + j)) := by
    refine triangle_subset_closure hj.cross_ne (segment_right_subset_triangle hj.cross_ne ?_)
    rw [← edge_eq_segment]
    exact pt_mem_edge P _ ⟨by norm_num, by norm_num⟩
  rw [← h0]
  exact winding_eq_of_isPreconnected cut_closes
    (isPreconnected_openTriangle.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hclos)))
    (disjoint_left.2 hmiss) (.inl hq) (.inr rfl)

/-- Each piece of a cut has an inner ear when smaller polygons have two ears apart. -/
lemma exists_innerEar (h : IsSimple n P) (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ boundary n P)
    (hcross : k = 2 → cross (P a - P (a + 1)) (P (a + 2) - P (a + 1)) ≠ 0)
    (ih : ∀ (Q : ℤ → ℂ), 3 ≤ k → IsSimple (k + 1) Q → ∃ x y, IsEar (k + 1) Q x ∧
      IsEar (k + 1) Q y ∧ ¬((k + 1 : ℕ) : ℤ) ∣ y - x ∧
      ¬((k + 1 : ℕ) : ℤ) ∣ y - x - 1 ∧ ¬((k + 1 : ℕ) : ℤ) ∣ y - x + 1) :
    ∃ j, IsInnerEar P a k j := by
  rcases hk.eq_or_lt with rfl | hk3
  · have hc := hcross rfl
    have hw : ∀ q, winding (2 + 1) (PlanePolygon.cut P a 2) q =
        triangleWinding (P a) (P (a + 1)) (P (a + 2)) q := fun q => by
      simp [winding_cut, arcSum, Finset.sum_range_succ, triangleWinding, add_assoc]
    refine ⟨1, ⟨one_pos, by norm_num, by simpa [add_assoc] using hc, ?_, ?_, ?_⟩⟩
    · refine disjoint_left.2 fun q hq hm => ?_
      rw [cornerInside, show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at hq
      rw [boundary_cut] at hm
      rcases hm with hm | hm
      · obtain ⟨i, ⟨hi0, hi2⟩, hi⟩ := mem_arc.1 hm
        rw [edge_eq_segment] at hi
        obtain rfl | rfl : i = 0 ∨ i = 1 := by push_cast at hi2; omega
        · rw [add_zero] at hi
          exact hq.2.1.ne' (coordW_eq_zero_of_mem hc hi)
        · rw [show a + 1 + 1 = a + 2 by ring] at hi
          exact hq.1.ne' (coordU_eq_zero_of_mem hc hi)
      · rw [segment_eq_image'] at hm
        obtain ⟨s, -, rfl⟩ := hm
        have := hq.2.2
        push_cast at this
        rw [Complex.real_smul, coordV_combo, (coord_corner_w hc).2.2,
          (coord_corner_u hc).2.2] at this
        simp at this
    · intro q _ hm
      rw [boundary_cut] at hm
      rcases hm with hm | hm
      · obtain ⟨i, ⟨hi0, hi2⟩, hi⟩ := mem_arc.1 hm
        obtain rfl | rfl : i = 0 ∨ i = 1 := by push_cast at hi2; omega
        · exact .inl (.inl (by simpa using hi))
        · exact .inl (.inr hi)
      · exact .inr ⟨hm, rfl⟩
    · intro q hq
      rw [hw]
      rw [cornerInside, show a + 1 - 1 = a by ring, show a + 1 + 1 = a + 2 by ring] at hq
      exact triangleWinding_ne_zero hq
  set Q := PlanePolygon.cut P a k with hQ
  have hQs : IsSimple (k + 1) Q := h.cut (by omega) (by omega) fun s hs hm =>
    hfree s hs (by rw [h.boundary_eq_union (k := k) (a := a) (by omega)]; exact .inl hm)
  obtain ⟨x, y, hx, hy, hxy, hxy1, hxy2⟩ := ih Q (by omega) hQs
  have pick : ∀ x, IsEar (k + 1) Q x → x % ((k + 1 : ℕ) : ℤ) ≠ 0 →
      x % ((k + 1 : ℕ) : ℤ) ≠ k → ∃ j, IsInnerEar P a k j := by
    intro x hx hx0 hxk
    set j := x % ((k + 1 : ℕ) : ℤ) with hj
    have hj0 : 0 ≤ j := Int.emod_nonneg _ (by omega)
    have hj1 : j < ((k + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
    push_cast at hj1
    have hd : ((k + 1 : ℕ) : ℤ) ∣ j - x := ⟨-(x / ((k + 1 : ℕ) : ℤ)), by
      rw [hj, Int.emod_def]; ring⟩
    have hd1 : ((k + 1 : ℕ) : ℤ) ∣ (j - 1) - (x - 1) := by simpa using hd
    have hd2 : ((k + 1 : ℕ) : ℤ) ∣ (j + 1) - (x + 1) := by simpa using hd
    have e0 : Q x = P (a + j) := by
      rw [← hQs.apply_eq_apply_of_dvd hd, hQ, cut_apply hj0 (by omega)]
    have e1 : Q (x - 1) = P (a + j - 1) := by
      rw [← hQs.apply_eq_apply_of_dvd hd1, hQ, cut_apply (by omega) (by omega), add_sub_assoc]
    have e2 : Q (x + 1) = P (a + j + 1) := by
      rw [← hQs.apply_eq_apply_of_dvd hd2, hQ, cut_apply (by omega) (by omega), add_assoc]
    have ed : edge Q x = edge P (a + j) := by
      rw [← hQs.edge_eq_of_dvd hd, hQ, edge_cut hj0 (by omega)]
    have ed1 : edge Q (x - 1) = edge P (a + j - 1) := by
      rw [← hQs.edge_eq_of_dvd hd1, hQ, edge_cut (by omega) (by omega), add_sub_assoc]
    have eT : cornerTriangle Q x = cornerTriangle P (a + j) := by
      simp [cornerTriangle, e0, e1, e2]
    have eI : cornerInside Q x = cornerInside P (a + j) := by simp [cornerInside, e0, e1, e2]
    refine ⟨j, ⟨by omega, by omega, by simpa [e0, e1, e2] using hx.cross_ne, ?_, ?_, ?_⟩⟩
    · rw [← eI]
      exact disjoint_left.2 fun q hq hm =>
        cornerInside_disjoint hx.cross_ne hq (hx.triangle_inter q (openTriangle_subset hq) hm)
    · intro q hq hm
      exact .inl (by rw [← ed, ← ed1]; exact hx.triangle_inter q (eT ▸ hq) hm)
    · intro q hq
      exact hx.winding_ne q (eI ▸ hq)
  by_cases hgood : x % ((k + 1 : ℕ) : ℤ) ≠ 0 ∧ x % ((k + 1 : ℕ) : ℤ) ≠ k
  · exact pick x hx hgood.1 hgood.2
  refine pick y hy (fun hy0 => ?_) fun hyk => ?_
  all_goals
    have dx := Int.emod_add_ediv_mul x ((k + 1 : ℕ) : ℤ)
    have dy := Int.emod_add_ediv_mul y ((k + 1 : ℕ) : ℤ)
  · rcases not_and_or.1 hgood with hx0 | hxk
    · push Not at hx0
      exact hxy ⟨y / ((k + 1 : ℕ) : ℤ) - x / ((k + 1 : ℕ) : ℤ), by linarith⟩
    · push Not at hxk
      refine hxy1 ⟨y / ((k + 1 : ℕ) : ℤ) - x / ((k + 1 : ℕ) : ℤ) - 1, ?_⟩
      push_cast at *; linarith
  · rcases not_and_or.1 hgood with hx0 | hxk
    · push Not at hx0
      refine hxy2 ⟨y / ((k + 1 : ℕ) : ℤ) - x / ((k + 1 : ℕ) : ℤ) + 1, ?_⟩
      push_cast at *; linarith
    · push Not at hxk
      exact hxy ⟨y / ((k + 1 : ℕ) : ℤ) - x / ((k + 1 : ℕ) : ℤ), by linarith⟩

/-- A point of a corner triangle on an edge away from the corner gives a vertex in the triangle,
away from the corner, at least as near to it. -/
lemma exists_vertex_nearer (h : IsSimple n P) (hn : 4 ≤ n) {i j : ℤ} {q : ℂ}
    (hc : cross (P (i - 1) - P i) (P (i + 1) - P i) ≠ 0)
    (hqT : q ∈ cornerTriangle P i) (hqj : q ∈ edge P j) (hqn : q ∉ edge P (i - 1) ∪ edge P i) :
    ∃ m : ℤ, P m ∈ cornerTriangle P i ∧ ¬(n : ℤ) ∣ m - (i - 1) ∧ ¬(n : ℤ) ∣ m - i ∧
      ¬(n : ℤ) ∣ m - (i + 1) ∧
      coordV (P (i - 1)) (P i) (P (i + 1)) q ≤ coordV (P (i - 1)) (P i) (P (i + 1)) (P m) := by
  set u := P (i - 1) with hu
  set v := P i with hv
  set w := P (i + 1) with hw
  have hU : 0 < coordU u v w q := hqT.1.lt_of_ne fun e => hqn <| .inr <| by
    have h1 := hqT.2.2
    rw [coordV, ← e] at h1
    rw [edge_eq_segment]
    exact mem_segment_of_coordU_eq_zero hc e.symm hqT.2.1 (by linarith)
  have hW : 0 < coordW u v w q := hqT.2.1.lt_of_ne fun e => hqn <| .inl <| by
    have h1 := hqT.2.2
    rw [coordV, ← e] at h1
    rw [edge_eq_segment, sub_add_cancel, segment_symm]
    exact mem_segment_of_coordW_eq_zero hc e.symm hqT.1 (by linarith)
  have hji : ¬(n : ℤ) ∣ j - i := fun hd => hqn (.inr (h.edge_eq_of_dvd hd ▸ hqj))
  have hji1 : ¬(n : ℤ) ∣ j - (i - 1) := fun hd => hqn (.inl (h.edge_eq_of_dvd hd ▸ hqj))
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hqj
  have stays : ∀ r : ℝ, (r = 0 ∨ r = 1) →
      coordV u v w (pt P j s) ≤ coordV u v w (pt P j r) →
      pt P j r ∈ cornerTriangle P i := by
    intro r hr hV
    by_contra hout
    have hout' : coordU u v w (pt P j r) < 0 ∨ coordW u v w (pt P j r) < 0 := by
      by_contra hc'
      push Not at hc'
      exact hout ⟨hc'.1, hc'.2, hqT.2.2.trans hV⟩
    set g : ℝ → ℝ := fun t => min (coordU u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s)))
      (coordW u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s))) with hg
    have hgc : Continuous g := by
      simp only [hg, coordU_combo, coordW_combo]
      fun_prop
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc' (f := g) zero_le_one hgc.continuousOn
      (show (0 : ℝ) ∈ Icc (g 1) (g 0) from ⟨by
          simp only [hg, ofReal_one, one_mul, add_sub_cancel]
          rcases hout' with h' | h'
          · exact min_le_of_left_le h'.le
          · exact min_le_of_right_le h'.le,
        by simp only [hg, ofReal_zero, zero_mul, add_zero]; exact le_min hU.le hW.le⟩)
    have ht0' : 0 < t := ht0.lt_of_ne fun e => by
      rw [← e] at ht
      simp only [hg, ofReal_zero, zero_mul, add_zero] at ht
      exact (lt_min hU hW).ne' ht
    have ht1' : t < 1 := ht1.lt_of_ne fun e => by
      rw [e] at ht
      simp only [hg, ofReal_one, one_mul, add_sub_cancel] at ht
      rcases hout' with h' | h'
      · exact (min_le_left _ _).trans_lt h' |>.ne ht
      · exact (min_le_right _ _).trans_lt h' |>.ne ht
    have hp : pt P j s + (t : ℂ) * (pt P j r - pt P j s) = pt P j (s + t * (r - s)) := by
      simp only [pt]; push_cast; ring
    have hV' : 0 ≤ coordV u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s)) := by
      rw [coordV_combo]
      nlinarith [hqT.2.2]
    obtain ⟨hgU, hgW⟩ : 0 ≤ coordU u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s)) ∧
        0 ≤ coordW u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s)) :=
      ⟨ht.symm.le.trans (min_le_left _ _), ht.symm.le.trans (min_le_right _ _)⟩
    have hon : pt P j (s + t * (r - s)) ∈ edge P (i - 1) ∪ edge P i := by
      rw [← hp]
      rcases le_total (coordU u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s)))
          (coordW u v w (pt P j s + (t : ℂ) * (pt P j r - pt P j s))) with hle | hle
      · simp only [hg, min_eq_left hle] at ht
        refine .inr ?_
        rw [edge_eq_segment]
        exact mem_segment_of_coordU_eq_zero hc ht hgW (by rw [coordV, ht] at hV'; linarith)
      · simp only [hg, min_eq_right hle] at ht
        refine .inl ?_
        rw [edge_eq_segment, sub_add_cancel, segment_symm]
        exact mem_segment_of_coordW_eq_zero hc ht hgU (by rw [coordV, ht] at hV'; linarith)
    have hrs : s ≠ r := fun e => by
      subst e
      rcases hout' with h' | h' <;> linarith
    have hσ : s + t * (r - s) ∈ Ioo (0 : ℝ) 1 := by
      rcases hr with rfl | rfl
      · have : 0 < s := hs0.lt_of_ne (Ne.symm hrs)
        constructor <;> nlinarith
      · have : s < 1 := hs1.lt_of_ne hrs
        constructor <;> nlinarith
    have hvert : ∀ c : ℤ, pt P j (s + t * (r - s)) ≠ P c := fun c e => hσ.1.ne'
      (h.pt_inj ⟨hσ.1.le, hσ.2⟩ (by simp) (show _ = pt P c 0 by simpa [pt] using e)).2
    rcases hon with hm | hm
    · rcases h.edge_inter hm (pt_mem_edge P j ⟨hσ.1.le, hσ.2.le⟩) with hd | ⟨-, e⟩ | ⟨-, e⟩
      exacts [hji1 hd, hvert _ e, hvert _ e]
    · rcases h.edge_inter hm (pt_mem_edge P j ⟨hσ.1.le, hσ.2.le⟩) with hd | ⟨-, e⟩ | ⟨-, e⟩
      exacts [hji hd, hvert _ e, hvert _ e]
  have hcombo : coordV u v w (pt P j s) =
      (1 - s) * coordV u v w (P j) + s * coordV u v w (P (j + 1)) := coordV_combo _ _ _
  have hnot : ∀ m, (m = j ∨ m = j + 1) → ¬(n : ℤ) ∣ m - i := by
    rintro m (rfl | rfl) hd
    · exact hji hd
    · exact hji1 (by rwa [show j - (i - 1) = j + 1 - i by ring])
  have hp0 : pt P j 0 = P j := by simp [pt]
  have hp1 : pt P j 1 = P (j + 1) := by simp [pt]
  have good : ∀ m r, (m = j ∨ m = j + 1) → (r = 0 ∨ r = 1) → pt P j r = P m →
      coordV u v w (pt P j s) ≤ coordV u v w (P m) →
      P m ≠ u → P m ≠ w → ∃ m : ℤ, P m ∈ cornerTriangle P i ∧ ¬(n : ℤ) ∣ m - (i - 1) ∧
        ¬(n : ℤ) ∣ m - i ∧ ¬(n : ℤ) ∣ m - (i + 1) ∧
        coordV u v w (pt P j s) ≤ coordV u v w (P m) := by
    intro m r hm hr he hV hmu hmw
    exact ⟨m, he ▸ stays r hr (by rwa [he]), fun hd => hmu (h.apply_eq_apply_of_dvd hd),
      hnot m hm, fun hd => hmw (h.apply_eq_apply_of_dvd hd), hV⟩
  have both : ∀ m, (m = j ∨ m = j + 1) → (P m = u ∨ P m = w) →
      coordV u v w (P m) = 0 := by
    rintro m - (e | e)
    · rw [e]; exact (coord_corner_u hc).2.2
    · rw [e]; exact (coord_corner_w hc).2.2
  have hne : ¬((P j = u ∨ P j = w) ∧ (P (j + 1) = u ∨ P (j + 1) = w)) := by
    rintro ⟨e₁ | e₁, e₂ | e₂⟩
    · exact hji1 (h.dvd_of_apply_eq (hu ▸ e₁).symm)
    · exact hji1 (h.dvd_of_apply_eq (hu ▸ e₁).symm)
    · obtain ⟨c, hc'⟩ := h.dvd_of_apply_eq (hw ▸ e₁).symm
      obtain ⟨d, hd⟩ := h.dvd_of_apply_eq (hu ▸ e₂).symm
      have h3 : (n : ℤ) * (d - c) = 3 := by linarith
      have : (n : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) ⟨d - c, h3.symm⟩
      omega
    · obtain ⟨c, hc'⟩ := h.dvd_of_apply_eq (hw ▸ e₁).symm
      obtain ⟨d, hd⟩ := h.dvd_of_apply_eq (hw ▸ e₂).symm
      have h3 : (n : ℤ) * (d - c) = 1 := by linarith
      have : (n : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) ⟨d - c, h3.symm⟩
      omega
  have hq0 := hqT.2.2
  by_cases hle : coordV u v w (P j) ≤ coordV u v w (P (j + 1))
  · have hV : coordV u v w (pt P j s) ≤ coordV u v w (P (j + 1)) := by rw [hcombo]; nlinarith
    by_cases hbad : P (j + 1) = u ∨ P (j + 1) = w
    · have h1 := both _ (.inr rfl) hbad
      have hV0 : coordV u v w (pt P j s) = 0 := le_antisymm (h1 ▸ hV) hq0
      have hs1' : s < 1 := hs1.lt_of_ne fun e => by
        subst e
        rw [hp1] at hU hW
        rcases hbad with e | e
        · rw [e, (coord_corner_u hc).2.1] at hW; exact lt_irrefl _ hW
        · rw [e, (coord_corner_w hc).1] at hU; exact lt_irrefl _ hU
      have h2 : coordV u v w (P j) = 0 := by rw [hcombo, h1] at hV0; nlinarith
      refine good j 0 (.inl rfl) (.inl rfl) hp0 (by rw [hV0, h2]) ?_ ?_
      · exact fun e => hne ⟨.inl e, hbad⟩
      · exact fun e => hne ⟨.inr e, hbad⟩
    · push Not at hbad
      exact good (j + 1) 1 (.inr rfl) (.inr rfl) hp1 hV hbad.1 hbad.2
  · push Not at hle
    have hV : coordV u v w (pt P j s) ≤ coordV u v w (P j) := by rw [hcombo]; nlinarith
    by_cases hbad : P j = u ∨ P j = w
    · have h1 := both _ (.inl rfl) hbad
      exfalso
      have hs0' : 0 < s := hs0.lt_of_ne fun e => by
        subst e
        rw [hp0] at hU hW
        rcases hbad with e | e
        · rw [e, (coord_corner_u hc).2.1] at hW; exact lt_irrefl _ hW
        · rw [e, (coord_corner_w hc).1] at hU; exact lt_irrefl _ hU
      rw [hcombo, h1] at hq0
      nlinarith
    · push Not at hbad
      exact good j 0 (.inl rfl) (.inl rfl) hp0 hV hbad.1 hbad.2

/-- Shifting by a period does not change an arc. -/
lemma arc_add_period (h : IsSimple n P) (b : ℤ) (m : ℕ) : arc P (b + n) m = arc P b m :=
  iUnion₂_congr fun j _ => h.edge_eq_of_dvd ⟨1, by ring⟩

/-- Shifting by a period does not change a cut. -/
lemma cut_add_period (h : IsSimple n P) (b : ℤ) (m : ℕ) :
    PlanePolygon.cut P (b + n) m = PlanePolygon.cut P b m := funext fun i => by
  rw [PlanePolygon.cut, PlanePolygon.cut, add_right_comm, h.periodic]

/-- A free chord stays free when its ends are exchanged. -/
lemma chord_free_symm (h : IsSimple n P) (hkn : k ≤ n)
    (hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ boundary n P) :
    ∀ s ∈ Ioo (0 : ℝ) 1, P (a + k + ((n - k : ℕ) : ℤ)) +
      (s : ℂ) * (P (a + k) - P (a + k + ((n - k : ℕ) : ℤ))) ∉ boundary n P := by
  intro s hs
  rw [show a + (k : ℤ) + ((n - k : ℕ) : ℤ) = a + n by omega, h.periodic]
  convert hfree (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ using 2
  push_cast
  ring

/-- Three successive vertices in line are in order. -/
lemma exists_neg_of_cross_eq_zero (h : IsSimple n P) {i : ℤ}
    (hc : cross (P (i - 1) - P i) (P (i + 1) - P i) = 0) :
    ∃ r : ℝ, r < 0 ∧ P (i + 1) - P i = (r : ℂ) * (P (i - 1) - P i) := by
  have hn := h.three_le
  have hu : P (i - 1) - P i ≠ 0 := sub_ne_zero.2 fun e => by
    obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e
    have h1 : 0 < d := by nlinarith
    nlinarith
  set r : ℝ := ((P (i + 1) - P i) / (P (i - 1) - P i)).re with hr
  have him : ((P (i + 1) - P i) / (P (i - 1) - P i)).im = 0 := by
    rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
    simp only [cross] at hc
    exact .inl (by linarith)
  have he : P (i + 1) - P i = (r : ℂ) * (P (i - 1) - P i) := by
    rw [hr, show ((((P (i + 1) - P i) / (P (i - 1) - P i)).re : ℝ) : ℂ) =
      (P (i + 1) - P i) / (P (i - 1) - P i) from Complex.ext (by simp) (by simp [him]),
      div_mul_cancel₀ _ hu]
  refine ⟨r, lt_of_not_ge fun hr0 => ?_, he⟩
  rcases hr0.eq_or_lt with e | hpos
  · rw [← e, ofReal_zero, zero_mul, sub_eq_zero] at he
    obtain ⟨d, hd⟩ := h.dvd_of_apply_eq he
    have h1 : -1 < d := by nlinarith
    have h2 : d < 0 := by nlinarith
    omega
  rcases le_or_gt r 1 with hr1 | hr1
  · have e : pt P (i + 1) 0 = pt P (i - 1) (1 - r) := by
      simp only [pt, sub_add_cancel, ofReal_zero, zero_mul, add_zero]
      push_cast
      linear_combination he
    obtain ⟨⟨d, hd⟩, -⟩ := h.pt_inj (by simp) ⟨by linarith, by linarith⟩ e
    have h1 : d < 0 := by nlinarith
    nlinarith
  · have e : pt P (i - 1) 0 = pt P i (1 / r) := by
      simp only [pt, ofReal_zero, zero_mul, add_zero, he]
      push_cast
      have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hpos.ne'
      field_simp
      ring
    have h01 : 1 / r < 1 := by rw [div_lt_one hpos]; exact hr1
    exact (one_div_pos.2 hpos).ne (h.pt_inj (by simp) ⟨(one_div_pos.2 hpos).le, h01⟩ e).2

/-- A simple triangle is not degenerate. -/
lemma cross_ne_zero_of_three (h : IsSimple 3 P) (i : ℤ) :
    cross (P (i - 1) - P i) (P (i + 1) - P i) ≠ 0 := fun hc => by
  obtain ⟨r, hr, he⟩ := h.exists_neg_of_cross_eq_zero hc
  have hp : P (i + 1 + 1) = P (i - 1) := h.apply_eq_apply_of_dvd ⟨1, by push_cast; ring⟩
  have e : pt P i 0 = pt P (i + 1) (-r / (1 - r)) := by
    simp only [pt, ofReal_zero, zero_mul, add_zero, hp]
    push_cast
    have : (1 : ℂ) - r ≠ 0 := by exact_mod_cast (by linarith : 1 - r ≠ 0)
    field_simp
    linear_combination -he
  have hpos : 0 < -r / (1 - r) := div_pos (by linarith) (by linarith)
  exact hpos.ne (h.pt_inj (by simp) ⟨hpos.le, by rw [div_lt_one (by linarith)]; linarith⟩ e).2

end IsSimple

/-- A polygon with its vertices in a half-plane lies in it. -/
lemma re_le_of_mem_boundary {n : ℕ} {P : ℤ → ℂ} {c : ℝ} (hP : ∀ i, c ≤ (P i).re) {q : ℂ}
    (hq : q ∈ boundary n P) : c ≤ q.re := by
  obtain ⟨i, -, s, ⟨hs0, hs1⟩, rfl⟩ := mem_boundary.1 hq
  have h1 := hP i
  have h2 := hP (i + 1)
  simp only [pt, add_re, mul_re, sub_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith

/-- A polygon to the right of one of its points, inside the angle there near it, winds zero times
round the points just outside that angle. -/
lemma exists_winding_eq_zero_near {l : ℕ} {Q : ℤ → ℂ} (hQ : Q l = Q 0) {u v w : ℂ}
    (hc : cross (u - v) (w - v) ≠ 0) (hu : v.re ≤ u.re) (hw : v.re ≤ w.re)
    (hB : ∀ q ∈ boundary l Q, v.re ≤ q.re)
    (hnear : ∀ᶠ q in 𝓝 v, q ∈ boundary l Q →
      0 ≤ coordU u v w q ∧ 0 ≤ coordW u v w q ∧ (coordW u v w q = 0 → q = v)) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, winding l Q (v + (ε : ℂ) * (u - v)) = 0 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set M : ℝ := ‖u - v‖ + ‖w - v‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set ε : ℝ := min (1 / 2) (ρ / (2 * M)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεM : ε * M < ρ := by
    have : ε ≤ ρ / (2 * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  set A : ℂ := v + (ε : ℂ) * (u - v) with hA
  set B : ℂ := v + ((-ε : ℝ) : ℂ) * (w - v) with hB'
  set C : ℂ := v - (ε : ℂ) with hC
  obtain ⟨vU, vW, -⟩ := coord_corner_v (u := u) (v := v) (w := w)
  obtain ⟨uU, uW, -⟩ := coord_corner_u hc
  obtain ⟨wU, wW, -⟩ := coord_corner_w hc
  have AU : coordU u v w A = ε := by rw [hA, coordU_combo, vU, uU]; ring
  have AW : coordW u v w A = 0 := by rw [hA, coordW_combo, vW, uW]; ring
  have BU : coordU u v w B = 0 := by rw [hB', coordU_combo, vU, wU]; ring
  have BW : coordW u v w B = -ε := by rw [hB', coordW_combo, vW, wW]; ring
  have hCre : C.re < v.re := by simp [hC]; exact hε0
  have hnotboth : ¬(0 ≤ coordU u v w C ∧ 0 ≤ coordW u v w C) := by
    rintro ⟨h1, h2⟩
    have e := congrArg Complex.re (eq_add_coord hc C)
    simp at e
    nlinarith
  have hd : ∀ p ∈ [A, B, C], dist p v < ρ := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have e1 : ε * ‖u - v‖ ≤ ε * M := by gcongr; linarith [norm_nonneg (w - v)]
    have e2 : ε * ‖w - v‖ ≤ ε * M := by gcongr; linarith [norm_nonneg (u - v)]
    have e3 : ε * 1 ≤ ε * M := by gcongr; linarith [norm_nonneg (u - v), norm_nonneg (w - v)]
    rcases hp with rfl | rfl | rfl <;> rw [dist_eq_norm]
    · simp [hA, abs_of_pos hε0]; linarith
    · simp [hB', abs_of_pos hε0]; linarith
    · simp [hC, abs_of_pos hε0]; linarith
  have hseg : ∀ p q : ℂ, p ∈ [A, B, C] → q ∈ [A, B, C] →
      (∀ s ∈ Icc (0 : ℝ) 1, ¬(0 ≤ coordU u v w (p + (s : ℂ) * (q - p)) ∧
        0 ≤ coordW u v w (p + (s : ℂ) * (q - p)) ∧
        (coordW u v w (p + (s : ℂ) * (q - p)) = 0 → p + (s : ℂ) * (q - p) = v))) →
      winding l Q p = winding l Q q := by
    intro p q hp hq hout
    refine winding_eq_of_isPreconnected hQ (convex_segment (𝕜 := ℝ) p q).isPreconnected ?_
      (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    refine disjoint_left.2 fun z hz hzB => ?_
    have hdz : dist z v < ρ :=
      (convex_ball v ρ).segment_subset (hd p hp) (hd q hq) hz
    rw [segment_eq_image'] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    simp only [Complex.real_smul] at hdz hzB ⊢
    exact hout s hs (hball hdz hzB)
  have hAB : winding l Q A = winding l Q B := hseg A B (by simp) (by simp) fun s hs => by
    rintro ⟨-, h2, h3⟩
    rw [coordW_combo, AW, BW] at h2 h3
    have hs0 : s = 0 := by nlinarith [hs.1]
    subst hs0
    have h4 := h3 (by ring)
    simp only [ofReal_zero, zero_mul, add_zero] at h4
    exact hε0.ne' (AU.symm.trans (h4 ▸ vU))
  have hBC : winding l Q B = winding l Q C := hseg B C (by simp) (by simp) fun s hs => by
    rintro ⟨h1, h2, -⟩
    rw [coordU_combo, BU] at h1
    rw [coordW_combo, BW] at h2
    rcases hs.1.eq_or_lt with rfl | hs0
    · linarith
    refine hnotboth ⟨by nlinarith, ?_⟩
    nlinarith [hs.2]
  refine ⟨ε, ⟨hε0, hε1⟩, ?_⟩
  rw [← hA, hAB, hBC]
  refine winding_eq_zero_of_ray hQ (e := -1) (by simp) fun t ht hm => ?_
  have := hB _ hm
  simp at this
  linarith

/-- A simple polygon with at least four vertices has two ears that are not adjacent. -/
theorem IsSimple.exists_two_ears {n : ℕ} {P : ℤ → ℂ} (h : IsSimple n P) (hn : 4 ≤ n) :
    ∃ x y, IsEar n P x ∧ IsEar n P y ∧ ¬(n : ℤ) ∣ y - x ∧ ¬(n : ℤ) ∣ y - x - 1 ∧
      ¬(n : ℤ) ∣ y - x + 1 := by
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  obtain ⟨i, hre, hlex⟩ : ∃ i : ℤ, (∀ c, (P i).re ≤ (P c).re) ∧
      ∀ c, (P c).re = (P i).re → (P i).im ≤ (P c).im := by
    obtain ⟨m, hm, hmin⟩ := (Finset.Ico (0 : ℤ) n).exists_min_image
      (fun c => toLex ((P c).re, (P c).im)) ⟨0, by simp; omega⟩
    have key : ∀ c, toLex ((P m).re, (P m).im) ≤ toLex ((P c).re, (P c).im) := fun c => by
      rw [← h.apply_emod c]
      exact hmin _ (Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega)⟩)
    refine ⟨m, fun c => ?_, fun c hc => ?_⟩
    · rcases Prod.Lex.toLex_le_toLex.1 (key c) with h' | ⟨h', -⟩
      exacts [h'.le, h'.le]
    · rcases Prod.Lex.toLex_le_toLex.1 (key c) with h' | ⟨-, h'⟩
      exacts [absurd hc h'.ne', h']
  set u := P (i - 1) with hu
  set v := P i with hv
  set w := P (i + 1) with hw
  have hc : cross (u - v) (w - v) ≠ 0 := fun hc => by
    obtain ⟨r, hr, he⟩ := h.exists_neg_of_cross_eq_zero hc
    have e1 : w.re - v.re = r * (u.re - v.re) := by simpa using congrArg Complex.re he
    have e2 : w.im - v.im = r * (u.im - v.im) := by simpa using congrArg Complex.im he
    have a1 : u.re = v.re := by nlinarith [hre (i - 1), hre (i + 1)]
    have a2 : w.re = v.re := by rw [a1] at e1; linarith
    have a3 : u.im = v.im := by nlinarith [hlex (i - 1) a1, hlex (i + 1) a2]
    obtain ⟨d, hd⟩ := h.dvd_of_apply_eq (Complex.ext a1 a3 : P (i - 1) = P i)
    have h1 : 0 < d := by nlinarith
    nlinarith
  have hU1 : ∀ q ∈ edge P i, coordU u v w q = 0 := fun q hq => by
    rw [edge_eq_segment] at hq; exact coordU_eq_zero_of_mem hc hq
  have hW1 : ∀ q ∈ edge P (i - 1), coordW u v w q = 0 := fun q hq => by
    rw [edge_eq_segment, sub_add_cancel] at hq; exact coordW_eq_zero_of_mem hc hq
  have build : ∀ (a : ℤ) (k : ℕ), 2 ≤ k → k + 2 ≤ n →
      (∀ s ∈ Ioo (0 : ℝ) 1, P (a + k) + (s : ℂ) * (P a - P (a + k)) ∉ boundary n P) →
      (∀ q ∈ arc P (a + k) (n - k), q ≠ P a → q ≠ P (a + k) →
        winding (k + 1) (PlanePolygon.cut P a k) q = 0) →
      (∀ q ∈ arc P a k, q ≠ P a → q ≠ P (a + k) →
        winding (n - k + 1) (PlanePolygon.cut P (a + k) (n - k)) q = 0) →
      ∃ x y, IsEar n P x ∧ IsEar n P y ∧ ¬(n : ℤ) ∣ y - x ∧ ¬(n : ℤ) ∣ y - x - 1 ∧
        ¬(n : ℤ) ∣ y - x + 1 := by
    intro a k hk hkn hfree hz₁ hz₂
    have htri : ∀ (b : ℤ) (m : ℕ), m < n →
        (∀ s ∈ Ioo (0 : ℝ) 1, P (b + m) + (s : ℂ) * (P b - P (b + m)) ∉ boundary n P) →
        m = 2 → cross (P b - P (b + 1)) (P (b + 2) - P (b + 1)) ≠ 0 := by
      rintro b m hm hf rfl
      have hs : IsSimple 3 (PlanePolygon.cut P b 2) := h.cut le_rfl hm fun s hs hq =>
        hf s hs (by rw [h.boundary_eq_union (k := 2) (a := b) (by omega)]; exact .inl hq)
      simpa [cut_apply, PlanePolygon.cut] using hs.cross_ne_zero_of_three 1
    have hfree' := h.chord_free_symm (by omega) hfree
    have hc2 : a + (k : ℤ) + ((n - k : ℕ) : ℤ) = a + n := by omega
    obtain ⟨j, hj⟩ := h.exists_innerEar hk hkn hfree (htri a k (by omega) hfree)
      fun Q hQ hs => ih (k + 1) (by omega) hs (by omega)
    obtain ⟨l, hl⟩ := h.exists_innerEar (a := a + k) (k := n - k) (by omega) (by omega) hfree'
      (htri _ _ (by omega) hfree')
      fun Q hQ hs => ih (n - k + 1) (by omega) hs (by omega)
    have hx := h.isEar_of_innerEar hk hkn hfree hz₁ hz₂ hj
    have hy := h.isEar_of_innerEar (a := a + k) (k := n - k) (by omega) (by omega) hfree'
      (fun q hq h1 h2 => by
        rw [hc2] at hq h2
        rw [h.periodic] at h2
        rw [show n - (n - k) = k by omega, h.arc_add_period] at hq
        exact hz₂ q hq h2 h1)
      (fun q hq h1 h2 => by
        rw [hc2, h.periodic] at h2
        rw [show n - (n - k) = k by omega, hc2, h.cut_add_period]
        exact hz₁ q hq h2 h1) hl
    refine ⟨a + j, a + k + l, hx, hy, ?_⟩
    have := hj.pos; have := hj.lt; have := hl.pos; have := hl.lt
    have hnd : ∀ e : ℤ, 0 < e → e < n → ¬(n : ℤ) ∣ e := fun e h1 h2 hd =>
      absurd (Int.le_of_dvd h1 hd) (not_le.2 h2)
    exact ⟨hnd _ (by omega) (by omega), hnd _ (by omega) (by omega), hnd _ (by omega) (by omega)⟩
  by_cases hE : ∀ q ∈ cornerTriangle P i, q ∈ boundary n P → q ∈ edge P (i - 1) ∪ edge P i
  · -- the triangle at the leftmost vertex is empty
    have h2 : i - 1 + ((2 : ℕ) : ℤ) = i + 1 := by push_cast; ring
    have hfree : ∀ s ∈ Ioo (0 : ℝ) 1, P (i - 1 + ((2 : ℕ) : ℤ)) +
        (s : ℂ) * (P (i - 1) - P (i - 1 + ((2 : ℕ) : ℤ))) ∉ boundary n P := by
      intro s hs hm
      rw [h2, ← hu, ← hw] at hm
      obtain ⟨uU, uW, uV⟩ := coord_corner_u hc
      obtain ⟨wU, wW, wV⟩ := coord_corner_w hc
      have hT : w + (s : ℂ) * (u - w) ∈ cornerTriangle P i :=
        ⟨by rw [coordU_combo, wU, uU]; linarith [hs.1], by rw [coordW_combo, wW, uW]; linarith [hs.2],
          by rw [coordV_combo, wV, uV]; linarith⟩
      rcases hE _ hT hm with he | he
      · have := hW1 _ he
        rw [coordW_combo, wW, uW] at this
        linarith [hs.2]
      · have := hU1 _ he
        rw [coordU_combo, wU, uU] at this
        linarith [hs.1]
    refine build (i - 1) 2 le_rfl hn hfree (fun q hq h1 h1' => ?_) ?_
    · rw [winding_cut]
      have e : arcSum P (i - 1) 2 q + angle (P (i - 1 + ((2 : ℕ) : ℤ))) (P (i - 1)) q =
          triangleWinding u v w q := by
        simp [arcSum, Finset.sum_range_succ, triangleWinding, hu, hv, hw, sub_add, add_assoc]
      rw [e]
      refine triangleWinding_eq_zero hc fun hT => ?_
      have hqP : q ∈ boundary n P := by
        rw [h.boundary_eq_union (k := 2) (a := i - 1) (by omega)]; exact .inr hq
      have hq1 : q ∈ arc P (i - 1) 2 := by
        rcases hE q hT hqP with he | he
        · exact mem_arc.2 ⟨0, ⟨le_rfl, by norm_num⟩, by simpa using he⟩
        · exact mem_arc.2 ⟨1, ⟨zero_le_one, by norm_num⟩, by simpa using he⟩
      exact (h.arc_inter (by omega) hq1 hq).elim h1 h1'
    · have hv0 : v ≠ P (i - 1) ∧ v ≠ P (i - 1 + ((2 : ℕ) : ℤ)) := by
        constructor <;> intro e <;> obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e
        · have h3 : -1 < d := by nlinarith
          have h4 : d < 0 := by nlinarith
          omega
        · rw [h2] at hd
          have h3 : 0 < d := by nlinarith
          nlinarith
      have hvarc : v ∈ arc P (i - 1) 2 :=
        mem_arc.2 ⟨1, ⟨zero_le_one, by norm_num⟩, by simpa using left_mem_edge P i⟩
      have hc3 : P (i - 1 + ((2 : ℕ) : ℤ) + ((n - 2 : ℕ) : ℤ)) = P (i - 1) := by
        rw [show i - 1 + ((2 : ℕ) : ℤ) + ((n - 2 : ℕ) : ℤ) = i - 1 + n by omega, h.periodic]
      have hmiss : ∀ q ∈ arc P (i - 1) 2, q ≠ P (i - 1) → q ≠ P (i - 1 + ((2 : ℕ) : ℤ)) →
          q ∉ boundary (n - 2 + 1) (PlanePolygon.cut P (i - 1 + ((2 : ℕ) : ℤ)) (n - 2)) := by
        intro q hq h1 h1'
        refine h.notMem_boundary_cut (by omega) (h.chord_free_symm (by omega) hfree) ?_ h1'
          (by rwa [hc3])
        rwa [show n - (n - 2) = 2 by omega,
          show i - 1 + ((2 : ℕ) : ℤ) + ((n - 2 : ℕ) : ℤ) = i - 1 + n by omega, h.arc_add_period]
      refine fun q hq h1 h1' =>
        h.winding_eq_zero_on_arc cut_closes (by omega) hmiss hvarc hv0.1 hv0.2 ?_ hq h1 h1'
      refine winding_eq_zero_of_ray cut_closes (e := -1) (by simp) fun t ht hm => ?_
      rcases ht.eq_or_lt with rfl | ht
      · exact hmiss v hvarc hv0.1 hv0.2 (by simpa using hm)
      · have h4 := re_le_of_mem_boundary (c := v.re) (fun c => hre _) hm
        simp at h4
        linarith
  · -- a vertex lies in the triangle
    push Not at hE
    obtain ⟨q₀, hq₀T, hq₀b, hq₀n⟩ := hE
    obtain ⟨j₀, hj₀⟩ := h.mem_boundary_iff.1 hq₀b
    obtain ⟨m₀, hm₀⟩ := h.exists_vertex_nearer hn hc hq₀T hj₀ hq₀n
    classical
    let S : Finset ℤ := (Finset.Ico (0 : ℤ) n).filter fun m => P m ∈ cornerTriangle P i ∧
      ¬(n : ℤ) ∣ m - (i - 1) ∧ ¬(n : ℤ) ∣ m - i ∧ ¬(n : ℤ) ∣ m - (i + 1)
    have hmemS : ∀ m, P m ∈ cornerTriangle P i → ¬(n : ℤ) ∣ m - (i - 1) → ¬(n : ℤ) ∣ m - i →
        ¬(n : ℤ) ∣ m - (i + 1) → m % (n : ℤ) ∈ S := fun m h1 h2 h3 h4 => by
      have key : ∀ e : ℤ, (n : ℤ) ∣ m % (n : ℤ) - e ↔ (n : ℤ) ∣ m - e := fun e => by
        rw [show m - e = m % (n : ℤ) - e + n * (m / n) by rw [Int.emod_def]; ring]
        exact (dvd_add_left (dvd_mul_right _ _)).symm
      exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ (by omega)⟩, by rwa [h.apply_emod], by rwa [key], by rwa [key],
        by rwa [key]⟩
    obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun m => coordV u v w (P m))
      ⟨_, hmemS m₀ hm₀.1 hm₀.2.1 hm₀.2.2.1 hm₀.2.2.2.1⟩
    obtain ⟨-, hzT, hm1, hm2, hm3⟩ := Finset.mem_filter.1 hmS
    set k : ℕ := ((m - i) % (n : ℤ)).toNat with hk
    have hknn : (k : ℤ) = (m - i) % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hdvd : (n : ℤ) ∣ i + k - m := ⟨-((m - i) / n), by rw [hknn, Int.emod_def]; ring⟩
    have hz : P (i + k) = P m := h.apply_eq_apply_of_dvd hdvd
    have hkb : 2 ≤ k ∧ k + 2 ≤ n := by
      have hkn : (k : ℤ) < n := hknn ▸ Int.emod_lt_of_pos _ (by omega)
      obtain ⟨d, hd⟩ := hdvd
      have k0 : k ≠ 0 := fun e => hm2 ⟨-d, by rw [e] at hd; push_cast at hd; linarith⟩
      have k1 : k ≠ 1 := fun e => hm3 ⟨-d, by rw [e] at hd; push_cast at hd; linarith⟩
      have k2 : k + 1 ≠ n := fun e => hm1 ⟨1 - d, by
        have e' : (k : ℤ) = n - 1 := by omega
        rw [e'] at hd; linarith⟩
      omega
    set z := P m with hz'
    have hzW : 0 < coordW u v w z := hzT.2.1.lt_of_ne fun e => by
      have h1 := hzT.2.2
      rw [coordV, ← e] at h1
      have hmem : z ∈ edge P (i - 1) := by
        rw [edge_eq_segment, sub_add_cancel, segment_symm]
        exact mem_segment_of_coordW_eq_zero hc e.symm hzT.1 (by linarith)
      rcases h.edge_inter (left_mem_edge P m) hmem with hd | ⟨-, e'⟩ | ⟨hd, -⟩
      · exact hm1 (by simpa [neg_sub] using hd.neg_right)
      · obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e'
        have h2 : 0 < d := by nlinarith
        nlinarith
      · exact hm2 (by simpa [neg_sub] using hd.neg_right)
    have hzU : 0 < coordU u v w z := hzT.1.lt_of_ne fun e => by
      have h1 := hzT.2.2
      rw [coordV, ← e] at h1
      have hmem : z ∈ edge P i := by
        rw [edge_eq_segment]
        exact mem_segment_of_coordU_eq_zero hc e.symm hzT.2.1 (by linarith)
      rcases h.edge_inter (left_mem_edge P m) hmem with hd | ⟨-, e'⟩ | ⟨hd, -⟩
      · exact hm2 (by simpa [neg_sub] using hd.neg_right)
      · obtain ⟨d, hd⟩ := h.dvd_of_apply_eq e'
        have h2 : 0 < d := by nlinarith
        nlinarith
      · exact hm3 (by rw [show m - (i + 1) = -(i + 1 - m) by ring]; exact hd.neg_right)
    obtain ⟨vU, vW, vV⟩ := coord_corner_v (u := u) (v := v) (w := w)
    have hfree : ∀ s ∈ Ioo (0 : ℝ) 1,
        P (i + k) + (s : ℂ) * (P i - P (i + k)) ∉ boundary n P := by
      intro s hs hm
      rw [hz, ← hv] at hm
      have qU : 0 < coordU u v w (z + (s : ℂ) * (v - z)) := by
        rw [coordU_combo, vU]; nlinarith [hs.2]
      have qW : 0 < coordW u v w (z + (s : ℂ) * (v - z)) := by
        rw [coordW_combo, vW]; nlinarith [hs.2]
      have qV : coordV u v w z < coordV u v w (z + (s : ℂ) * (v - z)) := by
        rw [coordV_combo, vV]
        have : coordV u v w z < 1 := by rw [coordV]; linarith
        nlinarith [hs.1]
      have hT : z + (s : ℂ) * (v - z) ∈ cornerTriangle P i :=
        ⟨qU.le, qW.le, hzT.2.2.trans qV.le⟩
      obtain ⟨j, hj⟩ := h.mem_boundary_iff.1 hm
      obtain ⟨m', h1, h2, h3, h4, h5⟩ := h.exists_vertex_nearer hn hc hT hj
        (by rintro (he | he); exacts [qW.ne' (hW1 _ he), qU.ne' (hU1 _ he)])
      have h6 := hmax _ (hmemS m' h1 h2 h3 h4)
      rw [h.apply_emod] at h6
      rw [← hu, ← hv, ← hw] at h5
      exact absurd (h5.trans h6) (not_le.2 qV)
    have hchord : ∀ q ∈ segment ℝ (P (i + k)) (P i), 0 ≤ coordU u v w q ∧
        0 ≤ coordW u v w q ∧ ((coordW u v w q = 0 ∨ coordU u v w q = 0) → q = v) := by
      intro q hq
      rw [hz, ← hv, segment_eq_image'] at hq
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hq
      simp only [Complex.real_smul, coordU_combo, coordW_combo, vU, vW, mul_zero, add_zero]
      refine ⟨by nlinarith, by nlinarith, fun e => ?_⟩
      have : s = 1 := by
        rcases e with e | e <;> rcases mul_eq_zero.1 e with e' | e' <;> linarith
      subst this
      simp
    have hedgeU : ∀ q ∈ edge P i, 0 ≤ coordU u v w q ∧ 0 ≤ coordW u v w q ∧
        (coordW u v w q = 0 → q = v) := by
      intro q hq
      rw [edge_eq_segment] at hq
      have h1 := segment_right_subset_triangle hc hq
      refine ⟨h1.1, h1.2.1, fun e => ?_⟩
      have h2 := eq_add_coord hc q
      rw [e, coordU_eq_zero_of_mem hc hq] at h2
      simpa using h2
    have hedgeW : ∀ q ∈ edge P (i - 1), 0 ≤ coordU u v w q ∧ 0 ≤ coordW u v w q ∧
        (coordU u v w q = 0 → q = v) := by
      intro q hq
      rw [edge_eq_segment, sub_add_cancel] at hq
      have h1 := segment_left_subset_triangle hc hq
      refine ⟨h1.1, h1.2.1, fun e => ?_⟩
      have h2 := eq_add_coord hc q
      rw [e, coordW_eq_zero_of_mem hc hq] at h2
      simpa using h2
    have hc4 : i + (k : ℤ) + ((n - k : ℕ) : ℤ) = i + n := by omega
    have hvfar : ∀ b : ℤ, ¬(n : ℤ) ∣ i - b → ¬(n : ℤ) ∣ i - b - 1 → v ∉ edge P b := by
      intro b h1 h2 hb
      rcases h.edge_inter hb (left_mem_edge P i) with hd | ⟨hd, -⟩ | ⟨-, e⟩
      · exact h1 hd
      · exact h2 (by rwa [show i - b - 1 = i - (b + 1) by ring])
      · exact h1 (h.dvd_of_apply_eq e.symm)
    have hnd : ∀ e : ℤ, (-(n : ℤ) < e ∧ e < 0 ∨ 0 < e ∧ e < n) → ¬(n : ℤ) ∣ e := by
      rintro e he ⟨d, hd⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : d < 0 := by nlinarith
        nlinarith
      · have : 0 < d := by nlinarith
        nlinarith
    refine build i k hkb.1 hkb.2 hfree ?_ ?_
    · obtain ⟨ε, hε, h0⟩ := exists_winding_eq_zero_near (l := k + 1)
        (Q := PlanePolygon.cut P i k) cut_closes hc (hre _) (hre _)
        (fun q hq => re_le_of_mem_boundary (fun c => hre _) hq) (by
          have hK : IsClosed (arc P (i + 1) (k - 1)) :=
            (Finset.finite_toSet _).isClosed_biUnion fun _ _ => (isCompact_edge P _).isClosed
          have hvK : v ∉ arc P (i + 1) (k - 1) := fun hv' => by
            obtain ⟨j, ⟨hj0, hjk⟩, hj⟩ := mem_arc.1 hv'
            exact hvfar _ (hnd _ (by omega)) (hnd _ (by omega)) hj
          filter_upwards [hK.isOpen_compl.mem_nhds hvK] with q hq hqB
          rw [boundary_cut] at hqB
          rcases hqB with hqB | hqB
          · obtain ⟨j, ⟨hj0, hjk⟩, hj⟩ := mem_arc.1 hqB
            rcases hj0.eq_or_lt with rfl | hj0
            · exact hedgeU q (by simpa using hj)
            · exact absurd (mem_arc.2 ⟨j - 1, ⟨by omega, by omega⟩,
                by rwa [show i + 1 + (j - 1) = i + j by ring]⟩) hq
          · exact ⟨(hchord q hqB).1, (hchord q hqB).2.1,
              fun e => (hchord q hqB).2.2 (.inl e)⟩)
      have e0 : v + (ε : ℂ) * (u - v) = pt P (i - 1) (1 - ε) := by
        simp only [pt, sub_add_cancel, hu, hv]; push_cast; ring
      rw [e0] at h0
      have hmemarc : pt P (i - 1) (1 - ε) ∈ arc P (i + k) (n - k) :=
        mem_arc.2 ⟨((n - k : ℕ) : ℤ) - 1, ⟨by omega, by omega⟩, by
          rw [h.edge_eq_of_dvd (i := i - 1) (by exact ⟨1, by omega⟩)]
          exact pt_mem_edge P _ ⟨by linarith [hε.2], by linarith [hε.1]⟩⟩
      have hne : ∀ c, pt P (i - 1) (1 - ε) ≠ P c := fun c e => by
        have := (h.pt_inj (i := i - 1) (j := c) (s := 1 - ε) (t := 0)
          ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by simp) (by simpa [pt] using e)).2
        linarith [hε.2]
      have hend : P (i + k + ((n - k : ℕ) : ℤ)) = P i := by rw [hc4, h.periodic]
      intro q hq h1 h2
      refine h.winding_eq_zero_on_arc cut_closes (by omega) (fun p hp hp1 hp2 =>
        h.notMem_boundary_cut (by omega) hfree hp (by rwa [hend] at hp2) hp1)
        hmemarc (hne _) (hne _) h0 hq h2 (by rwa [hend])
    · obtain ⟨ε, hε, h0⟩ := exists_winding_eq_zero_near (l := n - k + 1)
        (Q := PlanePolygon.cut P (i + k) (n - k)) cut_closes (u := w) (v := v) (w := u)
        (by rwa [cross_swap, neg_ne_zero]) (hre _) (hre _)
        (fun q hq => re_le_of_mem_boundary (fun c => hre _) hq) (by
          have hK : IsClosed (arc P (i + k) (n - k - 1)) :=
            (Finset.finite_toSet _).isClosed_biUnion fun _ _ => (isCompact_edge P _).isClosed
          have hvK : v ∉ arc P (i + k) (n - k - 1) := fun hv' => by
            obtain ⟨j, ⟨hj0, hjk⟩, hj⟩ := mem_arc.1 hv'
            exact hvfar _ (hnd _ (by omega)) (hnd _ (by omega)) hj
          filter_upwards [hK.isOpen_compl.mem_nhds hvK] with q hq hqB
          rw [boundary_cut, hc4, h.periodic, segment_symm] at hqB
          rw [coordU_swap u v w q, coordW_swap u v w q]
          rcases hqB with hqB | hqB
          · obtain ⟨j, ⟨hj0, hjk⟩, hj⟩ := mem_arc.1 hqB
            by_cases hlast : j = ((n - k : ℕ) : ℤ) - 1
            · subst hlast
              rw [h.edge_eq_of_dvd (i := i - 1) (by exact ⟨1, by omega⟩)] at hj
              exact ⟨(hedgeW q hj).2.1, (hedgeW q hj).1, (hedgeW q hj).2.2⟩
            · exact absurd (mem_arc.2 ⟨j, ⟨hj0, by omega⟩, hj⟩) hq
          · exact ⟨(hchord q hqB).2.1, (hchord q hqB).1,
              fun e => (hchord q hqB).2.2 (.inr e)⟩)
      have e0 : v + (ε : ℂ) * (w - v) = pt P i ε := rfl
      rw [e0] at h0
      have hmemarc : pt P i ε ∈ arc P i k :=
        mem_arc.2 ⟨0, ⟨le_rfl, by omega⟩, by simpa using pt_mem_edge P i ⟨hε.1.le, hε.2.le⟩⟩
      have hne : ∀ c, pt P i ε ≠ P c := fun c e => hε.1.ne'
        (h.pt_inj (i := i) (j := c) (s := ε) (t := 0) ⟨hε.1.le, hε.2⟩ (by simp)
          (by simpa [pt] using e)).2
      intro q hq h1 h2
      refine h.winding_eq_zero_on_arc cut_closes (by omega) (fun p hp hp1 hp2 =>
        h.notMem_boundary_cut (by omega) (h.chord_free_symm (by omega) hfree)
          (by rwa [show n - (n - k) = k by omega, hc4, h.arc_add_period]) hp2
          (by rwa [hc4, h.periodic]))
        hmemarc (hne _) (hne _) h0 hq h1 h2

end Port.PlanePolygon

end
