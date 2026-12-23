import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Line
import Canon.Other.Proofs.Lemmas.Topology.SeamPaths
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Two surfaces glued along arcs of parallel lines

Two spaces are glued along half of a torus in the boundary of each, `Re z ≥ 0` in the first and
`Re z ≤ 0` in the second, by `z ↦ -conj z`; the other halves make up a torus. Line surfaces in the
two that match along the seam make up one set. A segment of a line between outer points slides
into the outer torus if it stays in the outer half, and every such segment does so once the arcs
across the seam do.

## Main results

* `Canon.ConnectedSumSurface.SeamedLines.isFlexible_of_arcs`
* `Canon.ConnectedSumSurface.SeamedLines.isFlexible_of_loop_null`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval ComplexConjugate
open Canon.TorusExamples (expPair expPair_add continuous_expPair)

namespace Canon.ConnectedSumSurface

/-- The height of a point of a torus towards the seam of the side `s`. -/
def seamSign (s : Bool) (z : Torus) : ℝ := SeamPaths.sideSign s * (z.1 : ℂ).re

/-- The identification of the two halves along the seam. -/
def seamFlip (z : Torus) : Torus := (Circle.exp π * z.1⁻¹, z.2)

theorem seamFlip_seamFlip (z : Torus) : seamFlip (seamFlip z) = z := by
  simp [seamFlip, mul_inv_rev, ← mul_assoc, mul_comm z.1]

theorem seamFlip_expPair (w : ℝ × ℝ) : seamFlip (expPair w) = expPair (π - w.1, w.2) := by
  simp [seamFlip, expPair, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]

theorem coe_seamFlip (z : Torus) : ((seamFlip z).1 : ℂ) = -conj (z.1 : ℂ) := by
  simp [seamFlip, Circle.coe_exp, Complex.inv_eq_conj (Circle.norm_coe z.1)]

theorem seamSign_seamFlip (s : Bool) (z : Torus) :
    seamSign (!s) (seamFlip z) = seamSign s z := by
  simp [seamSign, coe_seamFlip, SeamPaths.sideSign_not]

theorem seamSign_expPair (s : Bool) (w : ℝ × ℝ) :
    seamSign s (expPair w) = SeamPaths.sideSign s * Real.cos w.1 := by
  simp [seamSign, expPair, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem seamSign_not (s : Bool) (z : Torus) : seamSign (!s) z = -seamSign s z := by
  simp [seamSign, SeamPaths.sideSign_not]

/-- The two signs of a point are opposite, so one is not positive. -/
theorem exists_seamSign_nonpos (z : Torus) : ∃ s, seamSign s z ≤ 0 := by
  rcases le_total (seamSign true z) 0 with h | h
  · exact ⟨true, h⟩
  · exact ⟨!true, by rw [seamSign_not]; linarith⟩

/-- The points between which the sign of the cosine is constant. -/
def seamEnd (j : ℤ) : ℝ := π / 2 + j * π

theorem cos_seamEnd (j : ℤ) : Real.cos (seamEnd j) = 0 := by
  simp [seamEnd, Real.cos_add_int_mul_pi]

theorem seamEnd_le_succ (j : ℤ) : seamEnd j ≤ seamEnd (j + 1) := by
  simp only [seamEnd, Int.cast_add, Int.cast_one]
  linarith [Real.pi_pos]

/-- Between two neighbouring such points the sign is constant. -/
theorem seamSign_nonpos_or_nonneg (s : Bool) (j : ℤ) :
    (∀ u ∈ Icc (seamEnd j) (seamEnd (j + 1)), SeamPaths.sideSign s * Real.cos u ≤ 0) ∨
      ∀ u ∈ Icc (seamEnd j) (seamEnd (j + 1)), 0 ≤ SeamPaths.sideSign s * Real.cos u := by
  have key : ∀ u ∈ Icc (seamEnd j) (seamEnd (j + 1)), ∃ x : ℝ, 0 ≤ x ∧
      Real.cos u = -(-1 : ℝ) ^ j * x := by
    intro u hu
    refine ⟨Real.sin (u - seamEnd j), Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1])
      (by have := hu.2; simp only [seamEnd, Int.cast_add, Int.cast_one] at this ⊢; linarith), ?_⟩
    rw [show u = (u - seamEnd j + π / 2) + j * π by rw [seamEnd]; ring,
      Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, seamEnd]
    ring_nf
  rcases le_total (SeamPaths.sideSign s * -(-1 : ℝ) ^ j) 0 with h | h
  · exact Or.inl fun u hu => by
      obtain ⟨x, hx, e⟩ := key u hu
      rw [e, ← mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg h hx
  · exact Or.inr fun u hu => by
      obtain ⟨x, hx, e⟩ := key u hu
      rw [e, ← mul_assoc]
      exact mul_nonneg h hx

/-- A point with a sign lies with one of its neighbouring ends in an interval of that sign. -/
theorem exists_seamEnd {g : ℝ} (hg : g = 1 ∨ g = -1) {u : ℝ} (hu : 0 ≤ g * Real.cos u) :
    ∃ j : ℤ, ∀ v ∈ uIcc u (seamEnd j), 0 ≤ g * Real.cos v := by
  obtain ⟨s, rfl⟩ : ∃ s, g = SeamPaths.sideSign s := by
    rcases hg with rfl | rfl
    exacts [⟨true, rfl⟩, ⟨false, rfl⟩]
  set j := ⌊(u - π / 2) / π⌋
  have h1 : seamEnd j ≤ u := by
    have := Int.floor_le ((u - π / 2) / π)
    rw [le_div_iff₀ Real.pi_pos] at this
    simp only [seamEnd]
    linarith
  have h2 : u ≤ seamEnd (j + 1) := by
    have := (Int.lt_floor_add_one ((u - π / 2) / π)).le
    rw [div_le_iff₀ Real.pi_pos] at this
    simp only [seamEnd, Int.cast_add, Int.cast_one]
    linarith
  rcases seamSign_nonpos_or_nonneg s j with h | h
  · -- the sign vanishes at the point, which is then an end
    have h0 : Real.cos u = 0 :=
      (mul_eq_zero.1 (le_antisymm (h u ⟨h1, h2⟩) hu)).resolve_left
        (by cases s <;> simp [SeamPaths.sideSign])
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
    refine ⟨k, fun v hv => ?_⟩
    rw [show seamEnd k = u by rw [hk, seamEnd]; ring, uIcc_self, mem_singleton_iff] at hv
    rw [hv, h0, mul_zero]
  · exact ⟨j, fun v hv => h v (uIcc_subset_Icc ⟨h1, h2⟩ ⟨le_rfl, h1.trans h2⟩ hv)⟩

/-- A path of reals passes through the segment between its ends. -/
theorem forall_uIcc_of_forall {P : ℝ → Prop} (L : C(I, ℝ)) (h : ∀ t, P (L t)) :
    ∀ v ∈ uIcc (L 0) (L 1), P v := fun v hv => by
  obtain ⟨t, rfl⟩ : v ∈ range L := by
    have hI := (isPreconnected_range L.continuous).ordConnected
    exact hI.uIcc_subset (mem_range_self 0) (mem_range_self 1) hv
  exact h t

/-- An interval on which the cosine has one sign has length at most `π`. -/
theorem abs_sub_le_pi {g : ℝ} (hg : g ≠ 0) {a b : ℝ}
    (h : ∀ v ∈ uIcc a b, g * Real.cos v ≤ 0) : |b - a| ≤ π := by
  by_contra hlt
  rw [not_le] at hlt
  have hab : min a b + π < max a b := by
    rcases le_total a b with h' | h'
    · rw [min_eq_left h', max_eq_right h']
      rw [abs_of_nonneg (sub_nonneg.2 h')] at hlt
      linarith
    · rw [min_eq_right h', max_eq_left h']
      rw [abs_of_nonpos (sub_nonpos.2 h')] at hlt
      linarith
  set d := max a b - min a b - π
  have hd : 0 < d := by simp only [d]; linarith
  obtain ⟨v, hv, hcos⟩ : ∃ v ∈ Icc (min a b) (min a b + min d (π / 2)), Real.cos v ≠ 0 := by
    by_contra hall
    push Not at hall
    have hm : 0 < min d (π / 2) := lt_min hd (by linarith [Real.pi_pos])
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 (hall _ (left_mem_Icc.2 (by linarith)))
    obtain ⟨l, hl⟩ := Real.cos_eq_zero_iff.1 (hall _ (right_mem_Icc.2 (by linarith)))
    have e : min d (π / 2) = ((l - k : ℤ) : ℝ) * π := by
      push_cast
      linear_combination hl - hk
    have h1 : ((l - k : ℤ) : ℝ) ≤ 1 / 2 :=
      le_of_mul_le_mul_right (by linarith [e, min_le_right d (π / 2)]) Real.pi_pos
    have h2 : (0 : ℝ) < ((l - k : ℤ) : ℝ) := by
      by_contra hn
      nlinarith [Real.pi_pos, not_lt.1 hn]
    have h3 : (1 : ℝ) ≤ ((l - k : ℤ) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) < l - k by exact_mod_cast h2)
    linarith
  have hmem : ∀ x, min a b ≤ x → x ≤ max a b → g * Real.cos x ≤ 0 := fun x h1 h2 => h x ⟨h1, h2⟩
  have hv1 := hmem v hv.1 (by linarith [hv.2, min_le_left d (π / 2), Real.pi_pos])
  have hv2 := hmem (v + π) (by linarith [hv.1, Real.pi_pos])
    (by simp only [d] at hv; linarith [hv.2, min_le_left (max a b - min a b - π) (π / 2)])
  rw [Real.cos_add_pi] at hv2
  exact mul_ne_zero hg hcos (le_antisymm hv1 (by linarith))

variable (M : Bool → Type) [∀ s, TopologicalSpace (M s)] (X : Type) [TopologicalSpace X]

/-- Two line surfaces in spaces glued along halves of their tori, matching along the seam. -/
structure SeamedLines where
  /-- The surface on each side. -/
  surface : ∀ s, LineSurface (M s)
  /-- The inclusion of each side. -/
  incl : ∀ s, C(M s, X)
  isClosedEmbedding_incl : ∀ s, IsClosedEmbedding (incl s)
  range_union : range (incl true) ∪ range (incl false) = univ
  eq_iff : ∀ x y, incl true x = incl false y ↔
    ∃ z, 0 ≤ seamSign true z ∧ x = (surface true).torus z ∧ y = (surface false).torus (seamFlip z)
  /-- The torus made up of the other halves. -/
  outer : C(Torus, X)
  isEmbedding_outer : IsEmbedding outer
  incl_torus : ∀ s z, seamSign s z ≤ 0 → incl s ((surface s).torus z) = outer z
  mem_iff : ∀ z, 0 ≤ seamSign true z →
    ((surface true).torus z ∈ (surface true).carrier ↔
      (surface false).torus (seamFlip z) ∈ (surface false).carrier)

namespace SeamedLines

variable {M X} (S : SeamedLines M X)

/-- The seam. -/
def seam : Set X := range (S.incl true) ∩ range (S.incl false)

/-- The glued surface. -/
def glued : Set X :=
  S.incl true '' (S.surface true).carrier ∪ S.incl false '' (S.surface false).carrier

/-- Each side of the surface, in the glued surface. -/
def toGlued (s : Bool) : C((S.surface s).carrier, S.glued) :=
  ⟨fun x => ⟨S.incl s x, by
    cases s
    exacts [Or.inr ⟨x, x.2, rfl⟩, Or.inl ⟨x, x.2, rfl⟩]⟩, by fun_prop⟩

/-- Points of the two sides with one image lie on the seam. -/
theorem eq_iff' (s : Bool) (x : M s) (y : M (!s)) :
    S.incl s x = S.incl (!s) y ↔
      ∃ z, 0 ≤ seamSign s z ∧ x = (S.surface s).torus z ∧
        y = (S.surface (!s)).torus (seamFlip z) := by
  cases s
  · refine eq_comm.trans ((S.eq_iff y x).trans ⟨?_, ?_⟩)
    · rintro ⟨z, hz, e, e'⟩
      exact ⟨seamFlip z, (seamSign_seamFlip true z).symm ▸ hz, e', by
        rw [seamFlip_seamFlip]
        exact e⟩
    · rintro ⟨z, hz, e, e'⟩
      exact ⟨seamFlip z, (seamSign_seamFlip false z).symm ▸ hz, e', by
        rw [seamFlip_seamFlip]
        exact e⟩
  · exact S.eq_iff x y

/-- Two points of the seam that are identified lie in the surfaces together. -/
theorem mem_iff' (s : Bool) {z : Torus} (hz : 0 ≤ seamSign s z) :
    (S.surface s).torus z ∈ (S.surface s).carrier ↔
      (S.surface (!s)).torus (seamFlip z) ∈ (S.surface (!s)).carrier := by
  cases s
  · have h := S.mem_iff (seamFlip z) ((seamSign_seamFlip false z).symm ▸ hz)
    rw [seamFlip_seamFlip] at h
    exact h.symm
  · exact S.mem_iff z hz

/-- In each side the glued surface is that side of it. -/
theorem mem_carrier_of_mem_glued (s : Bool) {x : M s} (h : S.incl s x ∈ S.glued) :
    x ∈ (S.surface s).carrier := by
  have key : ∀ y ∈ (S.surface (!s)).carrier, S.incl (!s) y = S.incl s x →
      x ∈ (S.surface s).carrier := fun y hy e => by
    obtain ⟨z, hz, rfl, rfl⟩ := (S.eq_iff' s x y).1 e.symm
    exact (S.mem_iff' s hz).2 hy
  rcases h with ⟨y, hy, e⟩ | ⟨y, hy, e⟩
  · cases s
    · exact key y hy e
    · exact (S.isClosedEmbedding_incl true).injective e ▸ hy
  · cases s
    · exact (S.isClosedEmbedding_incl false).injective e ▸ hy
    · exact key y hy e

/-- A point of a side lies on the seam where its torus point does. -/
theorem incl_mem_seam_iff (s : Bool) (x : M s) :
    S.incl s x ∈ S.seam ↔ ∃ z, 0 ≤ seamSign s z ∧ x = (S.surface s).torus z := by
  have h : S.incl s x ∈ S.seam ↔ ∃ y, S.incl s x = S.incl (!s) y := by
    cases s <;> simp [seam, eq_comm] <;> first | exact Iff.rfl | exact exists_congr fun _ => eq_comm
  refine h.trans ⟨fun ⟨y, hy⟩ => ?_, fun ⟨z, hz, e⟩ => ⟨_, (S.eq_iff' s x _).2 ⟨z, hz, e, rfl⟩⟩⟩
  obtain ⟨z, hz, e, -⟩ := (S.eq_iff' s x y).1 hy
  exact ⟨z, hz, e⟩

/-- A point of a side lies on the outer torus where its torus point does. -/
theorem incl_mem_outer_iff (s : Bool) (x : M s) :
    S.incl s x ∈ range S.outer ↔ ∃ z, seamSign s z ≤ 0 ∧ x = (S.surface s).torus z := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz, e⟩ => ⟨z, by rw [e, S.incl_torus s z hz]⟩⟩
  obtain ⟨u, hu⟩ := exists_seamSign_nonpos z
  rw [← S.incl_torus u z hu] at hz
  by_cases hsu : u = s
  · subst hsu
    exact ⟨z, hu, (S.isClosedEmbedding_incl u).injective hz.symm⟩
  · obtain rfl : s = !u := by cases u <;> cases s <;> simp_all
    obtain ⟨z', hz', e, e'⟩ := (S.eq_iff' u _ x).1 hz
    obtain rfl := (S.surface u).isEmbedding_torus.injective e
    exact ⟨seamFlip z, by rw [seamSign_seamFlip]; exact hu, e'⟩

/-- A segment of a line of one side, in the glued surface. -/
def seg (s : Bool) (k : ℤ) (u u' : ℝ) :
    Path (S.toGlued s ((S.surface s).line k u)) (S.toGlued s ((S.surface s).line k u')) :=
  ((S.surface s).linePath k u u').map (S.toGlued s).continuous

/-- A path of the glued surface slides into the outer torus. -/
def Slides {a b : S.glued} (q : Path.Homotopic.Quotient a b) : Prop :=
  ∃ δ : Path a b, (∀ t, (δ t : X) ∈ range S.outer) ∧ q = .mk δ

variable {S} in
theorem Slides.trans {a m b : S.glued} {q : Path.Homotopic.Quotient a m}
    {r : Path.Homotopic.Quotient m b} (hq : S.Slides q) (hr : S.Slides r) :
    S.Slides (q.trans r) := by
  obtain ⟨δ, hδ, rfl⟩ := hq
  obtain ⟨δ', hδ', rfl⟩ := hr
  refine ⟨δ.trans δ', fun t => ?_, (Path.Homotopic.Quotient.mk_trans _ _).symm⟩
  rw [Path.trans_apply]
  split_ifs
  exacts [hδ _, hδ' _]

variable {S} in
theorem Slides.symm {a b : S.glued} {q : Path.Homotopic.Quotient a b} (hq : S.Slides q) :
    S.Slides q.symm := by
  obtain ⟨δ, hδ, rfl⟩ := hq
  exact ⟨δ.symm, fun t => hδ _, (Path.Homotopic.Quotient.mk_symm _).symm⟩

theorem seg_symm (s : Bool) (k : ℤ) (u u' : ℝ) :
    (Path.Homotopic.Quotient.mk (S.seg s k u u')).symm = .mk (S.seg s k u' u) := by
  rw [← Path.Homotopic.Quotient.mk_symm]
  refine Path.Homotopic.Quotient.eq.2 ?_
  rw [seg, seg, LineSurface.linePath, LineSurface.linePath, Path.map_symm, Path.map_symm]
  exact ((SimplyConnectedSpace.paths_homotopic _ _).map ((S.surface s).line k)).map (S.toGlued s)

theorem seg_trans (s : Bool) (k : ℤ) (u v w : ℝ) :
    (Path.Homotopic.Quotient.mk (S.seg s k u v)).trans (.mk (S.seg s k v w)) =
      .mk (S.seg s k u w) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 ?_
  rw [seg, seg, seg, LineSurface.linePath, LineSurface.linePath, LineSurface.linePath,
    ← Path.map_trans, ← Path.map_trans]
  exact ((SimplyConnectedSpace.paths_homotopic _ _).map ((S.surface s).line k)).map (S.toGlued s)

/-- A segment, along the straight path between the parameters. -/
theorem seg_eq_segment (s : Bool) (k : ℤ) (u u' : ℝ) :
    Path.Homotopic.Quotient.mk (S.seg s k u u') =
      .mk (((Path.segment u u').map ((S.surface s).line k).continuous).map
        (S.toGlued s).continuous) :=
  Path.Homotopic.Quotient.eq.2
    (((SimplyConnectedSpace.paths_homotopic _ _).map ((S.surface s).line k)).map (S.toGlued s))

/-- A segment in the outer half of the torus slides. -/
theorem slides_seg_of_nonpos (s : Bool) (k : ℤ) {u u' : ℝ}
    (h : ∀ v ∈ uIcc u u', SeamPaths.sideSign s * Real.cos v ≤ 0) :
    S.Slides (Path.Homotopic.Quotient.mk (S.seg s k u u')) := by
  refine ⟨_, fun t => ?_, S.seg_eq_segment s k u u'⟩
  refine (S.incl_mem_outer_iff s _).2 ⟨_, ?_, rfl⟩
  show seamSign s (expPair _) ≤ 0
  rw [seamSign_expPair]
  exact h _ (segment_eq_uIcc u u' ▸ Path.range_segment u u' ▸ mem_range_self t)

/-- Every segment between outer points of every line slides. -/
def IsFlexible : Prop :=
  ∀ (s : Bool) (k : ℤ) (u u' : ℝ), SeamPaths.sideSign s * Real.cos u ≤ 0 →
    SeamPaths.sideSign s * Real.cos u' ≤ 0 →
      S.Slides (Path.Homotopic.Quotient.mk (S.seg s k u u'))

/-- If all arcs across the seam slide, so does every segment. -/
theorem isFlexible_of_arcs
    (h : ∀ (s : Bool) (k j : ℤ),
      (∀ v ∈ Icc (seamEnd j) (seamEnd (j + 1)), 0 ≤ SeamPaths.sideSign s * Real.cos v) →
      S.Slides (Path.Homotopic.Quotient.mk (S.seg s k (seamEnd j) (seamEnd (j + 1))))) :
    S.IsFlexible := by
  intro s k u u' hu hu'
  have hg : -SeamPaths.sideSign s = 1 ∨ -SeamPaths.sideSign s = -1 := by
    cases s <;> simp [SeamPaths.sideSign]
  have hstep : ∀ j, S.Slides (Path.Homotopic.Quotient.mk
      (S.seg s k (seamEnd j) (seamEnd (j + 1)))) := fun j => by
    rcases seamSign_nonpos_or_nonneg s j with hj | hj
    · refine S.slides_seg_of_nonpos s k fun v hv => hj v ?_
      rwa [uIcc_of_le (seamEnd_le_succ j)] at hv
    · exact h s k j hj
  have hends : ∀ j : ℤ, S.Slides (Path.Homotopic.Quotient.mk
      (S.seg s k (seamEnd 0) (seamEnd j))) := fun j => by
    induction j using Int.induction_on with
    | zero =>
      exact S.slides_seg_of_nonpos s k fun v hv => (by
        rw [uIcc_self, mem_singleton_iff] at hv
        rw [hv, cos_seamEnd, mul_zero])
    | succ j ih =>
      have := ih.trans (hstep j)
      rwa [S.seg_trans] at this
    | pred j ih =>
      have h' := hstep (-j - 1)
      rw [sub_add_cancel] at h'
      have := ih.trans h'.symm
      rwa [S.seg_symm, S.seg_trans] at this
  have hto : ∀ v, SeamPaths.sideSign s * Real.cos v ≤ 0 →
      S.Slides (Path.Homotopic.Quotient.mk (S.seg s k v (seamEnd 0))) := fun v hv => by
    obtain ⟨j, hj⟩ := exists_seamEnd hg (u := v) (by linarith)
    have := (S.slides_seg_of_nonpos s k (u := v) (u' := seamEnd j)
      fun w hw => by linarith [hj w hw]).trans (hends j).symm
    rwa [S.seg_symm, S.seg_trans] at this
  have := (hto u hu).trans (hto u' hu').symm
  rwa [S.seg_symm, S.seg_trans] at this

/-- If on one side every line closes after one turn to a loop that is null in the surface, then
every segment slides. -/
theorem isFlexible_of_loop_null (s₀ : Bool)
    (h : ∀ k u, ∃ e : (S.surface s₀).line k (u + 2 * π) = (S.surface s₀).line k u,
      (((S.surface s₀).linePath k u (u + 2 * π)).cast rfl e.symm).Homotopic (Path.refl _)) :
    S.IsFlexible := by
  -- on that side an arc is homotopic to the rest of the closed line
  have harc : ∀ (k j : ℤ), (∀ v ∈ Icc (seamEnd j) (seamEnd (j + 1)),
      0 ≤ SeamPaths.sideSign s₀ * Real.cos v) →
      S.Slides (Path.Homotopic.Quotient.mk (S.seg s₀ k (seamEnd j) (seamEnd (j + 1)))) := by
    intro k j hj
    have e2 : seamEnd (j - 1) + 2 * π = seamEnd (j + 1) := by simp [seamEnd]; ring
    obtain ⟨e, hnull⟩ := h k (seamEnd (j - 1))
    rw [← e2]
    have hB : ∀ v ∈ uIcc (seamEnd j) (seamEnd (j - 1)),
        SeamPaths.sideSign s₀ * Real.cos v ≤ 0 := fun v hv => by
      have hs : seamEnd (j - 1) = seamEnd j - π := by simp [seamEnd]; ring
      rw [uIcc_of_ge (by rw [hs]; linarith [Real.pi_pos])] at hv
      have := hj (v + π) ⟨by linarith [hv.1], by
        simp only [seamEnd, Int.cast_add, Int.cast_one] at hv ⊢; linarith [hv.2]⟩
      rw [Real.cos_add_pi] at this
      linarith
    obtain ⟨δ, hδ, hδq⟩ := S.slides_seg_of_nonpos s₀ k hB
    refine ⟨δ.cast rfl (congrArg (S.toGlued s₀) e), fun t => hδ t, ?_⟩
    rw [← S.seg_trans s₀ k _ (seamEnd (j - 1)) _]
    have hnull' := Path.Homotopic.Quotient.eq.2 (hnull.map (S.toGlued s₀))
    have key : ∀ {a b c : S.glued} (e : c = b) (q : Path a b) (r : Path b c),
        Path.Homotopic.Quotient.mk (r.cast rfl e.symm) = .mk (Path.refl b) →
        (Path.Homotopic.Quotient.mk q).trans (.mk r) = .mk (q.cast rfl e) := by
      rintro a b _ rfl q r hr
      rw [Path.Homotopic.Quotient.mk_refl] at hr
      exact (congrArg _ hr).trans (Path.Homotopic.Quotient.trans_refl _)
    rw [key (congrArg (S.toGlued s₀) e) _ (S.seg s₀ k _ _)
      ((congrArg _ (by ext t; rfl)).trans (hnull'.trans (congrArg _ (by ext t; rfl))))]
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 hδq
    exact Path.Homotopic.Quotient.eq.2 ⟨F.pathCast rfl (congrArg (S.toGlued s₀) e)⟩
  refine S.isFlexible_of_arcs fun s k j hj => ?_
  by_cases hs : s = s₀
  · subst hs
    exact harc k j hj
  obtain rfl : s₀ = !s := by cases s <;> cases s₀ <;> simp_all
  -- the arcs of the two sides are the same
  let J := Icc (seamEnd j) (seamEnd (j + 1))
  let P := S.surface s
  let P' := S.surface (!s)
  have hflip : ∀ v ∈ J, P'.plane (π - v, (P.linePoint k v).2) ∈ P'.carrier := fun v hv => by
    have := (S.mem_iff' s (z := expPair (P.linePoint k v))
      (by rw [seamSign_expPair]; exact hj v hv)).1 (P.plane_linePoint_mem k v)
    rwa [seamFlip_expPair] at this
  obtain ⟨k', hk'⟩ : ∃ k' : ℤ, ∀ v ∈ J, P'.level (π - v, (P.linePoint k v).2) = k' := by
    have hJ : seamEnd j ∈ J := left_mem_Icc.2 (seamEnd_le_succ j)
    obtain ⟨k', hk'⟩ := (P'.mem_iff_level _).1 (hflip _ hJ)
    refine ⟨k', fun v hv => ?_⟩
    rw [← hk']
    exact isPreconnected_Icc.constant_of_mapsTo
      (T := range ((↑) : ℤ → ℝ)) Int.isClosedEmbedding_coe_real.isDiscrete_range
      (f := fun v => P'.level (π - v, (P.linePoint k v).2))
      ((P'.continuous_level.comp (by fun_prop)).continuousOn)
      (fun t ht => ((P'.mem_iff_level _).1 (hflip t ht)).imp fun _ e => e.symm) hv hJ
  have hpt : ∀ v ∈ J, S.toGlued s (P.line k v) = S.toGlued (!s) (P'.line k' (π - v)) := by
    intro v hv
    refine Subtype.ext ((S.eq_iff' s _ _).2 ⟨expPair (P.linePoint k v),
      by rw [seamSign_expPair]; exact hj v hv, rfl, ?_⟩)
    show P'.plane (P'.linePoint k' (π - v)) = _
    rw [seamFlip_expPair, show P'.linePoint k' (π - v) = _ from P'.eq_linePoint (hk' v hv)]
    rfl
  have hle := seamEnd_le_succ j
  have he : ∀ i : ℤ, π - seamEnd i = seamEnd (-i) := fun i => by simp [seamEnd]; ring
  obtain ⟨δ, hδ, hδq⟩ := (harc k' (-(j + 1)) fun v hv => by
    rw [← he, show -(j + 1) + 1 = -j by ring, ← he] at hv
    have := hj (π - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [Real.cos_pi_sub] at this
    rw [SeamPaths.sideSign_not]
    linarith).symm
  rw [S.seg_symm, S.seg_eq_segment] at hδq
  rw [S.seg_eq_segment]
  have e0 : S.toGlued s (P.line k (seamEnd j)) =
      S.toGlued (!s) (P'.line k' (seamEnd (-(j + 1) + 1))) := by
    rw [hpt _ (left_mem_Icc.2 hle), he, show -(j + 1) + 1 = -j by ring]
  have e1 : S.toGlued s (P.line k (seamEnd (j + 1))) =
      S.toGlued (!s) (P'.line k' (seamEnd (-(j + 1)))) := by
    rw [hpt _ (right_mem_Icc.2 hle), he]
  refine ⟨δ.cast e0 e1, fun t => hδ t, ?_⟩
  obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 hδq
  refine Path.Homotopic.Quotient.eq.2 ⟨(F.pathCast e0 e1).cast ?_ rfl⟩
  ext t
  refine Eq.symm ?_
  show (S.toGlued s (P.line k (Path.segment _ _ t)) : X) =
    S.toGlued (!s) (P'.line k' (Path.segment _ _ t))
  rw [show Path.segment (seamEnd (-(j + 1) + 1)) (seamEnd (-(j + 1))) t =
      π - Path.segment (seamEnd j) (seamEnd (j + 1)) t by
    show AffineMap.lineMap (seamEnd _) (seamEnd _) (t : ℝ) =
      π - AffineMap.lineMap (seamEnd _) (seamEnd _) (t : ℝ)
    simp only [AffineMap.lineMap_apply_module, seamEnd, smul_eq_mul]
    push_cast
    ring]
  exact congrArg Subtype.val (hpt _ ((segment_eq_Icc hle).subset
    (Path.range_segment (seamEnd j) _ ▸ mem_range_self t)))

end SeamedLines

end Canon.ConnectedSumSurface

end
