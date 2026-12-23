/-
The arcs of the ribbons of a surface diagram between two of its levels.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Canon.Lemmas.RibbonGraph.Surface.LegDirection

/-!
# Arcs of ribbons between two levels

Between two regular levels `a < b` the ribbons of a diagram fall into arcs, which end on the
levels or at bases attached to coupons, and into annuli which meet neither level. The parameters
of a ribbon range over `[0, 1]`, or over the line for an annulus, so that an arc of an annulus is
an interval of the line, found again after every integer shift.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.domain`: the parameters of a ribbon.
* `RibbonGraphB.SurfaceDiagram.IsArc`: an arc of a ribbon between two levels.
* `RibbonGraphB.SurfaceDiagram.IsLoop`: an annulus between two levels.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_isArc_of_mem`: the arcs cover the slab.
* `RibbonGraphB.SurfaceDiagram.IsArc.eq_of_mem`: two arcs with a common point are equal.
* `RibbonGraphB.SurfaceDiagram.IsArc.end_cases`: an arc ends on a level or at a coupon.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (S : SurfaceDiagram U A B)

/-- The parameters of a ribbon: the line for an annulus, and `[0, 1]` otherwise. -/
def domain (r : Fin S.graph.ribbons) : Set ℝ :=
  if S.graph.annular r = true then univ else Icc 0 1

theorem Icc_subset_domain (r : Fin S.graph.ribbons) : Icc (0 : ℝ) 1 ⊆ S.domain r := by
  unfold domain
  split_ifs
  exacts [subset_univ _, Subset.rfl]

theorem domain_eq_univ {r : Fin S.graph.ribbons} (hr : S.graph.annular r = true) :
    S.domain r = univ :=
  if_pos hr

theorem domain_eq_Icc {r : Fin S.graph.ribbons} (hr : S.graph.annular r = false) :
    S.domain r = Icc 0 1 :=
  if_neg (by simp [hr])

theorem isClosed_domain (r : Fin S.graph.ribbons) : IsClosed (S.domain r) := by
  unfold domain
  split_ifs
  exacts [isClosed_univ, isClosed_Icc]

theorem ordConnected_domain (r : Fin S.graph.ribbons) : (S.domain r).OrdConnected := by
  unfold domain
  split_ifs
  exacts [ordConnected_univ, ordConnected_Icc]

/-- An annulus is the same after an integer shift of the parameter. -/
theorem annular_add_int {r : Fin S.graph.ribbons} (hr : S.graph.annular r = true) (x : ℝ)
    (n : ℤ) : S.strand r (x + n) = S.strand r x ∧ S.framing r (x + n) = S.framing r x ∧
      S.speed r (x + n) = S.speed r x := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (S.annular_periodic r hr).1.int_mul n x
  · simpa using (S.annular_periodic r hr).2.int_mul n x
  · simpa using (S.speed_periodic r hr).int_mul n x

/-- Every parameter of a ribbon has a representative in `[0, 1]`. -/
theorem exists_shift_mem_Icc {r : Fin S.graph.ribbons} {x : ℝ} (hx : x ∈ S.domain r) :
    ∃ n : ℤ, x + n ∈ Icc (0 : ℝ) 1 ∧ S.strand r (x + n) = S.strand r x ∧
      S.framing r (x + n) = S.framing r x ∧ S.speed r (x + n) = S.speed r x := by
  cases hr : S.graph.annular r
  · exact ⟨0, by simpa [S.domain_eq_Icc hr] using hx, by simp, by simp, by simp⟩
  · refine ⟨-⌊x⌋, ⟨?_, ?_⟩, S.annular_add_int hr x _⟩
    · push_cast
      linarith [Int.floor_le x]
    · push_cast
      linarith [Int.lt_floor_add_one x]

theorem strand_fst_mem_domain {r : Fin S.graph.ribbons} {x : ℝ} (hx : x ∈ S.domain r) :
    (S.strand r x).1 ∈ U := by
  obtain ⟨n, hn, h1, -⟩ := S.exists_shift_mem_Icc hx
  exact h1 ▸ S.strand_fst_mem r hn

/-- The height along a ribbon is continuous. -/
theorem continuous_height (r : Fin S.graph.ribbons) : Continuous fun x => (S.strand r x).2 :=
  (S.strand_contMDiff r).2.continuous

variable {S}

theorem IsRegularLevel.speed_ne_domain {t : ℝ} (h : S.IsRegularLevel t)
    {r : Fin S.graph.ribbons} {x : ℝ} (hx : x ∈ S.domain r) (hxt : (S.strand r x).2 = t) :
    S.speed r x ≠ 0 := by
  obtain ⟨n, hn, h1, -, h3⟩ := S.exists_shift_mem_Icc hx
  exact h3 ▸ h.speed_ne r _ hn (by rw [h1]; exact hxt)

variable (S) (a b : ℝ)

/-- The parameter `x` of a ribbon is an end: it lies on one of the two levels, or it is an end of
a ribbon that is not an annulus. -/
def IsEnd (r : Fin S.graph.ribbons) (x : ℝ) : Prop :=
  (S.strand r x).2 = a ∨ (S.strand r x).2 = b ∨ (S.graph.annular r = false ∧ (x = 0 ∨ x = 1))

/-- The interval `[u, v]` of parameters is an arc of the ribbon between the levels `a` and `b`:
it lies strictly between them inside, and both its ends are ends. -/
structure IsArc (r : Fin S.graph.ribbons) (u v : ℝ) : Prop where
  lt : u < v
  mem_left : u ∈ S.domain r
  mem_right : v ∈ S.domain r
  inside : ∀ y ∈ Ioo u v, (S.strand r y).2 ∈ Ioo a b
  end_left : S.IsEnd a b r u
  end_right : S.IsEnd a b r v

/-- The ribbon is an annulus strictly between the levels `a` and `b`. -/
def IsLoop (r : Fin S.graph.ribbons) : Prop :=
  S.graph.annular r = true ∧ ∀ x, (S.strand r x).2 ∈ Ioo a b

variable {S a b} {r : Fin S.graph.ribbons} {u v u' v' x : ℝ}

theorem isClosed_setOf_isEnd : IsClosed {x | S.IsEnd a b r x} := by
  have h1 := (isClosed_singleton (x := a)).preimage (S.continuous_height r)
  have h2 := (isClosed_singleton (x := b)).preimage (S.continuous_height r)
  have h3 : IsClosed {x : ℝ | S.graph.annular r = false ∧ (x = 0 ∨ x = 1)} :=
    isClosed_const.inter (isClosed_singleton.union isClosed_singleton)
  exact h1.union (h2.union h3)

/-- A point strictly between the levels in the interior of the parameters is no end. -/
theorem not_isEnd_of_inside (hx : (S.strand r x).2 ∈ Ioo a b)
    (hi : S.graph.annular r = true ∨ x ∈ Ioo (0 : ℝ) 1) : ¬ S.IsEnd a b r x := by
  rintro (h | h | ⟨hr, h | h⟩)
  · exact hx.1.ne' h
  · exact hx.2.ne h
  · exact lt_irrefl (0 : ℝ) (h ▸ (hi.resolve_left (by simp [hr])).1)
  · exact lt_irrefl (1 : ℝ) (h ▸ (hi.resolve_left (by simp [hr])).2)

theorem IsArc.Icc_subset_domain (h : S.IsArc a b r u v) : Icc u v ⊆ S.domain r :=
  (S.ordConnected_domain r).out h.mem_left h.mem_right

theorem IsArc.interior_mem (h : S.IsArc a b r u v) {y : ℝ} (hy : y ∈ Ioo u v) :
    S.graph.annular r = true ∨ y ∈ Ioo (0 : ℝ) 1 := by
  cases hr : S.graph.annular r
  · have hu := h.mem_left
    have hv := h.mem_right
    rw [S.domain_eq_Icc hr] at hu hv
    exact Or.inr ⟨hu.1.trans_lt hy.1, hy.2.trans_le hv.2⟩
  · exact Or.inl rfl

/-- The closed arc lies in the closed slab. -/
theorem IsArc.mem_slab (h : S.IsArc a b r u v) {y : ℝ} (hy : y ∈ Icc u v) :
    (S.strand r y).2 ∈ Icc a b := by
  have hc : Icc u v ⊆ (fun y => (S.strand r y).2) ⁻¹' Icc a b := by
    rw [← closure_Ioo h.lt.ne]
    exact closure_minimal (fun z hz => Ioo_subset_Icc_self (h.inside z hz))
      (isClosed_Icc.preimage (S.continuous_height r))
  exact hc hy

/-- An end of an arc lies on a level or is an original end of its ribbon on the same side. -/
theorem IsArc.end_cases (h : S.IsArc a b r u v) (e : Bool) :
    (S.strand r (if e then v else u)).2 = a ∨ (S.strand r (if e then v else u)).2 = b ∨
      (S.graph.annular r = false ∧ (if e then v else u) = level e ∧
        (S.strand r (if e then v else u)).2 ∈ Ioo a b) := by
  have hmem := h.mem_slab (y := if e then v else u) (by cases e <;> simp [h.lt.le])
  rcases hmem.1.eq_or_lt' with h1 | h1
  · exact Or.inl h1
  rcases hmem.2.eq_or_lt with h2 | h2
  · exact Or.inr (Or.inl h2)
  have hend : S.IsEnd a b r (if e then v else u) := by
    cases e
    exacts [h.end_left, h.end_right]
  rcases hend with h3 | h3 | ⟨hr, h3⟩
  · exact absurd h3 h1.ne'
  · exact absurd h3 h2.ne
  · refine Or.inr (Or.inr ⟨hr, ?_, h1, h2⟩)
    have hu := h.mem_left
    have hv := h.mem_right
    rw [S.domain_eq_Icc hr] at hu hv
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, level] at h3 ⊢ <;>
      rcases h3 with rfl | rfl
    · rfl
    · linarith [h.lt, hv.2]
    · linarith [h.lt, hu.1]
    · rfl

/-- The shift of an arc of an annulus by an integer is an arc. -/
theorem IsArc.shift (h : S.IsArc a b r u v) (hr : S.graph.annular r = true) (n : ℤ) :
    S.IsArc a b r (u + n) (v + n) where
  lt := by linarith [h.lt]
  mem_left := by simp [S.domain_eq_univ hr]
  mem_right := by simp [S.domain_eq_univ hr]
  inside y hy := by
    have h1 := h.inside (y - n) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rwa [← (S.annular_add_int hr (y - n) n).1, sub_add_cancel] at h1
  end_left := by
    have := h.end_left
    unfold IsEnd at this ⊢
    rw [(S.annular_add_int hr u n).1]
    simpa [hr] using this
  end_right := by
    have := h.end_right
    unfold IsEnd at this ⊢
    rw [(S.annular_add_int hr v n).1]
    simpa [hr] using this

/-- Two arcs whose interiors meet are equal. -/
theorem IsArc.eq_of_interior (h : S.IsArc a b r u v) (h' : S.IsArc a b r u' v') {y : ℝ}
    (hy : y ∈ Ioo u v) (hy' : y ∈ Ioo u' v') : u = u' ∧ v = v' := by
  have key : ∀ {u v u' v' : ℝ}, S.IsArc a b r u v → S.IsArc a b r u' v' →
      ∀ y, y ∈ Ioo u v → y ∈ Ioo u' v' → u' ≤ u ∧ v ≤ v' := by
    intro u v u' v' h h' y hy hy'
    refine ⟨le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
    · have hm : u' ∈ Ioo u v := ⟨hlt, hy'.1.trans hy.2⟩
      exact not_isEnd_of_inside (h.inside _ hm) (h.interior_mem hm) h'.end_left
    · have hm : v' ∈ Ioo u v := ⟨hy.1.trans hy'.2, hlt⟩
      exact not_isEnd_of_inside (h.inside _ hm) (h.interior_mem hm) h'.end_right
  obtain ⟨h1, h2⟩ := key h h' y hy hy'
  obtain ⟨h3, h4⟩ := key h' h y hy' hy
  exact ⟨le_antisymm h3 h1, le_antisymm h2 h4⟩

variable (ha : S.IsRegularLevel a) (hb : S.IsRegularLevel b)

include ha hb in
/-- At a crossing of a level the ribbon is strictly between the levels on at most one side. -/
theorem not_inside_both_sides (hx : x ∈ S.domain r)
    (hxt : (S.strand r x).2 = a ∨ (S.strand r x).2 = b)
    (hl : ∀ᶠ y in 𝓝[<] x, (S.strand r y).2 ∈ Ioo a b)
    (hr : ∀ᶠ y in 𝓝[>] x, (S.strand r y).2 ∈ Ioo a b) : False := by
  have hd := S.hasDerivAt_height r x
  rcases hxt with h | h
  · have hmin : IsLocalMin (fun y => (S.strand r y).2) x := by
      show ∀ᶠ y in 𝓝 x, _
      rw [← nhdsLT_sup_nhdsGE, ← nhdsGT_sup_nhdsWithin_singleton, eventually_sup, eventually_sup]
      exact ⟨hl.mono fun y hy => h.trans_le hy.1.le, hr.mono fun y hy => h.trans_le hy.1.le, by simp⟩
    exact ha.speed_ne_domain hx h (hmin.hasDerivAt_eq_zero hd)
  · have hmax : IsLocalMax (fun y => (S.strand r y).2) x := by
      show ∀ᶠ y in 𝓝 x, _
      rw [← nhdsLT_sup_nhdsGE, ← nhdsGT_sup_nhdsWithin_singleton, eventually_sup, eventually_sup]
      exact ⟨hl.mono fun y hy => hy.2.le.trans h.ge, hr.mono fun y hy => hy.2.le.trans h.ge, by simp⟩
    exact hb.speed_ne_domain hx h (hmax.hasDerivAt_eq_zero hd)

include ha hb in
/-- An arc does not end where another begins. -/
theorem IsArc.right_ne_left (h : S.IsArc a b r u v) (h' : S.IsArc a b r u' v') : v ≠ u' := by
  rintro rfl
  rcases h.end_cases true with hc | hc | ⟨hr, he, -⟩
  · exact not_inside_both_sides ha hb h.mem_right (Or.inl hc)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT h.lt) h.inside)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT h'.lt) h'.inside)
  · exact not_inside_both_sides ha hb h.mem_right (Or.inr hc)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT h.lt) h.inside)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT h'.lt) h'.inside)
  · have hv := h'.mem_right
    rw [S.domain_eq_Icc hr] at hv
    simp only [↓reduceIte, level] at he
    linarith [h'.lt, hv.2]

include ha hb in
/-- **Two arcs with a common point are equal.** -/
theorem IsArc.eq_of_mem (h : S.IsArc a b r u v) (h' : S.IsArc a b r u' v')
    (hx : x ∈ Icc u v) (hx' : x ∈ Icc u' v') : u = u' ∧ v = v' := by
  by_cases hlap : max u u' < min v v'
  · obtain ⟨y, hy1, hy2⟩ := exists_between hlap
    exact h.eq_of_interior h' ⟨(le_max_left _ _).trans_lt hy1, hy2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans_lt hy1, hy2.trans_le (min_le_right _ _)⟩
  · exfalso
    rw [not_lt, min_le_iff] at hlap
    rcases hlap with hlap | hlap <;> rcases le_max_iff.1 hlap with h1 | h1
    · exact h1.not_gt h.lt
    · exact h.right_ne_left ha hb h' (le_antisymm h1 (hx'.1.trans hx.2))
    · exact h'.right_ne_left ha hb h (le_antisymm h1 (hx.1.trans hx'.2))
    · exact h1.not_gt h'.lt

include ha hb in
/-- An arc of an annulus has length at most one. -/
theorem IsArc.le_add_one (h : S.IsArc a b r u v) (hr : S.graph.annular r = true) :
    v ≤ u + 1 := by
  by_contra hlt
  have := h.shift hr 1
  push_cast at this
  exact absurd (h.eq_of_mem ha hb this (x := u + 1) ⟨by linarith, (not_le.1 hlt).le⟩
    ⟨le_rfl, this.lt.le⟩).1 (by linarith)

omit ha hb in
/-- A ribbon with an arc is no loop. -/
theorem IsArc.not_isLoop (h : S.IsArc a b r u v) : ¬ S.IsLoop a b r := by
  rintro ⟨hr, hin⟩
  exact not_isEnd_of_inside (hin u) (Or.inl hr) h.end_left

/-- A point strictly between the levels in the interior of the parameters lies inside an arc,
unless its ribbon is a loop. -/
theorem exists_isArc_of_inside (hl : ¬ S.IsLoop a b r)
    (hx : (S.strand r x).2 ∈ Ioo a b)
    (hi : S.graph.annular r = true ∨ x ∈ Ioo (0 : ℝ) 1) :
    ∃ u v, S.IsArc a b r u v ∧ x ∈ Ioo u v := by
  have hcl : IsClosed (S.domain r ∩ {y | S.IsEnd a b r y}) :=
    (S.isClosed_domain r).inter isClosed_setOf_isEnd
  have hne : (∃ y, y ≤ x ∧ y ∈ S.domain r ∧ S.IsEnd a b r y) ∧
      ∃ y, x ≤ y ∧ y ∈ S.domain r ∧ S.IsEnd a b r y := by
    cases hr : S.graph.annular r
    · have hx' : x ∈ Ioo (0 : ℝ) 1 := hi.resolve_left (by simp [hr])
      exact ⟨⟨0, hx'.1.le, S.Icc_subset_domain r (left_mem_Icc.2 zero_le_one),
          Or.inr (Or.inr ⟨hr, Or.inl rfl⟩)⟩,
        ⟨1, hx'.2.le, S.Icc_subset_domain r (right_mem_Icc.2 zero_le_one),
          Or.inr (Or.inr ⟨hr, Or.inr rfl⟩)⟩⟩
    · obtain ⟨y₀, hy₀⟩ : ∃ y, (S.strand r y).2 ∉ Ioo a b := by
        by_contra hall
        push Not at hall
        exact hl ⟨hr, hall⟩
      obtain ⟨c, -, hc⟩ : ∃ c ∈ uIcc x y₀, (S.strand r c).2 = a ∨ (S.strand r c).2 = b := by
        have hivt := intermediate_value_uIcc (a := x) (b := y₀)
          (f := fun y => (S.strand r y).2) (S.continuous_height r).continuousOn
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy₀
        rcases hy₀ with h | h
        · obtain ⟨c, hc, h'⟩ := hivt (mem_uIcc.2 (Or.inr ⟨h, hx.1.le⟩))
          exact ⟨c, hc, Or.inl h'⟩
        · obtain ⟨c, hc, h'⟩ := hivt (mem_uIcc.2 (Or.inl ⟨hx.2.le, h⟩))
          exact ⟨c, hc, Or.inr h'⟩
      have he : ∀ n : ℤ, S.IsEnd a b r (c + n) := fun n => by
        unfold IsEnd
        rw [(S.annular_add_int hr c n).1]
        tauto
      refine ⟨⟨c + (⌊x - c⌋ : ℤ), by linarith [Int.floor_le (x - c)], ?_, he _⟩,
        ⟨c + (⌈x - c⌉ : ℤ), by linarith [Int.le_ceil (x - c)], ?_, he _⟩⟩ <;>
      simp [S.domain_eq_univ hr]
  obtain ⟨⟨y₁, hy₁, hy₁d, hy₁e⟩, ⟨y₂, hy₂, hy₂d, hy₂e⟩⟩ := hne
  set L := S.domain r ∩ {y | S.IsEnd a b r y} ∩ Iic x
  set R := S.domain r ∩ {y | S.IsEnd a b r y} ∩ Ici x
  have hLb : BddAbove L := ⟨x, fun y hy => hy.2⟩
  have hRb : BddBelow R := ⟨x, fun y hy => hy.2⟩
  have hu : sSup L ∈ L := (hcl.inter isClosed_Iic).csSup_mem ⟨y₁, ⟨hy₁d, hy₁e⟩, hy₁⟩ hLb
  have hv : sInf R ∈ R := (hcl.inter isClosed_Ici).csInf_mem ⟨y₂, ⟨hy₂d, hy₂e⟩, hy₂⟩ hRb
  have hnx : ¬ S.IsEnd a b r x := not_isEnd_of_inside hx hi
  have hux : sSup L < x := lt_of_le_of_ne hu.2 fun h => hnx (h ▸ hu.1.2)
  have hxv : x < sInf R := lt_of_le_of_ne hv.2 fun h => hnx (h ▸ hv.1.2)
  refine ⟨sSup L, sInf R, ⟨hux.trans hxv, hu.1.1, hv.1.1, ?_, hu.1.2, hv.1.2⟩, hux, hxv⟩
  have hno : ∀ z ∈ Ioo (sSup L) (sInf R), ¬ S.IsEnd a b r z := by
    intro z hz he
    have hzd : z ∈ S.domain r :=
      (S.ordConnected_domain r).out hu.1.1 hv.1.1 (Ioo_subset_Icc_self hz)
    rcases le_total z x with h | h
    · exact (le_csSup hLb ⟨⟨hzd, he⟩, h⟩).not_gt hz.1
    · exact (csInf_le hRb ⟨⟨hzd, he⟩, h⟩).not_gt hz.2
  intro y hy
  have hsub : uIcc x y ⊆ Ioo (sSup L) (sInf R) := ordConnected_Ioo.uIcc_subset ⟨hux, hxv⟩ hy
  have hivt := intermediate_value_uIcc (a := x) (b := y)
    (f := fun z => (S.strand r z).2) (S.continuous_height r).continuousOn
  refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
  · obtain ⟨c, hc, h'⟩ := hivt (mem_uIcc.2 (Or.inr ⟨h, hx.1.le⟩))
    exact hno c (hsub hc) (Or.inl h')
  · obtain ⟨c, hc, h'⟩ := hivt (mem_uIcc.2 (Or.inl ⟨hx.2.le, h⟩))
    exact hno c (hsub hc) (Or.inr (Or.inl h'))

omit ha hb in
/-- An original end of a ribbon has the height `0` or `1` or is attached to a coupon. -/
theorem free_or_leg (hr : S.graph.annular r = false) (e : Bool) :
    (∃ top, ∃ a ∈ (if top then B else A).pts,
        IsSurfaceVerticalEnd (S.strand r) (S.framing r) e top a.1) ∨
      ∃ c top, (r, e) ∈ S.graph.legs c top := by
  by_cases hf : S.graph.IsFree (r, e)
  · obtain ⟨top, a, ha, -, -, h⟩ := S.free_end (r, e) hf
    exact Or.inl ⟨top, a, ha, h⟩
  · refine Or.inr ?_
    by_contra hne
    push Not at hne
    exact hf ⟨hr, hne⟩

variable (h0 : 0 ≤ a) (h1 : b ≤ 1)

include ha hb h0 h1 in
/-- From a parameter in the closed slab the ribbon runs strictly between the levels on one side,
through the interior of the parameters. -/
theorem exists_side (hab : a < b) (hxd : x ∈ S.domain r)
    (hx : (S.strand r x).2 ∈ Icc a b) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), (S.strand r (x + σ * z)).2 ∈ Ioo a b ∧
      (S.graph.annular r = true ∨ x + σ * z ∈ Ioo (0 : ℝ) 1) := by
  have htend : ∀ σ : ℝ, Tendsto (fun z => x + σ * z) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun σ =>
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 x (by simp)).mono_left
      nhdsWithin_le_nhds
  -- the sides that stay among the parameters
  have hroom : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (S.graph.annular r = false →
      ¬(σ = 1 ∧ x = 1) ∧ ¬(σ = -1 ∧ x = 0)) →
      ∀ᶠ z in 𝓝[>] (0 : ℝ), S.graph.annular r = true ∨ x + σ * z ∈ Ioo (0 : ℝ) 1 := by
    intro σ hσ hn
    cases hr : S.graph.annular r
    · obtain ⟨hn1, hn0⟩ := hn hr
      have hxd' := (S.domain_eq_Icc hr) ▸ hxd
      rcases hσ with rfl | rfl
      · have hlt : x < 1 := lt_of_le_of_ne hxd'.2 fun h => hn1 ⟨rfl, h⟩
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hlt)] with δ hδ
        exact Or.inr ⟨by linarith [hxd'.1, hδ.1], by linarith [hδ.2]⟩
      · have hlt : 0 < x := lt_of_le_of_ne hxd'.1 fun h => hn0 ⟨rfl, h.symm⟩
        filter_upwards [Ioo_mem_nhdsGT hlt] with δ hδ
        exact Or.inr ⟨by linarith [hδ.2], by linarith [hxd'.2, hδ.1]⟩
    · exact Eventually.of_forall fun _ => Or.inl rfl
  by_cases hin : (S.strand r x).2 ∈ Ioo a b
  · have hev : ∀ σ : ℝ, ∀ᶠ z in 𝓝[>] (0 : ℝ), (S.strand r (x + σ * z)).2 ∈ Ioo a b := fun σ =>
      (htend σ).eventually
        ((S.continuous_height r).continuousAt.eventually (isOpen_Ioo.mem_nhds hin))
    by_cases hx1 : x = 1
    · exact ⟨-1, Or.inr rfl, (hev _).and (hroom _ (Or.inr rfl) fun _ => by
        subst hx1; norm_num)⟩
    · exact ⟨1, Or.inl rfl, (hev _).and (hroom _ (Or.inl rfl) fun _ => by
        norm_num; exact hx1)⟩
  · have hcut : (S.strand r x).2 = a ∨ (S.strand r x).2 = b := by
      rcases hx.1.eq_or_lt' with h | h
      · exact Or.inl h
      · exact Or.inr (le_antisymm hx.2 (not_lt.1 fun h' => hin ⟨h, h'⟩))
    have hne : S.speed r x ≠ 0 :=
      hcut.elim (ha.speed_ne_domain hxd) (hb.speed_ne_domain hxd)
    obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        (((S.strand r x).2 = a ∧ 0 < σ * S.speed r x) ∨
          ((S.strand r x).2 = b ∧ σ * S.speed r x < 0)) := by
      rcases lt_or_gt_of_ne hne with h | h <;> rcases hcut with h' | h'
      · exact ⟨-1, Or.inr rfl, Or.inl ⟨h', by linarith⟩⟩
      · exact ⟨1, Or.inl rfl, Or.inr ⟨h', by linarith⟩⟩
      · exact ⟨1, Or.inl rfl, Or.inl ⟨h', by linarith⟩⟩
      · exact ⟨-1, Or.inr rfl, Or.inr ⟨h', by linarith⟩⟩
    have hnext : S.graph.annular r = false → ∀ e, x = level e →
        σ = if e then -1 else 1 := by
      rintro hr e rfl
      rcases free_or_leg hr e with ⟨top, p, -, h⟩ | ⟨c, top, hleg⟩
      · obtain ⟨hs, hiff⟩ := S.speed_ne_of_verticalEnd r h
        have hh : (S.strand r (level e)).2 = level top := congrArg Prod.snd h.1
        have htop : (0 < σ * S.speed r (level e) ∧ top = false) ∨
            (σ * S.speed r (level e) < 0 ∧ top = true) := by
          rcases hpos with ⟨h', hp⟩ | ⟨h', hp⟩ <;> rw [hh] at h' <;> cases top <;>
            simp [level] at h' <;> first | exact Or.inl ⟨hp, rfl⟩ | exact Or.inr ⟨hp, rfl⟩ |
              linarith
        rcases htop with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> cases e <;> rcases hσ with rfl | rfl <;>
          simp at hiff hp ⊢ <;> linarith
      · exfalso
        obtain ⟨z, hz, hleg'⟩ := S.exists_isSurfaceLegAt hleg
        have hq : ((z, level top) : ℝ × ℝ) ∈ unitSquare :=
          ⟨⟨hz.1.le, hz.2.le⟩, level_mem_Icc top⟩
        rcases hcut with h | h
        · exact ha.avoid c _ hq (by rw [← hleg'.1]; exact h)
        · exact hb.avoid c _ hq (by rw [← hleg'.1]; exact h)
    refine ⟨σ, hσ, Filter.Eventually.and ?_ (hroom σ hσ fun hr => ⟨?_, ?_⟩)⟩
    · have hd : HasDerivAt (fun z => (S.strand r (x + σ * z)).2) (S.speed r x * σ) 0 := by
        have h1 : HasDerivAt (fun z => x + σ * z) σ 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add x
        exact (S.hasDerivAt_height r x).comp_of_eq 0 h1 (by simp)
      have hlim := (hd.tendsto_slope).mono_left
        (nhdsWithin_mono 0 fun z (hz : (0 : ℝ) < z) => hz.ne')
      rw [mul_comm σ] at hpos
      rcases hpos with ⟨h, hp⟩ | ⟨h, hp⟩
      · have hlt := (htend σ).eventually ((S.continuous_height r).continuousAt.eventually
          (eventually_lt_nhds (h ▸ hab : (S.strand r x).2 < b)))
        filter_upwards [hlim.eventually (eventually_gt_nhds hp), hlt, self_mem_nhdsWithin]
          with z hz hz' hz0
        rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hz0] at hz
        simp only [mul_zero, add_zero] at hz
        exact ⟨by linarith, hz'⟩
      · have hlt := (htend σ).eventually ((S.continuous_height r).continuousAt.eventually
          (eventually_gt_nhds (h ▸ hab : a < (S.strand r x).2)))
        filter_upwards [hlim.eventually (eventually_lt_nhds hp), hlt, self_mem_nhdsWithin]
          with z hz hz' hz0
        rw [slope_def_field, sub_zero, div_lt_iff₀ hz0, zero_mul] at hz
        simp only [mul_zero, add_zero] at hz
        exact ⟨hz', by linarith⟩
    · rintro ⟨rfl, rfl⟩
      have := hnext hr true rfl
      norm_num at this
    · rintro ⟨rfl, rfl⟩
      have := hnext hr false rfl
      norm_num at this

include ha hb h0 h1 in
/-- **The arcs cover the slab.** A point of a ribbon in the closed slab lies on an arc, unless
the ribbon is a loop. -/
theorem exists_isArc_of_mem (hl : ¬ S.IsLoop a b r) (hab : a < b) (hxd : x ∈ S.domain r)
    (hx : (S.strand r x).2 ∈ Icc a b) : ∃ u v, S.IsArc a b r u v ∧ x ∈ Icc u v := by
  obtain ⟨σ, hσ, hev⟩ := exists_side ha hb h0 h1 hab hxd hx
  obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  obtain ⟨hyin, hy⟩ := hsub ⟨hd, le_rfl⟩
  obtain ⟨u, v, huv, hyu⟩ := exists_isArc_of_inside hl hyin hy
  -- between `x` and that point nothing leaves the slab or ends
  have hbetween : ∀ z ∈ uIcc x (x + σ * d), z ≠ x → ¬ S.IsEnd a b r z := by
    intro z hz hzx
    obtain ⟨h1, h2⟩ := hsub (show σ * (z - x) ∈ Ioc (0 : ℝ) d by
      rcases hσ with rfl | rfl <;> rcases mem_uIcc.1 hz with h | h <;>
        rcases lt_or_gt_of_ne hzx with h' | h' <;>
        constructor <;> linarith [h.1, h.2, mem_Ioi.1 hd])
    rw [show x + σ * (σ * (z - x)) = z by rcases hσ with rfl | rfl <;> ring] at h1 h2
    exact not_isEnd_of_inside h1 h2
  refine ⟨u, v, huv, le_of_not_gt fun hlt => ?_, le_of_not_gt fun hlt => ?_⟩
  · exact hbetween u (mem_uIcc.2 (Or.inl ⟨hlt.le, hyu.1.le⟩)) hlt.ne' huv.end_left
  · exact hbetween v (mem_uIcc.2 (Or.inr ⟨hyu.2.le, hlt.le⟩)) hlt.ne huv.end_right

variable (S a b)

/-- A piece of a ribbon between the levels: a loop with the parameters `[0, 1]`, or an arc, which
starts in `[0, 1)` on an annulus. -/
def IsPiece (r : Fin S.graph.ribbons) (p : ℝ × ℝ) : Prop :=
  (S.IsLoop a b r ∧ p = (0, 1)) ∨
    (S.IsArc a b r p.1 p.2 ∧ (S.graph.annular r = true → p.1 ∈ Ico (0 : ℝ) 1))

variable {S a b}

include ha hb in
/-- There are finitely many pieces. -/
theorem finite_pieces : {q : Fin S.graph.ribbons × ℝ × ℝ | S.IsPiece a b q.1 q.2}.Finite := by
  have hends : ∀ r, (S.domain r ∩ Icc (0 : ℝ) 2 ∩ {x | S.IsEnd a b r x}).Finite := by
    intro r
    have h1 : ({x ∈ Icc (0 : ℝ) 1 | (S.strand r x).2 = a} ∪
        {x ∈ Icc (0 : ℝ) 1 | (S.strand r x).2 = b} ∪ {0, 1}).Finite :=
      ((ha.finite_crossings r).union (hb.finite_crossings r)).union (toFinite _)
    refine (h1.union (h1.image fun x => x + 1)).subset ?_
    rintro x ⟨⟨hxd, hx⟩, he⟩
    rcases he with he | he | ⟨-, he⟩
    · by_cases h : x ≤ 1
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hx.1, h⟩, he⟩))
      · cases hr : S.graph.annular r
        · exact absurd ((S.domain_eq_Icc hr) ▸ hxd).2 h
        · refine Or.inr ⟨x - 1, Or.inl (Or.inl ⟨⟨by linarith, by linarith [hx.2]⟩, ?_⟩), by ring⟩
          rw [← (S.annular_add_int hr (x - 1) 1).1]
          simpa using he
    · by_cases h : x ≤ 1
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hx.1, h⟩, he⟩))
      · cases hr : S.graph.annular r
        · exact absurd ((S.domain_eq_Icc hr) ▸ hxd).2 h
        · refine Or.inr ⟨x - 1, Or.inl (Or.inr ⟨⟨by linarith, by linarith [hx.2]⟩, ?_⟩), by ring⟩
          rw [← (S.annular_add_int hr (x - 1) 1).1]
          simpa using he
    · exact Or.inl (Or.inr (by simpa using he))
  refine (Set.finite_iUnion fun r => ((Set.finite_singleton r).prod
    ((((hends r).union (toFinite {0, 1})).prod ((hends r).union (toFinite {0, 1})))))).subset ?_
  rintro ⟨r, u, v⟩ h
  refine mem_iUnion.2 ⟨r, rfl, ?_⟩
  rcases h with ⟨-, hp⟩ | ⟨h, hn⟩
  · simp only [Prod.mk.injEq] at hp
    exact ⟨Or.inr (by simp [hp.1]), Or.inr (by simp [hp.2])⟩
  · have hle : u ∈ Icc (0 : ℝ) 2 ∧ v ∈ Icc (0 : ℝ) 2 := by
      cases hr : S.graph.annular r
      · have hu := (S.domain_eq_Icc hr) ▸ h.mem_left
        have hv := (S.domain_eq_Icc hr) ▸ h.mem_right
        exact ⟨⟨hu.1, by linarith [hu.2]⟩, ⟨hv.1, by linarith [hv.2]⟩⟩
      · have hu := hn hr
        exact ⟨⟨hu.1, by linarith [hu.2]⟩,
          ⟨by linarith [hu.1, h.lt], by linarith [h.le_add_one ha hb hr, hu.2]⟩⟩
    exact ⟨Or.inl ⟨⟨h.mem_left, hle.1⟩, h.end_left⟩, Or.inl ⟨⟨h.mem_right, hle.2⟩, h.end_right⟩⟩

include ha hb in
/-- **Two pieces with a common point are equal**, up to an integer shift on an annulus. -/
theorem IsPiece.eq_of_mem {p p' : ℝ × ℝ} (h : S.IsPiece a b r p) (h' : S.IsPiece a b r p')
    {y y' : ℝ} (hy : y ∈ Icc p.1 p.2) (hy' : y' ∈ Icc p'.1 p'.2)
    (hn : ∃ n : ℤ, y' = y + n ∧ (S.graph.annular r = false → n = 0)) :
    p = p' ∧ (y = y' ∨ S.IsLoop a b r ∧ |y - y'| = 1) := by
  obtain ⟨n, rfl, hn⟩ := hn
  rcases h with ⟨hl, rfl⟩ | ⟨h, hu⟩ <;> rcases h' with ⟨hl', rfl⟩ | ⟨h', hu'⟩
  · refine ⟨rfl, ?_⟩
    have h1 : ((n : ℤ) : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; linarith [hy.1, hy'.2]
    have h2 : ((-1 : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith [hy.2, hy'.1]
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by
      have := Int.cast_le.1 h1
      have := Int.cast_le.1 h2
      omega
    exacts [Or.inr ⟨hl, by simp⟩, Or.inl (by simp), Or.inr ⟨hl, by simp⟩]
  · exact absurd hl h'.not_isLoop
  · exact absurd hl' h.not_isLoop
  · obtain rfl : n = 0 := by
      cases hr : S.graph.annular r
      · exact hn hr
      · have hs := h.shift hr n
        obtain ⟨e1, -⟩ := hs.eq_of_mem ha hb h' (x := y + n)
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ hy'
        have h1 : ((n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
          push_cast; linarith [(hu hr).1, (hu' hr).2]
        have h2 : ((-1 : ℤ) : ℝ) < ((n : ℤ) : ℝ) := by
          push_cast; linarith [(hu hr).2, (hu' hr).1]
        have := Int.cast_lt.1 h1
        have := Int.cast_lt.1 h2
        omega
    simp only [Int.cast_zero, add_zero] at hy'
    obtain ⟨e1, e2⟩ := h.eq_of_mem ha hb h' hy hy'
    exact ⟨Prod.ext e1 e2, Or.inl (by simp)⟩

include ha hb h0 h1 in
/-- **The pieces cover the slab.** -/
theorem exists_isPiece_of_mem (hab : a < b) (hxd : x ∈ S.domain r)
    (hx : (S.strand r x).2 ∈ Icc a b) : ∃ p, S.IsPiece a b r p ∧
      ∃ n : ℤ, (S.graph.annular r = false → n = 0) ∧ x + n ∈ Icc p.1 p.2 := by
  by_cases hl : S.IsLoop a b r
  · refine ⟨(0, 1), Or.inl ⟨hl, rfl⟩, -⌊x⌋, fun h => absurd hl.1 (by simp [h]), ?_, ?_⟩ <;>
      push_cast <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · obtain ⟨u, v, h, hxuv⟩ := exists_isArc_of_mem ha hb h0 h1 hl hab hxd hx
    cases hr : S.graph.annular r
    · exact ⟨(u, v), Or.inr ⟨h, fun h' => absurd h' (by simp [hr])⟩, 0, fun _ => rfl,
        by simpa using hxuv⟩
    · refine ⟨(u + (-⌊u⌋ : ℤ), v + (-⌊u⌋ : ℤ)), Or.inr ⟨h.shift hr _, fun _ => ⟨?_, ?_⟩⟩,
        -⌊u⌋, fun h' => absurd h' (by simp),
        by linarith [hxuv.1], by linarith [hxuv.2]⟩ <;>
      push_cast <;> linarith [Int.floor_le u, Int.lt_floor_add_one u]

end SurfaceDiagram

end RibbonGraphB

end
