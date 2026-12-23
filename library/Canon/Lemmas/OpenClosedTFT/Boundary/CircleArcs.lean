/-
The free arcs between finitely many disjoint closed arcs on circles.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.ArcSystem
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Disjoint closed arcs on circles

On finitely many oriented circles `P × Circle` let finitely many pairwise disjoint closed arcs be
given, the arc `i` running positively from `exp (lo i)` to `exp (hi i)` on the circle `comp i`.
The complement of the open arcs, the free part, is an arc system: from the last point of an arc
the free part runs positively to the first point of the next one.

## Main definitions and results

* `OpenClosedTFT.CircleArcs`: disjoint closed arcs on circles.
* `OpenClosedTFT.CircleArcs.boundaryArcs`: the arc system of the free part.
* `OpenClosedTFT.CircleArcs.exists_gap`: the successor is the next arc in the positive direction.
* `OpenClosedTFT.CircleArcs.sameCycle_succ_iff`: the cycles of the successor are the circles that
  contain arcs.
* `OpenClosedTFT.CircleArcs.windowEquiv`: the windows are the circles without arcs.
-/

open Function Set Real

noncomputable section

namespace OpenClosedTFT

/-- Pairwise disjoint closed arcs, indexed by `I`, on the circles `P × Circle`. -/
structure CircleArcs (P I : Type*) where
  /-- The circle of an arc. -/
  comp : I → P
  /-- A lift of the first point of an arc. -/
  lo : I → ℝ
  /-- A lift of the last point of an arc. -/
  hi : I → ℝ
  /-- An arc has positive length. -/
  lo_lt_hi : ∀ i, lo i < hi i
  /-- An arc is shorter than the circle. -/
  hi_lt : ∀ i, hi i < lo i + 2 * π
  /-- The closed arcs on one circle are disjoint. -/
  disjoint : ∀ i j (t u : ℝ), t ∈ Icc (lo i) (hi i) → u ∈ Icc (lo j) (hi j) →
    comp i = comp j → Circle.exp t = Circle.exp u → i = j

namespace CircleArcs

variable {P I : Type*} (A : CircleArcs P I)

/-- The free part: the points outside all open arcs. -/
def free : Set (P × Circle) :=
  {q | ∀ i, ∀ t ∈ Ioo (A.lo i) (A.hi i), q ≠ (A.comp i, Circle.exp t)}

/-- Two points of one closed arc with the same image in the circle are equal. -/
theorem eq_of_exp_eq {i : I} {t u : ℝ} (ht : t ∈ Icc (A.lo i) (A.hi i))
    (hu : u ∈ Icc (A.lo i) (A.hi i)) (h : Circle.exp t = Circle.exp u) : t = u := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have := A.hi_lt i
  have h1 : (m : ℝ) < 1 := by nlinarith [ht.1, ht.2, hu.1, hu.2, pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [ht.1, ht.2, hu.1, hu.2, pi_pos]
  have : m = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
    (Int.lt_iff_add_one_le.1 (by exact_mod_cast h2 : (-1 : ℤ) < m))
  simpa [this] using hm

/-- The first point of an arc is free. -/
theorem start_mem_free (i : I) : (A.comp i, Circle.exp (A.lo i)) ∈ A.free := by
  intro k t ht h
  obtain ⟨hc, he⟩ := Prod.ext_iff.1 h
  obtain rfl := A.disjoint i k _ t (left_mem_Icc.2 (A.lo_lt_hi i).le) (Ioo_subset_Icc_self ht) hc he
  exact ht.1.ne (A.eq_of_exp_eq (left_mem_Icc.2 (A.lo_lt_hi i).le) (Ioo_subset_Icc_self ht) he)

/-- The last point of an arc is free. -/
theorem finish_mem_free (i : I) : (A.comp i, Circle.exp (A.hi i)) ∈ A.free := by
  intro k t ht h
  obtain ⟨hc, he⟩ := Prod.ext_iff.1 h
  obtain rfl := A.disjoint i k _ t (right_mem_Icc.2 (A.lo_lt_hi i).le) (Ioo_subset_Icc_self ht)
    hc he
  exact ht.2.ne' (A.eq_of_exp_eq (right_mem_Icc.2 (A.lo_lt_hi i).le) (Ioo_subset_Icc_self ht) he)

/-- A gap after the arc `i`: a lift `z` of the first point of an arc `j` of the same circle, after
the last point of `i`, with no first point of an arc strictly between. -/
structure IsGap (i j : I) (z : ℝ) : Prop where
  comp_eq : A.comp j = A.comp i
  exp_eq : Circle.exp z = Circle.exp (A.lo j)
  lt : A.hi i < z
  le : ∀ k t, A.comp k = A.comp i → Circle.exp t = Circle.exp (A.lo k) → A.hi i < t → z ≤ t

/-- After every arc there is a gap. -/
theorem exists_isGap [Finite I] (i : I) : ∃ j z, A.IsGap i j z := by
  have : Nonempty {k // A.comp k = A.comp i} := ⟨⟨i, rfl⟩⟩
  obtain ⟨⟨j, hj⟩, hmin⟩ := Finite.exists_min fun k : {k // A.comp k = A.comp i} =>
    toIocMod two_pi_pos (A.hi i) (A.lo k)
  refine ⟨j, _, hj, ?_, (toIocMod_mem_Ioc two_pi_pos _ (A.lo j)).1, fun k t hk ht hit => ?_⟩
  · refine Circle.exp_eq_exp.2 ⟨-toIocDiv two_pi_pos (A.hi i) (A.lo j), ?_⟩
    have := toIocMod_add_toIocDiv_zsmul two_pi_pos (A.hi i) (A.lo j)
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  · refine (hmin ⟨k, hk⟩).trans ?_
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    have h1 := toIocMod_add_toIocDiv_zsmul two_pi_pos (A.hi i) (A.lo k)
    rw [zsmul_eq_mul] at h1
    have h2 := (toIocMod_mem_Ioc two_pi_pos (A.hi i) (A.lo k)).2
    set d := toIocDiv two_pi_pos (A.hi i) (A.lo k)
    have h3 : (0 : ℝ) < (m : ℝ) + d + 1 := by nlinarith [pi_pos]
    have h4 : (0 : ℤ) ≤ m + d := by
      have : (0 : ℤ) < m + d + 1 := by exact_mod_cast h3
      omega
    have h5 : (0 : ℝ) ≤ (m : ℝ) + d := by exact_mod_cast h4
    nlinarith [pi_pos]

variable {A}

/-- No point of a gap lies in an open arc. -/
theorem IsGap.mem_free {i j : I} {z : ℝ} (g : A.IsGap i j z) {t : ℝ}
    (ht : t ∈ Icc (A.hi i) z) : (A.comp i, Circle.exp t) ∈ A.free := by
  intro k s hs h
  obtain ⟨hc, he⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hlo : A.lo k + m * (2 * π) ≤ A.hi i := not_lt.1 fun hlt => by
    have := g.le k (A.lo k + m * (2 * π)) hc.symm (Circle.exp_eq_exp.2 ⟨m, rfl⟩) hlt
    linarith [hs.1, ht.2]
  have hv : A.hi i - m * (2 * π) ∈ Icc (A.lo k) (A.hi k) :=
    ⟨by linarith, by linarith [ht.1, hs.2]⟩
  have he' : Circle.exp (A.hi i) = Circle.exp (A.hi i - m * (2 * π)) :=
    Circle.exp_eq_exp.2 ⟨m, by ring⟩
  obtain rfl := A.disjoint i k _ _ (right_mem_Icc.2 (A.lo_lt_hi i).le) hv hc he'
  have := A.eq_of_exp_eq (right_mem_Icc.2 (A.lo_lt_hi i).le) hv he'
  linarith [hs.2, ht.1]

/-- The free points near a gap lie in the gap. -/
theorem IsGap.mem_Icc {i j : I} {z : ℝ} (g : A.IsGap i j z) {t : ℝ}
    (ht : t ∈ Ioo (A.lo i) (z + (A.hi j - A.lo j)))
    (hfree : (A.comp i, Circle.exp t) ∈ A.free) : t ∈ Icc (A.hi i) z := by
  refine ⟨not_lt.1 fun h => hfree i t ⟨ht.1, h⟩ rfl, not_lt.1 fun h => ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 g.exp_eq
  refine hfree j (t - m * (2 * π)) ⟨by linarith, by linarith [ht.2]⟩ (Prod.ext g.comp_eq.symm ?_)
  exact Circle.exp_eq_exp.2 ⟨m, by ring⟩

/-- The only first point in a gap is its end. -/
theorem IsGap.eq_of_start {i j k : I} {z t : ℝ} (g : A.IsGap i j z)
    (ht : t ∈ Icc (A.hi i) z) (hk : A.comp k = A.comp i)
    (he : Circle.exp t = Circle.exp (A.lo k)) : k = j := by
  rcases ht.1.eq_or_lt with rfl | hlt
  · obtain rfl := A.disjoint i k _ _ (right_mem_Icc.2 (A.lo_lt_hi i).le)
      (left_mem_Icc.2 (A.lo_lt_hi k).le) hk.symm he
    exact absurd (A.eq_of_exp_eq (right_mem_Icc.2 (A.lo_lt_hi i).le)
      (left_mem_Icc.2 (A.lo_lt_hi i).le) he) (A.lo_lt_hi i).ne'
  · obtain rfl : t = z := le_antisymm ht.2 (g.le k t hk he hlt)
    exact A.disjoint k j _ _ (left_mem_Icc.2 (A.lo_lt_hi k).le)
      (left_mem_Icc.2 (A.lo_lt_hi j).le) (hk.trans g.comp_eq.symm) (he.symm.trans g.exp_eq)

/-- The only last point in a gap is its beginning. -/
theorem IsGap.eq_of_finish {i j k : I} {z t : ℝ} (g : A.IsGap i j z)
    (ht : t ∈ Icc (A.hi i) z) (hk : A.comp k = A.comp i)
    (he : Circle.exp t = Circle.exp (A.hi k)) : k = i := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have hlo : A.lo k + m * (2 * π) ≤ A.hi i := not_lt.1 fun hlt => by
    have := g.le k (A.lo k + m * (2 * π)) hk (Circle.exp_eq_exp.2 ⟨m, rfl⟩) hlt
    linarith [A.lo_lt_hi k, ht.2]
  exact A.disjoint k i (A.hi i - m * (2 * π)) (A.hi i)
    ⟨by linarith, by linarith [ht.1]⟩ (right_mem_Icc.2 (A.lo_lt_hi i).le) hk
    (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩)

variable (A) [TopologicalSpace P] [DiscreteTopology P]

/-- The gap after an arc, as a set of free points. -/
def gapSet (i : I) (z : ℝ) : Set A.free :=
  {q | (q : P × Circle).1 = A.comp i ∧ (q : P × Circle).2 ∈ Circle.exp '' Icc (A.hi i) z}

variable {A}

/-- A gap is the component of the last point of its arc in the free part. -/
theorem IsGap.mk_eq_iff {i j : I} {z : ℝ} (g : A.IsGap i j z) (q : A.free) :
    ConnectedComponents.mk q = ConnectedComponents.mk
      (⟨_, A.finish_mem_free i⟩ : A.free) ↔ q ∈ A.gapSet i z := by
  have hconn : IsPreconnected (A.gapSet i z) := by
    have h := (isPreconnected_Icc (a := A.hi i) (b := z)).image
      (fun t => (A.comp i, Circle.exp t)) (by fun_prop)
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert h using 1
    ext q
    constructor
    · rintro ⟨q, ⟨h1, t, ht, h2⟩, rfl⟩
      exact ⟨t, ht, Prod.ext h1.symm h2⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨_, g.mem_free ht⟩, ⟨rfl, t, ht, rfl⟩, rfl⟩
  have hmem : (⟨_, A.finish_mem_free i⟩ : A.free) ∈ A.gapSet i z :=
    ⟨rfl, A.hi i, left_mem_Icc.2 g.lt.le, rfl⟩
  have hclopen : IsClopen (A.gapSet i z) := by
    constructor
    · exact IsClosed.inter ((isClosed_discrete {A.comp i}).preimage
        (continuous_fst.comp continuous_subtype_val))
        ((isCompact_Icc.image Circle.exp.continuous).isClosed.preimage
          (continuous_snd.comp continuous_subtype_val))
    · convert ((isOpen_discrete {A.comp i}).preimage
        (continuous_fst.comp (continuous_subtype_val (p := (· ∈ A.free))))).inter
        ((isLocalHomeomorph_circleExp.isOpenMap _ (isOpen_Ioo (a := A.lo i)
          (b := z + (A.hi j - A.lo j)))).preimage (continuous_snd.comp continuous_subtype_val))
        using 1
      ext q
      constructor
      · rintro ⟨h1, t, ht, h2⟩
        exact ⟨h1, t, ⟨by linarith [ht.1, A.lo_lt_hi i], by linarith [ht.2, A.lo_lt_hi j]⟩, h2⟩
      · rintro ⟨h1, t, ht, h2⟩
        refine ⟨h1, t, g.mem_Icc ht ?_, h2⟩
        convert q.2
        · exact h1.symm
        · exact h2
  rw [ConnectedComponents.coe_eq_coe']
  exact ⟨fun h => hclopen.connectedComponent_subset hmem h,
    fun h => hconn.subset_connectedComponent hmem h⟩

variable (A) [Finite I]

/-- The arc system of the free part of finitely many disjoint closed arcs on circles. -/
def boundaryArcs : BoundaryArcs A.free I := by
  have key : ∀ i, ∃ j, (ConnectedComponents.mk (⟨_, A.finish_mem_free i⟩ : A.free) =
      ConnectedComponents.mk (⟨_, A.start_mem_free j⟩ : A.free)) ∧
      (∀ k, ConnectedComponents.mk (⟨_, A.finish_mem_free i⟩ : A.free) =
        ConnectedComponents.mk (⟨_, A.start_mem_free k⟩ : A.free) → k = j) ∧
      ∀ k, ConnectedComponents.mk (⟨_, A.finish_mem_free k⟩ : A.free) =
        ConnectedComponents.mk (⟨_, A.finish_mem_free i⟩ : A.free) → k = i := by
    intro i
    obtain ⟨j, z, g⟩ := A.exists_isGap i
    refine ⟨j, Eq.symm ((g.mk_eq_iff _).2 ⟨g.comp_eq, z, right_mem_Icc.2 g.lt.le, g.exp_eq⟩),
      fun k h => ?_, fun k h => ?_⟩
    · obtain ⟨h1, t, ht, h2⟩ := (g.mk_eq_iff _).1 h.symm
      exact g.eq_of_start ht h1 h2
    · obtain ⟨h1, t, ht, h2⟩ := (g.mk_eq_iff _).1 h
      exact g.eq_of_finish ht h1 h2
  choose s hs hu hinj using key
  have hsinj : Injective s := fun i i' h => by
    refine hinj i' i ?_
    rw [hs i, hs i', h]
  have hssurj : Surjective s := Finite.injective_iff_surjective.1 hsinj
  exact
  { start := fun i => ⟨_, A.start_mem_free i⟩
    finish := fun i => ⟨_, A.finish_mem_free i⟩
    existsUnique_start := fun i => ⟨s i, hs i, fun k hk => hu i k hk⟩
    existsUnique_finish := fun j => by
      obtain ⟨i, rfl⟩ := hssurj j
      exact ⟨i, hs i, fun k hk => hsinj (hu k _ hk).symm⟩ }

/-- A free arc starts at the first point of the closed arc of its index. -/
@[simp]
theorem boundaryArcs_start (i : I) :
    ((A.boundaryArcs.start i : A.free) : P × Circle) = (A.comp i, Circle.exp (A.lo i)) :=
  rfl

/-- A free arc finishes at the last point of the closed arc of its index. -/
@[simp]
theorem boundaryArcs_finish (i : I) :
    ((A.boundaryArcs.finish i : A.free) : P × Circle) = (A.comp i, Circle.exp (A.hi i)) :=
  rfl

/-- The successor of an arc begins where the gap after the arc ends. -/
theorem exists_gap (i : I) : ∃ z, A.IsGap i (A.boundaryArcs.succ i) z := by
  obtain ⟨j, z, g⟩ := A.exists_isGap i
  have h : A.boundaryArcs.succ i = j := (A.boundaryArcs.succ_eq_iff i j).2
    (Eq.symm ((g.mk_eq_iff _).2 ⟨g.comp_eq, z, right_mem_Icc.2 g.lt.le, g.exp_eq⟩))
  exact ⟨z, h ▸ g⟩

/-- An arc and its successor lie on the same circle. -/
theorem comp_succ (i : I) : A.comp (A.boundaryArcs.succ i) = A.comp i :=
  (A.exists_gap i).choose_spec.comp_eq

/-- The cycles of the successor are the circles that contain arcs. -/
theorem sameCycle_succ_iff (i j : I) :
    A.boundaryArcs.succ.SameCycle i j ↔ A.comp i = A.comp j := by
  constructor
  · intro h
    obtain ⟨n, -, -, rfl⟩ := h.exists_pow_eq''
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, A.comp_succ, ih]
  · intro h
    obtain ⟨c, hc, hc', hcz⟩ : ∃ c, A.hi i < c ∧ c ≤ A.hi i + 2 * π ∧
        Circle.exp c = Circle.exp (A.lo j) := by
      refine ⟨toIocMod two_pi_pos (A.hi i) (A.lo j), (toIocMod_mem_Ioc two_pi_pos _ _).1,
        (toIocMod_mem_Ioc two_pi_pos _ _).2, ?_⟩
      refine Circle.exp_eq_exp.2 ⟨-toIocDiv two_pi_pos (A.hi i) (A.lo j), ?_⟩
      have := toIocMod_add_toIocDiv_zsmul two_pi_pos (A.hi i) (A.lo j)
      rw [zsmul_eq_mul] at this
      push_cast
      linarith
    induction n : {k | ∃ t ∈ Ioo (A.hi i) c, A.comp k = A.comp i ∧
        Circle.exp t = Circle.exp (A.lo k)}.ncard using Nat.strong_induction_on
    generalizing i c with
    | _ n ih =>
      subst n
      obtain ⟨z, g⟩ := A.exists_gap i
      set s := A.boundaryArcs.succ i with hs
      have hsame : A.boundaryArcs.succ.SameCycle i s := ⟨1, by simp [hs]⟩
      rcases (g.le j c h.symm hcz hc).eq_or_lt with rfl | hlt
      · convert hsame
        exact (g.eq_of_start (right_mem_Icc.2 g.lt.le) h.symm hcz)
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 g.exp_eq
        have hend : A.hi s + m * (2 * π) < c := by
          by_contra! hle
          have hmem : c - m * (2 * π) ∈ Icc (A.lo s) (A.hi s) := ⟨by linarith, by linarith⟩
          obtain rfl := A.disjoint s j _ _ hmem (left_mem_Icc.2 (A.lo_lt_hi j).le)
            (g.comp_eq.trans h) ((Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩).trans hcz)
          have := A.eq_of_exp_eq hmem (left_mem_Icc.2 (A.lo_lt_hi s).le)
            ((Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩).trans hcz)
          linarith
        refine hsame.trans (ih _ ?_ s (g.comp_eq.trans h) (c - m * (2 * π)) (by linarith)
          (by linarith [g.lt, A.lo_lt_hi s])
          ((Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩).trans hcz) rfl)
        refine Set.ncard_lt_ncard ⟨fun k ⟨t, ht, hk, he⟩ => ⟨t + m * (2 * π), ⟨?_, ?_⟩,
          hk.trans g.comp_eq, (Circle.exp_eq_exp.2 ⟨m, rfl⟩).trans he⟩, fun hsub => ?_⟩
        · linarith [ht.1, g.lt, A.lo_lt_hi s]
        · linarith [ht.2]
        · obtain ⟨t, ht, -, he⟩ := hsub
            (show s ∈ _ from ⟨z, ⟨g.lt, hlt⟩, g.comp_eq, g.exp_eq⟩)
          obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 he
          -- a shift of the first point of `s` after its last point lies a full turn later
          have h1 : (0 : ℝ) < m' := by nlinarith [ht.1, A.lo_lt_hi s, pi_pos]
          have h2 : (1 : ℝ) ≤ m' := by
            exact_mod_cast (show (1 : ℤ) ≤ m' from by exact_mod_cast h1)
          nlinarith [ht.2, g.lt, pi_pos]

/-- A free point on a circle with arcs lies in the component of the last point of an arc. -/
theorem exists_mk_eq_finish (q : A.free) {k₀ : I} (h₀ : A.comp k₀ = (q : P × Circle).1) :
    ∃ i, ConnectedComponents.mk q = ConnectedComponents.mk (A.boundaryArcs.finish i) := by
  obtain ⟨t, ht⟩ : ∃ t, Circle.exp t = (q : P × Circle).2 := Circle.exp_surjective _
  have : Nonempty {k // A.comp k = (q : P × Circle).1} := ⟨⟨k₀, h₀⟩⟩
  obtain ⟨⟨i, hi⟩, hmax⟩ := Finite.exists_max fun k : {k // A.comp k = (q : P × Circle).1} =>
    toIocMod two_pi_pos (t - 2 * π) (A.hi k)
  have hy := toIocMod_mem_Ioc two_pi_pos (t - 2 * π) (A.hi i)
  have hy' := toIocMod_add_toIocDiv_zsmul two_pi_pos (t - 2 * π) (A.hi i)
  rw [zsmul_eq_mul] at hy'
  set y := toIocMod two_pi_pos (t - 2 * π) (A.hi i)
  set d := toIocDiv two_pi_pos (t - 2 * π) (A.hi i)
  obtain ⟨z, g⟩ := A.exists_gap i
  set j := A.boundaryArcs.succ i
  refine ⟨i, (g.mk_eq_iff q).2 ⟨hi.symm, t + d * (2 * π), ⟨by linarith [hy.2], ?_⟩, ?_⟩⟩
  · by_contra! hlt
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 g.exp_eq
    by_cases hlong : t + d * (2 * π) < z + (A.hi j - A.lo j)
    · refine q.2 j (t + d * (2 * π) - m * (2 * π)) ⟨by linarith, by linarith⟩
        (Prod.ext (hi.symm.trans g.comp_eq.symm) ?_)
      rw [← ht]
      exact Circle.exp_eq_exp.2 ⟨m - d, by push_cast; ring⟩
    · -- the last point of the next arc would come later than the greatest one before `t`
      have hgt := A.lo_lt_hi j
      have hle : toIocMod two_pi_pos (t - 2 * π) (A.hi j) ≤ y :=
        hmax ⟨j, g.comp_eq.trans hi⟩
      have hv : toIocMod two_pi_pos (t - 2 * π) (A.hi j) = A.hi j + (m - d) * (2 * π) := by
        refine (toIocMod_eq_iff two_pi_pos).2 ⟨⟨?_, by linarith⟩, d - m, ?_⟩
        · nlinarith [hy.1, g.lt, pi_pos]
        · rw [zsmul_eq_mul]
          push_cast
          ring
      linarith [g.lt]
  · rw [← ht]
    exact Circle.exp_eq_exp.2 ⟨d, rfl⟩

omit [TopologicalSpace P] [DiscreteTopology P] [Finite I] in
/-- A circle without arcs is free. -/
theorem mem_free_of_comp_ne {p : P} (hp : ∀ i, A.comp i ≠ p) (x : Circle) : (p, x) ∈ A.free :=
  fun i _ _ h => hp i (Prod.ext_iff.1 h).1.symm

/-- The windows are the circles without arcs, each circle going to its own component. -/
def windowEquiv : {p // ∀ i, A.comp i ≠ p} ≃ A.boundaryArcs.Window := by
  have hfst : ∀ {q q' : A.free}, ConnectedComponents.mk q = ConnectedComponents.mk q' →
      (q : P × Circle).1 = (q' : P × Circle).1 := fun {q q'} h =>
    ((continuous_fst.comp continuous_subtype_val).image_connectedComponent_eq_singleton q).subset
      ⟨q', (ConnectedComponents.coe_eq_coe'.1 h.symm), rfl⟩ |>.symm
  refine Equiv.ofBijective (fun p => ⟨ConnectedComponents.mk
    ⟨(p.1, 1), A.mem_free_of_comp_ne p.2 1⟩, ?_⟩) ⟨fun p p' h => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rintro ⟨i, hi⟩
    exact p.2 i (hfst hi)
  · exact Subtype.ext (hfst (congrArg Subtype.val h))
  · obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    have hp : ∀ i, A.comp i ≠ (q : P × Circle).1 := fun k hk => by
      obtain ⟨i, hi⟩ := A.exists_mk_eq_finish q hk
      exact hc ⟨i, hi.symm⟩
    refine ⟨⟨_, hp⟩, Subtype.ext ?_⟩
    let f : Circle → A.free := fun x => ⟨(q.1.1, x), A.mem_free_of_comp_ne hp x⟩
    have hf : Continuous f := by fun_prop
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range hf).subset_connectedComponent
      ⟨q.1.2, rfl⟩ ⟨1, rfl⟩)

end CircleArcs

end OpenClosedTFT
