import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.Through

/-!
# Counting closed curves

The closed curves made of arcs and seam crossings are the orbits without a free end of two
involutions of a finite set.  If the points are numbered, they are counted from two tables of
numbers: a curve is counted at its point with the smallest number.  This takes few steps, so that
the number of circles of a smoothing can be computed for diagrams with many arcs.

## Main results

* `FurtherNotions.CurveCount.card_closedCurve`: the number of closed curves is `count`.
* `FurtherNotions.CurveCount.loopCount_smoothing`: the number of circles of a smoothing is
  `circleCount`.
-/

open BarNatan

namespace FurtherNotions.CurveCount

/-- The value of `f` at the number `n`, which is computed first. -/
def evalNat {α : Type*} : ℕ → (ℕ → α) → α
  | 0, f => f 0
  | n + 1, f => f (n + 1)

theorem evalNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : evalNat n f = f n := by
  cases n <;> rfl

/-- The value of `f` at the list `l` of numbers, which are computed first. -/
def evalList {α : Type*} : List ℕ → (List ℕ → α) → α
  | [], f => f []
  | n :: l, f => evalNat n fun n => evalList l fun l => f (n :: l)

theorem evalList_eq {α : Type*} (l : List ℕ) (f : List ℕ → α) : evalList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons n l ih => rw [evalList, evalNat_eq, ih]

/-- Whether the curve that runs from the point number `x` has, in its first `t` steps, neither a
free end nor a point with a smaller number than `m`.  The lists are the tables of the arcs and of
the seam crossings. -/
def isFirst (A B : List ℕ) (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t + 1, x => Nat.ble m x && evalNat (B.getD x 0) fun y =>
      Nat.ble m y && !Nat.beq y x && evalNat (A.getD y 0) (isFirst A B m t)

/-- The number of closed curves with the given tables of arcs and seam crossings. -/
def count (A B : List ℕ) : ℕ :=
  ((List.range A.length).filter fun m => isFirst A B m (A.length + 2) m).length

section

variable {Z : Type*} {a b : Z → Z} {l : List Z} {c : Z → ℕ}

/-- The table of a map `f`, for a list `l` of the points and their numbers `c`. -/
def table (l : List Z) (c : Z → ℕ) (f : Z → Z) : List ℕ := l.map fun z => c (f z)

/-- If the numbers of the points of a list are `0`, `1`, `2` and so on, a point stands at its
number. -/
theorem getElem?_eq (hc : l.map c = List.range l.length) {z : Z} (hz : z ∈ l) :
    l[c z]? = some z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have h := congrArg (·[i]?) hc
  rw [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_range hi] at h
  rw [Option.some.inj h, List.getElem?_eq_getElem hi]

theorem table_getD (hc : l.map c = List.range l.length) (f : Z → Z) {z : Z} (hz : z ∈ l) :
    (table l c f).getD (c z) 0 = c (f z) := by
  rw [table, List.getD_eq_getElem?_getD, List.getElem?_map, getElem?_eq hc hz]
  rfl

theorem injective_of_mem (hc : l.map c = List.range l.length) (hl : ∀ z, z ∈ l) :
    Function.Injective c := fun z z' h =>
  Option.some.inj ((getElem?_eq hc (hl z)).symm.trans (h ▸ getElem?_eq hc (hl z')))

theorem isFirst_iff (hc : l.map c = List.range l.length) (hl : ∀ z, z ∈ l)
    (ha : Function.Involutive a) (hb : Function.Involutive b) (m t : ℕ) (x : Z) :
    isFirst (table l c a) (table l c b) m t (c x) = true ↔
      ∀ i < t, m ≤ c ((throughPerm ha hb ^ i) x) ∧ m ≤ c (b ((throughPerm ha hb ^ i) x)) ∧
        b ((throughPerm ha hb ^ i) x) ≠ (throughPerm ha hb ^ i) x := by
  induction t generalizing x with
  | zero => simp [isFirst]
  | succ t ih =>
    rw [isFirst, evalNat_eq, table_getD hc b (hl x), evalNat_eq, table_getD hc a (hl (b x))]
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', ih]
    have h : ∀ i, (throughPerm ha hb ^ (i + 1)) x = (throughPerm ha hb ^ i) (a (b x)) := fun i => by
      rw [pow_succ, Equiv.Perm.mul_apply, throughPerm_apply]
    have hne : Nat.beq (c (b x)) (c x) = false ↔ b x ≠ x := by
      rw [← Bool.not_eq_true, Nat.beq_eq, (injective_of_mem hc hl).eq_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩ (_ | i) hi
      · exact ⟨h1, h2, hne.1 h3⟩
      · rw [h]
        exact h4 i (Nat.lt_of_succ_lt_succ hi)
    · intro h'
      have h0 := h' 0 (Nat.succ_pos t)
      refine ⟨h0.1, ⟨h0.2.1, hne.2 h0.2.2⟩, fun i hi => ?_⟩
      rw [← h]
      exact h' (i + 1) (Nat.succ_lt_succ hi)

/-- The points that are reached from `x` lie on the curve through `x`. -/
theorem rel_pow (ha : Function.Involutive a) (hb : Function.Involutive b) (x : Z) (i : ℕ) :
    (curveSetoid ha hb).r x ((throughPerm ha hb ^ i) x) ∧
      (curveSetoid ha hb).r x (b ((throughPerm ha hb ^ i) x)) := by
  have h : (throughPerm ha hb).SameCycle x ((throughPerm ha hb ^ i) x) := ⟨i, by simp⟩
  exact ⟨.inl h, .inr ((sameCycle_throughPerm_b_b ha hb).2 h)⟩

variable [Fintype Z] [DecidableEq Z]

/-- A point of the curve through `x` is reached from `x`, or lies across the seam from such a
point, in few steps. -/
theorem exists_pow_eq (ha : Function.Involutive a) (hb : Function.Involutive b) {x y : Z}
    (h : (curveSetoid ha hb).r x y) : ∃ i < Fintype.card Z + 2,
      y = (throughPerm ha hb ^ i) x ∨ y = b ((throughPerm ha hb ^ i) x) := by
  have key : ∀ {z}, (throughPerm ha hb).SameCycle x z → ∃ i < Fintype.card Z + 2,
      (throughPerm ha hb ^ i) x = z := fun {z} hz => by
    obtain ⟨i, -, hi, h⟩ := hz.exists_pow_eq
    have := (throughPerm ha hb).cycleOf x |>.support.card_le_univ
    exact ⟨i, by omega, h⟩
  rcases h with h | h
  · obtain ⟨i, hi, h⟩ := key h
    exact ⟨i, hi, .inl h.symm⟩
  · have h' := (sameCycle_throughPerm_b_b ha hb).2 h
    rw [hb x] at h'
    obtain ⟨i, hi, h⟩ := key h'
    exact ⟨i, hi, .inr (by rw [h, hb])⟩

/-- **The number of closed curves**, from the tables of the arcs and of the seam crossings. -/
theorem card_closedCurve (ha : Function.Involutive a) (hb : Function.Involutive b)
    (hc : l.map c = List.range l.length) (hl : ∀ z, z ∈ l) :
    Fintype.card (ClosedCurve ha hb) = count (table l c a) (table l c b) := by
  have hn : l.Nodup := .of_map c (hc ▸ List.nodup_range)
  have hlen : l.length = Fintype.card Z := by
    rw [← List.toFinset_card_of_nodup hn, ← Finset.card_univ]
    exact congrArg _ (Finset.eq_univ_iff_forall.2 fun z => List.mem_toFinset.2 (hl z))
  let F (z : Z) : Prop := isFirst (table l c a) (table l c b) (c z) (l.length + 2) (c z)
  have hF : ∀ z, F z ↔ ∀ y, (curveSetoid ha hb).r z y → c z ≤ c y ∧ b y ≠ y := by
    intro z
    rw [show F z ↔ _ from isFirst_iff hc hl ha hb _ _ _, hlen]
    constructor
    · intro h y hy
      obtain ⟨i, hi, rfl | rfl⟩ := exists_pow_eq ha hb hy
      · exact ⟨(h i hi).1, (h i hi).2.2⟩
      · exact ⟨(h i hi).2.1, fun e => (h i hi).2.2 (by rw [hb] at e; exact e.symm)⟩
    · exact fun h i _ => ⟨(h _ (rel_pow ha hb z i).1).1, (h _ (rel_pow ha hb z i).2).1,
        (h _ (rel_pow ha hb z i).1).2⟩
  have h1 : Fintype.card {z // F z} = Fintype.card (ClosedCurve ha hb) := by
    refine Fintype.card_of_bijective (f := fun z => ⟨Quotient.mk _ z.1, fun x hx =>
      ((hF z.1).1 z.2 x (Quotient.exact hx.symm)).2⟩) ⟨fun z z' h => ?_, fun q => ?_⟩
    · have h' := Quotient.exact (congrArg Subtype.val h)
      exact Subtype.ext (injective_of_mem hc hl (le_antisymm ((hF z.1).1 z.2 _ h').1
        ((hF z'.1).1 z'.2 _ ((curveSetoid ha hb).symm h')).1))
    · obtain ⟨q, hq⟩ := q
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun y => (curveSetoid ha hb).r x y) c
        ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, (curveSetoid ha hb).refl x⟩⟩
      rw [Finset.mem_filter] at hy
      refine ⟨⟨y, (hF y).2 fun w hw => ⟨hmin w ?_, hq w (Quotient.sound ?_)⟩⟩,
        Subtype.ext (Quotient.sound ((curveSetoid ha hb).symm hy.2))⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (curveSetoid ha hb).trans hy.2 hw⟩
      · exact (curveSetoid ha hb).symm ((curveSetoid ha hb).trans hy.2 hw)
  have h2 : ((List.range l.length).filter fun m =>
      isFirst (table l c a) (table l c b) m (l.length + 2) m).length = Fintype.card {z // F z} := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Fintype.card_subtype]
    refine (Finset.card_bij (fun z _ => c z) (fun z hz => ?_)
      (fun z _ z' _ h => injective_of_mem hc hl h) fun m hm => ?_).symm
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
      exact ⟨(List.getElem?_eq_some_iff.1 (getElem?_eq hc (hl z))).1, (Finset.mem_filter.1 hz).2⟩
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hm
      have h : c (l[m]'hm.1) = m := by
        have h := congrArg (·[m]?) hc
        rwa [List.getElem?_map, List.getElem?_eq_getElem hm.1, Option.map_some,
          List.getElem?_range hm.1, Option.some.injEq] at h
      exact ⟨l[m]'hm.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        show isFirst _ _ _ _ _ = true
        rw [h]
        exact hm.2⟩, h⟩
  rw [← h1, ← h2, count, table, List.length_map]

end

section Smoothing

variable {ι : Type} [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The points at the holes of an arc diagram, from a list of the holes: each of them is one point
of the diagram and one of the smoothing in the hole. -/
def holePoints (is : List ι) (ks : ι → ℕ) (k : ℕ) :
    List (ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) fun _ i => i.elim0) :=
  is.flatMap fun i => (List.finRange (ks i)).flatMap fun p =>
    [Sum.inl (Sum.inr ⟨i, p⟩), Sum.inr ⟨i, Sum.inl p⟩]

/-- The points of an arc diagram and of the smoothings in its holes, from a list of the holes. -/
def points (is : List ι) (ks : ι → ℕ) (k : ℕ) :
    List (ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) fun _ i => i.elim0) :=
  (List.finRange k).map (fun q => Sum.inl (Sum.inl q)) ++ holePoints is ks k

/-- The number of the first point of the hole `i`, if those of the first hole begin with `s`. -/
def holeStart (ks : ι → ℕ) (i : ι) : List ι → ℕ → ℕ
  | [], s => s
  | j :: is, s => if i = j then s else holeStart ks i is (s + 2 * ks j)

/-- The number of a point, if those of the first hole begin with `s`. -/
def number (is : List ι) (s : ℕ) :
    ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) → ℕ
  | Sum.inl (Sum.inl q) => q
  | Sum.inl (Sum.inr ⟨i, p⟩) => holeStart ks i is s + 2 * p
  | Sum.inr ⟨i, Sum.inl p⟩ => holeStart ks i is s + 2 * p + 1
  | Sum.inr ⟨_, Sum.inr ⟨j, _⟩⟩ => j.elim0

theorem map_number_holePoints {is : List ι} (h : is.Nodup) (s : ℕ) :
    (holePoints is ks k).map (number is s) = List.range' s (2 * (is.map ks).sum) := by
  induction is generalizing s with
  | nil => rfl
  | cons j is ih =>
    obtain ⟨hj, h⟩ := List.nodup_cons.1 h
    have h1 : ∀ n : ℕ, ((List.finRange n).flatMap fun p : Fin n =>
        [s + 2 * p.val, s + 2 * p.val + 1]) = List.range' s (2 * n) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
        refine (congrArg (· ++ _) ih).trans ?_
        rw [Nat.mul_succ, ← List.range'_append_1 (s := s) (m := 2 * n) (n := 2)]
        simp [List.range']
    have h2 : (holePoints is ks k).map (number (j :: is) s) =
        (holePoints is ks k).map (number is (s + 2 * ks j)) := by
      refine List.map_congr_left fun z hz => ?_
      simp only [holePoints, List.mem_flatMap] at hz
      obtain ⟨i, hi, p, -, hz⟩ := hz
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      rcases List.mem_pair.1 hz with rfl | rfl <;> simp [number, holeStart, hij]
    have h3 : (holePoints (j :: is) ks k).map (number (j :: is) s) =
        ((List.finRange (ks j)).flatMap fun p : Fin (ks j) =>
          [s + 2 * p.val, s + 2 * p.val + 1]) ++ (holePoints is ks k).map (number (j :: is) s) := by
      rw [holePoints, List.flatMap_cons, List.map_append, List.map_flatMap]
      simp [number, holeStart, holePoints]
    rw [h3, h1, h2, ih h, List.map_cons, List.sum_cons, mul_add, List.range'_append_1]

theorem map_number_points {is : List ι} (h : is.Nodup) :
    (points is ks k).map (number is k) = List.range (points is ks k).length := by
  have h1 : (holePoints is ks k).length = 2 * (is.map ks).sum := by
    rw [← List.length_map (number is k), map_number_holePoints h, List.length_range']
  rw [points, List.map_append, map_number_holePoints h, List.length_append, List.length_map,
    List.length_finRange, h1, List.range_eq_range', ← List.range'_append_1 (s := 0), zero_add,
    ← List.range_eq_range', List.map_map]
  exact congrArg (· ++ _) (List.map_coe_finRange_eq_range (n := k))

variable [Fintype ι]

/-- The number of circles of a smoothing, from a list of the holes and the numbers of circles of the
smoothings in the holes. -/
def circleCount (is : List ι) (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (n : ι → ℕ) :
    ℕ :=
  D.loops + ((is.map n).sum +
    evalList (table (points is ks k) (number is k)
      (ArcDiagram.substArc D fun i => (O i).toArcDiagram)) fun A =>
      evalList (table (points is ks k) (number is k) ArcDiagram.substSeam) fun B => count A B)

/-- **The number of circles of a smoothing.** -/
theorem loopCount_smoothing {is : List ι} (h : ∀ i, i ∈ is) (hn : is.Nodup)
    (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) {n : ι → ℕ}
    (hO : ∀ i, (O i).loopCount = n i) : (D.smoothing O).loopCount = circleCount is D O n := by
  rw [circleCount, evalList_eq, evalList_eq, ← card_closedCurve (ArcDiagram.substArc_involutive D _)
    ArcDiagram.substSeam_involutive (map_number_points hn) ?_]
  · refine (Fintype.card_congr (β := Fin D.loops ⊕ (Σ i, (O i).Loop) ⊕
      D.SubstLoop fun i => (O i).toArcDiagram) (Equiv.refl _)).trans ?_
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma,
      ← List.sum_toFinset n hn, show is.toFinset = Finset.univ from
        Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (h i)]
    exact congrArg (_ + ·) (congrArg (· + _) (Finset.sum_congr rfl fun i _ => hO i))
  · rintro ((q | ⟨i, p⟩) | ⟨i, p | ⟨j, -⟩⟩)
    · simp [points]
    · simp [points, holePoints, h]
    · simp [points, holePoints, h]
    · exact j.elim0

/-- The holes of an arc diagram that are numbered in two groups. -/
def cutHoles (c d : ℕ) : List (Fin c ⊕ₗ Fin d) :=
  (List.finRange c).map Sum.inlₗ ++ (List.finRange d).map Sum.inrₗ

theorem mem_cutHoles {c d : ℕ} : ∀ i, i ∈ cutHoles c d
  | Sum.inl i => List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | Sum.inr i => List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

theorem nodup_cutHoles (c d : ℕ) : (cutHoles c d).Nodup :=
  List.nodup_append.2 ⟨(List.nodup_finRange c).map Sum.inl_injective,
    (List.nodup_finRange d).map Sum.inr_injective, fun x hx y hy h => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact Sum.inl_ne_inr h⟩

/-- The number of circles of a smoothing whose holes are numbered in two groups. -/
theorem loopCount_cut {c d : ℕ} {ks : Fin c ⊕ₗ Fin d → ℕ} (D : ArcDiagram (Fin c ⊕ₗ Fin d) ks k)
    (O : ∀ i, Smoothing (ks i)) :
    (D.smoothing O).loopCount = circleCount (cutHoles c d) D O fun i => (O i).loopCount :=
  loopCount_smoothing mem_cutHoles (nodup_cutHoles c d) D O fun _ => rfl

end Smoothing

end FurtherNotions.CurveCount
