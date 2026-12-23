/-
Two closed paths of chords side by side.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Cut
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Runs
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Contract
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.GlueExchange
import Mathlib.Algebra.CharP.Two

/-!
# Paths side by side

Two closed paths of chords are side by side when their chords have the same levels and their points
are neighbours in the gaps.  As chords do not cross, the lower points alternate between the two.
On a disc a closed path cannot lie beside itself with half a turn: in every slab the polygons of
the disc that it cuts off meet the interval under a chord midway between the two halves an even
number of times, and around the loop these numbers add up to an odd one.  So two paths side by side
whose points have opposite signs, for a sign that changes along the chords, do not meet.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.Path.IsBeside`: paths side by side.

## Main results

* `LowDimensionalTopology.Matching.Sheet.IsSucc.mate_succ`: neighbours with neighbouring far ends.
* `LowDimensionalTopology.Matching.Sheet.Path.false_of_halfTurn`: **no path lies beside itself with half a
  turn**.
* `LowDimensionalTopology.Matching.Sheet.Path.IsBeside.pt_ne`: **opposite paths side by side are disjoint**.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness Finset

namespace Sheet

variable {n : ℕ} {R : Rim n} {S : Sheet R}

/-- The point after another in its gap is unique. -/
theorem IsSucc.right_unique {x y y' : Fin n × ℤ} (h : S.IsSucc x y) (h' : S.IsSucc x y') :
    y = y' := by
  refine Prod.ext (h.2.1.trans h'.2.1.symm) (le_antisymm ?_ ?_)
  · rcases h.2.2.2 y' h'.1 h'.2.1 with a | a
    · exact absurd a h'.2.2.1.not_ge
    · exact a
  · rcases h'.2.2.2 y h.1 h.2.1 with a | a
    · exact absurd a h.2.2.1.not_ge
    · exact a

/-- The relation is not symmetric. -/
theorem IsSucc.asymm {x y : Fin n × ℤ} (h : S.IsSucc x y) : ¬ S.IsSucc y x :=
  fun h' => h.2.2.1.not_gt h'.2.2.1

/-- A point and the next one differ. -/
theorem IsSucc.ne {x y : Fin n × ℤ} (h : S.IsSucc x y) : x ≠ y :=
  fun e => lt_irrefl x.2 (e ▸ h.2.2.1 : x.2 < x.2)

/-- The order of a point and the next one. -/
theorem IsSucc.key_lt {x y : Fin n × ℤ} (h : S.IsSucc x y) :
    R.key (.inl x) < R.key (.inl y) :=
  (R.key_inl_lt_iff h.2.1).2 h.2.2.1

/-- Nothing of a level lies between a point and the next one. -/
theorem IsSucc.not_between {x y : Fin n × ℤ} (h : S.IsSucc x y) {k : ZMod n} {p : Point n}
    (hp : p ∈ R.levelPts S.pts k) :
    ¬ (R.key (.inl x) < R.key p ∧ R.key p < R.key (.inl y)) := fun ⟨h₁, h₂⟩ => by
  obtain ⟨g, i⟩ := x
  obtain ⟨g', j⟩ := y
  obtain rfl : g' = g := h.2.1
  obtain ⟨l, rfl, a, b⟩ := R.exists_inl_of_between h₁ h₂
  rcases h.2.2.2 _ ((R.inl_mem_levelPts S.pts k).1 hp) rfl with c | c <;>
    dsimp only at c <;> omega

/-- Every other point of a level is on one side of a point and the next one. -/
theorem IsSucc.key_lt_iff {x y : Fin n × ℤ} (h : S.IsSucc x y) {k : ZMod n} {p : Point n}
    (hp : p ∈ R.levelPts S.pts k) (hy : p ≠ .inl y) :
    R.key (.inl y) < R.key p ↔ R.key (.inl x) < R.key p := by
  refine ⟨fun e => h.key_lt.trans e, fun e => ?_⟩
  rcases (R.key_injective.ne hy).lt_or_gt with a | a
  · exact absurd ⟨e, a⟩ (h.not_between hp)
  · exact a

/-- **Far ends that are neighbours follow each other the other way.** -/
theorem IsSucc.mate_succ {k : ZMod n} {x x' y y' : Fin n × ℤ} (h : S.IsSucc x x')
    (hx : x ∈ S.pts) (e : S.mate k (.inl x) = .inl y) (e' : S.mate k (.inl x') = .inl y')
    (hy : S.IsSucc y y' ∨ S.IsSucc y' y) : S.IsSucc y' y := by
  rcases hy with hy | hy
  swap
  · exact hy
  exfalso
  have hpx := (R.inl_mem_levelPts S.pts k).2 hx
  have hpx' := (R.inl_mem_levelPts S.pts k).2 h.1
  have hpy : (Sum.inl y : Point n) ∈ R.levelPts S.pts k := e ▸ S.mate_mem k _ hpx
  have hpy' : (Sum.inl y' : Point n) ∈ R.levelPts S.pts k := e' ▸ S.mate_mem k _ hpx'
  have ey : S.mate k (.inl y) = .inl x := by rw [← e, S.mate_mate k _ hpx]
  have ey' : S.mate k (.inl y') = .inl x' := by rw [← e', S.mate_mate k _ hpx']
  have hne : (Sum.inl y : Point n) ≠ .inl x := e ▸ S.mate_ne k _ hpx
  rcases (R.key_injective.ne hne).lt_or_gt with hlt | hlt
  · rcases lt_trichotomy (R.key (.inl y')) (R.key (.inl x)) with c | c | c
    · have := S.noncrossing k _ hpy _ hpy' hy.key_lt (by rwa [ey])
      rw [ey, ey'] at this
      exact this.2.not_gt h.key_lt
    · obtain rfl : y' = x := Sum.inl_injective (R.key_injective c)
      obtain rfl : y = x' := Sum.inl_injective (e.symm.trans ey')
      exact h.asymm hy
    · exact hy.not_between hpx ⟨hlt, c⟩
  · rcases lt_trichotomy (R.key (.inl x')) (R.key (.inl y)) with c | c | c
    · have := S.noncrossing k _ hpx _ hpx' h.key_lt (by rwa [e])
      rw [e, e'] at this
      exact this.2.not_gt hy.key_lt
    · obtain rfl : x' = y := Sum.inl_injective (R.key_injective c)
      obtain rfl : y' = x := Sum.inl_injective (e'.symm.trans ey)
      exact h.asymm hy
    · exact h.not_between hpy ⟨hlt, c⟩

variable {m : ℕ}

/-- The index of the `i`-th point of a closed path. -/
def cyc (m i : ℕ) : Fin (m + 2) :=
  ⟨i % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- The index after another. -/
theorem cyc_succ (i : ℕ) : cyc m (i + 1) = cyc m i + 1 :=
  Fin.ext (by simp [cyc, Fin.val_add])

/-- The indices are periodic. -/
theorem cyc_add_self (i : ℕ) : cyc m (i + (m + 2)) = cyc m i :=
  Fin.ext (by simp [cyc])

/-- An index is that of its value. -/
theorem cyc_val (i : Fin (m + 2)) : cyc m i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Indices in one period differ. -/
theorem cyc_injOn {i j : ℕ} (hi : i < m + 2) (hj : j < m + 2) (h : cyc m i = cyc m j) : i = j := by
  simpa [cyc, Nat.mod_eq_of_lt, hi, hj] using h

/-- A flag of a path, by its level and its point. -/
theorem Path.mem_flags_iff (P : S.Path m) {k : ZMod n} {q : Fin n × ℤ} {b : Bool}
    (h : Sum.inl q ∈ R.levelPts S.pts k ∧ R.Meets (.inl q) b) :
    (⟨(k, .inl q, b), h⟩ : R.Flag S.pts) ∈ P.flags ↔
      ∃ i, P.level i = k ∧ (P.pt i = q ∨ P.pt (i + 1) = q) := by
  simp only [Path.flags, Set.mem_ofPred_eq, Sum.inl_injective.eq_iff, eq_comm (a := k),
    eq_comm (a := q)]

/-- The piece of a path changes at a level exactly when the path has a chord there. -/
theorem Path.mem_level_succ_iff (P : S.Path m) {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K)
    (hfr : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) (k : ZMod n)
    {q : Fin n × ℤ} (hq : q ∈ S.pts) :
    (S.flagAt q hq (k + 1) true ∈ K ↔ S.flagAt q hq k true ∈ K) ↔
      ¬ ∃ i, P.level i = k + 1 ∧ (P.pt i = q ∨ P.pt (i + 1) = q) := by
  have h₂ : R.changePolygon S.pts (S.flagAt q hq (k + 1) false) = S.flagAt q hq (k + 1) true :=
    Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
  have hx := hK.mem₁ (S.flagAt q hq k true)
  rw [changeSide_flagAt] at hx
  rw [← P.mem_flags_iff (b := false) ⟨(R.inl_mem_levelPts S.pts _).2 hq, R.meets_inl q _⟩,
    show (⟨(k + 1, .inl q, false), _⟩ : R.Flag S.pts) = S.flagAt q hq (k + 1) false from rfl,
    ← hfr, h₂, not_not, hx]
  exact Iff.comm

/-- At a point of a path there are two sectors: after every level the point is in such a set as it
is after one of the two levels of the path there. -/
theorem Path.exists_sector [NeZero n] (P : S.Path m) (i : Fin (m + 2)) (k : ZMod n) :
    ∃ j, (j = i ∨ j = i + 1) ∧ ∀ K : Set (R.Flag S.pts),
      (∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K) →
      (∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) → x ∈ P.flags) →
      (S.flagAt (P.pt (i + 1)) (P.pt_mem _) k true ∈ K ↔
        S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level j) true ∈ K) := by
  set q := P.pt (i + 1)
  have hq : q ∈ S.pts := P.pt_mem _
  -- nothing changes until the path is met
  have hsteps : ∀ (l : ZMod n) (u : ℕ),
      (∀ v < u, l + (v + 1 : ℕ) ≠ P.level i ∧ l + (v + 1 : ℕ) ≠ P.level (i + 1)) →
      ∀ K : Set (R.Flag S.pts), (∀ x, R.changeSide S.pts x ∈ K ↔ x ∈ K) →
        (∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) → x ∈ P.flags) →
        (S.flagAt q hq (l + (u : ℕ)) true ∈ K ↔ S.flagAt q hq l true ∈ K) := by
    intro l u hu K h₁ hsub
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← ih fun v hv => hu v (by omega)]
      obtain ⟨hne, hne'⟩ := hu u (Nat.lt_succ_self u)
      push_cast at hne hne' ⊢
      rw [← add_assoc] at hne hne' ⊢
      have hpol : R.changePolygon S.pts (S.flagAt q hq (l + (u : ℕ) + 1) false) =
          S.flagAt q hq (l + (u : ℕ) + 1) true :=
        Subtype.ext (by simp [flagAt, Rim.changePolygon_val, R.meets_inl])
      rw [← h₁ (S.flagAt q hq (l + (u : ℕ)) true), changeSide_flagAt, ← hpol]
      refine Iff.symm (not_not.1 fun e => ?_)
      obtain ⟨r, hk, hp | hp⟩ := hsub _ e <;> have hp' := P.pt_injective (Sum.inl_injective hp)
      · exact hne' (hk.trans (congrArg P.level hp').symm)
      · exact hne (hk.trans (congrArg P.level (add_right_cancel hp')).symm)
  set α := P.level i
  set β := P.level (i + 1)
  by_cases hu : (k - α).val < (β - α).val
  · refine ⟨i, Or.inl rfl, fun K h₁ hsub => ?_⟩
    have := hsteps α (k - α).val (fun v hv => ?_) K h₁ hsub
    · rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    have hlt : (β - α).val < n := ZMod.val_lt _
    constructor <;> intro e
    · have := congrArg ZMod.val (add_eq_left.1 e)
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at this
      omega
    · have := congrArg ZMod.val (eq_sub_of_add_eq' e)
      rw [ZMod.val_cast_of_lt (by omega)] at this
      omega
  · refine ⟨i + 1, Or.inr rfl, fun K h₁ hsub => ?_⟩
    have hval : (k - β).val = (k - α).val - (β - α).val := by
      rw [← ZMod.val_sub (not_lt.1 hu), sub_sub_sub_cancel_right]
    have := hsteps β (k - β).val (fun v hv => ?_) K h₁ hsub
    · rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
    have hlt : (k - α).val < n := ZMod.val_lt _
    constructor <;> intro e
    · have e' : (((β - α).val + (v + 1) : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_eq_add_sub, e, sub_self]
      have := congrArg ZMod.val e'
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at this
      omega
    · have := congrArg ZMod.val (add_eq_left.1 e)
      rw [ZMod.val_cast_of_lt (by omega), ZMod.val_zero] at this
      omega

/-- The piece of a path is on the other side at the next chord. -/
theorem Path.mem_next_iff [NeZero n] (P : S.Path m) {K : Set (R.Flag S.pts)}
    (hK : IsPiece S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts)
      S.isBorderedSurface.invol₂ K)
    (hfr : ∀ x, ¬ (x ∈ K ↔ R.changePolygon S.pts x ∈ K) ↔ x ∈ P.flags) (i : Fin (m + 2)) :
    S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level (i + 1)) true ∈ K ↔
      ¬ S.flagAt (P.pt i) (P.pt_mem _) (P.level i) true ∈ K := by
  have he : S.changeEnd (S.flagAt (P.pt i) (P.pt_mem _) (P.level i) true) =
      S.flagAt (P.pt (i + 1)) (P.pt_mem _) (P.level i) true :=
    Subtype.ext (by simp [flagAt, changeEnd_val, P.mate_pt])
  rw [← hK.mem₀ (S.flagAt (P.pt i) _ _ _), he]
  obtain ⟨j, hj, hjK⟩ := P.exists_sector i (P.level (i + 1) - 1)
  have hlast := P.mem_level_succ_iff hK hfr (P.level (i + 1) - 1) (P.pt_mem (i + 1))
  rw [sub_add_cancel, hjK K hK.mem₁ fun x => (hfr x).1] at hlast
  have := mt hlast.1 (not_not_intro ⟨i + 1, rfl, Or.inl rfl⟩)
  rcases hj with rfl | rfl
  · tauto
  · exact absurd Iff.rfl this

/-- **No path lies beside itself with half a turn.** -/
theorem Path.false_of_halfTurn [NeZero n] (hS : S.IsSpherical) (hc : S.IsConnected)
    (L : S.Path m) {M : ℕ} (hM : Odd M) (hm : m + 2 = 2 * M)
    (hlev : ∀ i, L.level (cyc m (i + M)) = L.level (cyc m i))
    (hadj : ∀ i, S.IsSucc (L.pt (cyc m i)) (L.pt (cyc m (i + M))) ∨
      S.IsSucc (L.pt (cyc m (i + M))) (L.pt (cyc m i))) : False := by
  classical
  obtain ⟨K, hK, hfr, -, -⟩ := L.exists_piece hS hc
  set κ : ℕ → ZMod n := fun i => L.level (cyc m i) with hκ
  set a : ℕ → Fin n × ℤ := fun i => L.pt (cyc m i) with ha
  have ha_mem : ∀ i, a i ∈ S.pts := fun i => L.pt_mem _
  have ha_mate : ∀ i, S.mate (κ i) (.inl (a i)) = .inl (a (i + 1)) := fun i => by
    simp only [a, cyc_succ]; exact L.mate_pt _
  have ha_per : ∀ i, a (i + M + M) = a i := fun i => by
    simp only [a, add_assoc, ← two_mul, ← hm, cyc_add_self]
  have hadj' : ∀ i, S.IsSucc (a i) (a (i + M)) ∨ S.IsSucc (a (i + M)) (a i) := hadj
  have hκne : ∀ i, κ i ≠ κ (i + 1) := fun i => by
    simp only [κ, cyc_succ]; exact L.level_ne _
  have hM0 : 2 ≤ M := by
    rcases hM with ⟨r, rfl⟩
    by_contra hcon
    obtain rfl : r = 0 := by omega
    exact hκne 0 (hlev 0).symm
  -- whether the piece is after a level at a point
  let d : ZMod n → Fin n × ℤ → ZMod 2 := fun k q =>
    if ∃ x : R.Flag S.pts, x.1 = (k, .inl q, true) ∧ x ∈ K then 1 else 0
  let E : ZMod n → Fin n × ℤ → Prop := fun k q =>
    ∃ i, L.level i = k ∧ (L.pt i = q ∨ L.pt (i + 1) = q)
  have dval : ∀ k q, ∀ x : R.Flag S.pts, x.1 = (k, .inl q, true) →
      d k q = if x ∈ K then 1 else 0 := fun k q x hx => by
    simp only [d]
    refine if_congr ⟨?_, fun h => ⟨x, hx, h⟩⟩ rfl rfl
    rintro ⟨y, hy, hyK⟩
    rwa [show x = y from Subtype.ext (hx.trans hy.symm)]
  have hflip : ∀ k q, q ∈ S.pts → d (k + 1) q = d k q + if E (k + 1) q then 1 else 0 := by
    intro k q hq
    rw [dval (k + 1) q (S.flagAt q hq (k + 1) true) rfl, dval k q (S.flagAt q hq k true) rfl]
    have := L.mem_level_succ_iff hK hfr k hq
    change (_ ↔ _) ↔ ¬ E (k + 1) q at this
    split <;> split <;> split <;> first | rfl |
      simp only [*, iff_self, not_true, iff_false, iff_true, not_false_iff] at this
  have hsteps : ∀ k q, q ∈ S.pts → ∀ t : ℕ, (∀ u : ℕ, u < t → ¬ E (k + (u + 1 : ℕ)) q) →
      d (k + (t : ℕ)) q = d k q := by
    intro k q hq t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have := ht t (Nat.lt_succ_self t)
      push_cast at this ⊢
      rw [← add_assoc] at this ⊢
      rw [hflip _ q hq, ih fun u hu => ht u (by omega), if_neg this, add_zero]
  have hEiff : ∀ j k, E k (a (j + 1)) ↔ k = κ j ∨ k = κ (j + 1) := by
    intro j k
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl, e | e⟩ <;> have := L.pt_injective e
      · exact Or.inr (by simp [κ, this])
      · rw [cyc_succ] at this
        exact Or.inl (by simp [κ, add_right_cancel this])
    · rintro (rfl | rfl)
      · exact ⟨cyc m j, rfl, Or.inr (by simp [a, cyc_succ])⟩
      · exact ⟨cyc m (j + 1), rfl, Or.inl rfl⟩
  have halt : ∀ j t : ℕ, d (κ (j + t)) (a (j + t)) = d (κ j) (a j) + (t : ℕ) := fun j t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have h := L.mem_next_iff hK hfr (cyc m (j + t))
      rw [← cyc_succ] at h
      push_cast
      rw [← add_assoc (d _ _), ← ih, ← add_assoc,
        dval _ _ (S.flagAt (a (j + t + 1)) (ha_mem _) (κ (j + t + 1)) true) rfl,
        dval _ _ (S.flagAt (a (j + t)) (ha_mem _) (κ (j + t)) true) rfl, if_congr h rfl rfl]
      rw [ite_not]
      split <;> rfl
  -- one sector of a point is in the piece
  have hone : ∀ j, d (κ (j + 1)) (a (j + 1)) = d (κ j) (a (j + 1)) + 1 := fun j => by
    have h₁ := halt j 1
    rw [h₁, Nat.cast_one]
    congr 1
    rw [dval _ _ (S.flagAt (a j) (ha_mem _) (κ j) true) rfl,
      dval _ _ (S.flagAt (a (j + 1)) (ha_mem _) (κ j) true) rfl]
    refine if_congr ?_ rfl rfl
    rw [← hK.mem₀]
    exact iff_of_eq (congrArg (· ∈ K) (Subtype.ext (by simp [flagAt, changeEnd_val, ha_mate])))
  have hκM : ∀ j, κ (j + M) = κ j := hlev
  have hM2 : ((M : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.2 hM
  have hEper : ∀ j k, E k (a (j + M)) ↔ E k (a j) := by
    intro j k
    obtain ⟨i, hi⟩ : ∃ i, j + M = i + 1 := ⟨j + M - 1, by omega⟩
    have hja : a j = a (i + M + 1) := by
      rw [← ha_per j, hi, show i + M + 1 = i + 1 + M by omega]
    rw [hja, hi, hEiff, hEiff, hκM, show i + M + 1 = i + 1 + M by omega, hκM]
  have hpair : ∀ j k, d k (a j) + d k (a (j + M)) = 1 := by
    intro j k
    have hconst : ∀ t : ℕ, d (κ j + (t : ℕ)) (a j) + d (κ j + (t : ℕ)) (a (j + M)) = 1 := by
      intro t
      induction t with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        conv_lhs => arg 2; rw [← hκM j, halt j M, hM2]
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      | succ t ih =>
        push_cast
        rw [← add_assoc, hflip _ _ (ha_mem _), hflip _ _ (ha_mem _), if_congr (hEper j _) rfl rfl,
          add_add_add_comm, ih, CharTwo.add_self_eq_zero, add_zero]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, κ j + (t : ℕ) = k := ⟨(k - κ j).val, by simp⟩
    exact ht ▸ hconst t
  -- the lower and the upper point of each pair
  let lo : ℕ → Fin n × ℤ := fun i => if S.IsSucc (a i) (a (i + M)) then a i else a (i + M)
  let hi : ℕ → Fin n × ℤ := fun i => if S.IsSucc (a i) (a (i + M)) then a (i + M) else a i
  have hlohi : ∀ i, S.IsSucc (lo i) (hi i) := fun i => by
    by_cases h : S.IsSucc (a i) (a (i + M))
    · simp [lo, hi, h]
    · simpa [lo, hi, h] using (hadj' i).resolve_left h
  have hlo_per : ∀ i, lo (i + M) = lo i := fun i => by
    by_cases h : S.IsSucc (a i) (a (i + M))
    · simp [lo, ha_per, h, h.asymm]
    · simp [lo, ha_per, h, (hadj' i).resolve_left h]
  have hmate : ∀ i, S.mate (κ i) (.inl (lo i)) = .inl (hi (i + 1)) := fun i => by
    have e₁ := ha_mate i
    have e₂ : S.mate (κ i) (.inl (a (i + M))) = .inl (a (i + 1 + M)) := by
      have := ha_mate (i + M)
      rwa [hκM, show i + M + 1 = i + 1 + M by omega] at this
    rcases hadj' i with h | h
    · have := h.mate_succ (ha_mem i) e₁ e₂ (hadj' (i + 1))
      simpa [lo, hi, h, this.asymm] using e₁
    · have := h.mate_succ (ha_mem _) e₂ e₁ (hadj' (i + 1)).symm
      simpa [lo, hi, h.asymm, this] using e₂
  have hlomem : ∀ i, lo i ∈ S.pts := fun i => by
    simp only [lo]; split <;> exact ha_mem _
  have hsame : ∀ i j, i < M → j < M → lo i = lo j → i = j := fun i j hi' hj' e => by
    have key : ∀ u v, u < m + 2 → v < m + 2 → a u = a v → u = v := fun u v hu hv e =>
      cyc_injOn hu hv (L.pt_injective e)
    simp only [lo] at e
    split at e <;> split at e <;> have := key _ _ (by omega) (by omega) e <;> omega
  -- the position relative to the middle of a pair
  let pos : ℕ → Point n → ZMod 2 := fun i p => if R.key (.inl (lo i)) < R.key p then 1 else 0
  have hpos_per : ∀ p, pos M p = pos 0 p := fun p => by
    simp only [pos]; rw [← hlo_per 0, Nat.zero_add]
  let f : ℕ → Point n → ZMod 2 := fun i p => pos i p + pos (i + 1) p
  have htel : ∀ p, ∑ i ∈ range M, f i p = 0 := fun p => by
    have h₁ := sum_range_succ (fun i => pos i p) M
    have h₂ := sum_range_succ' (fun i => pos i p) M
    rw [h₁, hpos_per] at h₂
    simp only [f, sum_add_distrib]
    rw [← add_right_cancel h₂, CharTwo.add_self_eq_zero]
  -- across a chord the position does not change
  have hinv : ∀ i, ∀ p ∈ R.levelPts S.pts (κ i), f i (S.mate (κ i) p) = f i p := by
    intro i
    have hlv := (R.inl_mem_levelPts S.pts (κ i)).2 (hlomem i)
    have hhv : (Sum.inl (hi (i + 1)) : Point n) ∈ R.levelPts S.pts (κ i) :=
      hmate i ▸ S.mate_mem _ _ hlv
    -- the two ends of the chord
    have hends : f i (.inl (hi (i + 1))) = f i (.inl (lo i)) := by
      have hne : (Sum.inl (lo i) : Point n) ≠ .inl (hi (i + 1)) := by
        rw [← hmate i]; exact (S.mate_ne _ _ hlv).symm
      have c := (hlohi (i + 1)).key_lt_iff hlv hne
      simp only [f, pos, if_pos (hlohi (i + 1)).key_lt, lt_irrefl, if_false, zero_add, ← c]
      rcases (R.key_injective.ne hne).lt_or_gt with h | h
      · simp [h, h.not_gt, CharTwo.add_self_eq_zero]
      · simp [h, h.not_gt]
    intro p hp
    by_cases h₁ : p = .inl (lo i)
    · rw [h₁, hmate, hends]
    by_cases h₂ : p = .inl (hi (i + 1))
    · rw [h₂, ← hmate, S.mate_mate _ _ hlv, hmate, hends]
    have h₃ : S.mate (κ i) p ≠ .inl (hi (i + 1)) := fun e => h₁ (by
      have := congrArg (S.mate (κ i)) e
      rwa [S.mate_mate _ _ hp, ← hmate, S.mate_mate _ _ hlv] at this)
    have hs := S.side_mate hlv hp h₁ (by rw [hmate]; exact h₂)
    rw [hmate] at hs
    simp only [f, pos]
    rw [if_congr ((hlohi (i + 1)).key_lt_iff (S.mate_mem _ _ hp) h₃).symm rfl rfl,
      if_congr ((hlohi (i + 1)).key_lt_iff hp h₂).symm rfl rfl]
    simp only [Rim.side] at hs
    revert hs
    by_cases c₁ : R.key (.inl (lo i)) < R.key (S.mate (κ i) p) <;>
      by_cases c₂ : R.key (.inl (hi (i + 1))) < R.key (S.mate (κ i) p) <;>
      by_cases c₃ : R.key (.inl (lo i)) < R.key p <;>
      by_cases c₄ : R.key (.inl (hi (i + 1))) < R.key p <;>
      simp [c₁, c₂, c₃, c₄, CharTwo.add_self_eq_zero]
  -- in each slab the piece meets an even number of points under the chord
  have hT : ∀ i, ∑ q ∈ S.pts, d (κ i) q * f i (.inl q) = 0 := by
    intro i
    let fl : ∀ (k : ZMod n) (q : Fin n × ℤ) (b : Bool), q ∈ S.pts → R.Flag S.pts :=
      fun k q b hq => S.flagAt q hq k b
    have hinside : ∀ q ∈ S.pts, d (κ i) q = 1 →
        ∃ y, S.mate (κ i) (.inl q) = .inl y ∧ d (κ i) y = 1 := by
      intro q hq hd
      rw [dval _ _ (fl (κ i) q true hq) rfl] at hd
      have hqK : fl (κ i) q true hq ∈ K := by
        by_contra h
        rw [if_neg h] at hd
        exact zero_ne_one hd
      have hyK := (hK.mem₀ _).2 hqK
      rcases hy : S.mate (κ i) (.inl q) with y | y
      · refine ⟨y, rfl, ?_⟩
        rw [dval _ _ (S.changeEnd (fl (κ i) q true hq))
          (by simp [fl, flagAt, changeEnd_val, hy]), if_pos hyK]
      · obtain ⟨x₀, hx₀, hx₀'⟩ := S.exists_boundary_flag y.1
        refine absurd hx₀' (hK.interior_of_circle hyK (S.circle_of_pointOf_eq ?_))
        obtain ⟨⟨k, p, b⟩, hp⟩ := x₀
        simp only [Prod.mk.injEq] at hx₀
        obtain ⟨-, rfl, -⟩ := hx₀
        simp [Rim.startPt, pointOf_inr, fl, flagAt, changeEnd, Function.Involutive.toPerm, hy]
    rw [← sum_filter_add_sum_filter_not S.pts fun q => d (κ i) q = 1]
    have hzero : ∀ q ∈ S.pts.filter fun q => ¬ d (κ i) q = 1, d (κ i) q * f i (.inl q) = 0 := by
      intro q hq
      have : d (κ i) q = 0 := by
        have := (mem_filter.1 hq).2
        revert this
        generalize d (κ i) q = z
        revert z
        decide
      rw [this, zero_mul]
    rw [sum_eq_zero hzero, add_zero]
    choose! y hy hy' using hinside
    have hyp : ∀ q ∈ S.pts.filter (fun q => d (κ i) q = 1),
        (Sum.inl q : Point n) ∈ R.levelPts S.pts (κ i) := fun q hq =>
      (R.inl_mem_levelPts S.pts _).2 (mem_filter.1 hq).1
    refine sum_involution (fun q _ => y q) (fun q hq => ?_) (fun q hq _ e => ?_) (fun q hq => ?_)
      fun q hq => ?_
    all_goals obtain ⟨hq₁, hq₂⟩ := mem_filter.1 hq
    · rw [hq₂, hy' q hq₁ hq₂, one_mul, one_mul, ← hy q hq₁ hq₂, hinv i _ (hyp q hq),
        CharTwo.add_self_eq_zero]
    · exact S.mate_ne _ _ (hyp q hq) (by rw [hy q hq₁ hq₂, e])
    · exact mem_filter.2 ⟨(R.inl_mem_levelPts S.pts _).1 (hy q hq₁ hq₂ ▸ S.mate_mem _ _ (hyp q hq)),
        hy' q hq₁ hq₂⟩
    · have hy₁ : y q ∈ S.pts :=
        (R.inl_mem_levelPts S.pts _).1 (hy q hq₁ hq₂ ▸ S.mate_mem _ _ (hyp q hq))
      refine Sum.inl_injective (α := Fin n × ℤ) (β := Fin n × ℤ) ?_
      rw [← hy (y q) hy₁ (hy' q hq₁ hq₂), ← hy q hq₁ hq₂, S.mate_mate _ _ (hyp q hq)]
  -- around the loop they add up to an odd number
  let g : Fin n × ℤ → ZMod 2 := fun q => ∑ i ∈ range M, d (κ i) q * f i (.inl q)
  have hg0 : ∑ q ∈ S.pts, g q = 0 := by
    simp only [g]; rw [sum_comm]; exact sum_eq_zero fun i _ => hT i
  have hoff : ∀ q ∈ S.pts, (∀ j < m + 2, a j ≠ q) → g q = 0 := by
    intro q hq hne
    have hE : ∀ k, ¬ E k q := by
      rintro k ⟨i, -, e | e⟩
      · exact hne i.val i.isLt (by simp only [a, cyc_val, e])
      · exact hne (i + 1).val (i + 1).isLt (by simp only [a, cyc_val, e])
    have hd : ∀ k, d k q = d 0 q := fun k => by
      have := hsteps 0 q hq k.val fun u _ => hE _
      rwa [ZMod.natCast_zmod_val, zero_add] at this
    simp only [g, hd, ← mul_sum, htel, mul_zero]
  have hpairs : ∀ j < M, g (a j) + g (a (j + M)) = 1 := by
    intro j hj
    have e : g (a j) + g (a (j + M)) = g (lo j) + g (hi j) := by
      by_cases h : S.IsSucc (a j) (a (j + M))
      · simp only [lo, hi, if_pos h]
      · simp only [lo, hi, if_neg h]
        exact add_comm _ _
    have hd : ∀ k, d k (lo j) + d k (hi j) = 1 := fun k => by
      rw [← hpair j k]
      by_cases h : S.IsSucc (a j) (a (j + M))
      · simp only [lo, hi, if_pos h]
      · simp only [lo, hi, if_neg h]
        exact add_comm _ _
    have hlv := fun k => (R.inl_mem_levelPts S.pts k).2 (hlomem j)
    let δ : ℕ → ZMod 2 := fun i => if lo i = lo j then 1 else 0
    have hposhi : ∀ i, pos i (.inl (hi j)) = pos i (.inl (lo j)) + δ i := fun i => by
      simp only [pos, δ]
      by_cases he : lo i = lo j
      · simp [he, (hlohi j).key_lt]
      · have hne : (Sum.inl (lo i) : Point n) ≠ .inl (lo j) := fun h => he (Sum.inl_injective h)
        rw [if_neg he, add_zero]
        refine if_congr ⟨fun h => ?_, fun h => h.trans (hlohi j).key_lt⟩ rfl rfl
        rcases (R.key_injective.ne hne).lt_or_gt with c | c
        · exact c
        · exact absurd ⟨c, h⟩ ((hlohi j).not_between ((R.inl_mem_levelPts S.pts 0).2 (hlomem i)))
    have e' : g (lo j) + g (hi j) = ∑ i ∈ range M, d (κ i) (hi j) * (δ i + δ (i + 1)) := by
      rw [← add_zero (∑ i ∈ range M, d (κ i) (hi j) * (δ i + δ (i + 1))), ← htel (.inl (lo j))]
      simp only [g, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [f, hposhi]
      linear_combination (pos i (.inl (lo j)) + pos (i + 1) (.inl (lo j))) * hd (κ i)
    -- the two chords at the pair
    let F : ℕ → ZMod 2 := fun i => d (κ (i + (M - 1))) (hi j) * δ i
    have hδper : ∀ i, δ (i + M) = δ i := fun i => by simp only [δ, hlo_per]
    have hFper : F M = F 0 := by
      simp only [F]
      rw [show M + (M - 1) = 0 + (M - 1) + M by omega, hκM, show δ M = δ 0 by
        rw [← hδper 0, Nat.zero_add]]
    have hshift : ∑ i ∈ range M, F (i + 1) = ∑ i ∈ range M, F i := by
      have h₁ := sum_range_succ F M
      have h₂ := sum_range_succ' F M
      rw [h₁, hFper] at h₂
      exact (add_right_cancel h₂).symm
    have hsingle : ∀ G : ℕ → ZMod 2, ∑ i ∈ range M, G i * δ i = G j := fun G => by
      rw [sum_eq_single_of_mem j (mem_range.2 hj) fun i hi' hij => ?_]
      · simp [δ]
      · simp only [δ, if_neg fun e => hij (hsame i j (mem_range.1 hi') hj e), mul_zero]
    have e₂ : ∑ i ∈ range M, d (κ i) (hi j) * (δ i + δ (i + 1)) =
        d (κ j) (hi j) + d (κ (j + (M - 1))) (hi j) := by
      simp only [mul_add, sum_add_distrib]
      rw [hsingle fun i => d (κ i) (hi j)]
      congr 1
      rw [← hsingle fun i => d (κ (i + (M - 1))) (hi j), ← hshift]
      refine sum_congr rfl fun i _ => ?_
      simp only [F]
      rw [show i + 1 + (M - 1) = i + M by omega, hκM]
    rw [e, e', e₂]
    obtain ⟨i, hi', hκi⟩ : ∃ i, hi j = a (i + 1) ∧ κ i = κ (j + (M - 1)) ∧ κ (i + 1) = κ j := by
      by_cases h : S.IsSucc (a j) (a (j + M))
      · refine ⟨j + (M - 1), ?_, rfl, ?_⟩
        · simp only [hi, h, if_true]; congr 1; omega
        · rw [show j + (M - 1) + 1 = j + M by omega, hκM]
      · refine ⟨j + (M - 1) + M, ?_, hκM _, ?_⟩
        · simp only [hi, h, if_false]
          rw [show j + (M - 1) + M + 1 = j + M + M by omega, ha_per]
        · rw [show j + (M - 1) + M + 1 = j + M + M by omega, hκM, hκM]
    rw [← hκi.1, ← hκi.2, hi', hone]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have hsum : ∑ q ∈ S.pts, g q = ∑ j ∈ range (m + 2), g (a j) := by
    rw [← sum_image (f := g) (g := a) fun i hi' j hj' e =>
      cyc_injOn (mem_range.1 hi') (mem_range.1 hj') (L.pt_injective e)]
    refine (sum_subset ?_ fun q hq hq' => hoff q hq fun j hj e => hq'
      (mem_image.2 ⟨j, mem_range.2 hj, e⟩)).symm
    exact fun q hq => by obtain ⟨j, -, rfl⟩ := mem_image.1 hq; exact ha_mem j
  rw [hsum, hm, two_mul, sum_range_add, ← sum_add_distrib,
    sum_congr rfl fun j hj => (add_comm M j ▸ hpairs j (mem_range.1 hj) :
      g (a j) + g (a (M + j)) = 1)] at hg0
  simp [hM2] at hg0

namespace Path

/-- Two paths lie side by side: chords of the same levels at neighbouring points. -/
structure IsBeside (P Q : S.Path m) : Prop where
  /-- The chords have the same levels. -/
  level_eq : ∀ i, Q.level i = P.level i
  /-- The points are neighbours in their gaps. -/
  adjacent : ∀ i, S.IsSucc (P.pt i) (Q.pt i) ∨ S.IsSucc (Q.pt i) (P.pt i)

namespace IsBeside

variable {P Q : S.Path m}

/-- Side by side is symmetric. -/
theorem symm (h : P.IsBeside Q) : Q.IsBeside P :=
  ⟨fun i => (h.level_eq i).symm, fun i => (h.adjacent i).symm⟩

/-- **The lower points alternate between the two paths.** -/
theorem alternate (h : P.IsBeside Q) (i : Fin (m + 2)) :
    S.IsSucc (P.pt (i + 1)) (Q.pt (i + 1)) ↔ ¬ S.IsSucc (P.pt i) (Q.pt i) := by
  have hQ : S.mate (P.level i) (.inl (Q.pt i)) = .inl (Q.pt (i + 1)) :=
    h.level_eq i ▸ Q.mate_pt i
  refine ⟨fun h₁ h₀ => h₁.asymm (h₀.mate_succ (P.pt_mem i) (P.mate_pt i) hQ (h.adjacent _)),
    fun h₀ => ((h.adjacent i).resolve_left h₀).mate_succ (Q.pt_mem i) hQ (P.mate_pt i)
      (h.adjacent _).symm⟩

/-- **Opposite paths side by side are disjoint.** -/
theorem pt_ne [NeZero n] (hS : S.IsSpherical) (hc : S.IsConnected) (hgap : S.NoGapChord)
    (h : P.IsBeside Q) {σ : Fin n × ℤ → Bool}
    (hσ : ∀ k, ∀ x ∈ S.pts, ∀ y, S.mate k (.inl x) = .inl y → σ y = !σ x) (i₀ : Fin (m + 2))
    (hne : σ (Q.pt i₀) = !σ (P.pt i₀)) : ∀ i j, P.pt i ≠ Q.pt j := by
  classical
  set a : ℕ → Fin n × ℤ := fun i => P.pt (cyc m i) with ha
  set b : ℕ → Fin n × ℤ := fun i => Q.pt (cyc m i) with hb
  set κ : ℕ → ZMod n := fun i => P.level (cyc m i) with hκ
  have ha_mate : ∀ i, S.mate (κ i) (.inl (a i)) = .inl (a (i + 1)) := fun i => by
    simp only [a, cyc_succ]; exact P.mate_pt _
  have hb_mate : ∀ i, S.mate (κ i) (.inl (b i)) = .inl (b (i + 1)) := fun i => by
    simp only [b, κ, cyc_succ, ← h.level_eq]; exact Q.mate_pt _
  have hσa : ∀ i, σ (a (i + 1)) = !σ (a i) := fun i => hσ _ _ (P.pt_mem _) _ (ha_mate i)
  have hσb : ∀ i, σ (b (i + 1)) = !σ (b i) := fun i => hσ _ _ (Q.pt_mem _) _ (hb_mate i)
  have hadj : ∀ i, S.IsSucc (a i) (b i) ∨ S.IsSucc (b i) (a i) := fun i => h.adjacent _
  have halt : ∀ i, S.IsSucc (a (i + 1)) (b (i + 1)) ↔ ¬ S.IsSucc (a i) (b i) := fun i => by
    simp only [a, b, cyc_succ]; exact h.alternate _
  have hper : ∀ i, cyc m (i + (m + 2)) = cyc m i := cyc_add_self
  have hopp : ∀ i, σ (b i) = !σ (a i) := by
    have hmove : ∀ i t, (σ (b (i + t)) = !σ (a (i + t))) ↔ σ (b i) = !σ (a i) := by
      intro i t
      induction t with
      | zero => exact Iff.rfl
      | succ t ih =>
        rw [← ih, ← add_assoc, hσa, hσb]
        cases σ (a (i + t)) <;> cases σ (b (i + t)) <;> simp
    intro i
    have h0 : σ (b i₀.val) = !σ (a i₀.val) := by simpa [a, b, cyc_val] using hne
    have h1 := (hmove i₀.val (i + (m + 2) - i₀.val)).2 h0
    rw [show i₀.val + (i + (m + 2) - i₀.val) = i + (m + 2) by omega] at h1
    simpa [a, b, hper] using h1
  -- the side follows the sign
  have hdir : ∀ i, decide (S.IsSucc (a i) (b i)) = (decide (S.IsSucc (a 0) (b 0)) ^^ σ (a 0) ^^
      σ (a i)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [decide_eq_decide.2 (halt i), decide_not, ih, hσa]
      cases decide (S.IsSucc (a 0) (b 0)) <;> cases σ (a 0) <;> cases σ (a i) <;> rfl
  have hswap : ∀ i j, a j = b i → b j = a i := by
    intro i j e
    have hs : decide (S.IsSucc (a j) (b j)) = !decide (S.IsSucc (a i) (b i)) := by
      rw [hdir j, hdir i, e, hopp i]
      cases decide (S.IsSucc (a 0) (b 0)) <;> cases σ (a 0) <;> cases σ (a i) <;> rfl
    by_cases c : S.IsSucc (a i) (b i)
    · simp only [c, decide_true, Bool.not_true, decide_eq_false_iff_not] at hs
      have := (hadj j).resolve_left hs
      rw [e] at this
      exact this.left_unique c (Q.pt_mem _) (P.pt_mem _)
    · simp only [c, decide_false, Bool.not_false, decide_eq_true_eq] at hs
      rw [e] at hs
      exact hs.right_unique ((hadj i).resolve_left c)
  suffices hmeet : ∀ M, 0 < M → M < m + 2 → ∀ i, a (i + M) ≠ b i by
    intro i j e
    have e' : a i.val = b j.val := by simpa [a, b, cyc_val] using e
    rcases lt_trichotomy j.val i.val with c | c | c
    · exact hmeet (i.val - j.val) (by omega) (by omega) j.val (by rwa [Nat.add_sub_cancel' c.le])
    · rw [c] at e'
      rcases hadj i.val with d | d
      · exact d.ne e'
      · exact d.ne e'.symm
    · refine hmeet (i.val + (m + 2) - j.val) (by omega) (by omega) j.val ?_
      rw [Nat.add_sub_cancel' (by omega)]
      simp only [a, hper]
      exact e'
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM0 hMN i e
  have e' : b (i + M) = a i := hswap _ _ e
  have hModd : Odd M := by
    have hs : ∀ t, σ (a (i + t)) = (σ (a i) ^^ decide (Odd t)) := fun t => by
      induction t with
      | zero => simp
      | succ t ih' =>
        rw [← add_assoc, hσa, ih', decide_eq_decide.2 Nat.odd_add_one, decide_not]
        cases σ (a i) <;> cases decide (Odd t) <;> rfl
    have := hs M
    rw [e, hopp] at this
    by_contra hcon
    simp [hcon] at this
  obtain ⟨r, rfl⟩ := hModd
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- a chord between neighbours
    refine hgap (κ i) (a i) (P.pt_mem _) ?_
    rw [ha_mate, show i + 1 = i + (2 * 0 + 1) from rfl, e]
    rcases hadj i with c | c
    · exact site_eq_inl_iff.2 ⟨(b i).2, by rw [← c.2.1]⟩
    · exact (site_eq_inl_iff.2 ⟨(a i).2, by rw [← c.2.1]⟩).symm
  set M := 2 * r + 1 with hMdef
  have hjunction : κ (i + (M - 1)) ≠ κ i := fun eκ => by
    have h₁ : S.mate (κ i) (.inl (a (i + (M - 1)))) = .inl (b i) := by
      rw [← eκ, ha_mate, show i + (M - 1) + 1 = i + M by omega, e]
    have h₂ := congrArg (S.mate (κ i)) h₁
    rw [S.mate_mate _ _ ((R.inl_mem_levelPts S.pts _).2 (P.pt_mem _)), hb_mate] at h₂
    refine ih (M - 2) (by omega) (by omega) (by omega) (i + 1) ?_
    rw [show i + 1 + (M - 2) = i + (M - 1) by omega]
    exact Sum.inl_injective h₂
  have hin : ∀ u v, u < M → v < M → a (i + u) ≠ b (i + v) := by
    intro u v hu hv euv
    rcases lt_trichotomy u v with c | c | c
    · refine ih (v - u) (by omega) (by omega) (by omega) (i + u) ?_
      rw [show i + u + (v - u) = i + v by omega]
      exact (hswap _ _ euv).symm
    · subst c
      rcases hadj (i + u) with d | d
      · exact d.ne euv
      · exact d.ne euv.symm
    · refine ih (u - v) (by omega) (by omega) (by omega) (i + v) ?_
      rwa [show i + v + (u - v) = i + u by omega]
  have hinj : ∀ u v, u < M → v < M → cyc m (i + u) = cyc m (i + v) → u = v := by
    intro u v hu hv euv
    have h' : (i + u) % (m + 2) = (i + v) % (m + 2) := congrArg Fin.val euv
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' i h') (by omega) (by omega)
  -- the loop
  let m' := 2 * M - 2
  let c : ℕ → Fin n × ℤ := fun s => if s < M then a (i + s) else b (i + (s - M))
  let l : ℕ → ZMod n := fun s => κ (i + if s < M then s else s - M)
  have hc_succ : ∀ s, s < 2 * M → S.mate (l s) (.inl (c s)) =
      .inl (if s + 1 < 2 * M then c (s + 1) else c 0) := by
    intro s hs
    by_cases c₁ : s < M
    · simp only [l, c, if_pos c₁]
      rw [ha_mate, if_pos (by omega : s + 1 < 2 * M)]
      by_cases c₂ : s + 1 < M
      · rw [if_pos c₂, add_assoc]
      · rw [if_neg c₂, show i + s + 1 = i + M by omega, show s + 1 - M = 0 by omega, e, add_zero]
    · simp only [l, c, if_neg c₁]
      rw [hb_mate]
      by_cases c₂ : s + 1 < 2 * M
      · rw [if_pos c₂, if_neg (by omega), show s + 1 - M = s - M + 1 by omega, add_assoc]
      · rw [if_neg c₂, if_pos (by omega), show i + (s - M) + 1 = i + M by omega, e', add_zero]
  have hl_ne : ∀ s, s < 2 * M → l s ≠ if s + 1 < 2 * M then l (s + 1) else l 0 := by
    intro s hs
    have hPne : ∀ u, κ u ≠ κ (u + 1) := fun u => by simp only [κ, cyc_succ]; exact P.level_ne _
    by_cases c₁ : s < M
    · simp only [l, if_pos c₁]
      rw [if_pos (by omega : s + 1 < 2 * M)]
      by_cases c₂ : s + 1 < M
      · rw [if_pos c₂, ← add_assoc]; exact hPne _
      · rw [if_neg c₂, show s + 1 - M = 0 by omega, show s = M - 1 by omega, add_zero]
        exact hjunction
    · simp only [l, if_neg c₁]
      by_cases c₂ : s + 1 < 2 * M
      · rw [if_pos c₂, if_neg (by omega), show s + 1 - M = s - M + 1 by omega, ← add_assoc]
        exact hPne _
      · rw [if_neg c₂, if_pos (by omega), show s - M = M - 1 by omega, add_zero]
        exact hjunction
  have hm' : m' + 2 = 2 * M := by simp only [m']; omega
  have hsucc : ∀ s : Fin (m' + 2), (s + 1).val = if s.val + 1 < 2 * M then s.val + 1 else 0 := by
    intro s
    have := s.isLt
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show s.val + 1 = m' + 2 by omega, Nat.mod_self]
  let L : S.Path m' :=
    { pt := fun s => c s.val
      level := fun s => l s.val
      pt_mem := fun s => by simp only [c]; split <;> [exact P.pt_mem _; exact Q.pt_mem _]
      pt_injective := fun s t est => Fin.ext (by
        have hs' := s.isLt
        have ht' := t.isLt
        simp only [c] at est
        split at est <;> split at est
        · exact hinj _ _ ‹_› ‹_› (P.pt_injective est)
        · exact absurd est (hin _ _ ‹_› (by omega))
        · exact absurd est.symm (hin _ _ ‹_› (by omega))
        · have := hinj _ _ (by omega) (by omega) (Q.pt_injective est)
          omega)
      mate_pt := fun s => by
        rw [hc_succ _ (hm' ▸ s.isLt), hsucc]
        split <;> rfl
      level_ne := fun s => by
        have hs : s.val < 2 * M := lt_of_lt_of_eq s.isLt hm'
        have := hl_ne _ hs
        show l s.val ≠ l (s + 1).val
        rw [hsucc]
        by_cases c₁ : s.val + 1 < 2 * M
        · rwa [if_pos c₁] at this ⊢
        · rwa [if_neg c₁] at this ⊢ }
  have hcyc : ∀ s, (cyc m' s).val = s % (2 * M) := fun s => by simp [cyc, hm']
  have hmod : ∀ s, s % (2 * M) < M ∧ (s + M) % (2 * M) = s % (2 * M) + M ∨
      M ≤ s % (2 * M) ∧ (s + M) % (2 * M) = s % (2 * M) - M := fun s => by
    have hlt : s % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show M < 2 * M by omega)]
    by_cases c : s % (2 * M) < M
    · exact Or.inl ⟨c, Nat.mod_eq_of_lt (by omega)⟩
    · refine Or.inr ⟨by omega, ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine L.false_of_halfTurn hS hc ⟨r, rfl⟩ hm' (fun s => ?_) fun s => ?_
  · show l _ = l _
    rw [hcyc, hcyc]
    rcases hmod s with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩ <;> rw [c₂]
    · simp [l, c₁]
    · simp [l, c₁.not_gt, show s % (2 * M) - M < M by
        have := Nat.mod_lt s (show 0 < 2 * M by omega); omega]
  · show S.IsSucc (c _) (c _) ∨ S.IsSucc (c _) (c _)
    rw [hcyc, hcyc]
    rcases hmod s with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩ <;> rw [c₂]
    · simpa [c, c₁] using hadj (i + s % (2 * M))
    · simpa [c, c₁.not_gt, show s % (2 * M) - M < M by
        have := Nat.mod_lt s (show 0 < 2 * M by omega); omega] using
        (hadj (i + (s % (2 * M) - M))).symm

end IsBeside

end Path

end Sheet

end LowDimensionalTopology.Matching
