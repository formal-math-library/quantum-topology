/-
The two sides of curves of a pattern on the spheres of the cells.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Normal
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Potential
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Sides of curves

A set of curves on the sphere of a cell has two sides, however often the curves cross an edge: a
value mod two at every place that changes exactly at their points and is one value along arcs and
across the edges.  So every other curve lies on one side, and on the curves themselves the value
changes at every step, as a coorientation does.

## Main definitions

* `PatternedComplex.Pattern.IsSideLabel`: the sides of a set of curves.

## Main results

* `PatternedComplex.Pattern.exists_isSideLabel`: they exist.
* `PatternedComplex.Pattern.IsSideLabel.eq_of_sameCurve`: another curve is on one side.
* `PatternedComplex.Pattern.IsSideLabel.add_sign_eq`: on the curves a coorientation is a side.
* `PatternedComplex.Pattern.IsCoorientation.eq_or_eq_not`: a connected surface has two
  coorientations only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

/-- Four terms mod two, present in pairs, cancel. -/
theorem ite_add_eq_zero (v : ZMod 2) {a b c e : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable e] (h : (a ↔ b) ↔ (c ↔ e)) :
    (if a then v else 0) + (if b then v else 0) +
      ((if c then v else 0) + if e then v else 0) = 0 := by
  have key : ∀ (v : ZMod 2) (a b c e : Bool), (a == b) = (c == e) →
      (bif a then v else 0) + (bif b then v else 0) +
        ((bif c then v else 0) + bif e then v else 0) = 0 := by decide
  have := key v (decide a) (decide b) (decide c) (decide e)
    (by rw [Bool.eq_iff_iff]; simpa using h)
  simpa [Bool.cond_decide] using this

namespace Pattern

variable (P : C.Pattern)

/-- A value at every place that changes exactly at the points of `S` and agrees round corners,
along arcs and across edges. -/
structure IsSideLabel (S : Point P.count → Prop) (ℓ : Place P.count → ZMod 2) : Prop where
  /-- The side changes at a point of the set. -/
  cross : ∀ q, S q → ℓ q.place = ℓ (P.gapBefore q) + 1
  /-- The side is kept at other points. -/
  pass : ∀ q, ¬ S q → ℓ q.place = ℓ (P.gapBefore q)
  /-- The side is kept round a corner. -/
  corner : ∀ d, ℓ ⟨C.next d, 0⟩ = ℓ ⟨d, Fin.last _⟩
  /-- An arc has one side along it. -/
  arc : ∀ q, ℓ (P.arc q).place = ℓ (P.gapBefore q)
  /-- An edge has one side seen from both regions. -/
  flip : ∀ q, ℓ (P.gapBefore (P.flipPoint q)) = ℓ q.place
  /-- The first gap of an edge is the last one seen from the other end. -/
  flip_tail : ∀ d, ℓ ⟨C.flip d, Fin.last _⟩ = ℓ ⟨d, 0⟩

variable {P}

open Classical in
/-- Values that change at the points by given amounts and are kept round corners are told along a
rim by the amounts before. -/
theorem apply_rimPlace_of_step {ℓ : Place P.count → ZMod 2} {ind : Point P.count → ZMod 2}
    (hstep : ∀ q, ℓ q.place = ℓ (P.gapBefore q) + ind q)
    (hcorner : ∀ d, ℓ ⟨C.next d, 0⟩ = ℓ ⟨d, Fin.last _⟩) (d : Fin C.size) (n : ℕ)
    (hn : n < rimLength P.count d) : ℓ (rimPlace P.count d n) =
      ℓ ⟨d, 0⟩ + ∑ r : Point P.count with C.SameRegion d r.1 ∧ rimPos d r ≤ n, ind r := by
  revert hn
  induction n with
  | zero =>
    intro _
    rw [Finset.filter_false_of_mem fun r _ h => by simp [rimPos] at h, Finset.sum_empty,
      add_zero]
    rfl
  | succ n ih =>
    intro hn
    have hx := ih (by omega)
    have hsucc : rimPlace P.count d (n + 1) = succPlace P.count (rimPlace P.count d n) :=
      iterate_succ_apply' _ _ _
    have hreg : C.SameRegion d (rimPlace P.count d n).1 :=
      sameRegion_iterate_succPlace (⟨d, 0⟩ : Place P.count) n
    have hplace : ∀ r : Point P.count, C.SameRegion d r.1 → rimPos d r = n + 1 →
        r.place = succPlace P.count (rimPlace P.count d n) := fun r hr e => by
      rw [← hsucc, ← e, rimPlace_rimPos hr]
    rw [hsucc]
    generalize hxdef : rimPlace P.count d n = x at hx hsucc hreg hplace ⊢
    by_cases hlt : x.2.1 < P.count x.1
    · let q : Point P.count := ⟨x.1, ⟨x.2.1, hlt⟩⟩
      have hq' : succPlace P.count x = q.place := by rw [succPlace, dif_pos hlt]; rfl
      have hqx : P.gapBefore q = x := Place.ext_val rfl rfl
      have hpos : rimPos d q = n + 1 := rimPlace_injOn d (rimPos_lt (p := q) hreg) hn (by
        rw [rimPlace_rimPos (p := q) hreg, hsucc, hq'])
      have hset : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n + 1} : Finset (Point P.count)) =
          insert q ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n} : Finset (Point P.count)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hr, hle⟩
          rcases Nat.lt_or_eq_of_le hle with h | h
          · exact Or.inr ⟨hr, by omega⟩
          · exact Or.inl (place_injective ((hplace r hr h).trans hq'))
        · rintro (rfl | ⟨hr, hle⟩)
          · exact ⟨hreg, hpos.le⟩
          · exact ⟨hr, by omega⟩
      rw [hset, Finset.sum_insert (by simp [hpos]), hq', hstep, hqx, hx]
      abel
    · have hset : ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n + 1} : Finset (Point P.count)) =
          ({r | C.SameRegion d r.1 ∧ rimPos d r ≤ n} : Finset (Point P.count)) := by
        refine Finset.filter_congr fun r _ => ⟨fun ⟨hr, hle⟩ => ⟨hr, ?_⟩,
          fun ⟨hr, hle⟩ => ⟨hr, by omega⟩⟩
        rcases Nat.lt_or_eq_of_le hle with h | h
        · omega
        · have he := congrArg (fun y : Place P.count => y.2.1) (hplace r hr h)
          rw [succPlace, dif_neg hlt] at he
          simp [Point.place] at he
      have hx' : x = ⟨x.1, Fin.last _⟩ := Place.ext_val rfl (by
        have := x.2.2
        simp only [Fin.val_last]
        omega)
      rw [hset, succPlace, dif_neg hlt, hcorner, ← hx', hx]

open Classical in
/-- A labelling that counts points along rims changes nowhere along an arc. -/
private theorem label_arc {ind : Point P.count → ZMod 2} (hia : ∀ q, ind (P.arc q) = ind q)
    {ℓ : Place P.count → ZMod 2} {s : Fin C.size → ZMod 2}
    (hrim : ∀ d n, n < rimLength P.count d → ℓ (rimPlace P.count d n) =
      s d + ∑ r : Point P.count with C.SameRegion d r.1 ∧ rimPos d r ≤ n, ind r)
    (q : Point P.count) : ℓ (P.arc q).place = ℓ (P.gapBefore q) := by
  set d := q.1 with hd
  have hq : C.SameRegion d q.1 := Perm.SameCycle.refl _ _
  have ha : C.SameRegion d (P.arc q).1 := hq.trans (P.sameRegion_arc q)
  have hposq : rimPos d q = q.2.1 + 1 := by
    simp only [rimPos, dartDist_self, rimOffset_zero, zero_add, d]
  have hbefore : P.gapBefore q = rimPlace P.count d q.2.1 := by
    have := rimPlace_offset_add (count := P.count) d 0 q.2.1 q.2.2.le
    rw [rimOffset_zero, zero_add] at this
    rw [this]
    exact Place.ext_val rfl rfl
  have hinj : ∀ {x y : Point P.count}, C.SameRegion d x.1 → C.SameRegion d y.1 →
      rimPos d x = rimPos d y → x = y := fun hx hy e => place_injective (by
    rw [← rimPlace_rimPos hx, ← rimPlace_rimPos hy, e])
  have hne : rimPos d q ≠ rimPos d (P.arc q) := fun e => P.arc_ne q (hinj hq ha e).symm
  have hlq := rimPos_lt (count := P.count) hq
  rw [← rimPlace_rimPos ha, hbefore, hrim d _ (rimPos_lt ha), hrim d _ (by omega), add_right_inj]
  -- outside both stretches the points pair off along their arcs
  set f : Point P.count → ZMod 2 := fun r =>
    (if rimPos d r ≤ rimPos d (P.arc q) then ind r else 0) +
      if rimPos d r ≤ q.2.1 then ind r else 0
  have hzero : ∑ r : Point P.count with C.SameRegion d r.1, f r = 0 := by
    refine Finset.sum_involution (fun r _ => P.arc r) (fun r hr => ?_)
      (fun r _ _ => P.arc_ne r) (fun r hr => ?_) fun r _ => P.arc_arc r
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have har : C.SameRegion d (P.arc r).1 := hr.trans (P.sameRegion_arc r)
      simp only [f, hia]
      refine ite_add_eq_zero _ ?_
      rcases eq_or_ne r q with rfl | hrq
      · omega
      rcases eq_or_ne r (P.arc q) with rfl | hra
      · rw [P.arc_arc]
        omega
      have e₁ : rimPos d r ≠ rimPos d q := fun e => hrq (hinj hr hq e)
      have e₂ : rimPos d r ≠ rimPos d (P.arc q) := fun e => hra (hinj hr ha e)
      have e₃ : rimPos d (P.arc r) ≠ rimPos d q := fun e => hra (by
        rw [← hinj har hq e, P.arc_arc])
      have e₄ : rimPos d (P.arc r) ≠ rimPos d (P.arc q) := fun e => hrq
        (P.arc.injective (hinj har ha e))
      have h₁ : Between q.place (P.arc q).place r.place →
          Between q.place (P.arc q).place (P.arc r).place := P.between_arc q r
      have h₂ : Between q.place (P.arc q).place (P.arc r).place →
          Between q.place (P.arc q).place r.place := fun h => by
        simpa [P.arc_arc] using P.between_arc q (P.arc r) h
      rw [between_place_iff hq ha hr, between_place_iff hq ha har] at h₁ h₂
      omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.trans (P.sameRegion_arc r)
  rw [← CharTwo.add_eq_zero, ← hzero, Finset.sum_add_distrib]
  congr 1 <;>
    exact (Finset.sum_filter (fun r => rimPos d r ≤ _) ind ▸ by rw [Finset.filter_filter])

open scoped Classical in
/-- **Curves on the spheres of the cells have two sides.** -/
theorem exists_isSideLabel (hC : C.IsSpherical) {S : Point P.count → Prop}
    (harc : ∀ q, S (P.arc q) ↔ S q) (hflip : ∀ q, S (P.flipPoint q) ↔ S q) :
    ∃ ℓ, P.IsSideLabel S ℓ := by
  let ind : Point P.count → ZMod 2 := fun q => if S q then 1 else 0
  have hia : ∀ q, ind (P.arc q) = ind q := fun q => if_congr (harc q) rfl rfl
  have hif : ∀ q, ind (P.flipPoint q) = ind q := fun q => if_congr (hflip q) rfl rfl
  let z : Fin C.size → ZMod 2 := fun d => ∑ i, ind ⟨d, i⟩
  have hzf : ∀ d, z (C.flip d) = -z d := fun d => by
    rw [CharTwo.neg_eq]
    refine Fintype.sum_equiv ((finCongr (P.count_flip d)).trans Fin.revPerm) _ _ fun i => ?_
    rw [← hif ⟨C.flip d, i⟩]
    refine congrArg ind (Point.ext_val ((P.fst_flipPoint _).trans (C.flip_flip d)) ?_)
    rw [val_flipPoint]
    have := i.2
    have := P.count_flip d
    simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev]
    omega
  have hzr : ∀ d, ∑ e with C.SameRegion d e, z e = 0 := fun d => by
    have h : ∑ q : Point P.count with C.SameRegion d q.1, ind q = 0 :=
      Finset.sum_involution (fun q _ => P.arc q)
        (fun q _ => by rw [hia, CharTwo.add_self_eq_zero])
        (fun q _ _ => P.arc_ne q)
        (fun q hq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq.trans (P.sameRegion_arc q))
        fun q _ => P.arc_arc q
    refine Eq.trans ?_ h
    rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rfl
    · exact Finset.sum_const_zero.symm
  obtain ⟨s, hs₁, hs₂⟩ := hC.exists_cellPotential hzf hzr
  let ℓ : Place P.count → ZMod 2 := fun x =>
    s x.1 + ∑ i : Fin (P.count x.1) with i.1 < x.2.1, ind ⟨x.1, i⟩
  have hstep : ∀ q, ℓ q.place = ℓ (P.gapBefore q) + ind q := fun q => by
    show s q.1 + _ = s q.1 + _ + _
    rw [add_assoc]
    refine congrArg (s q.1 + ·) ?_
    show ∑ i : Fin (P.count q.1) with i.1 < q.2.1 + 1, ind ⟨q.1, i⟩ =
      (∑ i : Fin (P.count q.1) with i.1 < q.2.1, ind ⟨q.1, i⟩) + ind q
    rw [show ({i | i.1 < q.2.1 + 1} : Finset (Fin (P.count q.1))) =
      insert q.2 ({i | i.1 < q.2.1} : Finset (Fin (P.count q.1))) by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega, Finset.sum_insert (by simp), add_comm]
  have hlast : ∀ d, ℓ ⟨d, Fin.last _⟩ = s d + z d := fun d =>
    congrArg (s d + ·) (Finset.sum_congr
      (Finset.filter_true_of_mem fun i _ => by simp) fun _ _ => rfl)
  have hfirst : ∀ d, ℓ ⟨d, 0⟩ = s d := fun d => by simp [ℓ]
  have hcorner : ∀ d, ℓ ⟨C.next d, 0⟩ = ℓ ⟨d, Fin.last _⟩ := fun d => by
    rw [hfirst, hlast, next_apply, hs₁, hs₂]
  -- the side of a place by the points before it on its rim
  have hrim : ∀ d n, n < rimLength P.count d → ℓ (rimPlace P.count d n) =
      s d + ∑ r : Point P.count with C.SameRegion d r.1 ∧ rimPos d r ≤ n, ind r :=
    fun d n hn => (apply_rimPlace_of_step hstep hcorner d n hn).trans (by rw [hfirst])
  refine ⟨ℓ, ⟨fun q hq => by simp [hstep, ind, hq], fun q hq => by simp [hstep, ind, hq],
    hcorner, fun q => ?_, fun q => ?_,
    fun d => by rw [hlast, hfirst, hs₂, hzf]; abel⟩⟩
  · exact label_arc hia hrim q
  · show ℓ (P.gapBefore (P.flipPoint q)) = ℓ q.place
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (P.count q.1)))
      (fun i => i.1 < q.2.1 + 1) fun i => ind ⟨q.1, i⟩
    have hrev : ∑ i : Fin (P.count (P.flipPoint q).1) with i.1 < (P.flipPoint q).2.1,
        ind ⟨(P.flipPoint q).1, i⟩ =
          ∑ i : Fin (P.count q.1) with ¬ i.1 < q.2.1 + 1, ind ⟨q.1, i⟩ := by
      have hc : P.count (P.flipPoint q).1 = P.count q.1 := by rw [fst_flipPoint, P.count_flip]
      refine Finset.sum_equiv ((finCongr hc).trans Fin.revPerm) (fun i => ?_) fun i _ => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
          Fin.revPerm_apply, finCongr_apply, Fin.val_cast, Fin.val_rev, val_flipPoint]
        have := i.2
        have := q.2.2
        omega
      · rw [← hif ⟨(P.flipPoint q).1, i⟩]
        refine congrArg ind (Point.ext_val ((P.fst_flipPoint _).trans ?_) ?_)
        · show C.flip (P.flipPoint q).1 = q.1
          rw [fst_flipPoint, C.flip_flip]
        · rw [val_flipPoint]
          have := i.2
          simp only [Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.val_cast,
            Fin.val_rev]
          omega
    show s (P.flipPoint q).1 + _ = s q.1 + _
    have hlt : (P.gapBefore (P.flipPoint q)).2.1 = (P.flipPoint q).2.1 := rfl
    show s (P.flipPoint q).1 + ∑ i : Fin (P.count (P.flipPoint q).1) with i.1 <
      (P.flipPoint q).2.1, ind ⟨(P.flipPoint q).1, i⟩ = s q.1 +
        ∑ i : Fin (P.count q.1) with i.1 < q.2.1 + 1, ind ⟨q.1, i⟩
    rw [hrev, fst_flipPoint, hs₂]
    show s q.1 + z q.1 + _ = _
    rw [show z q.1 = _ from hsplit.symm, ← add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

namespace IsSideLabel

variable {S : Point P.count → Prop} {ℓ : Place P.count → ZMod 2}

/-- A point off the curves sees one side at both ends of its arc and from both regions. -/
theorem eq_step (h : P.IsSideLabel S ℓ) {q : Point P.count} (hq : ¬ S q)
    (hf : ¬ S (P.flipPoint q)) :
    ℓ (P.arc q).place = ℓ q.place ∧ ℓ (P.flipPoint q).place = ℓ q.place :=
  ⟨(h.arc q).trans (h.pass q hq).symm, (h.pass _ hf).trans (h.flip q)⟩

/-- **Another curve lies on one side.** -/
theorem eq_of_sameCurve (h : P.IsSideLabel S ℓ)
    (harc : ∀ q, S (P.arc q) ↔ S q) (hflip : ∀ q, S (P.flipPoint q) ↔ S q)
    {p q : Point P.count} (hp : ¬ S p) (hpq : P.SameCurve p q) : ℓ q.place = ℓ p.place := by
  classical
  have := circleSetoid_le (r := Setoid.ker fun x : Point P.count =>
      if S x then none else some (ℓ x.place)) (α := P.arc) (τ := P.flipPoint)
    (fun x => ?_) (fun x => ?_) hpq
  · simp only [Setoid.ker_def, if_neg hp] at this
    split_ifs at this with hq
    exact (Option.some.inj this).symm
  · show (if S x then none else some _) = if S (P.arc x) then none else some _
    by_cases hx : S x
    · rw [if_pos hx, if_pos ((harc x).2 hx)]
    · rw [if_neg hx, if_neg fun e => hx ((harc x).1 e),
        (h.eq_step hx fun e => hx ((hflip x).1 e)).1]
  · show (if S x then none else some _) = if S (P.flipPoint x) then none else some _
    by_cases hx : S x
    · rw [if_pos hx, if_pos ((hflip x).2 hx)]
    · rw [if_neg hx, if_neg fun e => hx ((hflip x).1 e),
        (h.eq_step hx fun e => hx ((hflip x).1 e)).2]

/-- The darts at a tail start on one side. -/
theorem tail (h : P.IsSideLabel S ℓ) (d : Fin C.size) : ℓ ⟨C.rot d, 0⟩ = ℓ ⟨d, 0⟩ := by
  rw [← h.flip_tail d, ← h.corner (C.flip d), next_flip]

open Classical in
/-- **The side along a rim** by the points of the curves before. -/
theorem apply_rimPlace (h : P.IsSideLabel S ℓ) (d : Fin C.size) {n : ℕ}
    (hn : n < rimLength P.count d) : ℓ (rimPlace P.count d n) = ℓ ⟨d, 0⟩ +
      ({r : Point P.count | C.SameRegion d r.1 ∧ rimPos d r ≤ n ∧ S r} : Finset _).card := by
  rw [apply_rimPlace_of_step (ind := fun q => if S q then 1 else 0) (fun q => ?_) h.corner d n hn,
    Finset.sum_boole, Finset.filter_filter]
  · simp only [and_assoc]
  · by_cases hq : S q
    · rw [h.cross q hq, if_pos hq]
    · rw [h.pass q hq, if_neg hq, add_zero]

/-- On the curves the side alternates with a coorientation: their sum is kept. -/
theorem add_sign_eq (h : P.IsSideLabel S ℓ)
    (harc : ∀ q, S (P.arc q) ↔ S q) (hflip : ∀ q, S (P.flipPoint q) ↔ S q)
    {σ : Point P.count → Bool} (hσ : P.IsCoorientation σ) {p q : Point P.count} (hp : S p)
    (hpq : P.SameCurve p q) :
    ℓ q.place + (if σ q then 1 else 0) = ℓ p.place + if σ p then 1 else 0 := by
  classical
  let g : Point P.count → ZMod 2 := fun x => ℓ x.place + if σ x then 1 else 0
  have hodd : ∀ b : Bool, (if !b then (1 : ZMod 2) else 0) = (if b then 1 else 0) + 1 := by decide
  have := circleSetoid_le (r := Setoid.ker fun x : Point P.count =>
      if S x then some (g x) else none) (α := P.arc) (τ := P.flipPoint)
    (fun x => ?_) (fun x => ?_) hpq
  · simp only [Setoid.ker_def, if_pos hp] at this
    split_ifs at this with hq
    exact (Option.some.inj this).symm
  · show (if S x then some (g x) else none) = if S (P.arc x) then some _ else none
    by_cases hx : S x
    · rw [if_pos hx, if_pos ((harc x).2 hx)]
      have e := h.cross x hx
      have e' := h.cross _ ((harc x).2 hx)
      simp only [g, hσ.arc, hodd, h.arc, e, Option.some.injEq]
      abel
    · rw [if_neg hx, if_neg fun e => hx ((harc x).1 e)]
  · show (if S x then some (g x) else none) = if S (P.flipPoint x) then some _ else none
    by_cases hx : S x
    · rw [if_pos hx, if_pos ((hflip x).2 hx)]
      simp only [g, hσ.flip, hodd, h.cross _ ((hflip x).2 hx), h.flip, h.cross x hx,
        Option.some.injEq]
      generalize ℓ (P.gapBefore x) = u
      generalize (if σ x = true then (1 : ZMod 2) else 0) = w
      revert u w
      decide
    · rw [if_neg hx, if_neg fun e => hx ((hflip x).1 e)]

end IsSideLabel

/-- **A connected surface has two coorientations only.** -/
theorem IsCoorientation.eq_or_eq_not {P : C.Pattern} {s t : Point P.count → Bool}
    (hs : P.IsCoorientation s) (ht : P.IsCoorientation t) (hc : P.IsConnected) :
    t = s ∨ t = fun p => !s p := by
  have key : ∀ p q, (t p = s p ↔ t q = s q) := fun p q => by
    induction hc p q with
    | rel p q hpq =>
      rcases hpq with rfl | rfl | rfl
      · simp [hs.arc, ht.arc]
      · simp [hs.flip, ht.flip]
      · by_cases hk : C.kind p.1 = .glued
        · simp [hs.glue p hk, ht.glue p hk]
        · rw [P.gluePoint_eq_self hk]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  by_cases h : ∃ p, t p = s p
  · obtain ⟨p, hp⟩ := h
    exact .inl (funext fun q => (key p q).1 hp)
  · exact .inr (funext fun q => Bool.eq_not_iff.2 fun e => h ⟨q, e⟩)

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
