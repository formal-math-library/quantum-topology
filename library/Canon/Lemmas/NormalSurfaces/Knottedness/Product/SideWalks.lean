/-
Walks in product parts that stay in the sides or in the ends.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.WalkValues

/-!
# Walks in the sides and in the ends of a product part

A path of a product part that crosses no rim at a lake stays in the sides or stays in the ends. A
null closed walk that stays in the ends is trivial, and so is one in the sides that crosses the
marks at most three times round a long circle.

## Main definitions

* `PatternedComplex.IsLongCircle`: four marks, or no power null in the complex.
* `IsProductPart.IsSideDart`, `IsProductPart.IsRimDart`.

## Main results

* `IsProductPart.path_type`, `IsProductPart.isTrivialWalk_sides`,
  `IsProductPart.isTrivialWalk_ends`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable (C : PatternedComplex)

/-- The circle of `w` round the boundary has four marks, or no power of it is null in the
complex. -/
def IsLongCircle (w : Fin C.size) : Prop :=
  (∃ S : Finset (Fin C.size), 4 ≤ S.card ∧
    ∀ u ∈ S, C.mark u = true ∧ C.boundaryNext.SameCycle w u) ∨
  ∀ r : ℤ, (C.boundaryNext ^ r) w = w →
    linePotential (fun j : ℤ => C.crossing C.piCochain.corner ((C.boundaryNext ^ j) w)) r = 1 →
      r = 0

variable {C}

/-- A list avoids a property or has a first member with it. -/
theorem forall_not_or_exists_first {β : Type*} (p : β → Prop) (l : List β) :
    (∀ e ∈ l, ¬ p e) ∨ ∃ l₁ f l₂, l = l₁ ++ f :: l₂ ∧ (∀ e ∈ l₁, ¬ p e) ∧ p f := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    by_cases ha : p a
    · exact .inr ⟨[], a, l, rfl, by simp, ha⟩
    rcases ih with h | ⟨l₁, f, l₂, rfl, h₁, hf⟩
    · exact .inl (List.forall_mem_cons.2 ⟨ha, h⟩)
    · exact .inr ⟨a :: l₁, f, l₂, rfl, List.forall_mem_cons.2 ⟨ha, h₁⟩, hf⟩

/-- A null walk stays null when it is rotated. -/
theorem piValue_rotate {l : List (Fin C.size)} (h : C.piValue l = 1) (n : ℕ) :
    C.piValue (l.rotate n) = 1 := by
  rw [piValue, walkValue, List.map_rotate]
  exact List.prod_rotate_eq_one_of_prod_eq_one h n

namespace StripPath

variable {w : Fin C.size} {p q : ℤ}

/-- The first crossing of a walk in the strip. -/
theorem cons_cases {d : Fin C.size} {m : List (Fin C.size)} (h : C.StripPath w p (d :: m) q) :
    d = (C.boundaryNext ^ p) w ∧ C.StripPath w (p + 1) m q ∨
      d = C.boundaryMate ((C.boundaryNext ^ (p - 1)) w) ∧ C.StripPath w (p - 1) m q := by
  cases h with
  | on h => exact .inl ⟨rfl, h⟩
  | back h => exact .inr ⟨rfl, h⟩

/-- A walk in the strip in two parts. -/
theorem exists_split {m m' : List (Fin C.size)} (h : C.StripPath w p (m ++ m') q) :
    ∃ o, C.StripPath w p m o ∧ C.StripPath w o m' q := by
  induction m generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons d m ih =>
    rw [List.cons_append] at h
    rcases h.cons_cases with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> obtain ⟨o, ho, ho'⟩ := ih h'
    · exact ⟨o, .on ho, ho'⟩
    · exact ⟨o, .back ho, ho'⟩

end StripPath

namespace IsProductPart

variable {vert : Finset (Fin C.size)} {top : Fin C.size → Bool}
  (h : C.IsProductPart vert top) {v w : Fin C.size}

include h

omit h in
/-- The dart is in a side of the part. -/
def IsSideDart (_ : C.IsProductPart vert top) (d : Fin C.size) : Prop :=
  d ∈ vert ∨ C.next.symm d ∈ vert

omit h in
/-- The dart is a rim at a lake, crossed between a side and an end. -/
def IsRimDart (_ : C.IsProductPart vert top) (d : Fin C.size) : Prop :=
  ∃ v ∈ vert, C.kind v = .lake ∧ (d = C.next v ∨ d = C.endRim v)

/-- An end is no side. -/
theorem not_isSideDart_endRim (hv : v ∈ vert) : ¬ h.IsSideDart (C.endRim v) :=
  fun e => e.elim (h.endRim_not_mem v hv) (h.not_endRim_eq_next hv)

omit h in
/-- The rim of a side is in the side. -/
theorem isSideDart_next (h : C.IsProductPart vert top) (hv : v ∈ vert) :
    h.IsSideDart (C.next v) :=
  .inr (by rwa [Equiv.symm_apply_apply])

/-- A region of the part is a side or an end. -/
theorem isSideDart_iff_of_sameRegion {x y : Fin C.size} (hx : h.dartSet x)
    (hs : C.SameRegion x y) : h.dartSet y ∧ (h.IsSideDart x ↔ h.IsSideDart y) := by
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  clear hs
  induction n with
  | zero => exact ⟨hx, Iff.rfl⟩
  | succ n ih =>
    obtain ⟨hd, hiff⟩ := ih
    rw [pow_succ', Perm.mul_apply]
    refine ⟨h.dartSet_next hd, hiff.trans ?_⟩
    generalize (C.next ^ n) x = u at hd
    rcases hd with hu | ⟨v, hv, rfl | rfl⟩
    · exact iff_of_true (.inl hu) (isSideDart_next h hu)
    · exact iff_of_true (isSideDart_next h hv) (.inl (h.opposite_mem v hv))
    · rw [h.next_endRim hv]
      exact iff_of_false (h.not_isSideDart_endRim hv) (h.not_isSideDart_endRim (h.endNext_mem hv))

/-- A crossing leaves a side for an end exactly at a rim at a lake. -/
theorem isSideDart_boundaryMate {d : Fin C.size} (hd : h.dartSet d) (hk : C.kind d = .lake) :
    (h.IsSideDart (C.boundaryMate d) ↔ h.IsSideDart d) ↔ ¬ h.IsRimDart d := by
  rcases hd with hu | ⟨v, hv, rfl | rfl⟩
  · refine iff_of_true (iff_of_true (.inl (h.boundaryMate_mem hu)) (.inl hu)) ?_
    rintro ⟨v, hv, -, rfl | rfl⟩
    · exact h.next_not_mem v hv hu
    · exact h.endRim_not_mem v hv hu
  · have hg : C.kind v = .lake := by
      rwa [← show C.kind (C.next v) = C.kind v from C.kind_next v]
    rw [h.boundaryMate_next hv (by simp [hg])]
    exact iff_of_false (fun e => h.not_isSideDart_endRim hv (e.2 (isSideDart_next h hv)))
      (fun e => e ⟨v, hv, hg, .inl rfl⟩)
  · by_cases hg : C.kind v = .glued
    · rw [h.boundaryMate_endRim_of_glued hv hg]
      refine iff_of_true (iff_of_false (h.not_isSideDart_endRim (h.endPartner_mem hv))
        (h.not_isSideDart_endRim hv)) ?_
      rintro ⟨u, hu, hlake, e | e⟩
      · have := isSideDart_next h hu
        rw [← e] at this
        exact h.not_isSideDart_endRim hv this
      · rw [← C.endRim.injective e, hg] at hlake
        cases hlake
    · rw [h.boundaryMate_endRim_of_lake hv hg]
      exact iff_of_false (fun e => h.not_isSideDart_endRim hv (e.1 (isSideDart_next h hv)))
        (fun e => e ⟨v, hv, h.kind_eq_lake hv hg, .inr rfl⟩)

/-- A rim at a lake is marked. -/
theorem mark_of_isRimDart {d : Fin C.size} (hd : h.IsRimDart d) : C.mark d = true := by
  obtain ⟨v, hv, hk, rfl | rfl⟩ := hd
  · rw [h.mark_next v hv, hk]; rfl
  · rw [h.mark_endRim hv, hk]; rfl

/-- A path without rims at lakes stays in the sides or stays in the ends. -/
theorem path_type {x y : Fin C.size} {l : List (Fin C.size)} (hx : h.dartSet x)
    (hp : C.IsPath x l y) (hk : ∀ d ∈ l, C.kind d = .lake) (hl : ∀ d ∈ l, ¬ h.IsRimDart d) :
    h.dartSet y ∧ (h.IsSideDart x ↔ h.IsSideDart y) ∧
      (h.IsSideDart x → ∀ d ∈ l, d ∈ vert) ∧
      (¬ h.IsSideDart x → ∀ d ∈ l, ∃ u ∈ vert, C.kind u = .glued ∧ d = C.endRim u) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨hy, hiff⟩ := h.isSideDart_iff_of_sameRegion hx hp
    exact ⟨hy, hiff, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨hxd, hp⟩ := hp
    obtain ⟨hd, hiff⟩ := h.isSideDart_iff_of_sameRegion hx hxd
    have hmate := (h.isSideDart_boundaryMate hd (hk d List.mem_cons_self)).2
      (hl d List.mem_cons_self)
    obtain ⟨hy, hiff', hside, hend⟩ := ih (h.dartSet_boundaryMate hd) hp
      (fun e he => hk e (List.mem_cons_of_mem _ he)) fun e he => hl e (List.mem_cons_of_mem _ he)
    refine ⟨hy, hiff.trans (hmate.symm.trans hiff'), fun hsx => ?_, fun hsx => ?_⟩
    · refine List.forall_mem_cons.2 ⟨?_, hside (hmate.2 (hiff.1 hsx))⟩
      rcases hd with hu | ⟨v, hv, rfl | rfl⟩
      · exact hu
      · refine absurd ⟨v, hv, ?_, .inl rfl⟩ (hl _ List.mem_cons_self)
        rw [← show C.kind (C.next v) = C.kind v from C.kind_next v, hk _ List.mem_cons_self]
      · exact absurd (hiff.1 hsx) (h.not_isSideDart_endRim hv)
    · refine List.forall_mem_cons.2 ⟨?_, hend fun e => hsx (hiff.2 (hmate.1 e))⟩
      rcases hd with hu | ⟨v, hv, rfl | rfl⟩
      · exact absurd (hiff.2 (.inl hu)) hsx
      · exact absurd (hiff.2 (isSideDart_next h hv)) hsx
      · refine ⟨v, hv, ?_, rfl⟩
        by_contra hg
        exact hl _ List.mem_cons_self ⟨v, hv, h.kind_eq_lake hv hg, .inr rfl⟩

/-- Round the boundary no side comes back turned round. -/
theorem zpow_ne_opposite (hv : v ∈ vert) (hk : C.kind v = .lake) (r : ℤ) :
    (C.boundaryNext ^ r) v ≠ C.opposite v := by
  have key : ∀ (n : ℕ) (u : Fin C.size), u ∈ vert → C.kind u = .lake →
      (C.boundaryNext ^ n) u ≠ C.opposite u := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu hk e
      rcases n with _ | _ | n
      · exact h.next_next_ne u hu e.symm
      · rw [pow_one, boundaryNext_apply] at e
        exact boundaryMate_ne (by simp [hk]) (C.opposite.injective e)
      · obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hu hk
        refine ih n (by omega) _ hn hnk (C.boundaryNext.injective ?_)
        rw [← Perm.mul_apply, ← pow_succ', ← Perm.mul_apply, ← pow_succ, e,
          h.opposite_boundaryNext hu, boundaryNext_apply, boundaryMate_boundaryMate]
  rcases r with n | n
  · exact key n v hv hk
  · intro e
    have hu := h.opposite_mem v hv
    refine key (n + 1) _ hu ((C.kind_opposite v).trans hk) ?_
    rw [h.opposite_opposite v hv, ← e, zpow_negSucc, ← Perm.mul_apply, mul_inv_cancel,
      Perm.one_apply]

/-- A side round the boundary in the region of the first one has its dart. -/
theorem eq_of_sameRegion_zpow (hv : v ∈ vert) (hk : C.kind v = .lake) {r : ℤ}
    (hs : C.SameRegion v ((C.boundaryNext ^ r) v)) : (C.boundaryNext ^ r) v = v :=
  (h.eq_or_eq_opposite_of_sameRegion hv (h.zpow_lake hv hk r).1 hs).resolve_right
    (h.zpow_ne_opposite hv hk r)

/-- A dart round the boundary is never across from another one. -/
theorem boundaryMate_ne_zpow (hv : v ∈ vert) (hk : C.kind v = .lake) (i j : ℤ) :
    C.boundaryMate ((C.boundaryNext ^ i) v) ≠ (C.boundaryNext ^ j) v := by
  intro e
  obtain ⟨hi, hik⟩ := h.zpow_lake hv hk (i + 1)
  refine h.zpow_ne_opposite hi hik (j - (i + 1)) ?_
  rw [← Perm.mul_apply, ← zpow_add, sub_add_cancel, boundaryNext_zpow_succ,
    h.opposite_boundaryNext (h.zpow_lake hv hk i).1, e]

omit h in
/-- A walk in the strip that comes back to its first number crosses an even number of marks. -/
theorem countP_mark_cast {p q : ℤ} {l : List (Fin C.size)}
    (hl : C.StripPath w p l q) (hr : q = p) : Even (l.countP C.mark) := by
  have key := hl.prod_map
    (g := fun d => Multiplicative.ofAdd (if C.mark d then (1 : ZMod 2) else 0)) fun j _ => by
      rw [mark_boundaryMate, ← ofAdd_add]
      split <;> decide
  rw [hr, inv_mul_cancel] at key
  have hsum : ∀ m : List (Fin C.size),
      (m.map fun d => Multiplicative.ofAdd (if C.mark d then (1 : ZMod 2) else 0)).prod =
        Multiplicative.ofAdd ((m.countP C.mark : ℕ) : ZMod 2) := by
    intro m
    induction m with
    | nil => rfl
    | cons d m ih =>
      rw [List.map_cons, List.prod_cons, ih, List.countP_cons, ← ofAdd_add]
      cases C.mark d <;> simp [add_comm]
  rw [hsum, ← ofAdd_zero, EmbeddingLike.apply_eq_iff_eq] at key
  exact ZMod.natCast_eq_zero_iff_even.1 key

/-- A long circle is not gone round by a null walk with few marks. -/
theorem eq_zero_of_isLongCircle (hw : w ∈ vert) (hk : C.kind w = .lake)
    (hlong : C.IsLongCircle w) {r : ℤ} {l : List (Fin C.size)} (hl : C.StripPath w 0 l r)
    (hr : (C.boundaryNext ^ r) w = w) (hc : l.countP C.mark ≤ 3) (hpi : C.piValue l = 1) :
    r = 0 := by
  rcases hlong with ⟨S, hS, hmem⟩ | hinf
  · by_contra h0
    have hsub : ∀ u ∈ S, u ∈ l ∨ C.boundaryMate u ∈ l := by
      intro u hu
      obtain ⟨j, rfl⟩ := (hmem u hu).2
      have hper : ∀ m : ℤ, (C.boundaryNext ^ (j + r * m)) w = (C.boundaryNext ^ j) w := by
        intro m
        rw [zpow_add, Perm.mul_apply, zpow_mul, Perm.zpow_apply_eq_self_of_apply_eq_self hr]
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · rw [← hper (-(j / r) + 1)]
        refine hl.mem_of_between (.inr ⟨?_, ?_⟩)
        all_goals
          have := Int.emod_nonneg j h0
          have := Int.emod_lt_abs j h0
          have := Int.emod_def j r
          rw [abs_of_neg hneg] at *
          ring_nf
          omega
      · rw [← hper (-(j / r))]
        refine hl.mem_of_between (.inl ⟨?_, ?_⟩)
        all_goals
          have := Int.emod_nonneg j h0
          have := Int.emod_lt_abs j h0
          have := Int.emod_def j r
          rw [abs_of_pos hpos] at *
          ring_nf
          omega
    classical
    let f : Fin C.size → Fin C.size := fun u => if u ∈ l then u else C.boundaryMate u
    have hcard : S.card ≤ (l.filter C.mark).toFinset.card := by
      refine Finset.card_le_card_of_injOn f (fun u hu => ?_) fun u hu u' hu' e => ?_
      · simp only [List.mem_toFinset, Finset.mem_coe, List.mem_filter, f]
        split
        · exact ⟨by assumption, (hmem u hu).1⟩
        · exact ⟨(hsub u hu).resolve_left (by assumption), by
            rw [mark_boundaryMate, (hmem u hu).1]⟩
      · obtain ⟨i, rfl⟩ := (hmem u hu).2
        obtain ⟨i', rfl⟩ := (hmem u' hu').2
        simp only [f] at e
        split at e <;> split at e
        · exact e
        · exact absurd e.symm (h.boundaryMate_ne_zpow hw hk i' i)
        · exact absurd e (h.boundaryMate_ne_zpow hw hk i i')
        · exact C.boundaryMate.injective e
    have := (l.filter C.mark).toFinset_card_le
    rw [← List.countP_eq_length_filter] at this
    omega
  · refine hinf r hr ?_
    rw [piValue, walkValue, hl.prod_map fun j _ => C.piCochain.crossing_mate
      (by simp [(h.zpow_lake hw hk j).2]), linePotential_zero, inv_one, one_mul] at hpi
    exact hpi

/-- The values in the faces of an unmarked walk in the strip. -/
theorem faceValue_strip (hw : w ∈ vert) (hk : C.kind w = .lake) {p q : ℤ}
    {l : List (Fin C.size)} (hl : C.StripPath w p l q) (hm : ∀ d ∈ l, C.mark d = false) :
    C.faceValue l = (C.stripFace w p)⁻¹ * C.stripFace w q := by
  rw [faceValue_eq_prod]
  refine hl.prod_map fun j hj => crossing_faceCorner_mate (by simp [(h.zpow_lake hw hk j).2]) ?_
  rcases hj with hj | hj
  · exact hm _ hj
  · rw [← mark_boundaryMate]; exact hm _ hj

/-- Null closed walks in the sides with few crossings are trivial, round a long circle. -/
theorem isTrivialWalk_sides (hw : w ∈ vert) (hk : C.kind w = .lake) (hlong : C.IsLongCircle w)
    {l : List (Fin C.size)} (hp : C.IsPath w l w) (hl : ∀ d ∈ l, d ∈ vert)
    (hfirst : ∀ e ∈ l, C.mark e = true → ∃ t, l = w :: t ∧ C.mark w = true)
    (hc : l.countP C.mark ≤ 3) (hpi : C.piValue l = 1) : C.IsTrivialWalk l := by
  obtain ⟨r, hpath, hreg⟩ := h.exists_stripPath hw hk l hl 0 (by simpa using hp)
  have hr := h.eq_of_sameRegion_zpow hw hk hreg.symm
  obtain rfl := h.eq_zero_of_isLongCircle hw hk hlong hpath hr hc hpi
  by_cases hm : ∀ e ∈ l, C.mark e = false
  · exact .null hm (by rw [h.faceValue_strip hw hk hpath hm, inv_mul_cancel])
  push Not at hm
  obtain ⟨e₀, he₀, hme₀⟩ := hm
  obtain ⟨t, rfl, hmw⟩ := hfirst e₀ he₀ (by simpa using hme₀)
  have heven := countP_mark_cast hpath rfl
  have hne : ∀ x : ℤ, C.boundaryMate ((C.boundaryNext ^ x) w) ≠ w := fun x => by
    simpa using h.boundaryMate_ne_zpow hw hk x 0
  have h0 : C.mark ((C.boundaryNext ^ (0 : ℤ)) w) = true := by simpa using hmw
  obtain ⟨-, hrest⟩ := hpath.cons_cases.resolve_right fun e => hne _ e.1.symm
  rcases forall_not_or_exists_first (fun e => C.mark e = true) t with hall | ⟨s, e, u, rfl, hs, he⟩
  · have := hrest.mark_eq_false_of_between (fun d hd => by simpa using hall d hd)
      (j := 0) (.inr ⟨le_rfl, by norm_num⟩)
    rw [this] at h0
    cases h0
  have hs' : ∀ d ∈ s, C.mark d = false := fun d hd => by simpa using hs d hd
  obtain ⟨o, hso, heu⟩ := hrest.exists_split
  have hu : ∀ d ∈ u, C.mark d = false := by
    intro d hd
    by_contra hmd
    rw [Bool.not_eq_false] at hmd
    have hu1 : 0 < u.countP C.mark := List.countP_pos_iff.2 ⟨d, hd, hmd⟩
    simp only [List.countP_cons, List.countP_append, hmw, he, if_true] at hc heven
    rw [Nat.even_iff] at heven
    omega
  have hnot : ∀ {j : ℤ}, (1 ≤ j ∧ j < o ∨ o ≤ j ∧ j < 1) →
      C.mark ((C.boundaryNext ^ j) w) = false := fun hj => hso.mark_eq_false_of_between hs' hj
  have ho : 1 ≤ o := by
    by_contra ho
    rw [hnot (.inr ⟨by omega, by omega⟩)] at h0
    cases h0
  rcases heu.cons_cases with ⟨rfl, hu'⟩ | ⟨rfl, hu'⟩
  · have := hu'.mark_eq_false_of_between hu (j := 0) (.inr ⟨le_rfl, by omega⟩)
    rw [this] at h0
    cases h0
  obtain rfl : o = 1 := by
    by_contra ho1
    have := hu'.mark_eq_false_of_between hu (j := 0) (.inr ⟨le_rfl, by omega⟩)
    rw [this] at h0
    cases h0
  refine .line 0 (d := w) (x := w) (s := s) (t := u) (a := 1) (b := 1) ?_ hmw hmw
    (fun d hd => (List.mem_append.1 hd).elim (hs' d) (hu d)) (Slide.refl w) ?_ ?_
  · simp
  · rw [one_mul, h.faceValue_strip hw hk hso hs', zero_add, inv_mul_cancel]
  · rw [mul_one, h.faceValue_strip hw hk hu' hu, sub_self, inv_mul_cancel]

/-- The rim of a side differs from the rims of ends and from vertical edges. -/
theorem injective_vertex (hj : v ∈ vert) (hk : C.kind v = .lake) :
    Function.Injective ![C.endRim (C.boundaryNext v), C.next v, C.boundaryMate v] := by
  obtain ⟨hn, -⟩ := h.boundaryNext_lake hj hk
  have hm := h.boundaryMate_mem hj
  have e₁ : C.endRim (C.boundaryNext v) ≠ C.next v := fun e =>
    h.not_isSideDart_endRim hn (e ▸ isSideDart_next h hj)
  have e₂ : C.endRim (C.boundaryNext v) ≠ C.boundaryMate v := fun e =>
    h.endRim_not_mem _ hn (e ▸ hm)
  have e₃ : C.next v ≠ C.boundaryMate v := fun e => h.next_not_mem v hj (e ▸ hm)
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

/-- The same three darts differ in the other order. -/
theorem injective_vertex' (hj : v ∈ vert) (hk : C.kind v = .lake) :
    Function.Injective ![C.next v, C.endRim (C.boundaryNext v), C.boundaryMate v] := by
  have e := (h.injective_vertex hj hk).comp (Equiv.swap (0 : Fin 3) 1).injective
  convert e using 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]

/-- From a marked vertical edge to the rim of the side. -/
theorem sector_mate_next (hj : v ∈ vert) (hk : C.kind v = .lake) (hm : C.mark v = true) :
    C.Sector (C.boundaryMate v) (C.next v) :=
  ⟨by rw [mark_boundaryMate, hm], by rw [h.mark_next v hj, hk]; rfl, 1, one_pos,
    by rw [pow_one, turn_boundaryMate], fun i hi hi' => by omega⟩

/-- From the rim beyond a marked vertical edge to the edge. -/
theorem sector_endRim_mate (hj : v ∈ vert) (hk : C.kind v = .lake) (hm : C.mark v = true) :
    C.Sector (C.endRim (C.boundaryNext v)) (C.boundaryMate v) := by
  obtain ⟨hn, hnk⟩ := h.boundaryNext_lake hj hk
  exact ⟨by rw [h.mark_endRim hn, hnk]; rfl, by rw [mark_boundaryMate, hm], 1, one_pos,
    by rw [pow_one, h.turn_endRim_boundaryNext hj hk], fun i hi hi' => by omega⟩

/-- Null closed walks in the ends are trivial. -/
theorem isTrivialWalk_ends {l : List (Fin C.size)} (hv : v ∈ vert)
    (hp : C.IsPath (C.endRim v) l (C.endRim v))
    (hl : ∀ d ∈ l, ∃ u ∈ vert, C.kind u = .glued ∧ d = C.endRim u) (hpi : C.piValue l = 1) :
    C.IsTrivialWalk l := by
  refine .null (fun d hd => ?_) ?_
  · obtain ⟨u, hu, hg, rfl⟩ := hl d hd
    rw [h.mark_endRim hu, hg]
    rfl
  · have hc := h.endCorner_mate
    have key := congrArg (h.endCochain C.endCorner hc).hom hpi
    rw [piValue, Cochain.hom_walkValue, map_one, walkValue] at key
    have := h.end_walk_apply hc hv hp hl 1
    rw [key, Perm.one_apply, h.faceValue_end hl, mul_one] at this
    exact (Prod.ext_iff.1 this).2.symm

end IsProductPart

end NormalSurfaces.Knottedness.PatternedComplex
