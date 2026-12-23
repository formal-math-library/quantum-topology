/-
The depth of nesting of the arcs of a pattern.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern

/-!
# The depth of nesting

From a base place of each region, count at every place the arcs that have begun and not yet ended.
This depth is a height, and its arcs are those of the pattern, since the arcs of a region are
disjoint. Conversely, for arcs given by a height, two places of equal height with nothing lower
between them lie on one face.

## Main results

* `PatternedComplex.Pattern.exists_height`: every pattern comes from a height.
* `PatternedComplex.IsHeight.faceSetoid_of_stretch`: a stretch above its ends lies over one face.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex}

namespace Pattern

variable (P : C.Pattern)

/-- A chosen dart of the region of a dart. -/
private noncomputable def base (d : Fin C.size) : Fin C.size :=
  (Quotient.mk (Perm.SameCycle.setoid C.next) d).out

/-- The chosen dart lies in the region. -/
private theorem sameRegion_base (d : Fin C.size) : C.SameRegion (base d) d :=
  Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d

/-- Darts of one region have one chosen dart. -/
private theorem base_eq {d e : Fin C.size} (h : C.SameRegion d e) : base d = base e :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid C.next) h)

/-- The number of a place counted from the base of its region. -/
private noncomputable def place₀ (x : Place P.count) : ℕ :=
  (exists_rimPlace_eq (sameRegion_base x.1)).choose

/-- The numbers are below the length of the rim and give back the places. -/
private theorem place₀_spec (x : Place P.count) :
    P.place₀ x < rimLength P.count (base x.1) ∧ rimPlace P.count (base x.1) (P.place₀ x) = x :=
  (exists_rimPlace_eq (sameRegion_base x.1)).choose_spec

/-- The number of a place is the only one. -/
private theorem place₀_eq {x : Place P.count} {n : ℕ} (hn : n < rimLength P.count (base x.1))
    (h : rimPlace P.count (base x.1) n = x) : P.place₀ x = n :=
  rimPlace_injOn _ (P.place₀_spec x).1 hn ((P.place₀_spec x).2.trans h.symm)

open Classical in
/-- The points whose arcs are open at a number. -/
private noncomputable def openAt (r : Fin C.size) (n : ℕ) : Finset (Point P.count) :=
  Finset.univ.filter fun q => C.SameRegion r q.1 ∧ rimPos r q ≤ n ∧ n < rimPos r (P.arc q)

/-- The depth at a place. -/
private noncomputable def depth (x : Place P.count) : ℤ :=
  (P.openAt (base x.1) (P.place₀ x)).card

variable {P}

/-- Membership in the open arcs. -/
private theorem mem_openAt {r : Fin C.size} {n : ℕ} {q : Point P.count} :
    q ∈ P.openAt r n ↔ C.SameRegion r q.1 ∧ rimPos r q ≤ n ∧ n < rimPos r (P.arc q) := by
  classical
  simp [openAt]

/-- Points of one position are one point, seen from a dart of their region. -/
private theorem point_eq {r : Fin C.size} {p q : Point P.count} (hp : C.SameRegion r p.1)
    (hq : C.SameRegion r q.1) (h : rimPos r p = rimPos r q) : p = q :=
  eq_of_rimPos_eq hp hq h

/-- The other end of an arc seen from a dart of the region. -/
private theorem sameRegion_arc_base {r : Fin C.size} {p : Point P.count}
    (hp : C.SameRegion r p.1) : C.SameRegion r (P.arc p).1 :=
  hp.trans (P.sameRegion_arc p)

/-- The ends of an arc have different positions. -/
private theorem rimPos_arc_ne {r : Fin C.size} {p : Point P.count} (hp : C.SameRegion r p.1) :
    rimPos r (P.arc p) ≠ rimPos r p := fun e =>
  P.arc_ne p (point_eq (sameRegion_arc_base hp) hp e)

/-- An arc that begins strictly between the ends of another ends there too. -/
private theorem arc_inside {r : Fin C.size} {p q : Point P.count} (hp : C.SameRegion r p.1)
    (hq : C.SameRegion r q.1) (h₁ : rimPos r p < rimPos r q)
    (h₂ : rimPos r q < rimPos r (P.arc p)) :
    rimPos r p < rimPos r (P.arc q) ∧ rimPos r (P.arc q) < rimPos r (P.arc p) := by
  have hb := P.between_arc p q
    ((between_place_iff hp (sameRegion_arc_base hp) hq).2 (Or.inl ⟨h₁, h₂⟩))
  have := (between_place_iff hp (sameRegion_arc_base hp) (sameRegion_arc_base hq)).1 hb
  omega

/-- Past the beginning of an arc it is open beside those open before. -/
private theorem openAt_eq_insert [DecidableEq (Point P.count)] {r : Fin C.size}
    {p : Point P.count} {n : ℕ} (hp : C.SameRegion r p.1) (hn : rimPos r p = n + 1)
    (h : rimPos r p < rimPos r (P.arc p)) :
    P.openAt r (n + 1) = insert p (P.openAt r n) := by
  ext q
  simp only [Finset.mem_insert, mem_openAt]
  constructor
  · rintro ⟨hq, h₁, h₂⟩
    rcases Nat.lt_or_ge (rimPos r q) (n + 1) with hlt | hge
    · exact Or.inr ⟨hq, by omega, by omega⟩
    · exact Or.inl (point_eq hq hp (by omega))
  · rintro (rfl | ⟨hq, h₁, h₂⟩)
    · exact ⟨hp, hn.le, hn ▸ h⟩
    · refine ⟨hq, by omega, lt_of_le_of_ne (by omega) fun e => ?_⟩
      have e' := point_eq (sameRegion_arc_base hq) hp (e.symm.trans hn.symm)
      rw [← e', P.arc_arc] at h
      omega

/-- Past the end of an arc it is no longer open, the others stay. -/
private theorem openAt_eq_erase [DecidableEq (Point P.count)] {r : Fin C.size}
    {p : Point P.count} {n : ℕ} (hp : C.SameRegion r p.1) (hn : rimPos r p = n + 1)
    (h : rimPos r (P.arc p) < rimPos r p) :
    P.openAt r (n + 1) = (P.openAt r n).erase (P.arc p) := by
  ext q
  simp only [Finset.mem_erase, mem_openAt]
  constructor
  · rintro ⟨hq, h₁, h₂⟩
    refine ⟨fun e => ?_, hq, ?_, by omega⟩
    · rw [e, P.arc_arc] at h₂
      omega
    · refine Nat.le_of_lt_succ (lt_of_le_of_ne h₁ fun e => ?_)
      have e' := point_eq hq hp (e.trans hn.symm)
      rw [e'] at h₂
      omega
  · rintro ⟨hne, hq, h₁, h₂⟩
    refine ⟨hq, by omega, lt_of_le_of_ne (by omega) fun e => hne ?_⟩
    have e' := point_eq (sameRegion_arc_base hq) hp (e.symm.trans hn.symm)
    rw [← e', P.arc_arc]

/-- At a number that is not a point nothing changes. -/
private theorem openAt_succ_eq {r : Fin C.size} {n : ℕ}
    (h : ∀ q : Point P.count, C.SameRegion r q.1 → rimPos r q ≠ n + 1) :
    P.openAt r (n + 1) = P.openAt r n := by
  ext q
  simp only [mem_openAt]
  refine and_congr_right fun hq => ?_
  have := h q hq
  have := h _ (sameRegion_arc_base hq)
  omega

/-- Along an arc the arcs open before it stay open, and it is open too. -/
private theorem insert_subset_openAt [DecidableEq (Point P.count)] {r : Fin C.size}
    {p : Point P.count} {n j : ℕ} (hp : C.SameRegion r p.1) (hn : rimPos r p = n + 1)
    (hj : n + 1 ≤ j) (hj' : j < rimPos r (P.arc p)) :
    insert p (P.openAt r n) ⊆ P.openAt r j := by
  intro q hq
  simp only [Finset.mem_insert, mem_openAt] at hq ⊢
  rcases hq with rfl | ⟨hq, h₁, h₂⟩
  · exact ⟨hp, hn.le.trans hj, hj'⟩
  · refine ⟨hq, by omega, not_le.1 fun hle => ?_⟩
    have hne : rimPos r (P.arc q) ≠ rimPos r p := fun e => by
      have e' := point_eq (sameRegion_arc_base hq) hp e
      rw [← e', P.arc_arc] at hj'
      omega
    have := arc_inside hp (sameRegion_arc_base hq) (by omega) (hle.trans_lt hj')
    rw [P.arc_arc] at this
    omega

/-- An arc closes to the arcs open before it. -/
private theorem openAt_arc {r : Fin C.size} {p : Point P.count} {n : ℕ}
    (hp : C.SameRegion r p.1) (hn : rimPos r p = n + 1) (h : rimPos r p < rimPos r (P.arc p)) :
    P.openAt r (rimPos r (P.arc p)) = P.openAt r n := by
  ext q
  simp only [mem_openAt]
  refine and_congr_right fun hq => ⟨fun ⟨h₁, h₂⟩ => ⟨?_, by omega⟩, fun ⟨h₁, h₂⟩ => ⟨by omega, ?_⟩⟩
  · by_contra hlt
    rcases eq_or_ne (rimPos r q) (rimPos r p) with e | e
    · rw [point_eq hq hp e] at h₂
      omega
    rcases eq_or_ne (rimPos r q) (rimPos r (P.arc p)) with e' | e'
    · rw [point_eq hq (sameRegion_arc_base hp) e', P.arc_arc] at h₂
      omega
    have := arc_inside hp hq (by omega) (by omega)
    omega
  · by_contra hle
    rcases eq_or_ne (rimPos r (P.arc q)) (rimPos r p) with e | e
    · have e' := point_eq (sameRegion_arc_base hq) hp e
      rw [← e', P.arc_arc] at h
      omega
    rcases eq_or_ne (rimPos r (P.arc q)) (rimPos r (P.arc p)) with e' | e'
    · have := P.arc.injective (point_eq (sameRegion_arc_base hq) (sameRegion_arc_base hp) e')
      rw [this] at h₁
      omega
    have := arc_inside hp (sameRegion_arc_base hq) (by omega) (by omega)
    rw [P.arc_arc] at this
    omega

variable (P)

/-- The depth read at any place of a region with a given number. -/
private theorem depth_eq {x : Place P.count} {r : Fin C.size} {n : ℕ} (hr : base x.1 = r)
    (hn : n < rimLength P.count r) (h : rimPlace P.count r n = x) :
    P.depth x = (P.openAt r n).card := by
  subst hr
  rw [depth, P.place₀_eq hn h]

/-- The depth at a point and just before it. -/
private theorem depth_point (p : Point P.count) :
    ∃ n, rimPos (base p.1) p = n + 1 ∧ P.depth p.place = (P.openAt (base p.1) (n + 1)).card ∧
      P.depth p.before = (P.openAt (base p.1) n).card := by
  have hp := sameRegion_base p.1
  obtain ⟨n, hn⟩ : ∃ n, rimPos (base p.1) p = n + 1 :=
    ⟨rimOffset P.count (base p.1) (dartDist (base p.1) p.1) + p.2.1, rfl⟩
  have hlt := rimPos_lt hp
  have h := rimPlace_rimPos hp
  rw [hn] at h
  refine ⟨n, hn, P.depth_eq rfl (hn ▸ hlt) h, P.depth_eq rfl (by omega) ?_⟩
  refine (succPlace_injective _) ?_
  rw [succPlace_before, ← h, rimPlace, rimPlace, iterate_succ_apply']

/-- The depth is a height. -/
private theorem isHeight_depth : IsHeight P.depth where
  corner d := by
    set r := base d with hr
    have hr' : base (C.next d) = r := (base_eq (Perm.SameCycle.symm ⟨1, by simp⟩))
    obtain ⟨hlt, hx⟩ := P.place₀_spec ⟨d, Fin.last _⟩
    set n := P.place₀ ⟨d, Fin.last _⟩
    have hnext : rimPlace P.count r (n + 1) = ⟨C.next d, 0⟩ := by
      rw [rimPlace, iterate_succ_apply']
      change succPlace P.count (rimPlace P.count r n) = _
      rw [hx, succPlace, dif_neg (by simp)]
    have hnone : ∀ q : Point P.count, C.SameRegion r q.1 → rimPos r q ≠ n + 1 := fun q hq e => by
      have h := rimPlace_rimPos hq
      rw [e, hnext] at h
      have := congrArg (fun z : Place P.count => z.2.1) h
      simp [Point.place] at this
    rcases Nat.lt_or_ge (n + 1) (rimLength P.count r) with h | h
    · rw [P.depth_eq (hr'.trans rfl) h hnext, openAt_succ_eq hnone]
      rfl
    · have e : n + 1 = rimLength P.count r := le_antisymm hlt h
      rw [e, rimPlace_rimLength] at hnext
      rw [P.depth_eq hr' (rimLength_pos r) hnext]
      have h₁ : P.openAt r 0 = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨-, h, -⟩ := mem_openAt.1 hq
        simp [rimPos] at h
      have h₂ : P.openAt r n = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨hq, -, h⟩ := mem_openAt.1 hq
        have := rimPos_lt (sameRegion_arc_base (P := P) hq)
        omega
      show ((P.openAt r 0).card : ℤ) = (P.openAt r n).card
      rw [h₁, h₂]
  step p := by
    classical
    obtain ⟨n, hn, e₁, e₂⟩ := P.depth_point p
    have hp := sameRegion_base p.1
    rcases lt_or_gt_of_ne (rimPos_arc_ne hp).symm with h | h
    · refine Or.inl ?_
      rw [e₁, e₂, openAt_eq_insert hp hn h, Finset.card_insert_of_notMem]
      · push_cast
        rfl
      · rw [mem_openAt]
        omega
    · refine Or.inr ?_
      have hmem : P.arc p ∈ P.openAt (base p.1) n :=
        mem_openAt.2 ⟨sameRegion_arc_base hp, by omega, by rw [P.arc_arc]; omega⟩
      rw [e₁, e₂, openAt_eq_erase hp hn h, Finset.card_erase_of_mem hmem]
      have := Finset.card_pos.2 ⟨_, hmem⟩
      omega

/-- The depth falls back along an arc from its lower end to its higher one. -/
private theorem isFall_depth {p : Point P.count}
    (h : rimPos (base p.1) p < rimPos (base p.1) (P.arc p)) :
    IsHeight.IsUp P.depth p ∧ IsHeight.IsFall P.depth p.place (P.depth p.before) (P.arc p) := by
  classical
  obtain ⟨n, hn, e₁, e₂⟩ := P.depth_point p
  have hp := sameRegion_base p.1
  set r := base p.1 with hr
  have hnot : p ∉ P.openAt r n := by
    rw [mem_openAt]
    omega
  have habove : ∀ j, n + 1 ≤ j → j < rimPos r (P.arc p) →
      (P.openAt r n).card < (P.openAt r j).card := fun j hj hj' => by
    have := Finset.card_le_card (insert_subset_openAt hp hn hj hj')
    rw [Finset.card_insert_of_notMem hnot] at this
    omega
  have hlt := rimPos_lt (sameRegion_arc_base (P := P) hp)
  have hbase : base (P.arc p).1 = r := (base_eq (P.sameRegion_arc p)).symm
  obtain ⟨m, hm, f₁, f₂⟩ := P.depth_point (P.arc p)
  rw [hbase] at hm f₁ f₂
  have hstart : rimPlace P.count r (n + 1) = p.place := hn ▸ rimPlace_rimPos hp
  refine ⟨?_, m - (n + 1), ?_, fun j hj => ?_, ?_⟩
  · rw [IsHeight.IsUp, e₁, e₂]
    exact_mod_cast habove (n + 1) le_rfl (by omega)
  · refine (succPlace_injective _) ?_
    rw [succPlace_before, ← iterate_succ_apply' (succPlace P.count), ← hstart,
      iterate_succPlace_rimPlace, ← rimPlace_rimPos (sameRegion_arc_base (P := P) hp), hm]
    congr 1
    omega
  · rw [← hstart, iterate_succPlace_rimPlace]
    have hreg : base (rimPlace P.count r (n + 1 + j)).1 = r := by
      exact (base_eq ((sameRegion_iterate_succPlace (⟨r, 0⟩ : Place P.count) (n + 1 + j)).symm.trans
        hp))
    rw [P.depth_eq hreg (by omega) rfl, e₂]
    exact_mod_cast habove _ (by omega) (by omega)
  · rw [f₁, ← hm, openAt_arc hp hn h, e₂]

/-- **Every pattern is given by a height**: the depth of nesting from a base place of each
region. -/
theorem exists_height :
    ∃ (h : Place P.count → ℤ) (hh : IsHeight h), (∀ p, P.arc p = hh.arcFun p) ∧
      (∀ x, 0 ≤ h x) ∧ ∀ d, ∃ e, C.SameRegion d e ∧ h ⟨e, 0⟩ = 0 := by
  refine ⟨P.depth, P.isHeight_depth, fun p => ?_, fun x => Nat.cast_nonneg _, fun d => ?_⟩
  · have hp := sameRegion_base p.1
    rcases lt_or_gt_of_ne (rimPos_arc_ne hp).symm with h | h
    · obtain ⟨hu, hf⟩ := P.isFall_depth h
      exact (P.isHeight_depth.arcFun_of_isUp hu hf).symm
    · have h' : rimPos (base (P.arc p).1) (P.arc p) <
          rimPos (base (P.arc p).1) (P.arc (P.arc p)) := by
        rw [← base_eq (P.sameRegion_arc p), P.arc_arc]
        exact h
      obtain ⟨hu, hf⟩ := P.isFall_depth h'
      have e := P.isHeight_depth.arcFun_fall hf
      rw [P.arc_arc] at e
      exact e.symm
  · refine ⟨base d, (sameRegion_base d).symm, ?_⟩
    rw [P.depth_eq (x := ⟨base d, 0⟩) (base_eq (sameRegion_base d)) (rimLength_pos _) rfl,
      Nat.cast_eq_zero,
      Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
    obtain ⟨-, h, -⟩ := mem_openAt.1 hq
    simp [rimPos] at h

end Pattern

namespace IsHeight

variable {P : C.Pattern} {h : Place P.count → ℤ} (hh : IsHeight h)
  (harc : ∀ p, P.arc p = hh.arcFun p)
include hh harc

/-- **A stretch above its ends lies over one face**: equal heights with nothing lower between are
on one face. -/
theorem faceSetoid_of_stretch {x y : Place P.count} {n : ℕ}
    (hn : (succPlace P.count)^[n] x = y) (hy : h y = h x)
    (habove : ∀ j ≤ n, h x ≤ h ((succPlace P.count)^[j] x)) : P.faceSetoid x y := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [iterate_zero, id] at hn
      exact hn ▸ P.faceSetoid.iseqv.refl _
    have hstep : P.faceSetoid x (P.nextGap x) := Relation.EqvGen.rel x (P.nextGap x) rfl
    have he := hh.apply_nextGap harc x
    rcases succPlace_eq_corner_or_place x with ⟨hx, e⟩ | ⟨p, rfl, e⟩
    · have hnext : P.nextGap x = succPlace P.count x := by
        have : ¬ x.2.1 < P.count x.1 := by rw [hx]; simp
        rw [Pattern.nextGap, dif_neg this, e]
      refine Relation.EqvGen.trans _ _ _ hstep (ih (n - 1) (by omega) ?_ (by omega) fun j hj => ?_)
      · rw [hnext, ← iterate_succ_apply, show (n - 1).succ = n by omega, hn]
      · rw [he, hnext, ← iterate_succ_apply]
        exact habove _ (by omega)
    · have hup : IsUp h p := by
        have := habove 1 hpos
        rw [iterate_one, e] at this
        have := hh.step p
        rw [IsUp]
        omega
      obtain ⟨b, hb⟩ := hh.exists_isFall_of_isUp hup
      have hnext : P.nextGap p.before = b.place := by
        rw [← hh.arcFun_of_isUp hup hb, ← harc]
        exact dif_pos p.2.2
      have hval := (hh.apply_fall hb).1
      obtain ⟨m, hm, hmabove, -⟩ := hb
      have hend : (succPlace P.count)^[m + 2] p.before = b.place := by
        rw [iterate_succ_apply', iterate_succ_apply, succPlace_before, hm, succPlace_before]
      have hlen : m + 2 ≤ n := by
        by_contra hlt
        have := hmabove (n - 1) (by omega)
        rw [← succPlace_before, ← iterate_succ_apply, show (n - 1).succ = n by omega, hn] at this
        omega
      refine Relation.EqvGen.trans _ _ _ hstep
        (ih (n - (m + 2)) (by omega) ?_ (by omega) fun j hj => ?_)
      · rw [hnext, ← hend, ← iterate_add_apply, show n - (m + 2) + (m + 2) = n by omega, hn]
      · rw [he, hnext, ← hend, ← iterate_add_apply]
        exact habove _ (by omega)

end IsHeight

end NormalSurfaces.Knottedness.PatternedComplex
