/-
Parts of the pattern in a complex that passes the final test.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndFaces

/-!
# Parts of the pattern

In a complex that passes the final test no edge of the pattern separates it, so every part left by
removing edges holds at least two darts of these edges. A small part with two of them is a line and
one with three has at most one vertex of three marks; a crossing of a part then slides to any other
one or to such a vertex.

## Main definitions

* `PatternedComplex.IsLine`: sliding up to the values in the faces.

## Main results

* `PatternedComplex.exists_three_sectors`: the order round a vertex of three marks.
* `PatternedComplex.IsSmallPart.card_le`: branching is bounded by the darts of the edges removed.
* `PatternedComplex.PassesEndTest.faceClass_boundaryMate_ne`: an edge has two faces.
* `PatternedComplex.isLine_of_lineSetoid`: sliding along a part.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- Crossings of the two darts slide to each other. -/
def IsLine (d x : Fin C.size) : Prop :=
  ∃ a b, C.Slide d a x b

variable {C} {X : List (Fin C.size)} {a d x : Fin C.size}

/-- Sliding back. -/
theorem IsLine.symm (h : C.IsLine d x) : C.IsLine x d :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, .symm h⟩

/-- Sliding on. -/
theorem IsLine.trans {y : Fin C.size} (h : C.IsLine d x) (h' : C.IsLine x y) : C.IsLine d y :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, h'⟩ := h'
  ⟨_, _, .trans h h'⟩

/-- Sliding crossings the other way. -/
theorem IsLine.reverse (h : C.IsLine d x) : C.IsLine (C.boundaryMate d) (C.boundaryMate x) :=
  let ⟨_, _, h⟩ := h
  ⟨_, _, .reverse h⟩

/-- A sector lies in one face. -/
theorem Sector.faceClass_eq {y z : Fin C.size} (h : C.Sector y z) :
    C.faceClass (C.boundaryMate y) = C.faceClass z := by
  obtain ⟨-, -, n, hn, rfl, hfree⟩ := h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction n with
  | zero => rw [zero_add, pow_one, faceClass_turn']
  | succ n ih =>
    rw [pow_succ' C.turn (n + 1), Perm.mul_apply,
      faceClass_turn (hfree (n + 1) (by omega) (by omega))]
    exact ih fun i hi hi' => hfree i hi (by omega)

/-- **Sliding keeps the faces on both sides.** -/
theorem IsLine.faceClass_eq (h : C.IsLine d x) : C.faceClass d = C.faceClass x ∧
    C.faceClass (C.boundaryMate d) = C.faceClass (C.boundaryMate x) := by
  obtain ⟨u, v, h⟩ := h
  induction h with
  | refl d => exact ⟨rfl, rfl⟩
  | vertex hdx hxd _ =>
    rw [boundaryMate_boundaryMate]
    exact ⟨hxd.faceClass_eq.symm, hdx.faceClass_eq⟩
  | reverse _ ih => simpa [boundaryMate_boundaryMate] using ih.symm
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

/-! ### Sectors -/

/-- A marked corner at a vertex of a line is on a line. -/
theorem IsLineDart.of_sameCycle (hd : C.IsLineDart d) (hx : C.mark x = true)
    (h : C.turn.SameCycle d x) : C.IsLineDart x := by
  refine ⟨hx, ?_⟩
  cases hk : C.kind x with
  | glued => exact absurd hk (vertexSetoid_of_sameCycle_turn hd.kind_ne h).2
  | lake => rfl
  | cap => exact absurd hk (C.kind_ne_cap_of_mark _ hx)

/-- Two sectors that lead back leave no room for a third mark. -/
theorem Sector.eq_or_eq {z : Fin C.size} (h : C.Sector d x) (h' : C.Sector x d)
    (hz : C.mark z = true) (hdz : C.turn.SameCycle d z) : z = d ∨ z = x := by
  obtain ⟨-, -, n, hn, hnx, hfree⟩ := h
  obtain ⟨-, -, m, hm, hmd, hfree'⟩ := h'
  obtain ⟨i, rfl⟩ := hdz.exists_nat_pow_eq
  suffices ∀ i, (∃ k < n, (C.turn ^ i) d = (C.turn ^ k) d) ∨
      ∃ k < m, (C.turn ^ i) d = (C.turn ^ k) x by
    rcases this i with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inl (by simpa using e)
      · rw [e, hfree k hk0 hk] at hz
        exact Bool.noConfusion hz
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact Or.inr (by simpa using e)
      · rw [e, hfree' k hk0 hk] at hz
        exact Bool.noConfusion hz
  intro i
  induction i with
  | zero => exact Or.inl ⟨0, hn, rfl⟩
  | succ i ih =>
    rw [pow_succ' C.turn i, Perm.mul_apply]
    rcases ih with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ <;> rw [e, ← Perm.mul_apply, ← pow_succ']
    · by_cases hk' : k + 1 < n
      · exact Or.inl ⟨k + 1, hk', rfl⟩
      · exact Or.inr ⟨0, hm, by rw [show k + 1 = n by omega, hnx]; simp⟩
    · by_cases hk' : k + 1 < m
      · exact Or.inr ⟨k + 1, hk', rfl⟩
      · exact Or.inl ⟨0, hn, by rw [show k + 1 = m by omega, hmd]; simp⟩

/-- Every mark is followed by one; by itself only if it is alone at its vertex. -/
theorem exists_sector (hd : C.mark d = true) : ∃ y, C.Sector d y ∧ C.turn.SameCycle d y ∧
    (y = d → ∀ z, C.mark z = true → C.turn.SameCycle d z → z = d) := by
  classical
  have hex : ∃ n, 0 < n ∧ C.mark ((C.turn ^ n) d) = true :=
    ⟨orderOf C.turn, orderOf_pos _, by rw [pow_orderOf_eq_one, Perm.one_apply, hd]⟩
  set n := Nat.find hex
  obtain ⟨hn, hmark⟩ : 0 < n ∧ C.mark ((C.turn ^ n) d) = true := Nat.find_spec hex
  have hfree : ∀ i, 0 < i → i < n → C.mark ((C.turn ^ i) d) = false := fun i hi hin =>
    Bool.eq_false_iff.2 fun e => Nat.find_min hex hin ⟨hi, e⟩
  refine ⟨_, ⟨hd, hmark, n, hn, rfl, hfree⟩, ⟨n, by simp⟩, fun e z hz hdz => ?_⟩
  have h : C.Sector d d := ⟨hd, hd, n, hn, e, hfree⟩
  exact (h.eq_or_eq h hz hdz).elim id id

/-- At a vertex of two marks each follows the other. -/
theorem exists_two_sectors (hd : C.IsLineDart d)
    (h : Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e} = 2) :
    ∃ y, y ≠ d ∧ C.Sector d y ∧ C.Sector y d ∧
      ∀ z, C.IsLineDart z → C.turn.SameCycle d z → z = d ∨ z = y := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_two] at h
  obtain ⟨u, v, huv, hset⟩ := h
  have hmem : ∀ z, C.IsLineDart z ∧ C.turn.SameCycle d z ↔ z = u ∨ z = v := fun z => by
    simpa using Finset.ext_iff.1 hset z
  obtain ⟨y, hy, hdy, halone⟩ := exists_sector hd.1
  have hyd : y ≠ d := fun e => by
    have hu := (hmem u).2 (Or.inl rfl)
    have hv := (hmem v).2 (Or.inr rfl)
    exact huv ((halone e u hu.1.1 hu.2).trans (halone e v hv.1.1 hv.2).symm)
  have hyl := hd.of_sameCycle hy.2.1 hdy
  have honly : ∀ z, C.IsLineDart z → C.turn.SameCycle d z → z = d ∨ z = y := by
    intro z hz hdz
    have hd' := (hmem d).1 ⟨hd, Perm.SameCycle.refl _ _⟩
    have hy' := (hmem y).1 ⟨hyl, hdy⟩
    rcases (hmem z).1 ⟨hz, hdz⟩ with rfl | rfl <;> grind
  obtain ⟨w, hw, hyw, halone'⟩ := exists_sector hy.2.1
  have hwd : w = d := (honly w (hyl.of_sameCycle hw.2.1 hyw) (hdy.trans hyw)).resolve_right
    fun e => hyd (halone' e d hd.1 hdy.symm).symm
  exact ⟨y, hyd, hy, hwd ▸ hw, honly⟩

/-- **The order round a vertex of three marks.** -/
theorem exists_three_sectors (hd : C.IsLineDart d)
    (h : Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e} = 3) :
    ∃ B : Fin 3 → Fin C.size, Function.Injective B ∧
      (∀ i, C.Sector (B i) (B (i + 1)) ∧ C.IsLineDart (B i) ∧ C.turn.SameCycle d (B i)) ∧
      ∀ z, C.IsLineDart z → C.turn.SameCycle d z → ∃ i, z = B i := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hnot2 : ∀ u v, ¬ (∀ z, C.IsLineDart z ∧ C.turn.SameCycle d z → z = u ∨ z = v) := by
    intro u v hall
    have := Finset.card_le_card
      (s := Finset.univ.filter fun z => C.IsLineDart z ∧ C.turn.SameCycle d z) (t := {u, v})
      fun z hz => by
      simpa using hall z (Finset.mem_filter.1 hz).2
    rw [h] at this
    exact absurd (this.trans Finset.card_le_two) (by omega)
  have hnext : ∀ u, C.IsLineDart u → C.turn.SameCycle d u →
      ∃ v, C.Sector u v ∧ v ≠ u ∧ C.IsLineDart v ∧ C.turn.SameCycle d v := fun u hu hdu => by
    obtain ⟨v, hv, huv, halone⟩ := exists_sector hu.1
    exact ⟨v, hv, fun e => hnot2 u u fun z hz => Or.inl (halone e z hz.1.1 (hdu.symm.trans hz.2)),
      hu.of_sameCycle hv.2.1 huv, hdu.trans huv⟩
  have hpair : ∀ u v, C.Sector u v → C.turn.SameCycle d u → ¬ C.Sector v u := fun u v huv hdu hvu =>
    hnot2 u v fun z hz => huv.eq_or_eq hvu hz.1.1 (hdu.symm.trans hz.2)
  obtain ⟨v, hdv, hvd, hvl, hv⟩ := hnext d hd (Perm.SameCycle.refl _ _)
  obtain ⟨w, hvw, hwv, hwl, hw⟩ := hnext v hvl hv
  have hwd : w ≠ d := fun e => hpair d v hdv (Perm.SameCycle.refl _ _) (e ▸ hvw)
  have hset : ({d, v, w} : Finset (Fin C.size)) =
      Finset.univ.filter fun z => C.IsLineDart z ∧ C.turn.SameCycle d z := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, Perm.SameCycle.refl _ _⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hvl, hv⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hwl, hw⟩]
    · rw [h, Finset.card_insert_of_notMem (by simp [hvd.symm, hwd.symm]),
        Finset.card_pair hwv.symm]
  have honly : ∀ z, C.IsLineDart z → C.turn.SameCycle d z → z = d ∨ z = v ∨ z = w := fun z hz hdz =>
    by simpa using hset.ge (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, hdz⟩)
  obtain ⟨u, hwu, huw, hul, hu⟩ := hnext w hwl hw
  have hud : u = d := by
    rcases honly u hul hu with e | e | e
    exacts [e, absurd (e ▸ hwu) (hpair v w hvw hv), absurd e huw]
  refine ⟨![d, v, w], ?_, fun i => ?_, fun z hz hdz => ?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · fin_cases i
    exacts [⟨hdv, hd, Perm.SameCycle.refl _ _⟩, ⟨hvw, hvl, hv⟩, ⟨hud ▸ hwu, hwl, hw⟩]
  · rcases honly z hz hdz with e | e | e
    exacts [⟨0, e⟩, ⟨1, e⟩, ⟨2, e⟩]

/-! ### Parts -/

/-- The tails of a part: another line at one of its vertices is of the part. -/
theorem lineSetoid_of_sameCycle {z : Fin C.size} (hx : C.IsLineDart x) (hz : C.IsLineDart z)
    (h : C.turn.SameCycle x z) : C.lineSetoid X x z :=
  Relation.EqvGen.rel _ _ ⟨hx, hz, Or.inl h⟩

/-- At least two marks meet at the vertex of a line. -/
theorem HasClosedMarks.two_le_card (hc : C.HasClosedMarks) (hd : C.IsLineDart d) :
    2 ≤ Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle d e} := by
  obtain ⟨g, hgd, hg, hdg⟩ := hc d hd
  exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.2
    ⟨⟨d, hd, Perm.SameCycle.refl _ _⟩, ⟨g, hg, hdg⟩,
      fun h => hgd (congrArg Subtype.val h).symm⟩)

/-- **Branching of a small part** is bounded by its darts of the edges removed. -/
theorem IsSmallPart.card_le (hc : C.HasClosedMarks) (ha : C.IsLineDart a)
    (h : C.IsSmallPart X a) (hx : C.lineSetoid X a x) :
    Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle x e} ≤
      Nat.card {e // C.lineSetoid X a e ∧ C.IsCutDart X e} := by
  classical
  let S := {e // C.lineSetoid X a e}
  let T := (Perm.SameCycle.setoid C.turn).comap (Subtype.val : S → Fin C.size)
  have : Fintype (Quotient T) := Fintype.ofFinite _
  have hline : ∀ e : S, C.IsLineDart e.1 := fun e => isLineDart_of_lineSetoid ha e.2
  have hfib : ∀ e : S, Nat.card {f : S // Quotient.mk T f = Quotient.mk T e} =
      Nat.card {f // C.IsLineDart f ∧ C.turn.SameCycle e.1 f} := fun e => by
    refine Nat.card_congr
      { toFun := fun f => ⟨f.1.1, hline f.1, (Quotient.exact f.2 : T f.1 e).symm⟩
        invFun := fun f => ⟨⟨f.1, Setoid.trans' _ e.2
          (lineSetoid_of_sameCycle (hline e) f.2.1 f.2.2)⟩, Quotient.sound f.2.2.symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have htwo : ∀ q, 2 ≤ (Finset.univ.filter fun f : S => Quotient.mk T f = q).card := fun q => by
    induction q using Quotient.ind with
    | _ e =>
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hfib]
      exact hc.two_le_card (hline e)
  -- the darts kept are even in number
  have heven : Even (Nat.card {e // C.lineSetoid X a e ∧ ¬ C.IsCutDart X e}) := by
    rw [Nat.card_eq_fintype_card, ← ZMod.natCast_eq_zero_iff_even, ← Finset.card_univ,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_involution (fun e _ => ⟨C.boundaryMate e.1, Setoid.trans' _ e.2.1
        (Relation.EqvGen.rel _ _ ⟨hline ⟨_, e.2.1⟩, (hline ⟨_, e.2.1⟩).boundaryMate,
          Or.inr ⟨e.2.2, rfl⟩⟩), fun h => e.2.2 ((isCutDart_boundaryMate_iff _).1 h)⟩)
      (fun _ _ => by simp [CharTwo.add_self_eq_zero])
      (fun e _ _ h => boundaryMate_ne (hline ⟨_, e.2.1⟩).kind_ne (congrArg Subtype.val h))
      (fun _ _ => Finset.mem_univ _) fun e _ => Subtype.ext (boundaryMate_boundaryMate _)
  have hsplit : Fintype.card S = Nat.card {e // C.lineSetoid X a e ∧ ¬ C.IsCutDart X e} +
      Nat.card {e // C.lineSetoid X a e ∧ C.IsCutDart X e} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Fintype.card_subtype, add_comm,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun e => C.lineSetoid X a e)
        (p := fun e => C.IsCutDart X e), Finset.filter_filter, Finset.filter_filter]
  have hsum : Fintype.card S =
      ∑ q : Quotient T, (Finset.univ.filter fun f : S => Quotient.mk T f = q).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Quotient.mk T ⟨x, hx⟩))] at hsum
  have hrest := Finset.card_nsmul_le_sum (Finset.univ.erase (Quotient.mk T ⟨x, hx⟩)) _ 2
    fun q _ => htwo q
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at hrest
  have hx' := hfib ⟨x, hx⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hx'
  obtain ⟨m, hm⟩ := heven
  have h1 : _ < 2 * Nat.card (Quotient T) := h.1
  simp only [] at hx'
  omega

/-- A function of the vertices constant along the edges kept is constant on a part. -/
theorem eq_of_lineSetoid {φ₀ : C.BoundaryFlag} {β : Type*} {t : Fin C.size → β}
    (ht : ∀ d, t (C.turn d) = t d)
    (hkeep : ∀ y, C.OnSphere φ₀ y → C.IsLineDart y → ¬ C.IsCutDart X y →
      t y = t (C.boundaryMate y))
    (hd : C.OnSphere φ₀ d) (h : C.lineSetoid X d x) : C.OnSphere φ₀ x ∧ t x = t d := by
  suffices ∀ y z, C.lineSetoid X y z → (C.OnSphere φ₀ y ↔ C.OnSphere φ₀ z) ∧
      (C.OnSphere φ₀ y → t z = t y) from ⟨((this _ _ h).1).1 hd, (this _ _ h).2 hd⟩
  intro y z hyz
  induction hyz with
  | rel y z hyz =>
    rcases hyz.2.2 with hc | ⟨hcut, rfl⟩
    · exact ⟨iff_of_eq (eq_of_sameCycle (fun d => propext onSphere_turn_iff) hc).symm,
        fun _ => eq_of_sameCycle ht hc⟩
    · exact ⟨onSphere_boundaryMate_iff.symm, fun hy => (hkeep y hy hyz.1 hcut).symm⟩
  | refl y => exact ⟨Iff.rfl, fun _ => rfl⟩
  | symm y z _ ih => exact ⟨ih.1.symm, fun hz => (ih.2 (ih.1.2 hz)).symm⟩
  | trans y z u _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hy => (ih'.2 (ih.1.1 hy)).trans (ih.2 hy)⟩

/-- **Sliding along a part.** In a part whose vertices outside a set are met by two marks every
dart slides, one way or the other, to a dart of the set. -/
theorem isLine_of_lineSetoid {B : Set (Fin C.size)} (haB : a ∈ B)
    (h2 : ∀ z, C.lineSetoid X a z →
      Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle z e} ≠ 2 → z ∈ B)
    (hx : C.lineSetoid X a x) :
    ∃ c ∈ B, C.IsLine x c ∨ C.IsLine (C.boundaryMate x) c := by
  let R : Fin C.size → Prop := fun z => ∃ c ∈ B, C.IsLine z c ∨ C.IsLine (C.boundaryMate z) c
  have hB : ∀ z ∈ B, R z := fun z hz => ⟨z, hz, Or.inl ⟨_, _, .refl z⟩⟩
  suffices ∀ y z, C.lineSetoid X y z → C.lineSetoid X a y → (R y ↔ R z) from
    (this a x hx (Setoid.refl' _ _)).1 (hB a haB)
  have hstep : ∀ y z, C.lineSetoid X a y → C.IsLineDart y → C.IsLineDart z →
      C.turn.SameCycle y z → R y → R z := by
    intro y z hay hy hz hyz hR
    by_cases hcount : Nat.card {e // C.IsLineDart e ∧ C.turn.SameCycle y e} = 2
    · obtain ⟨p, hpy, hyp, hpy', honly⟩ := exists_two_sectors hy hcount
      rcases honly z hz hyz with rfl | rfl
      · exact hR
      · have hline : C.IsLine y (C.boundaryMate z) := ⟨_, _, .vertex hyp hpy' hpy.symm⟩
        have hline' := hline.reverse
        rw [boundaryMate_boundaryMate] at hline'
        obtain ⟨c, hc, h | h⟩ := hR
        exacts [⟨c, hc, Or.inr (hline.symm.trans h)⟩, ⟨c, hc, Or.inl (hline'.symm.trans h)⟩]
    · refine hB z (h2 z (Setoid.trans' _ hay (lineSetoid_of_sameCycle hy hz hyz)) ?_)
      rwa [Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right fun _ =>
        (⟨hyz.trans, hyz.symm.trans⟩ : C.turn.SameCycle z e ↔ C.turn.SameCycle y e))]
  intro y z hyz
  induction hyz with
  | rel y z hyz =>
    intro hay
    rcases hyz.2.2 with hc | ⟨-, rfl⟩
    · exact ⟨hstep y z hay hyz.1 hyz.2.1 hc, hstep z y
        (Setoid.trans' _ hay (lineSetoid_of_sameCycle hyz.1 hyz.2.1 hc)) hyz.2.1 hyz.1 hc.symm⟩
    · simp only [R, boundaryMate_boundaryMate]
      exact exists_congr fun c => and_congr_right fun _ => or_comm
  | refl y => exact fun _ => Iff.rfl
  | symm y z hyz ih => exact fun hz => (ih (Setoid.trans' _ hz (Setoid.symm' _ hyz))).symm
  | trans y z u hyz _ ih ih' => exact fun hy => (ih hy).trans (ih' (Setoid.trans' _ hy hyz))

namespace PassesEndTest

variable (hP : C.PassesEndTest)
include hP

/-- **No edge separates the pattern.** -/
theorem lineSetoid_boundaryMate (hd : C.IsLineDart d) :
    C.lineSetoid [d, d, d] d (C.boundaryMate d) := by
  classical
  by_contra hne
  have key : ∀ e, C.IsSmallPart [d, d, d] e → C.IsLineDart e →
      (∀ z, C.lineSetoid [d, d, d] e z → C.IsCutDart [d, d, d] z → z = e) → False := by
    intro e hsmall he hone
    have h1 := hsmall.card_le hP.closed he (Setoid.refl' _ e)
    have h2 : Nat.card {z // C.lineSetoid [d, d, d] e z ∧ C.IsCutDart [d, d, d] z} ≤ 1 := by
      refine Nat.card_le_card_of_injective (β := Unit) (fun _ => ()) (fun u v _ =>
        Subtype.ext ((hone _ u.2.1 u.2.2).trans (hone _ v.2.1 v.2.2).symm)) |>.trans (by simp)
    have := hP.closed.two_le_card he
    omega
  have hcut : ∀ z, C.IsCutDart [d, d, d] z → z = d ∨ z = C.boundaryMate d := fun z hz => by
    obtain ⟨u, hu, hzu⟩ := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hu
    exact hu ▸ hzu
  rcases hP.cut d d d hd hd hd hne (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
      exact Or.inl ⟨hy ▸ Setoid.refl' _ _, hy ▸ Setoid.refl' _ _⟩) with h | h
  · exact key d h hd fun z hz hzc => (hcut z hzc).resolve_right fun e => hne (e ▸ hz)
  · exact key _ h hd.boundaryMate fun z hz hzc => (hcut z hzc).resolve_left
      fun e => hne (Setoid.symm' _ (e ▸ hz))

/-- **An edge of the pattern has two faces.** -/
theorem faceClass_boundaryMate_ne (hd : C.IsLineDart d) :
    C.faceClass (C.boundaryMate d) ≠ C.faceClass d := by
  intro h
  let φ₀ : C.BoundaryFlag := (⟨d, hd.kind_ne⟩, false)
  have hdK : C.OnSphere φ₀ d := ⟨hd.kind_ne, Setoid.refl' _ _⟩
  have hne : C.boundaryMate d ≠ d := boundaryMate_ne hd.kind_ne
  let w : Fin C.size → ZMod 2 := Pi.single d 1 + Pi.single (C.boundaryMate d) 1
  have hw : w ∈ C.slitSubmodule := by
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    rw [Submodule.Quotient.mk_add]
    exact (congrArg (_ + ·) h).trans (ZModModule.add_self _)
  have hmate : ∀ z, w (C.boundaryMate z) = w z := fun z => by
    rcases eq_or_ne z d with rfl | hzd
    · simp [w, hne, hne.symm]
    rcases eq_or_ne z (C.boundaryMate d) with rfl | hzm
    · simp [w, hne, hne.symm, boundaryMate_boundaryMate]
    have h1 : C.boundaryMate z ≠ d := fun e => hzm (by rw [← e, boundaryMate_boundaryMate])
    simp [w, hzd, hzm, h1, C.boundaryMate.injective.ne hzd]
  obtain ⟨t, ht, htw⟩ := exists_turnPotential (hP.sphere φ₀ hd.2) hmate hw
  have heq := (eq_of_lineSetoid (X := [d, d, d]) ht (fun y hy hyl hycut => ?_) hdK
    (hP.lineSetoid_boundaryMate hd)).2
  · have := htw d hdK hd.1
    simp [w, hne.symm, heq, CharTwo.add_self_eq_zero] at this
  · have h1 : y ≠ d := fun e => hycut ⟨d, by simp, Or.inl e⟩
    have h2 : y ≠ C.boundaryMate d := fun e => hycut ⟨d, by simp, Or.inr e⟩
    have := htw y hy hyl.1
    simp [w, h1, h2] at this
    exact CharTwo.add_eq_zero.1 this.symm

/-- **A part holds two darts of the edges removed.** -/
theorem exists_other_cut (hd : C.IsLineDart d) (hdX : C.IsCutDart X d) :
    ∃ e, C.lineSetoid X d e ∧ C.IsCutDart X e ∧ e ≠ d := by
  by_contra! hno
  suffices ∀ y z, C.lineSetoid [d, d, d] y z → (C.lineSetoid X d y ↔ C.lineSetoid X d z) by
    exact boundaryMate_ne hd.kind_ne (hno _ ((this _ _ (hP.lineSetoid_boundaryMate hd)).1
      (Setoid.refl' _ _)) ((isCutDart_boundaryMate_iff d).2 hdX))
  intro y z hyz
  induction hyz with
  | rel y z hyz =>
    rcases hyz.2.2 with hc | ⟨hcut, rfl⟩
    · exact ⟨fun h => Setoid.trans' _ h (lineSetoid_of_sameCycle hyz.1 hyz.2.1 hc),
        fun h => Setoid.trans' _ h (lineSetoid_of_sameCycle hyz.2.1 hyz.1 hc.symm)⟩
    · have hrel : ¬ C.IsCutDart X y → C.lineSetoid X y (C.boundaryMate y) := fun hyX =>
        Relation.EqvGen.rel _ _ ⟨hyz.1, hyz.2.1, Or.inr ⟨hyX, rfl⟩⟩
      refine ⟨fun h => Setoid.trans' _ h (hrel fun hyX => hcut ⟨d, by simp, Or.inl (hno y h hyX)⟩),
        fun h => Setoid.trans' _ h (Setoid.symm' _ (hrel fun hyX => hcut ⟨d, by simp, Or.inr ?_⟩))⟩
      rw [← hno _ h ((isCutDart_boundaryMate_iff y).2 hyX), boundaryMate_boundaryMate]
  | refl y => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end PassesEndTest

end NormalSurfaces.Knottedness.PatternedComplex
