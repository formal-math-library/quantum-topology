/-
Reading a surface from a certificate vector.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierEncoding

/-!
# Reading a surface from a certificate vector

A valid vector lists a carrier, so what is decoded from it is the compressed description, one
bundle for each carrier point, of a surface made by twice as many copies, which has two sides
everywhere.

## Main results

* `CarrierVector.exists_isCompressedBy_of_decode`: what is decoded is a surface.
* `CarrierVector.exists_decode_eq`: every carrier with a solution has a short vector.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open PatternedComplex StateCircles

namespace CarrierVector

variable {t : DartTable} {v : List ℕ} {C : PatternedComplex} {cnt : Fin C.size → ℕ}

/-- A valid vector lists a carrier and a weight whose double solves the matching equations. -/
theorem exists_encodes_of_isValid (h : isValid C.table v = true) :
    ∃ (R : C.Carrier) (w : Point R.count → ℕ),
      R.SolvesMatching (fun p => 2 * w p) ∧ R.IsEdgeOnce ∧ Encodes v R w := by
  simp only [isValid, Bool.and_eq_true, List.all_eq_true, List.mem_range, mem_points,
    length_table, isDartAt, isArcAt, isWeightAtPoint, isMatchedAt, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc] at h
  obtain ⟨hdart, hpt, hdis, hmatch, honce⟩ := h
  let cnt : Fin C.size → ℕ := fun d => count v d
  have hflip : ∀ d, cnt (C.flip d) = cnt d := fun d => by
    simpa [cnt] using (hdart d d.2).1
  have hp := fun p : Point cnt => hpt ((p.1 : ℕ), (p.2 : ℕ)) ⟨p.1.2, p.2.2⟩
  let a : Point cnt → Point cnt := fun p =>
    ⟨⟨(arcEnd C.table v (p.1, p.2)).1, (hp p).1⟩,
      ⟨(arcEnd C.table v (p.1, p.2)).2, (hp p).2.1⟩⟩
  have ha : ∀ p, a (a p) = p := fun p =>
    Point.ext_val (Fin.ext (congrArg Prod.fst (hp p).2.2.1)) (congrArg Prod.snd (hp p).2.2.1)
  let arc : Equiv.Perm (Point cnt) := Function.Involutive.toPerm a ha
  have hreg : ∀ p, C.SameRegion p.1 (arc p).1 := fun p =>
    (C.regionLabels_table_eq_iff p.1 (arc p).1).1 (hp p).2.2.2.2.1
  have harc : IsArcSystem arc := by
    refine ⟨ha, hreg, fun p q hb => ?_, fun p e => (hp p).2.2.2.1 (congrArg Fin.val e)⟩
    have hr : C.SameRegion p.1 q.1 := hb.sameRegion
    have hd := hdis ((p.1 : ℕ), (p.2 : ℕ)) ⟨p.1.2, p.2.2⟩ ((q.1 : ℕ), (q.2 : ℕ)) ⟨q.1.2, q.2.2⟩
    simp only [isDisjointAt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hd
    have h₁ := (isBetween_rimPosition_iff (v := v) (cnt := cnt) (fun _ => rfl) (p := p)
      (q := arc p) (r := q) (hreg p) hr).2 hb
    rcases hd with (hd | hd) | hd
    · exact absurd ((C.regionLabels_table_eq_iff p.1 q.1).2 hr) hd
    · exact absurd (hd.symm.trans h₁) Bool.false_ne_true
    · exact (isBetween_rimPosition_iff (v := v) (cnt := cnt) (fun _ => rfl) (p := p)
        (q := arc p) (r := arc q) (hreg p) (hr.trans (hreg q))).1 hd
  let R : C.Carrier :=
    { count := cnt
      count_flip := hflip
      count_eq_zero_of_cap := fun d hd => by
        refine ((hdart d d.2).2).resolve_left (not_not.2 ?_)
        rw [kindAt_table, hd]
        rfl
      arc := arc
      isArcSystem := harc }
  let w : Point R.count → ℕ := fun p => v.getD (entryPlace C.table v p.1 p.2 + 2) 0
  have he : Encodes v R w := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨R, w, ⟨⟨fun p => (hp p).2.2.2.2.2.1, fun p => ?_⟩, fun d hd e => ?_⟩,
    fun p q hc hd => ?_, he⟩
  · show 2 * w (R.flipPoint p) = 2 * w p
    rw [← he.weightAt_eq, ← he.weightAt_eq, R.flipPoint_val,
      congrArg Fin.val (R.flipPoint_fst p)]
    simpa [R, cnt] using (hp p).2.2.2.2.2.2
  · have hk : C.table.kindAt d = 0 := by rw [kindAt_table, hd]; rfl
    have := (hmatch d d.2).resolve_left (not_not.2 hk) e e.2
    rwa [glueAt_table, glueAt_table, he.pairWeightAt_eq, he.pairWeightAt_eq] at this
  · have := honce ((p.1 : ℕ), (p.2 : ℕ)) ⟨p.1.2, p.2.2⟩ ((q.1 : ℕ), (q.2 : ℕ)) ⟨q.1.2, q.2.2⟩
    simp only [isOnceAt, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, he.curveLabels_eq_iff] at this
    rcases this with (h' | h') | h'
    · exact absurd (congrArg Fin.val hd) h'
    · exact Point.ext_val hd h'
    · exact absurd hc h'

/-- **What is decoded is a surface**: the copies of a carrier under a doubled weight, none of
whose curves crosses an edge twice. -/
theorem exists_isCompressedBy_of_decode {m : CompressedPattern}
    (h : decode C.table v = some m) :
    ∃ (R : C.Carrier) (w : Point R.count → ℕ) (hs : R.SolvesMatching fun p => 2 * w p),
      (Carrier.blow hs).IsCompressedBy m ∧
        ∀ d, ∀ i j : Fin ((Carrier.blow hs).count d),
          (Carrier.blow hs).SameCurve ⟨d, i⟩ ⟨d, j⟩ → i = j := by
  simp only [decode] at h
  split_ifs at h with hv
  obtain rfl := Option.some_inj.1 h
  obtain ⟨R, w, hs, hR, he⟩ := exists_encodes_of_isValid hv
  exact ⟨R, w, hs, he.isCompressedBy hs, hR.blow hs⟩

/-- The entries at one place of a list of triples. -/
theorem getD_flatMap_triple {α : Type*} (f g k : α → ℕ) : ∀ (l : List α) (n : ℕ) (hn : n < l.length)
    (r : List ℕ),
    (l.flatMap (fun a => [f a, g a, k a]) ++ r).getD (3 * n) 0 = f l[n] ∧
    (l.flatMap (fun a => [f a, g a, k a]) ++ r).getD (3 * n + 1) 0 = g l[n] ∧
    (l.flatMap (fun a => [f a, g a, k a]) ++ r).getD (3 * n + 2) 0 = k l[n] := by
  intro l
  induction l with
  | nil => intro n hn; simp at hn
  | cons a l ih =>
    intro n hn r
    cases n with
    | zero => simp
    | succ n => simpa [Nat.mul_succ] using ih n (by simpa using hn) r

/-- **Every carrier with a solution has a short vector**, if none of its curves crosses an edge
twice. Other data may follow it: they begin where the entries of a point on a dart past the table
would. -/
theorem exists_decode_eq {R : C.Carrier} {w : Point R.count → ℕ} (hR : R.IsEdgeOnce)
    (hs : R.SolvesMatching w) :
    ∃ (v : List ℕ) (m : CompressedPattern), v.length = C.size + 3 * ∑ d, R.count d ∧
      (∀ B, C.size ≤ B → (∀ d, R.count d ≤ B) → (∀ p, w p ≤ B) → ∀ x ∈ v, x ≤ B) ∧
      (Carrier.blow hs.two_mul).IsCompressedBy m ∧ m.2.2.length = ∑ d, R.count d ∧
      ∀ rest, (v ++ rest).drop (entryPlace C.table (v ++ rest) C.size 0) = rest ∧
        decode C.table (v ++ rest) = some m := by
  let e := (finSigmaFinEquiv : Point R.count ≃ Fin (∑ d, R.count d))
  let l : List (Point R.count) := List.ofFn e.symm
  let u := List.ofFn R.count ++ l.flatMap fun p => [((R.arc p).1 : ℕ), ((R.arc p).2 : ℕ), w p]
  suffices key : (∀ rest, (u ++ rest).drop (entryPlace C.table (u ++ rest) C.size 0) = rest ∧
      Encodes (u ++ rest) R w) ∧
      ∀ B, C.size ≤ B → (∀ d, R.count d ≤ B) → (∀ p, w p ≤ B) → ∀ x ∈ u, x ≤ B by
    obtain ⟨key, hbits⟩ := key
    have h₀ := (key []).2
    refine ⟨u, _, by simp [u, l, List.length_flatMap, List.map_ofFn, List.sum_ofFn, mul_comm],
      hbits, h₀.isCompressedBy hs.two_mul, by simpa using h₀.length_points, fun rest => ?_⟩
    have he := (key rest).2
    exact ⟨(key rest).1, (h₀.decode_congr he (h₀.isValid_eq_true hR hs)
      (he.isValid_eq_true hR hs)).trans (if_pos (h₀.isValid_eq_true hR hs))⟩
  refine ⟨fun rest => ?_, fun B h₁ h₂ h₃ x hx => ?_⟩
  rotate_left
  · simp only [u, List.mem_append, List.mem_ofFn, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨d, rfl⟩ | ⟨p, -, rfl | rfl | rfl⟩
    · exact h₂ d
    · exact (R.arc p).1.2.le.trans h₁
    · exact (R.arc p).2.2.le.trans (h₂ _)
    · exact h₃ p
  · set v := List.ofFn R.count ++
      (l.flatMap fun p => [((R.arc p).1 : ℕ), ((R.arc p).2 : ℕ), w p]) ++ rest with hv
    have hlen : v.length = C.size + 3 * (∑ d, R.count d) + rest.length := by
      simp [hv, l, List.length_flatMap, List.map_ofFn, List.sum_ofFn, mul_comm]
      omega
    have hc : ∀ d : Fin C.size, count v d = R.count d := fun d => by
      have h₁ : R.count d ≤ ∑ e, R.count e := Finset.single_le_sum (by simp) (Finset.mem_univ d)
      have h₂ : v.getD d 0 = R.count d := by
        rw [hv, List.append_assoc, List.getD_append _ _ _ _ (by simp),
          List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      rw [count, h₂, hlen]
      omega
    have hoff : ∀ p : Point R.count, offset C.table v p.1 + (p.2 : ℕ) = e p := fun p => by
      rw [offset, length_table, min_eq_left p.1.2.le, sum_map_range,
        ← Fin.sum_univ_eq_sum_range]
      simp only [e, finSigmaFinEquiv_apply]
      exact congrArg (· + (p.2 : ℕ)) (Finset.sum_congr rfl fun j _ => hc ⟨j, _⟩)
    have hent : ∀ p : Point R.count,
        v.getD (entryPlace C.table v p.1 p.2) 0 = (R.arc p).1 ∧
        v.getD (entryPlace C.table v p.1 p.2 + 1) 0 = (R.arc p).2 ∧
        v.getD (entryPlace C.table v p.1 p.2 + 2) 0 = w p := fun p => by
      have hl : (e p : ℕ) < l.length := by simp [l]
      have := getD_flatMap_triple (fun p => ((R.arc p).1 : ℕ)) (fun p => ((R.arc p).2 : ℕ)) w l
        (e p) hl rest
      have he : l[(e p : ℕ)] = p := by simp [l]
      rw [he] at this
      rw [entryPlace, length_table, hoff, hv, List.append_assoc]
      simp only [Nat.add_assoc]
      refine ⟨?_, ?_, ?_⟩ <;> rw [List.getD_append_right _ _ _ _ (by simp)] <;>
        simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      exacts [this.1, this.2.1, this.2.2]
    have he : Encodes v R w := by
      refine ⟨hc, fun p => ?_, fun p => ?_⟩
      · simp only [arcEnd, (hent p).1, (hent p).2.1]
      · simp only [weightAt, (hent p).2.2]
    refine ⟨?_, he⟩
    · have : entryPlace C.table v C.size 0 = C.size + 3 * ∑ d, R.count d := by
        rw [entryPlace, offset, length_table, min_self, sum_map_range,
          ← Fin.sum_univ_eq_sum_range, Nat.add_zero, Finset.sum_congr rfl fun d _ => hc d]
      show v.drop _ = rest
      rw [this, hv, List.drop_left' (by simp [l, List.length_flatMap, List.map_ofFn, List.sum_ofFn,
        mul_comm])]

end CarrierVector

end NormalSurfaces.Knottedness
