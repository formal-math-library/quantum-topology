/-
The bigon across a seam.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Beside
import Canon.Lemmas.NormalSurfaces.Knottedness.SurfaceExact

/-!
# Bigons

Across an edge between two lakes there is a small disc with two points on the edge, joined in both
lakes. Its signed numbers vanish and it may be put outside any surface at one end of the edge.

## Main definitions

* `PatternedComplex.bigon`, with `PatternedComplex.bigonLow`.

## Main results

* `PatternedComplex.cost_bigon`, `PatternedComplex.isOuter_bigon`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {x : Fin C.size}

/-- The points of a bigon: two on either dart of the edge. -/
def bigonCount (x e : Fin C.size) : ℕ :=
  if e = x ∨ e = C.flip x then 2 else 0

/-- The points of a bigon that come first: the two on the chosen dart. -/
def bigonLow (x e : Fin C.size) : ℕ :=
  if e = x then 2 else 0

/-- The two points of a dart change places. -/
def bigonArc (x : Fin C.size) : Perm (Point (bigonCount x)) :=
  Involutive.toPerm (fun p => ⟨p.1, ⟨bigonCount x p.1 - 1 - p.2.1, by have := p.2.2; omega⟩⟩)
    fun p => Point.ext_val rfl (by
      show bigonCount x p.1 - 1 - (bigonCount x p.1 - 1 - p.2.1) = p.2.1
      have := p.2.2
      omega)

/-- A dart with a point of a bigon is one of the two. -/
theorem eq_or_eq_of_bigon (p : Point (bigonCount x)) : p.1 = x ∨ p.1 = C.flip x := by
  by_contra h
  have := p.2.2
  simp [bigonCount, h] at this

/-- A bigon has two points at either dart. -/
theorem bigonCount_point (p : Point (bigonCount x)) : bigonCount x p.1 = 2 :=
  if_pos (eq_or_eq_of_bigon p)

variable (hx : C.kind x = .lake) (hx' : C.kind (C.flip x) = .lake)
include hx hx'

/-- The darts of a bigon are of lakes. -/
theorem kind_of_bigon (p : Point (bigonCount x)) : C.kind p.1 = .lake :=
  (eq_or_eq_of_bigon p).elim (fun e => (congrArg C.kind e).trans hx)
    fun e => (congrArg C.kind e).trans hx'

/-- The gluing keeps the numbers of a bigon. -/
theorem bigonCount_glue (e : Fin C.size) : bigonCount x (C.glue e) = bigonCount x e := by
  have h₁ : C.glue x = x := C.glue_eq_self (by rw [hx]; decide)
  have h₂ : C.glue (C.flip x) = C.flip x := C.glue_eq_self (by rw [hx']; decide)
  refine if_congr (or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
  · rw [← C.glue_glue e, h, h₁]
  · rw [h, h₁]
  · rw [← C.glue_glue e, h, h₂]
  · rw [h, h₂]

/-- **The bigon.** -/
noncomputable def bigon : C.Pattern where
  count := bigonCount x
  count_flip e := by
    refine if_congr ?_ rfl rfl
    rw [or_comm]
    exact or_congr C.flip.injective.eq_iff
      ⟨fun h => by rw [← C.flip_flip e, h], fun h => by rw [h, C.flip_flip]⟩
  count_glue := bigonCount_glue hx hx'
  count_eq_zero_of_cap e he := if_neg fun h => by
    rcases h with rfl | rfl
    · rw [hx] at he; exact absurd he (by decide)
    · rw [hx'] at he; exact absurd he (by decide)
  arc := bigonArc x
  arc_arc p := Point.ext_val rfl (by
    show bigonCount x p.1 - 1 - (bigonCount x p.1 - 1 - p.2.1) = p.2.1
    have := p.2.2
    omega)
  arc_ne p e := by
    have h : bigonCount x p.1 - 1 - p.2.1 = p.2.1 :=
      congrArg (fun q : Point (bigonCount x) => q.2.1) e
    have := bigonCount_point p
    have := p.2.2
    omega
  sameRegion_arc p := Perm.SameCycle.refl _ _
  between_arc := by
    refine between_chord (inner := fun _ => False) (fun p => ?_) (fun p e => ?_)
      (fun p => Perm.SameCycle.refl _ _) (fun _ _ h => h.elim) fun p _ => ?_
    · exact Point.ext_val rfl (by
        show bigonCount x p.1 - 1 - (bigonCount x p.1 - 1 - p.2.1) = p.2.1
        have := p.2.2
        omega)
    · have h : bigonCount x p.1 - 1 - p.2.1 = p.2.1 :=
        congrArg (fun q : Point (bigonCount x) => q.2.1) e
      have := bigonCount_point p
      have := p.2.2
      omega
    · have := bigonCount_point p
      have := p.2.2
      rcases Nat.eq_zero_or_pos p.2.1 with h0 | h0
      · exact Or.inl (not_between_of_short (Or.inl ⟨rfl,
          show bigonCount x p.1 - 1 - p.2.1 = p.2.1 + 1 by omega⟩))
      · exact Or.inr (not_between_of_short (Or.inl ⟨rfl,
          show p.2.1 = bigonCount x p.1 - 1 - p.2.1 + 1 by omega⟩))
  arc_glue p := by
    have hfix : ∀ q : Point (bigonCount x),
        reversePoint C.glue C.glue_glue (bigonCount_glue hx hx') q = q := fun q =>
      if_pos (C.glue_eq_self (by rw [kind_of_bigon hx hx' q]; decide))
    rw [hfix, hfix]

/-- A point of the bigon. -/
noncomputable def bigonPoint (i : Fin 2) : Point (bigon hx hx').count :=
  ⟨x, ⟨i.1, lt_of_lt_of_eq i.2 (if_pos (Or.inl rfl)).symm⟩⟩

/-- The bigon may be put outside at the tail of its dart. -/
theorem isOuter_bigon : (bigon hx hx').IsOuter (bigonLow x) where
  le e := by
    show bigonLow x e ≤ bigonCount x e
    unfold bigonLow bigonCount
    split_ifs <;> simp_all
  flip e := by
    show bigonLow x (C.flip e) = bigonCount x e - bigonLow x e
    unfold bigonLow bigonCount
    by_cases h₁ : e = x
    · subst h₁; simp [C.flip_ne e]
    by_cases h₂ : e = C.flip x
    · subst h₂; simp [C.flip_flip, C.flip_ne x]
    · have : C.flip e ≠ x := fun h => h₂ (by rw [← h, C.flip_flip])
      simp [h₁, h₂, this]
  glue e hk := by
    have hne : ∀ {y}, C.kind y = .lake → C.glue e ≠ y ∧ e ≠ y := fun {y} hy =>
      ⟨fun h => by rw [← h, C.kind_glue, hk] at hy; exact absurd hy (by decide),
        fun h => by rw [← h, hk] at hy; exact absurd hy (by decide)⟩
    show bigonLow x (C.glue e) = bigonCount x e - bigonLow x e
    simp [bigonLow, bigonCount, (hne hx).1, (hne hx).2, (hne hx').2]
  short p := by
    have hc : bigonCount x p.1 = 2 := bigonCount_point p
    have hp : p.2.1 < bigonCount x p.1 := p.2.2
    have hlo : bigonLow x p.1 = 2 ∨ bigonLow x p.1 = 0 := by
      unfold bigonLow
      split_ifs <;> simp
    rcases Nat.eq_zero_or_pos p.2.1 with h0 | h0
    · refine ⟨p, (bigon hx hx').arc p, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, ?_, ?_⟩⟩
      · show bigonCount x p.1 - 1 - p.2.1 = p.2.1 + 1
        omega
      · show bigonCount x p.1 - 1 - p.2.1 < bigonLow x p.1 ∨ bigonLow x p.1 ≤ p.2.1
        omega
    · refine ⟨(bigon hx hx').arc p, p, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, ?_, ?_⟩⟩
      · show p.2.1 = bigonCount x p.1 - 1 - p.2.1 + 1
        omega
      · show p.2.1 < bigonLow x p.1 ∨ bigonLow x p.1 ≤ bigonCount x p.1 - 1 - p.2.1
        omega

/-- The bigon is one circle. -/
theorem sameCurve_bigon (p : Point (bigon hx hx').count) :
    (bigon hx hx').SameCurve (bigonPoint hx hx' 0) p := by
  let B := bigon hx hx'
  let o := bigonPoint hx hx' 0
  have hf : (B.flipPoint o).1 = C.flip x ∧ (B.flipPoint o).2.1 = 1 := by
    refine ⟨B.fst_flipPoint _, ?_⟩
    rw [B.val_flipPoint]
    show bigonCount x x - 1 - 0 = 1
    simp [bigonCount]
  have hc : bigonCount x (C.flip x) = 2 := if_pos (Or.inr rfl)
  have hcx : bigonCount x x = 2 := if_pos (Or.inl rfl)
  rcases eq_or_eq_of_bigon p with e | e
  · rcases Nat.eq_zero_or_pos p.2.1 with h0 | h0
    · rw [show p = o from Point.ext_val e h0]
      exact Pattern.SameCurve.refl _
    · rw [show p = B.arc o from Point.ext_val e (show p.2.1 = bigonCount x x - 1 - 0 by
        have := lt_of_lt_of_eq p.2.2 (bigonCount_point p); omega)]
      exact B.sameCurve_arc o
  · rcases Nat.eq_zero_or_pos p.2.1 with h0 | h0
    · rw [show p = B.arc (B.flipPoint o) from Point.ext_val (e.trans hf.1.symm) (show p.2.1 =
        bigonCount x (B.flipPoint o).1 - 1 - (B.flipPoint o).2.1 by
          rw [hf.2, bigonCount_point (B.flipPoint o)]; omega)]
      exact (B.sameCurve_flipPoint o).trans (B.sameCurve_arc _)
    · rw [show p = B.flipPoint o from Point.ext_val (e.trans hf.1.symm) (by
        have := lt_of_lt_of_eq p.2.2 (bigonCount_point p); rw [hf.2]; omega)]
      exact B.sameCurve_flipPoint o

/-- **The cost of the bigon is its crossings.** -/
theorem cost_bigon : (bigon hx hx').cost = (bigon hx hx').crossings := by
  classical
  let B := bigon hx hx'
  let o := bigonPoint hx hx' 0
  have hfix : ∀ p, B.gluePoint p = p := fun p =>
    B.gluePoint_eq_self (by rw [kind_of_bigon hx hx' p]; decide)
  have hconn : B.IsConnected := fun p q => by
    have hle : ∀ r, Relation.EqvGen (fun u v : Point B.count =>
        v = B.arc u ∨ v = B.flipPoint u ∨ v = B.gluePoint u) o r := fun r =>
      circleSetoid_le (r := Relation.EqvGen.setoid fun u v : Point B.count =>
        v = B.arc u ∨ v = B.flipPoint u ∨ v = B.gluePoint u)
        (fun u => Relation.EqvGen.rel _ _ (Or.inl rfl))
        (fun u => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) (sameCurve_bigon hx hx' r)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hle p)) (hle q)
  have hexact : B.IsExact := by
    intro z hz
    let G : Point B.count → ZMod 2 := fun p =>
      if p = o ∨ p = B.flipPoint o then z o else 0
    have harc : B.arc o ≠ B.flipPoint o := fun e =>
      C.flip_ne x ((congrArg Sigma.fst e).trans (B.fst_flipPoint o)).symm
    -- the two sides have one value
    have hsum := Pattern.IsClosedCochain.sum_mul_eq_zero B hz (m := fun _ => 1) (fun _ => rfl)
      fun _ => rfl
    have huniv : (Finset.univ : Finset (Point B.count)) =
        {o, B.arc o, B.flipPoint o, B.arc (B.flipPoint o)} := by
      refine (Finset.eq_univ_iff_forall.2 fun p => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have hf : (B.flipPoint o).2.1 = 1 := by
        rw [B.val_flipPoint]
        show bigonCount x x - 1 - 0 = 1
        simp [bigonCount]
      have hcp := bigonCount_point p
      have hp := lt_of_lt_of_eq p.2.2 hcp
      rcases eq_or_eq_of_bigon p with e | e <;>
        rcases (show p.2.1 = 0 ∨ p.2.1 = 1 by omega) with h | h
      · exact Or.inl (Point.ext_val e h)
      · refine Or.inr (Or.inl (Point.ext_val e ?_))
        show p.2.1 = bigonCount x x - 1 - 0
        simp [bigonCount, h]
      · refine Or.inr (Or.inr (Or.inr (Point.ext_val (e.trans (B.fst_flipPoint o).symm) ?_)))
        show p.2.1 = bigonCount x (B.flipPoint o).1 - 1 - (B.flipPoint o).2.1
        rw [bigonCount_point (B.flipPoint o), hf, h]
      · exact Or.inr (Or.inr (Or.inl (Point.ext_val (e.trans (B.fst_flipPoint o).symm)
          (by rw [hf, h]))))
    have n₁ : o ≠ B.arc o := (B.arc_ne o).symm
    have n₂ : o ≠ B.flipPoint o := fun e =>
      C.flip_ne x ((congrArg Sigma.fst e).trans (B.fst_flipPoint o)).symm
    have n₃ : o ≠ B.arc (B.flipPoint o) := fun e =>
      C.flip_ne x ((congrArg Sigma.fst e).trans (B.fst_flipPoint o)).symm
    have n₄ : B.arc o ≠ B.arc (B.flipPoint o) := fun e => n₂ (B.arc.injective e)
    simp only [one_mul, huniv] at hsum
    rw [Finset.sum_insert (by simp [n₁, n₂, n₃]), Finset.sum_insert (by simp [harc, n₄]),
      Finset.sum_pair (B.arc_ne _).symm, ← add_assoc, B.halfValue_add_arc hz.arc,
      B.halfValue_add_arc hz.arc, CharTwo.add_eq_zero] at hsum
    have hall : ∀ p, z p = z o := fun p => by
      have hp : p ∈ ({o, B.arc o, B.flipPoint o, B.arc (B.flipPoint o)} : Finset _) :=
        huniv ▸ Finset.mem_univ p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [rfl, hz.arc o, hsum.symm, (hz.arc _).trans hsum.symm]
    refine ⟨G, fun p => ?_, fun p => by rw [hfix], fun p => ?_⟩
    · refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rcases h with h | h
        · exact Or.inr (by rw [← h, B.flipPoint_flipPoint])
        · exact Or.inl (B.flipPoint.injective h)
      · rcases h with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (B.flipPoint_flipPoint o)
    · rw [hall p]
      have hp : p ∈ ({o, B.arc o, B.flipPoint o, B.arc (B.flipPoint o)} : Finset _) :=
        huniv ▸ Finset.mem_univ p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      have a₁ : ¬ (B.arc o = o ∨ B.arc o = B.flipPoint o) := fun h => h.elim (B.arc_ne o) harc
      have a₂ : ¬ (B.arc (B.flipPoint o) = o ∨ B.arc (B.flipPoint o) = B.flipPoint o) :=
        fun h => h.elim n₃.symm (B.arc_ne _)
      rcases hp with rfl | rfl | rfl | rfl <;> simp [G, a₁, a₂, B.arc_arc, n₂]
  have hp : C.kind o.1 ≠ .glued := by
    show C.kind x ≠ _
    rw [hx]
    decide
  have hdisc := hexact.isDisc hconn ⟨o, hx⟩
  show B.cost = B.crossings
  rw [Pattern.cost_eq_of_isConnected hdisc.1 hp, hdisc.2.1]
  ring

omit hx hx' in
/-- The signs of a bigon: opposite at its two points. -/
def bigonSign (x : Fin C.size) (b : Bool) (p : Point (bigonCount x)) : Bool :=
  xor b (decide (p.2.1 = 1))

/-- The bigon is two-sided. -/
theorem isCoorientation_bigon (b : Bool) : (bigon hx hx').IsCoorientation (bigonSign x b) := by
  have hrev : ∀ p q : Point (bigonCount x), q.2.1 = bigonCount x p.1 - 1 - p.2.1 →
      bigonSign x b q = !bigonSign x b p := fun p q e => by
    have := lt_of_lt_of_eq p.2.2 (bigonCount_point p)
    have := bigonCount_point p
    unfold bigonSign
    rcases (show p.2.1 = 0 ∨ p.2.1 = 1 by omega) with h | h
    · have e' : q.2.1 = 1 := by omega
      simp [h, e']
    · have e' : q.2.1 = 0 := by omega
      simp [h, e']
  refine ⟨fun p => hrev p _ ((bigon hx hx').val_flipPoint p), fun p => hrev p _ rfl,
    fun p hp => absurd (kind_of_bigon hx hx' p) (by rw [hp]; decide)⟩

/-- The signed numbers of a bigon vanish. -/
theorem signedCount_bigon (b : Bool) : (bigon hx hx').signedCount (bigonSign x b) = 0 := by
  funext e
  show ∑ i : Fin (bigonCount x e), Pattern.sideSign (bigonSign x b ⟨e, i⟩) = 0
  by_cases h : e = x ∨ e = C.flip x
  · have hc : bigonCount x e = 2 := if_pos h
    rw [← (finCongr hc.symm).sum_comp, Fin.sum_univ_two]
    cases b <;> simp [bigonSign, Pattern.sideSign]
  · have hc : bigonCount x e = 0 := if_neg h
    rw [← (finCongr hc.symm).sum_comp]
    simp

end NormalSurfaces.Knottedness.PatternedComplex
