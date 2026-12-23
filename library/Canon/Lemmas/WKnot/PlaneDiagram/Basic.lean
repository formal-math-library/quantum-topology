import Canon.Lemmas.WKnot.GaussDiagram
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-!
# Long v-knot diagrams in the plane

A long v-knot diagram is an arc in the plane, straight far out, whose double points are divided
into real crossings, at which one strand is the upper one, and virtual crossings.  The passages
through the real crossings, in their order along the arc, are the word of its Gauss diagram.

## Main definitions

* `WKnot.PlaneDiagram`: long v-knot diagrams.
* `WKnot.PlaneDiagram.HasGaussDiagram`: the Gauss diagram of a long v-knot diagram.

## Main results

* `WKnot.PlaneDiagram.existsUnique_hasGaussDiagram`: there is exactly one.
-/

open scoped ContDiff ComplexConjugate

noncomputable section

namespace WKnot

/-- A **long v-knot diagram**: an arc drawn smoothly in the plane from `-∞` to `+∞`, whose
self-intersections are transverse double points, and the finite set of those that are real
crossings, each given by its parameters on the upper and on the lower strand.  The other double
points are virtual crossings. -/
structure PlaneDiagram where
  /-- The arc. -/
  curve : ℝ → ℂ
  /-- The arc is smooth. -/
  contDiff : ContDiff ℝ ∞ curve
  /-- The arc has a tangent everywhere. -/
  deriv_ne_zero : ∀ t, deriv curve t ≠ 0
  /-- Far out the arc is the real line. -/
  eq_line : ∃ R : ℝ, ∀ t, R ≤ |t| → curve t = t
  /-- Two strands meet transversely. -/
  transverse : ∀ s t, s ≠ t → curve s = curve t → (conj (deriv curve s) * deriv curve t).im ≠ 0
  /-- There are no triple points. -/
  eq_or_eq : ∀ r s t, curve r = curve s → curve s = curve t → r = s ∨ s = t ∨ r = t
  /-- The real crossings, with the parameter of the upper strand first. -/
  real : Finset (ℝ × ℝ)
  /-- A crossing has two strands. -/
  ne_of_mem : ∀ x ∈ real, x.1 ≠ x.2
  /-- The two strands of a crossing meet. -/
  curve_eq : ∀ x ∈ real, curve x.1 = curve x.2
  /-- Only one of the two strands is the upper one. -/
  swap_notMem : ∀ x ∈ real, x.swap ∉ real

/-- Two signed words with the same Gauss diagram differ by the names of their arrows. -/
theorem LongGaussDiagram.exists_map_eq_of_ofWord_eq {ι κ : Type*} [DecidableEq ι]
    [DecidableEq κ] [Nonempty κ]
    {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {w' : List ((κ × ℤˣ) ⊕ (κ × ℤˣ))} (hw : Valid w)
    (hw' : Valid w') (h : ofWord w = ofWord w') :
    ∃ f : ι × ℤˣ → κ × ℤˣ, (∀ a ∈ arrows w, (f a).2 = a.2) ∧ w' = w.map (Sum.map f f) := by
  let r : ι × ℤˣ → ℕ × ℤˣ := fun a => ((tails w).idxOf a, a.2)
  let r' : κ × ℤˣ → ℕ × ℤˣ := fun a => ((tails w').idxOf a, a.2)
  have hr' : Set.InjOn r' (arrows w') := renumberSigned_injOn hw'
  have e : w.map (Sum.map r r) = w'.map (Sum.map r' r') := by
    rw [← word_ofWord_eq_map hw, ← word_ofWord_eq_map hw', h]
  have hex : ∀ a ∈ arrows w, ∃ b ∈ arrows w', r' b = r a := by
    intro a ha
    have h1 : Sum.inl (r a) ∈ w'.map (Sum.map r' r') := by
      rw [← e]
      exact List.mem_map.2 ⟨Sum.inl a, mem_tails.1 (hw.mem_arrows_iff.1 ha), rfl⟩
    obtain ⟨b | b, hb, hb'⟩ := List.mem_map.1 h1
    · exact ⟨b, arrowOf_mem_arrows hb, Sum.inl_injective hb'⟩
    · simp at hb'
  let f : ι × ℤˣ → κ × ℤˣ := fun a => Function.invFunOn r' (arrows w') (r a)
  have hf : ∀ a ∈ arrows w, f a ∈ arrows w' ∧ r' (f a) = r a := fun a ha =>
    ⟨Function.invFunOn_mem (hex a ha), Function.invFunOn_eq (hex a ha)⟩
  refine ⟨f, fun a ha => congrArg Prod.snd (hf a ha).2, ?_⟩
  have hlen : w'.length = w.length := by simpa using (congrArg List.length e).symm
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have h3 : i < w.length := hlen ▸ h1
  have h4 : Sum.map r r w[i] = Sum.map r' r' w'[i] := by
    have := List.getElem_of_eq e (i := i) (by simpa using h3)
    simpa using this
  rw [List.getElem_map]
  have hmem := List.getElem_mem h3
  have hmem' := List.getElem_mem h1
  generalize w[i] = x at h4 hmem
  generalize w'[i] = y at h4 hmem'
  rcases x with x | x <;> rcases y with y | y <;> simp only [Sum.map_inl, Sum.map_inr,
    reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h4 ⊢
  all_goals
    have h5 := hf x (arrowOf_mem_arrows hmem)
    exact hr' (arrowOf_mem_arrows hmem') h5.1 (h4.symm.trans h5.2.symm)

namespace PlaneDiagram

/-- The parameter of a crossing on its upper strand or on its lower one. -/
def strand (i : Bool) (x : ℝ × ℝ) : ℝ := cond i x.1 x.2

/-- The parameter at which an arc passes through a crossing: on the upper strand at the tail of
its arrow, on the lower strand at the head. -/
def passage : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ) → ℝ :=
  Sum.elim (fun a => a.1.1) fun a => a.1.2

variable {D : PlaneDiagram} {G : LongGaussDiagram}

/-- `a` consists of a real crossing of the diagram and its sign, which is positive if the turn from
the direction of the upper strand to that of the lower one is counterclockwise. -/
def IsSigned (D : PlaneDiagram) (a : (ℝ × ℝ) × ℤˣ) : Prop :=
  a.1 ∈ D.real ∧
    0 < ((a.2 : ℤ) : ℝ) * (conj (deriv D.curve a.1.1) * deriv D.curve a.1.2).im

/-- `G` is the Gauss diagram of the diagram `D`: its word lists the passages of the arc through
the real crossings, with their signs, in the order of their parameters. -/
def HasGaussDiagram (D : PlaneDiagram) (G : LongGaussDiagram) : Prop :=
  ∃ w : List (((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ)), (w.map passage).Pairwise (· < ·) ∧
    (∀ x, x ∈ w ↔ D.IsSigned (arrowOf x)) ∧ G = LongGaussDiagram.ofWord w

/-- A parameter over a real crossing is one of its two parameters. -/
theorem eq_or_eq_of_curve_eq {x : ℝ × ℝ} (hx : x ∈ D.real) {t : ℝ} (h : D.curve t = D.curve x.1) :
    t = x.1 ∨ t = x.2 := by
  rcases D.eq_or_eq t x.1 x.2 h (D.curve_eq x hx) with h1 | h1 | h1
  exacts [Or.inl h1, absurd h1 (D.ne_of_mem x hx), Or.inr h1]

/-- A crossing has only one sign. -/
theorem IsSigned.eq {a b : (ℝ × ℝ) × ℤˣ} (ha : D.IsSigned a) (hb : D.IsSigned b)
    (h : a.1 = b.1) : a = b := by
  obtain ⟨x, ε⟩ := a
  obtain ⟨y, ε'⟩ := b
  obtain rfl : x = y := h
  have h1 := ha.2
  have h2 := hb.2
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1 h2
  all_goals first | rfl | exact absurd h1 (by linarith)

/-- Every real crossing has a sign. -/
theorem exists_isSigned {x : ℝ × ℝ} (hx : x ∈ D.real) : ∃ ε, D.IsSigned (x, ε) := by
  rcases (D.transverse x.1 x.2 (D.ne_of_mem x hx) (D.curve_eq x hx)).lt_or_gt with h | h
  · exact ⟨-1, hx, by simpa using h⟩
  · exact ⟨1, hx, by simpa using h⟩

/-- The arc passes through the real crossings at different parameters. -/
theorem strand_inj {x y : ℝ × ℝ} (hx : x ∈ D.real) (hy : y ∈ D.real) {i j : Bool}
    (h : strand i x = strand j y) : x = y ∧ i = j := by
  have key : ∀ x ∈ D.real, ∀ y ∈ D.real, (x.1 = y.1 ∨ x.2 = y.2 → x = y) ∧ x.1 ≠ y.2 := by
    intro x hx y hy
    have hc := D.curve_eq x hx
    have hc' := D.curve_eq y hy
    have hne := D.ne_of_mem y hy
    have h1 : y.1 = x.1 ∨ y.1 = x.2 ∨ D.curve y.1 ≠ D.curve x.1 := by
      by_contra! h
      exact (eq_or_eq_of_curve_eq hx h.2.2).elim h.1 h.2.1
    have h2 : y.2 = x.1 ∨ y.2 = x.2 ∨ D.curve y.2 ≠ D.curve x.1 := by
      by_contra! h
      exact (eq_or_eq_of_curve_eq hx h.2.2).elim h.1 h.2.1
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | h)
      · refine Prod.ext h ?_
        rcases h2 with h2 | h2 | h2
        exacts [absurd (h.symm.trans h2.symm) hne, h2.symm, absurd (by rw [← hc', h]) h2]
      · refine Prod.ext ?_ h
        rcases h1 with h1 | h1 | h1
        exacts [h1.symm, absurd (h1.trans h) hne, absurd (by rw [hc', hc, h]) h1]
    · rcases h1 with h1 | h1 | h1
      · exact hne (h1.trans h)
      · exact D.swap_notMem x hx (by rwa [show x.swap = y from Prod.ext h1.symm h])
      · exact h1 (by rw [hc', h])
  cases i <;> cases j
  exacts [⟨(key x hx y hy).1 (Or.inr h), rfl⟩, absurd h.symm (key y hy x hx).2,
    absurd h (key x hx y hy).2, ⟨(key x hx y hy).1 (Or.inl h), rfl⟩]

/-- Different real crossings are different points. -/
theorem eq_of_curve_eq {x y : ℝ × ℝ} (hx : x ∈ D.real) (hy : y ∈ D.real)
    (h : D.curve x.1 = D.curve y.1) : x = y := by
  rcases eq_or_eq_of_curve_eq hy h with h1 | h1
  · exact (strand_inj hx hy (i := true) (j := true) h1).1
  · exact (strand_inj hx hy (i := true) (j := false) h1).1

/-- Different passages through real crossings have different parameters. -/
theorem passage_injOn : Set.InjOn passage {x | D.IsSigned (arrowOf x)} := by
  intro x hx y hy h
  have h1 := strand_inj (D := D) hx.1 hy.1 (i := x.isLeft) (j := y.isLeft) (by
    rcases x with a | a <;> rcases y with b | b <;> exact h)
  have h2 := IsSigned.eq hx hy h1.1
  rcases x with a | a <;> rcases y with b | b
  exacts [congrArg _ h2, absurd h1.2 (by simp), absurd h1.2 (by simp), congrArg _ h2]

/-- The passages can be listed in the order of their parameters. -/
theorem exists_word (D : PlaneDiagram) : ∃ w : List (((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ)),
    (w.map passage).Pairwise (· < ·) ∧ ∀ x, x ∈ w ↔ D.IsSigned (arrowOf x) := by
  have hfin : {x : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ) | D.IsSigned (arrowOf x)}.Finite := by
    refine ((D.real ×ˢ Finset.univ).disjSum (D.real ×ˢ Finset.univ)).finite_toSet.subset ?_
    rintro (a | a) ha <;> simpa using ⟨ha.1, Int.units_eq_one_or _⟩
  let w := hfin.toFinset.toList.insertionSort fun x y => passage x ≤ passage y
  have hw : ∀ x, x ∈ w ↔ D.IsSigned (arrowOf x) := fun x => by
    simp [w, List.mem_insertionSort]
  have hnd : w.Nodup := (List.perm_insertionSort _ _).nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨w, List.pairwise_map.2 ?_, hw⟩
  have hs : w.Pairwise fun x y => passage x ≤ passage y := by
    have : Std.Total fun x y : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ) => passage x ≤ passage y :=
      ⟨fun x y => le_total _ _⟩
    have : IsTrans _ fun x y : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ) => passage x ≤ passage y :=
      ⟨fun x y z => le_trans⟩
    exact List.pairwise_insertionSort _ _
  exact (hs.and hnd).imp_of_mem fun hx hy h =>
    h.1.lt_of_ne fun e => h.2 (D.passage_injOn ((hw _).1 hx) ((hw _).1 hy) e)

/-- In the word of a diagram every crossing has one upper and one lower passage. -/
theorem valid_word {w : List (((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ))}
    (hw : (w.map passage).Pairwise (· < ·)) (hmem : ∀ x, x ∈ w ↔ D.IsSigned (arrowOf x)) :
    Valid w := by
  have hnd : w.Nodup := List.Nodup.of_map _ (hw.imp ne_of_lt)
  have ht : (tails w).Nodup := hnd.filterMap fun a b c hb hc => by
    rw [Option.mem_def, Sum.getLeft?_eq_some_iff] at hb hc
    rw [hb, hc]
  have hh : (heads w).Nodup := hnd.filterMap fun a b c hb hc => by
    rw [Option.mem_def, Sum.getRight?_eq_some_iff] at hb hc
    rw [hb, hc]
  exact ⟨ht, (List.perm_ext_iff_of_nodup hh ht).2 fun a => by
    rw [mem_heads, mem_tails, hmem, hmem]
    rfl⟩

/-- **The Gauss diagram.**  Every long v-knot diagram has exactly one Gauss diagram. -/
theorem existsUnique_hasGaussDiagram (D : PlaneDiagram) : ∃! G, D.HasGaussDiagram G := by
  obtain ⟨w, hw, hmem⟩ := D.exists_word
  refine ⟨_, ⟨w, hw, hmem, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', hmem', rfl⟩
  have hp : w'.Perm w := (List.perm_ext_iff_of_nodup
    (List.Nodup.of_map _ (hw'.imp ne_of_lt)) (List.Nodup.of_map _ (hw.imp ne_of_lt))).2
      fun x => (hmem' x).trans (hmem x).symm
  rw [hp.eq_of_pairwise (fun x y _ _ h h' => absurd h' h.not_gt) (List.pairwise_map.1 hw')
    (List.pairwise_map.1 hw)]

end PlaneDiagram

end WKnot
