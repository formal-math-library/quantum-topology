/-
The double points of a tangle with a given code.
-/
import Canon.Lemmas.Tangle.BigonCrossings
import Canon.Lemmas.Tangle.CrossingMatch
import Canon.Lemmas.Tangle.SameCode.Layout

/-!
# The double points of a tangle with a code

A code placed on a tangle lists the double points of the plane diagram: the places of the strands in
front and behind, and the signs.

## Main definitions and results

* `TangleB.RawPD.upperEnd`, `TangleB.RawPD.lowerEnd`: the strands in front and behind at a crossing.
* `TangleB.RawPD.IsMarking.hasDoublePoints`: the crossings of the code list the double points.
* `TangleB.HasDoublePoints.congr`: the places of the double points up to periods.
-/

open Set Diagram Diagram.Layout

noncomputable section

namespace TangleB

variable {a b k l : ℕ} {T : TangleB k l}

namespace SamePlace

variable {u v w : Place k l}

theorem symm (h : SamePlace u v) : SamePlace v u := ⟨h.1.symm, h.1 ▸ h.2.symm⟩

theorem trans (h : SamePlace u v) (h' : SamePlace v w) : SamePlace u w :=
  ⟨h.1.trans h'.1, SameParam.trans h.2 (h.1 ▸ h'.2)⟩

/-- One place gives one point of the tangle. -/
theorem curve_eq (T : TangleB k l) (h : SamePlace u v) : T.curve u.1 u.2 = T.curve v.1 v.2 := by
  rw [← h.1]
  exact T.curve_eq_of_sameParam h.2

/-- One place gives one velocity of the tangle. -/
theorem deriv_eq (T : TangleB k l) (h : SamePlace u v) :
    deriv (T.curve u.1) u.2 = deriv (T.curve v.1) v.2 := by
  rw [← h.1]
  exact T.deriv_curve_eq_of_sameParam h.2

end SamePlace

/-- The list of the double points depends on their places only. -/
theorem HasDoublePoints.congr {Γ : Type} {upper lower upper' lower' : Γ → Place k l}
    {positive : Γ → Bool}
    (h : T.HasDoublePoints upper lower positive) (hu : ∀ c, SamePlace (upper c) (upper' c))
    (hl : ∀ c, SamePlace (lower c) (lower' c)) : T.HasDoublePoints upper' lower' positive where
  meet c := by
    rw [← (hu c).curve_eq T, ← (hl c).curve_eq T]
    exact h.meet c
  front c := by
    rw [← (hu c).curve_eq T, ← (hl c).curve_eq T]
    exact h.front c
  sign c := by
    rw [← (hu c).deriv_eq T, ← (hl c).deriv_eq T]
    exact h.sign c
  immersed := h.immersed
  complete u v hu' hv' huv := (h.complete u v hu' hv' huv).imp_right fun ⟨c, hc⟩ => ⟨c, hc.imp
    (fun h => ⟨h.1.trans (hu c), h.2.trans (hl c)⟩) fun h => ⟨h.1.trans (hl c), h.2.trans (hu c)⟩⟩

namespace RawPD

variable {P : RawPD a b} {o : P.Orientation} {comp : P.Dart → Fin k ⊕ Fin l} {par : P.Dart → ℝ}

/-- An end of the strand in front at a crossing. -/
def upperEnd (P : RawPD a b) (c : P.Crossing) : P.Crossing × ZMod 4 :=
    (c, if P.oddOver c then 1 else 0)

/-- An end of the strand behind at a crossing. -/
def lowerEnd (P : RawPD a b) (c : P.Crossing) : P.Crossing × ZMod 4 :=
    (c, if P.oddOver c then 0 else 1)

/-- The place of a dart. -/
def place (comp : P.Dart → Fin k ⊕ Fin l) (par : P.Dart → ℝ) (x : P.Crossing × ZMod 4) :
    Place k l :=
  (comp (Sum.inl x), par (Sum.inl x))

/-- The sign of a crossing. -/
def isPositive (o : P.Orientation) (c : P.Crossing) : Bool :=
  (o.out (Sum.inl (c, 0)) == o.out (Sum.inl (c, 1))) != P.oddOver c

namespace IsMarking

/-- The strand in front at a crossing is in front. -/
theorem inFront (hm : P.IsMarking o T comp par) (c : P.Crossing) :
    InFront (markPoint T comp par (Sum.inl (P.upperEnd c)))
      (markPoint T comp par (Sum.inl (P.lowerEnd c))) := by
  have h1 := hm.markPoint_zero_one c
  have h2 : P.oddOver c = true ↔ InFront (markPoint T comp par (Sum.inl (c, 1)))
    (markPoint T comp par (Sum.inl (c, 0))) := hm.2.2.2.1 c
  unfold upperEnd lowerEnd
  split_ifs with h
  · exact h2.1 h
  · exact (not_inFront_iff h1.1 h1.2).1 fun h' => h (h2.2 h')

/-- A crossing on an arc is not at its ends. -/
theorem par_mem_Ioo (hm : P.IsMarking o T comp par) (x : P.Crossing × ZMod 4) {i : Fin k}
    (h : comp (Sum.inl x) = Sum.inl i) : par (Sum.inl x) ∈ Ioo (0 : ℝ) 1 := by
  have hx := hm.proj_markPoint_mem_crossings x
  rw [markPoint, h] at hx
  exact T.mem_Ioo_of_proj_arc_mem_crossings (hm.2.1 _) hx

/-- The strands at the crossings are at different places. -/
theorem eq_of_samePlace (hm : P.IsMarking o T comp par) {u v : P.Crossing ⊕ P.Crossing}
    (h : SamePlace (place comp par (Sum.elim P.upperEnd P.lowerEnd u))
      (place comp par (Sum.elim P.upperEnd P.lowerEnd v))) : u = v := by
  have h1 : markPoint T comp par (Sum.inl (Sum.elim P.upperEnd P.lowerEnd u)) =
    markPoint T comp par (Sum.inl (Sum.elim P.upperEnd P.lowerEnd v)) := h.curve_eq T
  have h2 := hm.fst_eq_of_proj_markPoint_eq (congrArg proj h1)
  have h3 : ∀ c, markPoint T comp par (Sum.inl (P.upperEnd c)) ≠
      markPoint T comp par (Sum.inl (P.lowerEnd c)) := fun c h =>
    (hm.inFront c).2.ne (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h)
  rcases u with c | c <;> rcases v with c' | c' <;> obtain rfl : c = c' := h2
  · rfl
  · exact absurd h1 (h3 c)
  · exact absurd h1.symm (h3 c)
  · rfl

/-- **The crossings of a code list the double points of the tangle.** -/
theorem hasDoublePoints (hm : P.IsMarking o T comp par) (hT : T.HasGenericProjection) :
    T.HasDoublePoints (fun c => place comp par (P.upperEnd c))
      (fun c => place comp par (P.lowerEnd c)) (isPositive o) := by
  refine ⟨fun c => (hm.inFront c).1, fun c => (hm.inFront c).2, fun c => ?_, fun x t ht => ?_,
    fun u v hu hv huv => ?_⟩
  · have h01 := hm.markPoint_zero_one c
    have hne := hT.2.1 _ (hm.markPoint_mem_jets (Sum.inl (c, 0))) _
      (hm.markPoint_mem_jets (Sum.inl (c, 1))) h01.1 h01.2
    have h5 := hm.2.2.2.2.1 c
    simp only [place, upperEnd, lowerEnd, isPositive]
    cases P.oddOver c
    · exact ⟨by simpa using hne, by simpa using h5⟩
    · rw [if_pos rfl, if_pos rfl, det2_antisymm, neg_ne_zero, neg_pos, ← not_le, le_iff_lt_or_eq,
        or_iff_left hne.symm, ← h5]
      exact ⟨hne, by simp⟩
  · rcases x with i | j
    · exact hT.1 _ (Or.inl ⟨i, t, ht, rfl⟩)
    · exact hT.1 _ (Or.inr ⟨j, t, rfl⟩)
  · by_cases hp : T.curve u.1 u.2 = T.curve v.1 v.2
    · exact Or.inl (T.curve_eq_imp hu hv hp)
    have hu' := T.curve_mem_carrier_of_mem_familyDomain hu
    obtain ⟨c, -, hc⟩ := hm.2.2.2.2.2.1.surjOn
      ⟨_, hu', _, T.curve_mem_carrier_of_mem_familyDomain hv, hp, rfl, huv.symm⟩
    have key : ∀ w : Place k l, w.2 ∈ familyDomain w.1 →
        proj (T.curve w.1 w.2) = proj (T.curve u.1 u.2) →
        SamePlace w (place comp par (P.upperEnd c)) ∨
          SamePlace w (place comp par (P.lowerEnd c)) := by
      intro w hw hwu
      have h1 : ∀ x : P.Crossing × ZMod 4, T.curve w.1 w.2 = markPoint T comp par (Sum.inl x) →
          SamePlace w (place comp par x) := fun x hx =>
        T.curve_eq_imp hw (hm.par_mem_familyDomain (Sum.inl x)) hx
      rcases hT.2.2 _ (T.curve_mem_carrier_of_mem_familyDomain hw) _
        (hm.markPoint_mem_carrier (Sum.inl (P.upperEnd c))) _
        (hm.markPoint_mem_carrier (Sum.inl (P.lowerEnd c)))
        ((hwu.trans hc.symm).trans (hm.proj_markPoint_eq (P.upperEnd c)).symm)
          (hm.inFront c).1 with h | h | h
      · exact Or.inl (h1 _ h)
      · exact absurd (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h) (hm.inFront c).2.ne
      · exact Or.inr (h1 _ h)
    refine Or.inr ⟨c, ?_⟩
    rcases key u hu rfl with h | h <;> rcases key v hv huv.symm with h' | h'
    · exact absurd ((h.trans h'.symm).curve_eq T) hp
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd ((h.trans h'.symm).curve_eq T) hp

end IsMarking

end RawPD

end TangleB
