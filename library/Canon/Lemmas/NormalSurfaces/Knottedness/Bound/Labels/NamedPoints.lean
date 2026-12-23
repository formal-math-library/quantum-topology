/-
The named points of a labelling as a pattern of copies.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Labels.Flow

/-!
# Named points

The copies that a labelling gives are its named points, each once: a copy has for its position
the number of named points before its point.

## Main definitions

* `PatternedComplex.Pattern.namedPoint`: the point of a copy.

## Main results

* `PatternedComplex.Pattern.val_namedPoint`: its position.
* `PatternedComplex.Pattern.namedPoint_lt_iff`: the copies below a gap.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv

variable {C : PatternedComplex} {P : C.Pattern}

/-- The copies below a gap are no more than below a later one. -/
theorem copiesBelow_le (w : Point P.count → ℕ) {x y : Place P.count} (h : x.1 = y.1)
    (hle : x.2.1 ≤ y.2.1) : P.copiesBelow w x ≤ P.copiesBelow w y := by
  obtain ⟨d, i⟩ := x
  obtain ⟨e, j⟩ := y
  obtain rfl : d = e := h
  simp only [copiesBelow, ← Nat.cast_sum, Nat.cast_le]
  refine Finset.sum_le_sum_of_subset fun k hk => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hle ⊢
  omega

variable {hA : IsArcSystem P.arc} {ℓ : Point P.count → Bool}
  (hℓ : (P.selfCarrier hA).SolvesMatching (P.labelWeight ℓ))

/-- The point of the surface of a copy. -/
def namedPoint (u : Point (Carrier.blow hℓ).count) : Point P.count :=
  (((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).symm u).1

/-- A copy of a named point has that point. -/
theorem namedPoint_copyPoint (q : Point P.count) (c : Fin (P.labelWeight ℓ q)) :
    namedPoint hℓ ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ) ⟨q, c⟩) = q :=
  congrArg Sigma.fst (Equiv.symm_apply_apply _ _)

/-- A copy is on the dart of its point. -/
theorem fst_namedPoint (u : Point (Carrier.blow hℓ).count) : (namedPoint hℓ u).1 = u.1 := by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  exact congrArg Sigma.fst (namedPoint_copyPoint hℓ q c)

/-- Copies are of named points. -/
theorem label_namedPoint (u : Point (Carrier.blow hℓ).count) : ℓ (namedPoint hℓ u) = true := by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  refine (congrArg ℓ (namedPoint_copyPoint hℓ q c)).trans ?_
  have hc : c.1 < P.labelWeight ℓ q := c.2
  by_contra hq
  simp [labelWeight, hq] at hc

/-- The position of a copy counts the named points before its point. -/
theorem val_namedPoint (u : Point (Carrier.blow hℓ).count) :
    (u.2.1 : ℤ) = P.copiesBelow (P.labelWeight ℓ) (P.gapBefore (namedPoint hℓ u)) := by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  refine ((congrArg Nat.cast (Carrier.copyPoint_val _ _ q c)).trans ?_).trans
    (congrArg (fun r => P.copiesBelow (P.labelWeight ℓ) (P.gapBefore r))
      (namedPoint_copyPoint hℓ q c)).symm
  have hc : c.1 < P.labelWeight ℓ q := c.2
  have hle : P.labelWeight ℓ q ≤ 1 := by unfold labelWeight; split_ifs <;> omega
  rw [show c.1 = 0 by omega, copiesBelow, ← Nat.cast_sum, Nat.add_zero]
  rfl

/-- A named point has one copy. -/
theorem namedPoint_injective : Function.Injective (namedPoint hℓ) := fun u v e => by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  obtain ⟨⟨r, d⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective v
  obtain rfl : q = r :=
    (namedPoint_copyPoint hℓ q c).symm.trans (e.trans (namedPoint_copyPoint hℓ r d))
  have hc : c.1 < P.labelWeight ℓ q := c.2
  have hd : d.1 < P.labelWeight ℓ q := d.2
  have hle : P.labelWeight ℓ q ≤ 1 := by unfold labelWeight; split_ifs <;> omega
  rw [show c = d from Fin.ext (by omega)]

/-- The other end of a copy of an arc. -/
theorem namedPoint_arc (u : Point (Carrier.blow hℓ).count) :
    namedPoint hℓ ((Carrier.blow hℓ).arc u) = P.arc (namedPoint hℓ u) := by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  exact ((congrArg (namedPoint hℓ) (Carrier.blow_arc_copyPoint hℓ q c)).trans
    (namedPoint_copyPoint hℓ _ _)).trans (congrArg P.arc (namedPoint_copyPoint hℓ q c).symm)

/-- The other side of a copy. -/
theorem namedPoint_flipPoint (u : Point (Carrier.blow hℓ).count) :
    namedPoint hℓ ((Carrier.blow hℓ).flipPoint u) = P.flipPoint (namedPoint hℓ u) := by
  obtain ⟨⟨q, c⟩, rfl⟩ := ((P.selfCarrier hA).copyPoint (P.labelWeight ℓ)).surjective u
  exact ((congrArg (namedPoint hℓ) (Carrier.flipPoint_blow_copyPoint hℓ q c)).trans
    (namedPoint_copyPoint hℓ _ _)).trans (congrArg P.flipPoint (namedPoint_copyPoint hℓ q c).symm)

/-- The copies below a gap are those whose points are below it. -/
theorem namedPoint_lt_iff {u : Point (Carrier.blow hℓ).count} {x : Place P.count}
    (h : x.1 = u.1) :
    (namedPoint hℓ u).2.1 < x.2.1 ↔ (u.2.1 : ℤ) < P.copiesBelow (P.labelWeight ℓ) x := by
  have hv := val_namedPoint hℓ u
  have hd : x.1 = (namedPoint hℓ u).1 := h.trans (fst_namedPoint hℓ u).symm
  constructor
  · intro hlt
    have h₁ := copiesBelow_le (P.labelWeight ℓ) (x := (namedPoint hℓ u).place) (y := x) hd.symm
      (by simp only [Point.place, Fin.val_succ]; omega)
    rw [copiesBelow_place, show P.labelWeight ℓ (namedPoint hℓ u) = 1 from
      if_pos (label_namedPoint hℓ u)] at h₁
    push_cast at h₁
    omega
  · intro hlt
    by_contra hge
    have h₁ := copiesBelow_le (P.labelWeight ℓ) (x := x) (y := P.gapBefore (namedPoint hℓ u)) hd
      (by simp only [gapBefore, Fin.val_castSucc]; omega)
    omega

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
