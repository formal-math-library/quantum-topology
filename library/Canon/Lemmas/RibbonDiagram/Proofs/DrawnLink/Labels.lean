/-
Labels that the code of a sliced diagram keeps along its strands.
-/
import Canon.Bridge.Proofs.Diagram.SlicedCodeJoins

/-!
# Labels kept by the code of a sliced diagram

The code of the part of a sliced diagram below a line joins the places, which are the slots of the
crossings and the points of the line, in pairs.  Labels of the places that are equal on every pair
stay so when a crossing, a minimum or a maximum is put on top, provided that the new places get
fitting labels.

## Main results

* `Canon.SlicedTangle.PartialCode.Keeps.addCrossing`, `Canon.SlicedTangle.PartialCode.Keeps.addCup`,
  `Canon.SlicedTangle.PartialCode.Keeps.addCap`: labels after one more slice.
-/

universe u

namespace Canon.SlicedTangle

namespace PartialCode

variable {κ : Type u} {α : Type*} {t l r : List (TangleEnd κ)} {a b : TangleEnd κ}

/-- Two places that the code joins have the same label. -/
def Keeps (p : PartialCode ([] : List (TangleEnd κ)) t) (φ : Place → α) : Prop :=
  ∀ x y, p.Joins x y → φ x = φ y

/-- No place is joined to itself. -/
theorem joins_ne {p : PartialCode ([] : List (TangleEnd κ)) t} {x y : Place} (h : p.Joins x y) :
    x ≠ y := by
  rintro rfl
  simpa using h.placeOut_eq

/-- Every place has one partner, so one partner with the same label is enough. -/
private theorem keeps_of_exists {p : PartialCode ([] : List (TangleEnd κ)) t} {φ : Place → α}
    (h : ∀ x, p.IsPlace x → ∃ y, p.Joins x y ∧ φ x = φ y) : p.Keeps φ := fun x y hxy => by
  obtain ⟨z, hz, he⟩ := h x hxy.isPlace
  rwa [hxy.unique hz]

/-- Labels after a crossing: the old places keep theirs, the two lower slots of the crossing being
the old points, and each of the two new points has the label of the upper slot below it. -/
theorem Keeps.addCrossing {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))}
    {φ φ' : Place → α} (h : p.Keeps φ) (o : Bool)
    (hφ : ∀ x, p.IsPlace x → φ' (crossingShift l.length p.1 (firstSlot a b o) x) = φ x)
    (h₂ : φ' (.inr l.length) = φ' (.inl (p.1, 2 - firstSlot a b o)))
    (h₁ : φ' (.inr (l.length + 1)) = φ' (.inl (p.1, 1 - firstSlot a b o))) :
    (p.addCrossing l r a b o).Keeps φ' := by
  have hnum : (p.addCrossing l r a b o).1 = p.1 + 1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have old : ∀ x, p.IsPlace x → ∃ y,
      (p.addCrossing l r a b o).Joins (crossingShift l.length p.1 (firstSlot a b o) x) y ∧
        φ' (crossingShift l.length p.1 (firstSlot a b o) x) = φ' y := fun x hx => by
    obtain ⟨y, hy⟩ := hx.exists_joins
    exact ⟨_, joins_addCrossing l r a b o hy, by rw [hφ x hx, hφ y hy.symm.isPlace, h x y hy]⟩
  obtain ⟨j₂, j₁⟩ := joins_addCrossing_left l r a b o p
  have hl : p.IsPlace (.inr l.length) := by simp [IsPlace]
  have hl' : p.IsPlace (.inr (l.length + 1)) := by simp [IsPlace]
  refine keeps_of_exists fun x hx => ?_
  rcases x with ⟨c, q⟩ | j
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (show c < p.1 + 1 from hnum ▸ hx) with hc | rfl
    · exact old (.inl (c, q)) hc
    · obtain ⟨i, rfl⟩ : ∃ i, q = i - firstSlot a b o := ⟨q + firstSlot a b o, by simp⟩
      fin_cases i
      · simpa [crossingShift] using old _ hl'
      · exact ⟨_, j₁.symm, h₁.symm⟩
      · exact ⟨_, j₂.symm, h₂.symm⟩
      · simpa [crossingShift] using old _ hl
  · by_cases hj : j = l.length
    · exact hj ▸ ⟨_, j₂, h₂⟩
    by_cases hj' : j = l.length + 1
    · exact hj' ▸ ⟨_, j₁, h₁⟩
    simpa [crossingShift, hj, hj'] using old (.inr j) (by simpa [IsPlace] using hx)

/-- Labels after a minimum: the old places keep theirs, and the two new points have one label. -/
theorem Keeps.addCup {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))}
    {φ φ' : Place → α} (h : p.Keeps φ)
    (hφ : ∀ x, p.IsPlace x → φ' (cupShift l.length x) = φ x)
    (h₁ : φ' (.inr l.length) = φ' (.inr (l.length + 1))) :
    (p.addCup l r a).Keeps φ' := by
  have hnum : (p.addCup l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have old : ∀ x, p.IsPlace x → ∃ y, (p.addCup l r a).Joins (cupShift l.length x) y ∧
      φ' (cupShift l.length x) = φ' y := fun x hx => by
    obtain ⟨y, hy⟩ := hx.exists_joins
    exact ⟨_, joins_addCup l r a hy, by rw [hφ x hx, hφ y hy.symm.isPlace, h x y hy]⟩
  have j₁ := joins_addCup_new l r a p
  refine keeps_of_exists fun x hx => ?_
  rcases x with ⟨c, q⟩ | j
  · exact old (.inl (c, q)) (show c < p.1 from hnum ▸ hx)
  · have hx' : j < l.length + (r.length + 2) := by simpa [IsPlace] using hx
    rcases lt_trichotomy j l.length with hj | rfl | hj
    · simpa [cupShift, hj] using old (.inr j) (by simp [IsPlace]; omega)
    · exact ⟨_, j₁, h₁⟩
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with rfl | hj'
    · exact ⟨_, j₁.symm, h₁.symm⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
    simpa [cupShift, show ¬ i < l.length by omega] using
      old (.inr i) (by simp [IsPlace]; omega)

/-- Labels after a maximum: the labels of the two points that it joins become equal. -/
theorem Keeps.addCap {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    {φ φ' : Place → α} {g : α → α} (h : p.Keeps φ)
    (hφ : ∀ x, p.IsPlace x → x ≠ .inr l.length → x ≠ .inr (l.length + 1) →
      φ' (capShift l.length x) = g (φ x))
    (hg : g (φ (.inr l.length)) = g (φ (.inr (l.length + 1)))) :
    (p.addCap l r a).Keeps φ' := by
  have hnum : (p.addCap l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have hl : p.IsPlace (.inr l.length) := by simp [IsPlace]
  have hl' : p.IsPlace (.inr (l.length + 1)) := by simp [IsPlace]
  have old : ∀ x, p.IsPlace x → x ≠ .inr l.length → x ≠ .inr (l.length + 1) → ∃ y,
      (p.addCap l r a).Joins (capShift l.length x) y ∧ φ' (capShift l.length x) = φ' y := by
    intro x hx h0 h1
    obtain ⟨y, hy⟩ := hx.exists_joins
    by_cases hy0 : y = .inr l.length
    · subst hy0
      obtain ⟨z, hz⟩ := hl'.exists_joins
      have hz0 : z ≠ .inr l.length := fun e => h1 (hy.symm.unique (e ▸ hz).symm)
      have hz1 : z ≠ .inr (l.length + 1) := (joins_ne hz).symm
      exact ⟨_, joins_addCap_of_bridge l r a hy hz h0 h1 hz0 hz1, by
        rw [hφ x hx h0 h1, hφ z hz.symm.isPlace hz0 hz1, h _ _ hy, hg, h _ _ hz]⟩
    by_cases hy1 : y = .inr (l.length + 1)
    · subst hy1
      obtain ⟨z, hz⟩ := hl.exists_joins
      have hz1 : z ≠ .inr (l.length + 1) := fun e => h0 (hy.symm.unique (e ▸ hz).symm)
      have hz0 : z ≠ .inr l.length := (joins_ne hz).symm
      exact ⟨_, (joins_addCap_of_bridge l r a hz.symm hy.symm hz0 hz1 h0 h1).symm, by
        rw [hφ x hx h0 h1, hφ z hz.symm.isPlace hz0 hz1, h _ _ hy, ← hg, h _ _ hz]⟩
    exact ⟨_, joins_addCap_of_kept l r a hy h0 h1 hy0 hy1, by
      rw [hφ x hx h0 h1, hφ y hy.symm.isPlace hy0 hy1, h _ _ hy]⟩
  refine keeps_of_exists fun x hx => ?_
  rcases x with ⟨c, q⟩ | j
  · exact old (.inl (c, q)) (show c < p.1 from hnum ▸ hx) Sum.inl_ne_inr Sum.inl_ne_inr
  · have hx' : j < l.length + r.length := by simpa [IsPlace] using hx
    rcases lt_or_ge j l.length with hj | hj
    · simpa [capShift, hj] using old (.inr j) (by simp [IsPlace]; omega)
        (by simp; omega) (by simp; omega)
    · simpa [capShift, show ¬ j + 2 < l.length by omega] using old (.inr (j + 2))
        (by simp [IsPlace]; omega) (by simp; omega) (by simp; omega)

end PartialCode

end Canon.SlicedTangle
