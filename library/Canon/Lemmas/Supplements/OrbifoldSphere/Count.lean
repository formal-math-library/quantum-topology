/-
The state sum of the group of order two on the boundary of the 4-simplex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.GroupModel
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Graph

/-!
# The state sum of the group of order two on the boundary of the 4-simplex

A line of the foam dual to the boundary of the 4-simplex has as label two elements of `ℤ/2`.  At the
points the labels fit exactly when they are the differences of a function on the vertices along the
edges of the triangles, so there are sixteen choices of labels that fit at all points.

## Main results

* `Supplements.sum_prod_pointEntry`: the state sum is `16`.
-/

open CategoryTheory MonoidalCategory DefectTQFT.RelationModel DefectTQFT.SphereDual

noncomputable section

namespace Supplements

/-- The labels `p` and `q` below and above a positive point fit. -/
abbrev Fits (p q : (Fin 2 × Fin 2) × Fin 2 × Fin 2) : Prop :=
  p.1.2 = p.2.1 + p.2.2 ∧ q = ((p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1))

theorem twoAlpha_apply (p q : (Fin 2 × Fin 2) × Fin 2 × Fin 2) :
    twoAlpha p q = if Fits p q then 1 else 0 := by
  have h : ∀ p q : (Fin 2 × Fin 2) × Fin 2 × Fin 2, (if p.1.2 = p.2.1 + p.2.2 then
      ({((p.1.1 + p.2.1, p.2.2), (p.1.1, p.2.1))} : Multiset ((Fin 2 × Fin 2) × Fin 2 × Fin 2))
        else 0).count q = if Fits p q then 1 else 0 := by decide +kernel
  exact (congrArg Nat.cast (h p q)).trans (by split_ifs <;> simp)

theorem twoAlphaBar_apply (p q : (Fin 2 × Fin 2) × Fin 2 × Fin 2) :
    twoAlphaBar p q = if Fits q p then 1 else 0 := by
  have h : ∀ p q : (Fin 2 × Fin 2) × Fin 2 × Fin 2, (if p.1.1 = p.2.1 + p.2.2 then
      ({((p.2.1, p.2.2 + p.1.2), (p.2.2, p.1.2))} : Multiset ((Fin 2 × Fin 2) × Fin 2 × Fin 2))
        else 0).count q = if Fits q p then 1 else 0 := by decide +kernel
  exact (congrArg Nat.cast (h p q)).trans (by split_ifs <;> simp)

/-- The values at the two ribbons at a base of a coupon. -/
def basePair {X : Type} (l : Fin 10 → X) (c : Fin 5) (top : Bool) : X × X :=
  (l (ports c top).headI, l (ports c top).tail.headI)

/-- The labels of the lines fit at a point. -/
abbrev FitsAt (l : Fin 10 → Fin 2 × Fin 2) (c : Fin 5) : Prop :=
  if (-1 : ℤˣ) ^ (c : ℕ) = 1 then Fits (basePair l c false) (basePair l c true)
  else Fits (basePair l c true) (basePair l c false)

/-- The labels of all lines, given those of the lines dual to `012` and `034`. -/
def lineLabels (z : (Fin 2 × Fin 2) × Fin 2 × Fin 2) : Fin 10 → Fin 2 × Fin 2 :=
  let a := z.1.1
  let b := z.1.1 + z.1.2
  let c := z.2.1
  let d := z.2.1 + z.2.2
  ![(a + c, c + d), (a + b, b + c), (b, b + d), (a, a + c), (b + c, c + d), (a + b, b + d),
    (c, c + d), (b, b + c), (a, a + d), (a, a + b)]

theorem fitsAt_lineLabels (z : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (c : Fin 5) :
    FitsAt (lineLabels z) c := by
  revert z c
  decide +kernel

theorem eq_lineLabels {l : Fin 10 → Fin 2 × Fin 2} (h : ∀ c, FitsAt l c) :
    lineLabels (l 9, l 6) = l := by
  obtain ⟨e0, f0⟩ : Fits (l 5, l 4) (l 0, l 1) := h 0
  obtain ⟨e2, f2⟩ : Fits (l 8, l 0) (l 6, l 3) := h 2
  obtain ⟨-, f3⟩ : Fits (l 8, l 5) (l 2, l 9) := h 3
  obtain ⟨-, f4⟩ : Fits (l 3, l 1) (l 7, l 9) := h 4
  simp only [Prod.mk.injEq] at e0 e2 f0 f2 f3 f4
  have key : ∀ p q r s : Fin 2, lineLabels ((p, q), p + (q + r), s) =
      ![(q + r, s), (q, r), (p + q, r + s), (p, q + r), (r, s), (q, r + s), (p + (q + r), s),
        (p + q, r), (p, q + r + s), (p, q)] := by decide +kernel
  have h0 := f0.1
  have h6 : l 6 = ((l 8).1 + ((l 5).1 + (l 4).1), (l 4).2) := by simpa [h0] using f2.1
  rw [f3.2, h6, key]
  funext i
  fin_cases i
  exacts [f0.1.symm, f0.2.symm, by simp [f3.1, e0], by simp [f2.2, h0], rfl, Prod.ext rfl e0.symm,
    h6.symm, by simp [f4.1, f0.2, f2.2], Prod.ext rfl (by simp [e2, h0]), f3.2.symm]

/-- The entry of the coupon of a point of the foam. -/
def pointEntry (c : Fin 5) : twoLine ⊗ twoLine ⟶ twoLine ⊗ twoLine :=
  if (-1 : ℤˣ) ^ (c : ℕ) = 1 then twoAlpha else twoAlphaBar

/-- **The state sum on the boundary of the 4-simplex.** -/
theorem sum_prod_pointEntry : ∑ l : Fin 10 → Fin 2 × Fin 2,
    ∏ c, pointEntry c (basePair l c false) (basePair l c true) = 16 := by
  have h : ∀ l c, pointEntry c (basePair l c false) (basePair l c true) =
      if FitsAt l c then 1 else 0 := fun l c => by
    unfold pointEntry FitsAt
    split_ifs <;> simp_all [twoAlpha_apply, twoAlphaBar_apply]
  simp only [h, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_imp_iff,
    Finset.sum_boole]
  rw [Finset.card_nbij' (t := Finset.univ) (fun l => (l 9, l 6)) lineLabels
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    (fun z _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fitsAt_lineLabels z⟩))
    (fun l hl => eq_lineLabels (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).2) fun z _ => ?_]
  · simp
  · revert z
    decide +kernel

end Supplements

end
