/-
Merging two finite linear orders by keys.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin

/-!
# Merging two orders of vertices

Two finite linear orders with monotone keys have a merge: one linear order on both, increasing on
each, in which a point of the first comes before one of the second exactly when its key is at
most the other's.  A key that is the greatest label up to a point is kept by an increasing map
whose image carries all the labels.

## Main definitions

* `ShortProofs.TuraevViro.prefixKey`: the greatest label up to a point.

## Main results

* `ShortProofs.TuraevViro.exists_merge`: the merge.
* `ShortProofs.TuraevViro.prefixKey_comp`: the key along an increasing map.
-/

noncomputable section

namespace ShortProofs.TuraevViro

open Function Set

variable {a b : ℕ}

/-- **Two finite orders with monotone keys have a merge.** -/
theorem exists_merge {κ₁ : Fin a → ℕ} {κ₂ : Fin b → ℕ} (h₁ : Monotone κ₁) (h₂ : Monotone κ₂) :
    ∃ (f : Fin a → Fin (a + b)) (g : Fin b → Fin (a + b)), StrictMono f ∧ StrictMono g ∧
      (∀ x y, f x ≠ g y) ∧ (∀ w, w ∈ range f ∨ w ∈ range g) ∧
      ∀ x y, f x < g y ↔ κ₁ x ≤ κ₂ y := by
  classical
  -- the places: the key, the part, the index
  let P : Fin a → ℕ ×ₗ ℕ ×ₗ ℕ := fun x => toLex (κ₁ x, toLex (0, x.val))
  let R : Fin b → ℕ ×ₗ ℕ ×ₗ ℕ := fun y => toLex (κ₂ y, toLex (1, y.val))
  have hP : StrictMono P := fun x y hxy => Prod.Lex.toLex_lt_toLex.2
    ((h₁ hxy.le).lt_or_eq.imp id fun h =>
      ⟨h, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Fin.lt_def.1 hxy⟩)⟩)
  have hR : StrictMono R := fun x y hxy => Prod.Lex.toLex_lt_toLex.2
    ((h₂ hxy.le).lt_or_eq.imp id fun h =>
      ⟨h, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Fin.lt_def.1 hxy⟩)⟩)
  have hne : ∀ x y, P x ≠ R y := fun x y h => by
    simp [P, R] at h
  have hlt : ∀ x y, P x < R y ↔ κ₁ x ≤ κ₂ y := fun x y => by
    simp [P, R, Prod.Lex.toLex_lt_toLex, le_iff_lt_or_eq]
  let s : Finset (ℕ ×ₗ ℕ ×ₗ ℕ) := Finset.univ.image (Sum.elim P R)
  have hcard : s.card = a + b := by
    rw [Finset.card_image_of_injective _ (hP.injective.sumElim hR.injective hne)]
    simp
  let o := s.orderIsoOfFin hcard
  have hPs : ∀ x, P x ∈ s := fun x => Finset.mem_image.2 ⟨Sum.inl x, Finset.mem_univ _, rfl⟩
  have hRs : ∀ y, R y ∈ s := fun y => Finset.mem_image.2 ⟨Sum.inr y, Finset.mem_univ _, rfl⟩
  refine ⟨fun x => o.symm ⟨P x, hPs x⟩, fun y => o.symm ⟨R y, hRs y⟩,
    fun x y h => o.symm.strictMono (hP h), fun x y h => o.symm.strictMono (hR h),
    fun x y h => hne x y (congrArg Subtype.val (o.symm.injective h)), fun w => ?_,
    fun x y => o.symm.lt_iff_lt.trans (hlt x y)⟩
  obtain ⟨x | y, -, hz⟩ := Finset.mem_image.1 (o w).2
  · exact Or.inl ⟨x, (congrArg o.symm (Subtype.ext hz)).trans (o.symm_apply_apply w)⟩
  · exact Or.inr ⟨y, (congrArg o.symm (Subtype.ext hz)).trans (o.symm_apply_apply w)⟩

/-- The greatest label up to a point. -/
def prefixKey (L : Fin a → ℕ) (x : Fin a) : ℕ :=
  (Finset.Iic x).sup L

/-- The key increases. -/
theorem prefixKey_monotone (L : Fin a → ℕ) : Monotone (prefixKey L) := fun _ _ h =>
  Finset.sup_mono (Finset.Iic_subset_Iic.2 h)

/-- A label that is nowhere exceeded before its point is the key there. -/
theorem prefixKey_eq_self {L : Fin a → ℕ} {x : Fin a} (h : ∀ c ≤ x, L c ≤ L x) :
    prefixKey L x = L x :=
  le_antisymm (Finset.sup_le fun c hc => h c (Finset.mem_Iic.1 hc))
    (Finset.le_sup (f := L) (Finset.mem_Iic.2 le_rfl))

/-- **The key along an increasing map** whose image carries all the labels. -/
theorem prefixKey_comp {e : Fin a → Fin b} (he : StrictMono e) {L : Fin b → ℕ}
    (hL : ∀ z, L z ≠ 0 → z ∈ range e) (x : Fin a) :
    prefixKey L (e x) = prefixKey (L ∘ e) x := by
  refine le_antisymm (Finset.sup_le fun z hz => ?_) (Finset.sup_le fun c hc =>
    Finset.le_sup (f := L) (Finset.mem_Iic.2 (he.monotone (Finset.mem_Iic.1 hc))))
  rcases eq_or_ne (L z) 0 with h | h
  · exact h.le.trans (Nat.zero_le _)
  · obtain ⟨c, rfl⟩ := hL z h
    exact Finset.le_sup (f := L ∘ e) (Finset.mem_Iic.2 (he.le_iff_le.1 (Finset.mem_Iic.1 hz)))

end ShortProofs.TuraevViro
