/-
The union of two complexes along a common subcomplex exists.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.Pushout
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort

/-!
# Amalgamation of two ordered complexes

Two increasing maps out of one finite linear order extend to increasing maps into a common one in
which their images meet only in the image of that order.  So two complexes on ordered vertices
with a common subcomplex have a union along it.

## Main results

* `TuraevViro.Excision.exists_amalgam`: the amalgam of two orders of vertices.
-/

noncomputable section

namespace TuraevViro.Excision

variable {a b c : ℕ}

section Slot

variable (i : Fin c → Fin a)

/-- The number of points of the common order before a point. -/
def slot (x : Fin a) : ℕ := (Finset.univ.filter fun z => i z < x).card

/-- The slot is monotone. -/
theorem slot_mono {x y : Fin a} (h : x ≤ y) : slot i x ≤ slot i y :=
  Finset.card_le_card fun z hz => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact lt_of_lt_of_le hz h

/-- A point of the common order has its own number as slot. -/
theorem slot_apply {i : Fin c → Fin a} (hi : StrictMono i) (z : Fin c) : slot i (i z) = z := by
  have : (Finset.univ.filter fun w => i w < i z) = Finset.Iio z := by
    ext w
    simp [hi.lt_iff_lt]
  rw [slot, this, Fin.card_Iio]

/-- The slot increases past a point of the common order. -/
theorem slot_lt_slot {x : Fin a} {z : Fin c} (h : i z < x) : slot i (i z) < slot i x :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans h).2 ⟨z, by simpa using h, by simp⟩)

/-- The slot is at most the number of points of the common order. -/
theorem slot_le (x : Fin a) : slot i x ≤ c :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin c)

/-- The slot of a point of the common order is less than their number. -/
theorem slot_apply_lt (z : Fin c) : slot i (i z) < c :=
  (Finset.card_lt_card ((Finset.filter_ssubset (p := fun w => i w < i z)).2
    ⟨z, Finset.mem_univ z, lt_irrefl _⟩)).trans_eq (Fintype.card_fin c)

open Classical in
/-- The place of a point in the amalgam: its slot, its kind, which depends on the slot, and its
index. -/
def place (kind : ℕ → ℕ) (x : Fin a) : ℕ ×ₗ ℕ ×ₗ ℕ :=
  if x ∈ Set.range i then toLex (slot i x, toLex (2, 0))
  else toLex (slot i x, toLex (kind (slot i x), x.val))

/-- The kinds of the first order: last in the last slot, first in all others. -/
def firstKind (c s : ℕ) : ℕ := if s = c ∧ 0 < c then 2 else 0

/-- The places are increasing. -/
theorem place_strictMono {kind : ℕ → ℕ} (hk : ∀ s < c, kind s < 2) :
    StrictMono (place i kind) := by
  intro x y hxy
  rcases (slot_mono i hxy.le).lt_or_eq with hs | hs
  · simp only [place]
    split_ifs <;> exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hs)
  · have hx : x ∉ Set.range i := by
      rintro ⟨z, rfl⟩
      exact (slot_lt_slot i hxy).ne hs
    simp only [place, if_neg hx]
    split_ifs with hy <;>
      refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hs, Prod.Lex.toLex_lt_toLex.2 ?_⟩)
    · obtain ⟨z, rfl⟩ := hy
      exact Or.inl (hk _ (hs.trans_lt (slot_apply_lt i z)))
    · exact Or.inr ⟨congrArg kind hs, hxy⟩

/-- The place of a point of the common order. -/
theorem place_apply {i : Fin c → Fin a} (hi : StrictMono i) (kind : ℕ → ℕ) (z : Fin c) :
    place i kind (i z) = toLex (z.val, toLex (2, 0)) := by
  rw [place, if_pos ⟨z, rfl⟩, slot_apply hi]

/-- Only points of the common order have the same place in both orders. -/
theorem exists_eq_of_place_eq {i : Fin c → Fin a} {j : Fin c → Fin b} (hi : StrictMono i)
    (hj : StrictMono j) {x : Fin a} {y : Fin b}
    (h : place i (firstKind c) x = place j (fun _ => 1) y) : ∃ z, i z = x ∧ j z = y := by
  by_cases hx : x ∈ Set.range i <;> by_cases hy : y ∈ Set.range j
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    rw [place_apply hi, place_apply hj] at h
    exact ⟨z, rfl, congrArg j (Fin.ext (congrArg Prod.fst (toLex.injective h)))⟩
  · exfalso
    simp [place, hx, hy] at h
  · exfalso
    obtain ⟨w, rfl⟩ := hy
    rw [place_apply hj, place, if_neg hx] at h
    obtain ⟨hs, hk⟩ := Prod.mk.inj (toLex.injective h)
    have hk₁ := (Prod.mk.inj (toLex.injective hk)).1
    rw [firstKind, if_neg fun h' => w.isLt.ne (hs ▸ h'.1)] at hk₁
    exact absurd hk₁ (by norm_num)
  · exfalso
    simp only [place, if_neg hx, if_neg hy, firstKind] at h
    have hk₁ := (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective h)).2)).1
    split_ifs at hk₁
    norm_num at hk₁

/-- A point below the whole common order is placed before every point of the other order. -/
theorem place_lt_place {i : Fin c → Fin a} {j : Fin c → Fin b} {x : Fin a} (hx : ∀ z, x < i z)
    (y : Fin b) : place i (firstKind c) x < place j (fun _ => 1) y := by
  have hxr : x ∉ Set.range i := fun ⟨z, hz⟩ => (hz ▸ hx z).ne rfl
  have hs : slot i x = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z _ => (hx z).asymm)
  have h0 : firstKind c 0 = 0 := if_neg fun h => h.2.ne h.1
  simp only [place, if_neg hxr, hs, h0]
  rcases Nat.eq_zero_or_pos (slot j y) with h | h
  · split_ifs <;> exact Prod.Lex.toLex_lt_toLex.2
      (Or.inr ⟨h.symm, Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))⟩)
  · split_ifs <;> exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- A point above the whole nonempty common order is placed after every point of the other
order. -/
theorem place_gt_place {i : Fin c → Fin a} {j : Fin c → Fin b} (hc : 0 < c) {x : Fin a}
    (hx : ∀ z, i z < x) (y : Fin b) :
    place j (fun _ => 1) y < place i (firstKind c) x := by
  have hxr : x ∉ Set.range i := fun ⟨z, hz⟩ => (hz ▸ hx z).ne rfl
  have hs : slot i x = c := by
    rw [slot, Finset.filter_true_of_mem fun z _ => hx z, Finset.card_univ, Fintype.card_fin]
  have hkc : firstKind c c = 2 := if_pos ⟨rfl, hc⟩
  simp only [place, if_neg hxr, hs, hkc]
  split_ifs with hy
  · obtain ⟨z, rfl⟩ := hy
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (slot_apply_lt j z))
  · exact Prod.Lex.toLex_lt_toLex.2 ((slot_le j y).lt_or_eq.imp_right fun h =>
      ⟨h, Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))⟩)

end Slot

/-- **Two increasing maps out of one order extend to increasing maps into a common order that
meet only over it.**  A point of the first order below all of the common one comes before every
point of the second, and one above all of a nonempty common one after every point of it. -/
theorem exists_amalgam {i : Fin c → Fin a} {j : Fin c → Fin b} (hi : StrictMono i)
    (hj : StrictMono j) :
    ∃ (d : ℕ) (f : Fin a → Fin d) (g : Fin b → Fin d), StrictMono f ∧ StrictMono g ∧
      (∀ z, f (i z) = g (j z)) ∧ (∀ x y, f x = g y → ∃ z, i z = x ∧ j z = y) ∧
      (∀ w, w ∈ Set.range f ∨ w ∈ Set.range g) ∧
      ∀ x y, ((∀ z, x < i z) → f x < g y) ∧ (0 < c → (∀ z, i z < x) → g y < f x) := by
  classical
  let s := Finset.univ.image (place i (firstKind c)) ∪ Finset.univ.image (place j fun _ => 1)
  let e := s.orderIsoOfFin rfl
  have hf : ∀ x, place i (firstKind c) x ∈ s := fun x =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hg : ∀ y, place j (fun _ => 1) y ∈ s := fun y =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
  have hk : ∀ t < c, firstKind c t < 2 := fun t ht => by
    rw [firstKind, if_neg fun h => ht.ne h.1]
    norm_num
  refine ⟨s.card, fun x => e.symm ⟨_, hf x⟩, fun y => e.symm ⟨_, hg y⟩,
    fun x y h => e.symm.strictMono (place_strictMono i hk h),
    fun x y h => e.symm.strictMono (place_strictMono j (fun _ _ => Nat.one_lt_two) h),
    fun z => congrArg e.symm (Subtype.ext
      ((place_apply hi (firstKind c) z).trans (place_apply hj (fun _ => 1) z).symm)),
    fun x y h => exists_eq_of_place_eq hi hj (congrArg Subtype.val (e.symm.injective h)),
    fun w => ?_, fun x y => ⟨fun hx => e.symm.strictMono (place_lt_place hx y),
      fun hc hx => e.symm.strictMono (place_gt_place hc hx y)⟩⟩
  rcases Finset.mem_union.1 (e w).2 with h | h <;> obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
  · exact Or.inl ⟨x, (congrArg e.symm (Subtype.ext hx)).trans (e.symm_apply_apply w)⟩
  · exact Or.inr ⟨x, (congrArg e.symm (Subtype.ext hx)).trans (e.symm_apply_apply w)⟩

end TuraevViro.Excision
