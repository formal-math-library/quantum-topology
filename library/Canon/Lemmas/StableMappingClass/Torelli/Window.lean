/-
Automorphisms extended along consecutive handles.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles

/-!
# Windows of consecutive handles

Along the handles `r, …, r + k - 1` the extension of an automorphism of genus `k` is its shift:
its images of the generators are the old ones with `r` added to every handle.  Extensions along
windows that do not meet commute.

## Main definitions

* `StableMappingClass.Torelli.window r h`: the handles `r, …, r + k - 1`.
* `StableMappingClass.Torelli.shift r h`: the shift of words.

## Main results

* `StableMappingClass.Torelli.eq_ext_window`, `StableMappingClass.Torelli.ext_window_apply`
* `StableMappingClass.Torelli.commute_ext_window`
-/

open scoped commutatorElement

noncomputable section

namespace StableMappingClass.Torelli

open StableMappingClass.Handles (ext incl inclGen skip firstHandles)

variable {g k l r : ℕ}

/-- The handles `r, …, r + k - 1` among `g`. -/
def window (r : ℕ) (h : r + k ≤ g) : Fin k ↪o Fin g :=
  OrderEmbedding.ofStrictMono (fun i => ⟨r + i, by omega⟩) fun _ _ hab =>
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab r)

/-- The place of a handle of the window. -/
@[simp] theorem window_apply (h : r + k ≤ g) (i : Fin k) : (window r h i : ℕ) = r + i := rfl

/-- A window from the first handle is the choice of the first handles. -/
theorem window_zero (h : k ≤ g) : window 0 (by omega : 0 + k ≤ g) = firstHandles h :=
  RelEmbedding.ext fun _ => Fin.ext (Nat.zero_add _)

/-- The shift of words by `r` handles. -/
def shift (r : ℕ) (h : r + k ≤ g) : HandleFree k →* HandleFree g :=
  FreeGroup.map (Sum.map (window r h) (window r h))

/-- The shift of the generators. -/
theorem shift_handle (h : r + k ≤ g) {i : ℕ} (hi : i < k) :
    shift r h (handleA k i) = handleA g (r + i) ∧ shift r h (handleB k i) = handleB g (r + i) := by
  simp only [shift, handleA, handleB, dif_pos hi, dif_pos (show r + i < g by omega),
    FreeGroup.map.of]
  exact ⟨rfl, rfl⟩

/-- The shift of the word of a block. -/
theorem shift_seg (h : r + k ≤ g) {p q : ℕ} (hq : q ≤ k) :
    shift r h (seg k p q) = seg g (r + p) (r + q) := by
  induction q with
  | zero => simp [seg_of_le]
  | succ q ih =>
    rcases le_or_gt p q with hpq | hpq
    · rw [seg_succ hpq, ← Nat.add_assoc, seg_succ (by omega), map_mul, map_commutatorElement,
        (shift_handle h (show q < k by omega)).1, (shift_handle h (show q < k by omega)).2,
        ih (Nat.le_of_succ_le hq)]
    · simp [seg_of_le (show q + 1 ≤ p by omega), seg_of_le (show r + (q + 1) ≤ r + p by omega)]

/-- The handle `r + i` is in the window. -/
theorem mem_range_window (h : r + k ≤ g) {x : Fin g} (h₁ : r ≤ x) (h₂ : (x : ℕ) < r + k) :
    x ∈ Set.range (window r h) :=
  ⟨⟨x - r, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Nothing is passed over inside a window. -/
theorem skip_window (h : r + k ≤ g) {i : ℕ} (hi : i ≤ k) :
    skip (window r h) (r + i) = skip (window r h) r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc, ← ih (Nat.le_of_succ_le hi)]
    exact Handles.skip_succ_of_mem (window r h) (m := ⟨r + i, by omega⟩)
      (mem_range_window h (Nat.le_add_right r i) (show r + i < r + k by omega))

/-- The inclusion along a window is the shift, conjugated by what lies before it. -/
theorem incl_window (h : r + k ≤ g) (a : HandleFree k) :
    incl (window r h) a =
      skip (window r h) r * shift r h a * (skip (window r h) r)⁻¹ := by
  suffices incl (window r h) =
      (MulAut.conj (skip (window r h) r)).toMonoidHom.comp (shift r h) from
    DFunLike.congr_fun this a
  refine FreeGroup.ext_hom _ _ fun y => ?_
  have hy : skip (window r h) (window r h (Sum.elim id id y)) = skip (window r h) r :=
    skip_window h (Sum.elim id id y : Fin k).isLt.le
  rw [Handles.incl_of, inclGen, hy]
  simp [shift]

/-- The extension along a window on a handle of the window. -/
theorem ext_window_apply (h : r + k ≤ g) (α : MulAut (HandleFree k)) {i : ℕ} (hi : i < k) :
    ext (window r h) α (handleA g (r + i)) = shift r h (α (handleA k i)) ∧
      ext (window r h) α (handleB g (r + i)) = shift r h (α (handleB k i)) := by
  have key : ∀ y : Fin k ⊕ Fin k,
      ext (window r h) α (FreeGroup.of (Sum.map (window r h) (window r h) y)) =
        shift r h (α (FreeGroup.of y)) := fun y => by
    have hy : skip (window r h) (window r h (Sum.elim id id y)) = skip (window r h) r :=
      skip_window h (Sum.elim id id y : Fin k).isLt.le
    rw [Handles.ext_apply, Handles.extHom_of_map, hy, incl_window]
    simp [mul_assoc]
  have hA := key (.inl ⟨i, hi⟩)
  have hB := key (.inr ⟨i, hi⟩)
  simp only [handleA, handleB, dif_pos hi, dif_pos (show r + i < g by omega)]
  exact ⟨hA, hB⟩

/-- The extension along a window fixes the other handles. -/
theorem ext_window_out (h : r + k ≤ g) (α : MulAut (HandleFree k)) {i : ℕ} (hi : i < g)
    (ho : i < r ∨ r + k ≤ i) :
    ext (window r h) α (handleA g i) = handleA g i ∧
      ext (window r h) α (handleB g i) = handleB g i := by
  have hx : (⟨i, hi⟩ : Fin g) ∉ Set.range (window r h) := by
    rintro ⟨j, hj⟩
    have : r + (j : ℕ) = i := congrArg Fin.val hj
    omega
  simp only [handleA, handleB, dif_pos hi]
  exact ⟨Handles.ext_of_notMem _ α (x := .inl _) hx, Handles.ext_of_notMem _ α (x := .inr _) hx⟩

/-- An automorphism that acts on a window as the shift of `α` and fixes the other handles is the
extension of `α`. -/
theorem eq_ext_window (h : r + k ≤ g) {α : MulAut (HandleFree k)} {β : MulAut (HandleFree g)}
    (h₁ : ∀ i < k, β (handleA g (r + i)) = shift r h (α (handleA k i)) ∧
      β (handleB g (r + i)) = shift r h (α (handleB k i)))
    (h₂ : ∀ i < g, i < r ∨ r + k ≤ i →
      β (handleA g i) = handleA g i ∧ β (handleB g i) = handleB g i) :
    ext (window r h) α = β := by
  have key : ∀ i < g, ext (window r h) α (handleA g i) = β (handleA g i) ∧
      ext (window r h) α (handleB g i) = β (handleB g i) := fun i hi => by
    rcases (show (i < r ∨ r + k ≤ i) ∨ ∃ j < k, i = r + j from
      (Classical.em (i < r ∨ r + k ≤ i)).imp_right fun hn =>
        ⟨i - r, by omega, by omega⟩) with ho | ⟨j, hj, rfl⟩
    · rw [(ext_window_out h α hi ho).1, (ext_window_out h α hi ho).2, (h₂ i hi ho).1,
        (h₂ i hi ho).2]
      exact ⟨rfl, rfl⟩
    · rw [(ext_window_apply h α hj).1, (ext_window_apply h α hj).2, (h₁ j hj).1, (h₁ j hj).2]
      exact ⟨rfl, rfl⟩
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  rcases x with x | x
  · simpa [handleA] using (key x x.isLt).1
  · simpa [handleB] using (key x x.isLt).2

/-- The extension along a window fixes the shifted words of a window that does not meet it. -/
theorem ext_window_shift (h : r + k ≤ g) {r' : ℕ} (h' : r' + l ≤ g)
    (hd : r' + l ≤ r ∨ r + k ≤ r') (α : MulAut (HandleFree k)) (a : HandleFree l) :
    ext (window r h) α (shift r' h' a) = shift r' h' a := by
  suffices (ext (window r h) α).toMonoidHom.comp (shift r' h') = shift r' h' from
    DFunLike.congr_fun this a
  refine FreeGroup.ext_hom _ _ fun y => ?_
  have hy : ∀ y : Fin l, r' + (y : ℕ) < g := fun y => by omega
  rcases y with y | y
  · have e := (ext_window_out h α (hy y) (by omega)).1
    simp only [handleA, dif_pos (hy y)] at e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, shift, FreeGroup.map.of]
    exact e
  · have e := (ext_window_out h α (hy y) (by omega)).2
    simp only [handleB, dif_pos (hy y)] at e
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, shift, FreeGroup.map.of]
    exact e

/-- Extensions along windows that do not meet commute. -/
theorem commute_ext_window (h : r + k ≤ g) {r' : ℕ} (h' : r' + l ≤ g)
    (hd : r' + l ≤ r ∨ r + k ≤ r') (α : MulAut (HandleFree k)) (β : MulAut (HandleFree l)) :
    Commute (ext (window r h) α) (ext (window r' h') β) := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  suffices key : ∀ i < g, ∀ z ∈ ({handleA g i, handleB g i} : Set (HandleFree g)),
      ext (window r h) α (ext (window r' h') β z) =
        ext (window r' h') β (ext (window r h) α z) by
    rcases x with x | x
    · simpa [handleA] using key x x.isLt (handleA g x) (Set.mem_insert _ _)
    · simpa [handleB] using key x x.isLt (handleB g x) (Set.mem_insert_of_mem _ rfl)
  intro i hi z hz
  rcases (show (∃ j < l, i = r' + j) ∨ (i < r' ∨ r' + l ≤ i) from
    (Classical.em (i < r' ∨ r' + l ≤ i)).symm.imp_left fun hn =>
      ⟨i - r', by omega, by omega⟩) with ⟨j, hj, rfl⟩ | ho'
  · obtain ⟨a₁, b₁⟩ := ext_window_apply h' β hj
    obtain ⟨a₂, b₂⟩ := ext_window_out h α hi (by omega)
    rcases hz with rfl | hz
    · rw [a₁, ext_window_shift h h' hd, a₂, a₁]
    · rw [Set.mem_singleton_iff.1 hz, b₁, ext_window_shift h h' hd, b₂, b₁]
  rcases (show (∃ j < k, i = r + j) ∨ (i < r ∨ r + k ≤ i) from
    (Classical.em (i < r ∨ r + k ≤ i)).symm.imp_left fun hn =>
      ⟨i - r, by omega, by omega⟩) with ⟨j, hj, rfl⟩ | ho
  · obtain ⟨a₁, b₁⟩ := ext_window_apply h α hj
    obtain ⟨a₂, b₂⟩ := ext_window_out h' β hi ho'
    rcases hz with rfl | hz
    · rw [a₂, a₁, ext_window_shift h' h (by omega)]
    · rw [Set.mem_singleton_iff.1 hz, b₂, b₁, ext_window_shift h' h (by omega)]
  · obtain ⟨a₁, b₁⟩ := ext_window_out h α hi ho
    obtain ⟨a₂, b₂⟩ := ext_window_out h' β hi ho'
    rcases hz with rfl | hz
    · rw [a₂, a₁, a₂]
    · rw [Set.mem_singleton_iff.1 hz, b₂, b₁, b₂]

end StableMappingClass.Torelli
