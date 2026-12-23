/-
Change of labels in planar tangles, and the labels of the boxes of a tangle.
-/
import Canon.PlanarAlgebra.Tangle
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.MapFold

/-!
# Change of labels

A family of maps between label sets changes the labels of the boxes of a tangle; this respects
isotopy, stacking and the empty tangle, so that bijective maps of labels give bijections of
tangles.  The labels of the boxes of a tangle, counted with multiplicity, do not change under
isotopy; they tell a box from the empty tangle and a label from another one.

## Main definitions

* `PlanarAlgebraB.TangleB.relabel`: the tangle with the labels of its boxes changed.
* `PlanarAlgebraB.TangleB.labels`: the labels of the boxes of a tangle, with multiplicity.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {L' : ℕ → Type v} {L'' : ℕ → Type w}

/-- A slice with the label of its box changed by `f`; cups and caps are kept. -/
def Slice.relabel (f : ∀ k, L k → L' k) : Slice L → Slice L'
  | (i, Sum.inl c) => (i, Sum.inl c)
  | (i, Sum.inr x) => (i, Sum.inr ⟨x.1, f x.1 x.2⟩)

/-- Changing the labels keeps a cup. -/
theorem Slice.relabel_cup (f : ∀ k, L k → L' k) (i : ℕ) :
    (Slice.cup i : Slice L).relabel f = Slice.cup i := rfl

/-- Changing the labels keeps a cap. -/
theorem Slice.relabel_cap (f : ∀ k, L k → L' k) (i : ℕ) :
    (Slice.cap i : Slice L).relabel f = Slice.cap i := rfl

/-- Changing the labels by `f` turns the box `Slice.box i x` into the box `Slice.box i (f k x)`. -/
theorem Slice.relabel_box (f : ∀ k, L k → L' k) (i : ℕ) {k : ℕ} (x : L k) :
    (Slice.box i x).relabel f = Slice.box i (f k x) := rfl

/-- Changing the labels of a slice `(i, t)` by `f` keeps `i`, and applies `f` to the label of `t`
when `t` is a box. -/
theorem Slice.relabel_mk (f : ∀ k, L k → L' k) (i : ℕ) (t : Bool ⊕ Sigma L) :
    Slice.relabel f (i, t) = (i, t.map id fun x => ⟨x.1, f x.1 x.2⟩) := by
  rcases t with c | x <;> rfl

/-- Changing the labels of a slice does not change the number of end points on its upper side. -/
theorem Slice.top_relabel (f : ∀ k, L k → L' k) (g : Slice L) : (g.relabel f).top = g.top := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- Changing the labels of a slice does not change the number of end points on its lower side. -/
theorem Slice.bot_relabel (f : ∀ k, L k → L' k) (g : Slice L) : (g.relabel f).bot = g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- Changing the labels of a slice does not change the number of strings on its left. -/
theorem Slice.pos_relabel (f : ∀ k, L k → L' k) (g : Slice L) : (g.relabel f).pos = g.pos := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- A slice with changed labels fits exactly when the slice fits. -/
theorem Slice.fits_relabel (f : ∀ k, L k → L' k) (s : Bool) (c : ℕ) (g : Slice L) :
    (g.relabel f).Fits s c ↔ g.Fits s c := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> exact Iff.rfl

/-- Changing the labels of a slice by `f` and then by `f'` is changing them by the composite of `f`
and `f'`. -/
theorem Slice.relabel_relabel (f : ∀ k, L k → L' k) (f' : ∀ k, L' k → L'' k) (g : Slice L) :
    (g.relabel f).relabel f' = g.relabel fun k x => f' k (f k x) := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- Changing the labels of a slice by the identity does not change the slice. -/
theorem Slice.relabel_id (g : Slice L) : g.relabel (fun _ x => x) = g := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

/-- A list of slices fits between the same numbers of end points after a change of labels. -/
theorem valid_map_relabel (f : ∀ k, L k → L' k) {s : Bool} {a b : ℕ} {w : List (Slice L)} :
    Valid s a (w.map (Slice.relabel f)) b ↔ Valid s a w b := by
  induction w generalizing a with
  | nil => exact Iff.rfl
  | cons g w ih =>
    show (g.relabel f).Fits s a ∧ Valid s (a - (g.relabel f).top + (g.relabel f).bot) _ b ↔
      g.Fits s a ∧ Valid s (a - g.top + g.bot) w b
    rw [Slice.fits_relabel, Slice.top_relabel, Slice.bot_relabel, ih]

/-- An isotopy move stays one after a change of labels. -/
theorem Step.map_relabel (f : ∀ k, L k → L' k) {w w' : List (Slice L)}
    (h : Step (fun _ => True) w w') :
    Step (fun _ => True) (w.map (Slice.relabel f)) (w'.map (Slice.relabel f)) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map (Slice.relabel f), v.map (Slice.relabel f), l.map (Slice.relabel f),
    l'.map (Slice.relabel f), by simp, by simp, ?_⟩
  rcases h with ⟨⟨x, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨x, k, y, -, rfl, rfl | rfl⟩
  · exact Or.inl ⟨⟨x, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨x, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨g.relabel f, t.map id fun x => ⟨x.1, f x.1 x.2⟩, d, ?_, ?_⟩)
    · simp [Slice.relabel_mk, Slice.pos_relabel, Slice.bot_relabel]
    · simp [Slice.relabel_mk, Slice.pos_relabel, Slice.top_relabel]
  · refine Or.inr (Or.inr ⟨x, k, f k y, trivial, rfl, Or.inl ?_⟩)
    simp [Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box, Function.comp_def]
  · refine Or.inr (Or.inr ⟨x, k, f k y, trivial, rfl, Or.inr ?_⟩)
    simp [Slice.relabel_cap, Slice.relabel_cup, Slice.relabel_box, Function.comp_def]

/-- The labels of the boxes of a list of slices, with multiplicity. -/
def boxLabels (w : List (Slice L)) : Multiset (Sigma L) :=
  (w.filterMap fun g => g.2.getRight?)

/-- The empty list of slices has no box labels. -/
theorem boxLabels_nil : boxLabels ([] : List (Slice L)) = 0 := rfl

/-- The box labels of a concatenation of two lists of slices are the box labels of the first
together with those of the second. -/
theorem boxLabels_append (w w' : List (Slice L)) :
    boxLabels (w ++ w') = boxLabels w + boxLabels w' := by
  simp [boxLabels]

/-- The box labels of `g :: w` are the box labels of `[g]` together with those of `w`. -/
theorem boxLabels_cons (g : Slice L) (w : List (Slice L)) :
    boxLabels (g :: w) = boxLabels [g] + boxLabels w :=
  boxLabels_append [g] w

/-- The only box label of the list of the single box `Slice.box i x` is `⟨k, x⟩`. -/
theorem boxLabels_box (i : ℕ) {k : ℕ} (x : L k) : boxLabels [Slice.box i x] = {⟨k, x⟩} := rfl

/-- A list of caps has no box labels. -/
theorem boxLabels_map_cap (f : ℕ → ℕ) (l : List ℕ) :
    boxLabels (l.map fun t => (Slice.cap (f t) : Slice L)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, boxLabels_cons, ih]
    rfl

/-- A list of cups has no box labels. -/
theorem boxLabels_map_cup (f : ℕ → ℕ) (l : List ℕ) :
    boxLabels (l.map fun t => (Slice.cup (f t) : Slice L)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, boxLabels_cons, ih]
    rfl

/-- An isotopy move keeps the labels of the boxes. -/
theorem boxLabels_eq_of_step {p : Sigma L → Prop} {w w' : List (Slice L)} (h : Step p w w') :
    boxLabels w = boxLabels w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rw [boxLabels_append, boxLabels_append, boxLabels_append, boxLabels_append]
  congr 2
  rcases h with ⟨⟨x, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨x, k, y, -, rfl, rfl | rfl⟩
  · rfl
  · rfl
  · rcases g with ⟨i, c | z⟩ <;> rcases t with c' | z'
    · rfl
    · rfl
    · rfl
    · exact Multiset.coe_eq_coe.2 (List.Perm.swap _ _ _)
  · rw [boxLabels_append, boxLabels_cons (Slice.box (x + (k + k)) y), boxLabels_map_cap,
      boxLabels_map_cup, Multiset.zero_add, Multiset.add_zero]
    rfl
  · rw [boxLabels_append, boxLabels_cons (Slice.box (x + (k + k)) y), boxLabels_map_cap,
      boxLabels_map_cup, Multiset.zero_add, Multiset.add_zero]
    rfl

/-- The box labels of a list of slices with labels changed by `f` are the images under `f` of the
box labels of the list. -/
theorem boxLabels_map_relabel (f : ∀ k, L k → L' k) (w : List (Slice L)) :
    boxLabels (w.map (Slice.relabel f)) =
      (boxLabels w).map fun x => (⟨x.1, f x.1 x.2⟩ : Sigma L') := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, boxLabels_cons, ih, boxLabels_cons g w, Multiset.map_add]
    congr 1
    rcases g with ⟨i, c | x⟩ <;> rfl

/-- The numbers of end points on the two edges of a list of slices that fits have the same
parity. -/
theorem Valid.mod_two_eq {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    a % 2 = b % 2 := by
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    rw [e]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [← ih hw]
    rcases g with ⟨i, (_ | _) | x⟩
    · have h2 : i + 2 ≤ a := hg
      show a % 2 = (a - 2 + 0) % 2
      omega
    · show a % 2 = (a - 0 + 2) % 2
      omega
    · have hx : i + x.1 ≤ a := hg.1
      show a % 2 = (a - x.1 + x.1) % 2
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hx)]

namespace TangleB

variable {s : Bool} {a b k : ℕ}

/-- There is no tangle whose numbers of end points on the two edges differ in parity. -/
theorem isEmpty_of_mod_two_ne (s : Bool) {a b : ℕ} (h : a % 2 ≠ b % 2) :
    IsEmpty (TangleB L s a b) :=
  ⟨fun T => by
    obtain ⟨w, hw⟩ := T
    exact h hw.mod_two_eq⟩

/-- The tangle with the labels of its boxes changed by `f`. -/
def relabel (f : ∀ k, L k → L' k) : TangleB L s a b → TangleB L' s a b :=
  Quot.map (fun w => ⟨w.1.map (Slice.relabel f), (valid_map_relabel f).2 w.2⟩)
    fun _ _ h => h.map_relabel f

/-- Changing the labels of the tangle of a word `w` gives the tangle of the word of the slices of
`w` with changed labels. -/
theorem relabel_ofWord (f : ∀ k, L k → L' k) (w : List (Slice L)) (h : Valid s a w b) :
    relabel f (ofWord w h) = ofWord (w.map (Slice.relabel f)) ((valid_map_relabel f).2 h) :=
  rfl

/-- Changing the labels of the identity tangle gives the identity tangle. -/
theorem relabel_one (f : ∀ k, L k → L' k) : relabel f (1 : TangleB L s k k) = 1 := rfl

/-- Changing the labels commutes with the product of tangles. -/
theorem relabel_mul (f : ∀ k, L k → L' k) (T T' : TangleB L s k k) :
    relabel f (T * T') = relabel f T * relabel f T' := by
  obtain ⟨x⟩ := T
  obtain ⟨y⟩ := T'
  exact congrArg (Quot.mk _) (Subtype.ext (List.map_append))

/-- Changing the labels of a tangle by `f` and then by `f'` is changing them by the composite of `f`
and `f'`. -/
theorem relabel_relabel (f : ∀ k, L k → L' k) (f' : ∀ k, L' k → L'' k) (T : TangleB L s a b) :
    relabel f' (relabel f T) = relabel (fun k x => f' k (f k x)) T := by
  obtain ⟨x⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  simp [Slice.relabel_relabel, Function.comp_def]

/-- Changing the labels of a tangle by the identity does not change the tangle. -/
theorem relabel_id (T : TangleB L s a b) : relabel (fun _ x => x) T = T := by
  obtain ⟨x⟩ := T
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  have : (Slice.relabel fun _ x => x : Slice L → Slice L) = id := funext Slice.relabel_id
  show List.map (Slice.relabel fun _ x => x) x.1 = x.1
  rw [this, List.map_id]

/-- Bijective maps of labels give a bijection of tangles. -/
theorem relabel_bijective {f : ∀ k, L k → L' k} (hf : ∀ k, Function.Bijective (f k)) :
    Function.Bijective (relabel f : TangleB L s a b → TangleB L' s a b) := by
  choose g hgf hfg using fun k => Function.bijective_iff_has_inverse.1 (hf k)
  refine Function.bijective_iff_has_inverse.2 ⟨relabel g, fun T => ?_, fun T => ?_⟩
  · rw [relabel_relabel]
    have : (fun k x => g k (f k x)) = fun _ x => x := by
      funext k x
      exact hgf k x
    rw [this, relabel_id]
  · rw [relabel_relabel]
    have : (fun k x => f k (g k x)) = fun _ x => x := by
      funext k x
      exact hfg k x
    rw [this, relabel_id]

/-- The labels of the boxes of a tangle, with multiplicity. -/
def labels : TangleB L s a b → Multiset (Sigma L) :=
  Quot.lift (fun w => boxLabels w.1) fun _ _ h => boxLabels_eq_of_step h

/-- The labels of the tangle of a word are the box labels of the word. -/
theorem labels_ofWord (w : List (Slice L)) (h : Valid s a w b) :
    (ofWord w h).labels = boxLabels w := rfl

/-- The identity tangle has no labels. -/
theorem labels_one : (1 : TangleB L s k k).labels = 0 := rfl

/-- The labels of a product of two tangles are the labels of the first together with those of the
second. -/
theorem labels_mul (T T' : TangleB L s k k) : (T * T').labels = T.labels + T'.labels := by
  obtain ⟨x⟩ := T
  obtain ⟨y⟩ := T'
  exact boxLabels_append _ _

/-- The labels of a tangle with labels changed by `f` are the images under `f` of the labels of the
tangle. -/
theorem labels_relabel (f : ∀ k, L k → L' k) (T : TangleB L s a b) :
    (relabel f T).labels = T.labels.map fun x => (⟨x.1, f x.1 x.2⟩ : Sigma L') := by
  obtain ⟨x⟩ := T
  exact boxLabels_map_relabel f _

end TangleB

end PlanarAlgebraB
