/-
Drawings above and beside each other, by their marks.
-/
import Canon.Lemmas.PlaneMaps.Deform.Marks

/-!
# Drawings above and beside each other

The marks of a drawing with others above it, with strands on its left and with strands on its
right. The strands on the right of a drawing run along the graph of its width.

## Main definitions

* `GraphMarks.upright`: the marks of vertical strands.
* `GraphMarks.width`: where the first strand on the right of a drawing passes.

## Main results

* `GraphMarks.marks_comp`, `GraphMarks.marks_left`, `GraphMarks.marks_right`: the marks of composed
  drawings.
* `GraphMarks.in_of_mem_marks`: a drawing lies on the left of its width.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

/-! ### Places in a layer -/

theorem layerLine_of_lt {p i : ℕ} (h : i < p) (m : ℕ) (y : ℝ) : layerLine p m i y = i := by
  simp [layerLine, midPlace, h]

theorem layerLine_of_le {p m i : ℕ} (h : p + m ≤ i) (y : ℝ) :
    layerLine p m i y = i + 2 * y * (1 - m) := by
  have h₁ : ¬i < p := by omega
  have h₂ : m ≤ i + 1 := by omega
  simp only [layerLine, midPlace, if_neg h₁, if_neg h.not_gt, Nat.cast_sub h₂]
  push_cast
  ring

theorem layerLine_add (a p m i : ℕ) (y : ℝ) :
    layerLine (a + p) m (a + i) y = layerLine p m i y + a := by
  have h : midPlace (a + p) m (a + i) = a + midPlace p m i := by
    unfold midPlace
    split_ifs <;> omega
  simp only [layerLine, h]
  push_cast
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-! ### Translations -/

theorem shift_shift (z w : ℂ) (M : Set (Mark obj)) : shift z (shift w M) = shift (w + z) M := by
  have h : OnePoint.map (· + z) ∘ OnePoint.map (· + w) = OnePoint.map (· + (w + z)) :=
    (OnePoint.map_comp _ _).symm.trans (congrArg OnePoint.map (funext fun x => add_assoc x w z))
  exact (image_image _ _ _).trans
    (image_congr fun m _ => (m.map_map _ _).trans (congrArg (Mark.map · m) h))

theorem shift_graph (z : ℂ) (a : List (L × Bool)) (u : ℕ → ℝ → ℝ) (y y' : ℝ) :
    shift z (rowMarks (obj := obj) a (fun i => graph (u i)) y y') =
      rowMarks a (fun i => graph fun s => u i (s - z.im) + z.re) (y + z.im) (y' + z.im) := by
  refine image_rowMarks (OrderIso.addRight z.im) fun i _ s _ => ?_
  refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_) <;> simp

/-- The marks of vertical strands over `0, 1, 2, …` between two heights. -/
def upright (a : List (L × Bool)) (y y' : ℝ) : Set (Mark obj) :=
  rowMarks a (fun i => graph fun _ => i) y y'

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- The marks of a drawing above another. -/
theorem marks_comp {a b : Drawings K} (d : a ⟶ b) : ∀ {c : Drawings K} (e : b ⟶ c),
    marks K (d ≫ e) = marks K d ∪ shift ⟨0, d.length⟩ (marks K e)
  | _, .nil => by
    simp only [marks, shift, image_empty, union_empty]
    rfl
  | _, .cons e l => by
    have h₁ : marks K (d ≫ Quiver.Path.cons e l) =
      marks K (d ≫ e) ∪ shift ⟨0, (d ≫ e).length⟩ (layerMarks K l) := rfl
    have h₂ : marks K (Quiver.Path.cons e l) = marks K e ∪ shift ⟨0, e.length⟩ (layerMarks K l) :=
      rfl
    have h₃ : (⟨0, (d ≫ e).length⟩ : ℂ) = ⟨0, e.length⟩ + ⟨0, d.length⟩ := by
      have : (d ≫ e).length = d.length + e.length := Quiver.Path.length_comp d e
      refine Complex.ext ?_ ?_ <;> simp [this, add_comm]
    rw [h₁, h₂, h₃, marks_comp d e, shift_union, shift_shift, union_assoc]

theorem shift_pieceMarks (a p : ℕ) : ∀ x : DrawingPiece obj Empty,
    shift ⟨a, 0⟩ (pieceMarks K p x) = pieceMarks K (a + p) x
  | .inr _ => image_empty _
  | .inl v => by
    refine (image_starMarks K (OrderIso.refl ℝ) (z' := ((⟨(a + p : ℕ), 1 / 2⟩ : ℂ) : OnePoint ℂ))
      (γ' := fun j => graph fun y => layerLine (a + p) v.1.length (a + p + j) (1 - y))
      ?_ (lt_add_one _) fun j _ s _ => ?_)
    · exact congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp [add_comm]) (by simp))
    · rw [add_assoc]
      refine congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext ?_ ?_)
      · simp [layerLine_add]
      · simp

omit [PivotalCategoryB C] in
theorem rowMarks_left (p a : List (L × Bool)) (p' m : ℕ) (f : ℝ → ℝ) (y y' : ℝ) :
    rowMarks (obj := obj) (p ++ a)
        (fun i => graph fun s => layerLine (p.length + p') m i (f s)) y y' =
      upright p y y' ∪
        shift ⟨p.length, 0⟩ (rowMarks a (fun i => graph fun s => layerLine p' m i (f s)) y y') := by
  rw [rowMarks_append, shift_graph]
  refine congrArg₂ (· ∪ ·) (rowMarks_congr fun i hi s _ => ?_) ?_
  · simp only [graph, layerLine_of_lt (hi.trans_le (Nat.le_add_right _ _))]
  · simp [layerLine_add]

/-- The marks of a layer with strands on its left. -/
theorem layerMarks_left (p : List (L × Bool)) {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) :
    layerMarks K (leftStrandsHom p l) = upright p 0 1 ∪ shift ⟨p.length, 0⟩ (layerMarks K l) := by
  have hl : (leftStrandsHom p l).1.1.length = p.length + l.1.1.length := List.length_append
  have h₁ := rowMarks_left (obj := obj) p a l.1.1.length (pieceDom K l.1.2.1).length id 0 (1 / 2)
  have h₂ := rowMarks_left (obj := obj) p b l.1.1.length (pieceCod K l.1.2.1).length (1 - ·)
    (1 / 2) 1
  have h₃ := shift_pieceMarks K p.length l.1.1.length l.1.2.1
  have h₄ := rowMarks_union (obj := obj) p (fun i => graph fun _ => i) (y := 0) (y' := 1 / 2)
    (y'' := 1) (by norm_num) (by norm_num)
  have h₅ : ∀ A B X Y Z : Set (Mark obj), A ∪ X ∪ (B ∪ Y) ∪ Z = A ∪ B ∪ (X ∪ Y ∪ Z) :=
    fun A B X Y Z => by
      ext m
      simp only [mem_union]
      tauto
  rw [← hl] at h₁ h₂ h₃
  have h₆ : shift ⟨p.length, 0⟩ (layerMarks K l) = _ :=
    (shift_union _ _ _).trans (congrArg (· ∪ _) (shift_union _ _ _))
  exact (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) h₁ h₂) h₃.symm).trans ((h₅ _ _ _ _ _).trans
    (congrArg₂ (· ∪ ·) h₄ h₆.symm))

omit [PivotalCategoryB C] in
theorem shift_upright (a : List (L × Bool)) (h y y' : ℝ) :
    shift ⟨0, h⟩ (upright (obj := obj) a y y') = upright a (y + h) (y' + h) := by
  rw [upright, shift_graph]
  simp [upright]

omit [PivotalCategoryB C] in
theorem rowMarks_self (a : List (L × Bool)) (γ : ℕ → ℝ → OnePoint ℂ) (y : ℝ) :
    rowMarks (obj := obj) a γ y y = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro m ⟨i, ⟨c, _ | _⟩, -, s, hs, -⟩ <;> simp at hs

omit [PivotalCategoryB C] in
theorem upright_union (a : List (L × Bool)) {y y' y'' : ℝ} (h : y ≤ y') (h' : y' ≤ y'') :
    upright (obj := obj) a y y' ∪ upright a y' y'' = upright a y y'' :=
  rowMarks_union a _ h h'

omit [PivotalCategoryB C] in
theorem length_left (p : List (L × Bool)) {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    ((leftStrands p).map d).length = d.length
  | _, .nil => rfl
  | _, .cons d _ => congrArg (· + 1) (length_left p d)

omit [PivotalCategoryB C] in
theorem length_right (q : List (L × Bool)) {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    ((rightStrands q).map d).length = d.length
  | _, .nil => rfl
  | _, .cons d _ => congrArg (· + 1) (length_right q d)

/-- The marks of a drawing with strands on its left. -/
theorem marks_left (p : List (L × Bool)) {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    marks K ((leftStrands p).map d) =
      upright p 0 d.length ∪ shift ⟨p.length, 0⟩ (marks K d)
  | _, .nil => by
    refine Eq.trans (b := ∅) rfl (Eq.symm ?_)
    exact (congrArg₂ (· ∪ ·) ((congrArg (upright p 0) Nat.cast_zero).trans (rowMarks_self p _ 0))
      (image_empty _)).trans (union_empty _)
  | _, .cons (b := b) (c := c) d l => by
    have h₁ : shift ⟨0, ((leftStrands p).map d).length⟩ (layerMarks K (leftStrandsHom p l)) =
        shift ⟨0, d.length⟩ (upright p 0 1 ∪ shift ⟨p.length, 0⟩ (layerMarks K l)) :=
      congrArg₂ (fun n M => shift ⟨0, (n : ℕ)⟩ M) (length_left K p d) (layerMarks_left K p l)
    have h₂ : marks K (.cons d l) = marks K d ∪ shift ⟨0, d.length⟩ (layerMarks K l) := rfl
    have h₃ : ((Quiver.Path.cons d l).length : ℝ) = 1 + d.length := by
      rw [add_comm]
      exact Nat.cast_succ _
    have h₄ := upright_union (obj := obj) p (y := 0) (Nat.cast_nonneg d.length)
      (le_add_of_nonneg_left zero_le_one)
    have h₅ : ∀ A B X Y : Set (Mark obj), A ∪ X ∪ (B ∪ Y) = A ∪ B ∪ (X ∪ Y) :=
      fun A B X Y => by
        ext m
        simp only [mem_union]
        tauto
    refine (congrArg₂ (· ∪ ·) (marks_left p d) h₁).trans ?_
    rw [h₂, h₃, shift_union, shift_upright, zero_add, h₅, h₄, shift_union, shift_shift, shift_shift,
      add_comm (⟨p.length, 0⟩ : ℂ)]

/-! ### Strands on the right -/

/-- The function that rises from zero at zero to one at one. -/
def ramp (t : ℝ) : ℝ :=
  max 0 (min 1 t)

theorem continuous_ramp : Continuous ramp := by
  unfold ramp
  fun_prop

theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

theorem ramp_of_mem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : ramp t = t := by
  rw [ramp, min_eq_right h.2, max_eq_right h.1]

theorem ramp_mem (t : ℝ) : ramp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The ends in a row of a drawing. -/
def ends (a : Drawings K) : List (L × Bool) :=
  a

/-- Where the first strand on the right of a layer passes. -/
noncomputable def layerWidth {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) (s : ℝ) : ℝ :=
  a.length + (1 - (pieceDom K l.1.2.1).length) * ramp (2 * s) +
    ((pieceCod K l.1.2.1).length - 1) * ramp (2 * s - 1)

/-- Where the first strand on the right of a drawing passes. -/
noncomputable def width {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → ℝ → ℝ
  | _, .nil, _ => (ends K a).length
  | _, .cons (b := b) d l, y => width d y + (layerWidth K l (y - d.length) -
      (ends K b).length)

omit [PivotalCategoryB C] in
theorem continuous_layerWidth {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) : Continuous (layerWidth K l) := by
  have := continuous_ramp
  unfold layerWidth
  fun_prop

omit [PivotalCategoryB C] in
theorem continuous_width {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b), Continuous (width K d)
  | _, .nil => continuous_const
  | _, .cons d l => (continuous_width d).add (((continuous_layerWidth K l).comp
      (continuous_id.sub continuous_const)).sub continuous_const)

omit [PivotalCategoryB C] in
theorem layerWidth_of_nonpos {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) {s : ℝ} (hs : s ≤ 0) :
    layerWidth K l s = a.length := by
  rw [layerWidth, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
  ring

omit [PivotalCategoryB C] in
theorem layerWidth_of_one_le {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) {s : ℝ} (hs : 1 ≤ s) :
    layerWidth K l s = b.length := by
  have h₁ : (a.length : ℝ) = l.1.1.length + ((pieceDom K l.1.2.1).length + l.1.2.2.length) := by
    exact_mod_cast (congrArg List.length l.2.1).symm.trans (by simp)
  have h₂ : (b.length : ℝ) = l.1.1.length + ((pieceCod K l.1.2.1).length + l.1.2.2.length) := by
    exact_mod_cast (congrArg List.length l.2.2).symm.trans (by simp)
  rw [layerWidth, ramp_of_one_le (by linarith), ramp_of_one_le (by linarith), h₁, h₂]
  ring

omit [PivotalCategoryB C] in
theorem width_of_nonpos {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {y : ℝ}, y ≤ 0 →
    width K d y = (ends K a).length
  | _, .nil, _, _ => rfl
  | _, .cons (b := b) d l, y, hy => by
    have h₁ : layerWidth K l (y - d.length) = (ends K b).length :=
      layerWidth_of_nonpos K l (by linarith [(Nat.cast_nonneg d.length : (0 : ℝ) ≤ _)])
    exact (congrArg₂ (fun s t => s + (t - _)) (width_of_nonpos d hy) h₁).trans (by simp)

omit [PivotalCategoryB C] in
theorem width_of_ge {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {y : ℝ}, d.length ≤ y →
    width K d y = (ends K b).length
  | _, .nil, _, _ => rfl
  | c, .cons d l, y, hy => by
    have h : (d.length : ℝ) + 1 ≤ y := (Nat.cast_succ d.length).symm.trans_le hy
    have h₁ : layerWidth K l (y - d.length) = (ends K c).length :=
      layerWidth_of_one_le K l (by linarith)
    exact (congrArg₂ (fun s t => s + (t - _)) (width_of_ge d (by linarith)) h₁).trans (by simp)

omit [PivotalCategoryB C] in
theorem layerWidth_nonneg {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) (s : ℝ) : 0 ≤ layerWidth K l s := by
  have ha : ((pieceDom K l.1.2.1).length : ℝ) ≤ a.length := by
    rw [show a.length = l.1.1.length + ((pieceDom K l.1.2.1).length + l.1.2.2.length) from
      (congrArg List.length l.2.1).symm.trans (by simp)]
    exact Nat.cast_le.2 (by omega)
  have h₁ := ramp_mem (2 * s)
  have h₂ := ramp_mem (2 * s - 1)
  have h₃ : (0 : ℝ) ≤ (pieceCod K l.1.2.1).length := Nat.cast_nonneg _
  have h₄ : (0 : ℝ) ≤ (pieceDom K l.1.2.1).length := Nat.cast_nonneg _
  have h₅ : ramp (2 * s - 1) ≤ ramp (2 * s) := max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have h₆ := mul_nonneg h₃ h₂.1
  have h₇ := mul_le_of_le_one_right h₄ h₁.2
  unfold layerWidth
  linarith

omit [PivotalCategoryB C] in
theorem width_nonneg {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) (y : ℝ), 0 ≤ width K d y
  | _, .nil, _ => Nat.cast_nonneg _
  | _, .cons (b := b) d l, y => by
    have hw : width K (.cons d l) y = width K d y + (layerWidth K l (y - d.length) -
      (ends K b).length) := rfl
    rcases le_total y d.length with h | h
    · have h₁ : layerWidth K l (y - d.length) = (ends K b).length :=
        layerWidth_of_nonpos K l (sub_nonpos.2 h)
      rw [hw, h₁, sub_self, add_zero]
      exact width_nonneg d y
    · rw [hw, width_of_ge K d h, add_sub_cancel]
      exact layerWidth_nonneg K l _

omit [PivotalCategoryB C] in
theorem exists_width_le {a b : Drawings K} (d : a ⟶ b) : ∃ N : ℝ, ∀ y, width K d y ≤ N := by
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) d.length)
    (continuous_width K d).continuousOn
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  refine ⟨N, fun y => ?_⟩
  rcases le_total y 0 with h | h
  · rw [width_of_nonpos K d h, ← width_of_nonpos K d le_rfl]
    exact (le_abs_self _).trans (hN 0 ⟨le_rfl, hd⟩)
  rcases le_total (d.length : ℝ) y with h' | h'
  · rw [width_of_ge K d h', ← width_of_ge K d le_rfl]
    exact (le_abs_self _).trans (hN _ ⟨hd, le_rfl⟩)
  · exact (le_abs_self _).trans (hN y ⟨h, h'⟩)

omit [PivotalCategoryB C] in
theorem rowMarks_right (a q : List (L × Bool)) {p' m : ℕ} (h : p' + m ≤ a.length) (f : ℝ → ℝ)
    (y y' : ℝ) :
    rowMarks (obj := obj) (a ++ q) (fun i => graph fun s => layerLine p' m i (f s)) y y' =
      rowMarks a (fun i => graph fun s => layerLine p' m i (f s)) y y' ∪
        rowMarks q (fun j => graph fun s => a.length + 2 * f s * (1 - m) + j) y y' := by
  rw [rowMarks_append]
  refine congrArg₂ (· ∪ ·) rfl (rowMarks_congr fun i _ s _ => ?_)
  simp only [graph, layerLine_of_le (h.trans (Nat.le_add_right _ i))]
  push_cast
  ring_nf

/-- The marks of a layer with strands on its right. -/
theorem layerMarks_right (q : List (L × Bool)) {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) :
    layerMarks K (rightStrandsHom q l) =
      layerMarks K l ∪ rowMarks q (fun j => graph fun s => layerWidth K l s + j) 0 1 := by
  have ha : a.length = l.1.1.length + ((pieceDom K l.1.2.1).length + l.1.2.2.length) :=
    (congrArg List.length l.2.1).symm.trans (by simp)
  have hb : b.length = l.1.1.length + ((pieceCod K l.1.2.1).length + l.1.2.2.length) :=
    (congrArg List.length l.2.2).symm.trans (by simp)
  have h₁ := rowMarks_right (obj := obj) a q (p' := l.1.1.length) (m := (pieceDom K l.1.2.1).length)
    (by omega) id 0 (1 / 2)
  have h₂ := rowMarks_right (obj := obj) b q (p' := l.1.1.length) (m := (pieceCod K l.1.2.1).length)
    (by omega) (1 - ·) (1 / 2) 1
  have h₃ : rowMarks (obj := obj) q (fun j => graph fun s => a.length +
      2 * id s * (1 - (pieceDom K l.1.2.1).length) + j) 0 (1 / 2) =
        rowMarks q (fun j => graph fun s => layerWidth K l s + j) 0 (1 / 2) :=
    rowMarks_congr fun i _ s hs => by
      simp only [graph, layerWidth, id]
      rw [ramp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩, ramp_of_nonpos (by linarith [hs.2])]
      ring_nf
  have h₄ : rowMarks (obj := obj) q (fun j => graph fun s => b.length +
      2 * (1 - s) * (1 - (pieceCod K l.1.2.1).length) + j) (1 / 2) 1 =
        rowMarks q (fun j => graph fun s => layerWidth K l s + j) (1 / 2) 1 :=
    rowMarks_congr fun i _ s hs => by
      simp only [graph, layerWidth]
      rw [ramp_of_one_le (by linarith [hs.1]), ramp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩,
        ha, hb]
      push_cast
      ring_nf
  rw [h₃] at h₁
  rw [h₄] at h₂
  have h₅ := rowMarks_union (obj := obj) q (fun j => graph fun s => layerWidth K l s + j) (y := 0)
    (y' := 1 / 2) (y'' := 1) (by norm_num) (by norm_num)
  have h₆ : ∀ A B X Y Z : Set (Mark obj), A ∪ X ∪ (B ∪ Y) ∪ Z = A ∪ B ∪ Z ∪ (X ∪ Y) :=
    fun A B X Y Z => by
      ext m
      simp only [mem_union]
      tauto
  exact (congrArg (· ∪ _) (congrArg₂ (· ∪ ·) h₁ h₂)).trans ((h₆ _ _ _ _ _).trans
    (congrArg (_ ∪ ·) h₅))

/-- The marks of a drawing with strands on its right. -/
theorem marks_right (q : List (L × Bool)) {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b),
    marks K ((rightStrands q).map d) =
      marks K d ∪ rowMarks q (fun j => graph fun y => width K d y + j) 0 d.length
  | _, .nil => by
    refine Eq.trans (b := ∅) rfl (Eq.symm ?_)
    exact (congrArg (∅ ∪ ·) ((congrArg (rowMarks q _ 0) Nat.cast_zero).trans
      (rowMarks_self q _ 0))).trans (union_empty _)
  | _, .cons (b := b) (c := c) d l => by
    have h₁ : shift ⟨0, ((rightStrands q).map d).length⟩ (layerMarks K (rightStrandsHom q l)) =
        shift ⟨0, d.length⟩ (layerMarks K l ∪
          rowMarks q (fun j => graph fun s => layerWidth K l s + j) 0 1) :=
      congrArg₂ (fun n M => shift ⟨0, (n : ℕ)⟩ M) (length_right K q d) (layerMarks_right K q l)
    have h₂ : marks K (.cons d l) = marks K d ∪ shift ⟨0, d.length⟩ (layerMarks K l) := rfl
    have h₃ : ((Quiver.Path.cons d l).length : ℝ) = 1 + d.length := by
      rw [add_comm]
      exact Nat.cast_succ _
    have hw : ∀ y, width K (.cons d l) y = width K d y + (layerWidth K l (y - d.length) -
      (ends K b).length) := fun y => rfl
    have h₄ : rowMarks (obj := obj) q (fun j => graph fun y => width K d y + j) 0 d.length =
        rowMarks q (fun j => graph fun y => width K (.cons d l) y + j) 0 d.length :=
      rowMarks_congr fun i _ s hs => by
        have : layerWidth K l (s - d.length) = (ends K b).length :=
          layerWidth_of_nonpos K l (by linarith [hs.2])
        simp only [graph, hw, this, sub_self, add_zero]
    have h₅ : rowMarks (obj := obj) q
          (fun j => graph fun s => layerWidth K l (s - d.length) + j + 0)
          (0 + d.length) (1 + d.length) =
        rowMarks q (fun j => graph fun y => width K (.cons d l) y + j) d.length (1 + d.length) := by
      rw [zero_add]
      refine rowMarks_congr fun i _ s hs => ?_
      have := width_of_ge K d hs.1
      simp only [graph, hw, this, add_zero, add_sub_cancel]
    have h₆ := rowMarks_union (obj := obj) q (fun j => graph fun y => width K (.cons d l) y + j)
      (y := 0) (y' := d.length) (y'' := 1 + d.length) (Nat.cast_nonneg _)
      (le_add_of_nonneg_left zero_le_one)
    have h₇ : ∀ A B X Y : Set (Mark obj), A ∪ X ∪ (B ∪ Y) = A ∪ B ∪ (X ∪ Y) :=
      fun A B X Y => by
        ext m
        simp only [mem_union]
        tauto
    refine (congrArg₂ (· ∪ ·) (marks_right q d) h₁).trans ?_
    rw [h₂, h₃, shift_union, shift_graph, h₅, h₄, h₇, h₆]

/-! ### The part of the plane that a drawing takes -/

theorem layerLine_mem {p m i n : ℕ} (h : p + m ≤ n) (hi : i < n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    0 ≤ layerLine p m i s ∧ layerLine p m i s ≤ n + 2 * s * (1 - m) - 1 := by
  have h₁ : midPlace p m i + m ≤ n := by
    unfold midPlace
    split_ifs <;> omega
  have h₁' : (midPlace p m i : ℝ) + m ≤ n := by exact_mod_cast h₁
  have h₂ : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h₃ : (0 : ℝ) ≤ midPlace p m i := Nat.cast_nonneg _
  have h₄ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h₅ : 0 ≤ 1 - 2 * s := by linarith [hs.2]
  have h₆ := hs.1
  have e : layerLine p m i s = (1 - 2 * s) * i + 2 * s * midPlace p m i := by
    unfold layerLine
    ring
  constructor
  · rw [e]
    positivity
  · have h₇ := mul_le_mul_of_nonneg_left h₂ h₅
    have h₈ := mul_le_mul_of_nonneg_left h₁' (mul_nonneg zero_le_two h₆)
    rw [e]
    linarith

/-- The points between the vertical axis and the first strand on the right, at most one before it,
between two heights. -/
def leftOf (w : ℝ → ℝ) (y y' : ℝ) : Set (OnePoint ℂ) :=
  (fun z : ℂ => (z : OnePoint ℂ)) '' {z | 0 ≤ z.re ∧ z.re ≤ w z.im - 1 ∧ z.im ∈ Icc y y'}

omit [PivotalCategoryB C] in
theorem Mark.In.mono {S T : Set (OnePoint ℂ)} (h : S ⊆ T) {m : Mark obj} (hm : m.In S) :
    m.In T := by
  rcases m with ⟨c, F⟩ | ⟨z, v, l⟩
  · exact Filter.mem_of_superset hm h
  · exact ⟨h hm.1, fun F hF => Filter.mem_of_superset (hm.2 F hF) h⟩

omit [PivotalCategoryB C] in
theorem Mark.in_map {φ : OnePoint ℂ → OnePoint ℂ} {S : Set (OnePoint ℂ)} {m : Mark obj} :
    (m.map φ).In S ↔ m.In (φ ⁻¹' S) := by
  rcases m with ⟨c, F⟩ | ⟨z, v, l⟩
  · exact Iff.rfl
  · simp [Mark.In, Mark.map]

theorem in_of_mem_starMarks {S : Set (OnePoint ℂ)}
    {v : Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))} {z : OnePoint ℂ}
    {γ : ℕ → ℝ → OnePoint ℂ} {s s' : ℝ} (hz : z ∈ S) (hs : s < s')
    (h : ∀ j < v.1.length, ∀ r ∈ Ioo s s', γ j r ∈ S) {m : Mark obj}
    (hm : m ∈ starMarks K z v γ s) : m.In S := by
  obtain ⟨n, rfl⟩ := hm
  refine ⟨hz, fun F hF => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 (List.mem_rotate.1 hF)
  exact mem_map.2 (Filter.mem_of_superset (Ioo_mem_nhdsGT hs) (h j hj))

theorem in_of_mem_layerMarks {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) {m : Mark obj}
    (hm : m ∈ layerMarks K l) : m.In (leftOf (layerWidth K l) 0 1) := by
  have ha : a.length = l.1.1.length + ((pieceDom K l.1.2.1).length + l.1.2.2.length) :=
    (congrArg List.length l.2.1).symm.trans (by simp)
  have hb : b.length = l.1.1.length + ((pieceCod K l.1.2.1).length + l.1.2.2.length) :=
    (congrArg List.length l.2.2).symm.trans (by simp)
  have h₁ : ∀ i < a.length, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      graph (layerLine l.1.1.length (pieceDom K l.1.2.1).length i) s ∈
        leftOf (layerWidth K l) 0 1 := fun i hi s hs => by
    obtain ⟨h, h'⟩ := layerLine_mem (p := l.1.1.length) (m := (pieceDom K l.1.2.1).length)
      (n := a.length) (by omega) hi hs
    refine mem_image_of_mem _ ⟨h, h'.trans (le_of_eq ?_), hs.1, hs.2.trans (by norm_num)⟩
    rw [layerWidth, ramp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      ramp_of_nonpos (by linarith [hs.2])]
    ring
  have h₂ : ∀ i < b.length, ∀ s ∈ Icc (1 / 2 : ℝ) 1,
      graph (fun y => layerLine l.1.1.length (pieceCod K l.1.2.1).length i (1 - y)) s ∈
        leftOf (layerWidth K l) 0 1 := fun i hi s hs => by
    obtain ⟨h, h'⟩ := layerLine_mem (p := l.1.1.length) (m := (pieceCod K l.1.2.1).length)
      (n := b.length) (s := 1 - s) (by omega) hi ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine mem_image_of_mem _ ⟨h, h'.trans (le_of_eq ?_), by linarith [hs.1], hs.2⟩
    rw [layerWidth, ramp_of_one_le (by linarith [hs.1]),
      ramp_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩, ha, hb]
    push_cast
    ring
  rcases hm with (⟨i, e, he, hm⟩ | ⟨i, e, he, hm⟩) | hm
  · exact in_of_mem_pathMarks (fun s hs => h₁ i (List.getElem?_eq_some_iff.1 he).1 s
      (Ioo_subset_Icc_self hs)) hm
  · exact in_of_mem_pathMarks (fun s hs => h₂ i (List.getElem?_eq_some_iff.1 he).1 s
      (Ioo_subset_Icc_self hs)) hm
  · obtain ⟨⟨p, v | x, q⟩, h⟩ := l
    · have hp : p.length + v.1.length ≤ b.length := by
        rw [hb]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      refine in_of_mem_starMarks K ?_ (by norm_num : (1 / 2 : ℝ) < 1) (fun j hj s hs =>
        h₂ (p.length + j) (by omega) s (Ioo_subset_Icc_self hs)) hm
      have h₃ : (p.length : ℝ) ≤ a.length := by
        rw [ha]
        exact Nat.cast_le.2 (Nat.le_add_right _ _)
      have h₄ : layerWidth K ⟨(p, .inl v, q), h⟩ (1 / 2) = a.length + 1 := by
        rw [layerWidth, ramp_of_one_le (by norm_num), ramp_of_nonpos (by norm_num)]
        simp [pieceDom]
      refine mem_image_of_mem _ ⟨Nat.cast_nonneg _, ?_, by norm_num, by norm_num⟩
      rw [h₄, add_sub_cancel_right]
      exact h₃
    · exact hm.elim

/-- A drawing lies on the left of the strands on its right. -/
theorem in_of_mem_marks {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {m : Mark obj},
    m ∈ marks K d → m.In (leftOf (width K d) 0 d.length)
  | _, .nil, _, hm => hm.elim
  | _, .cons (b := b) (c := c) d l, m, hm => by
    have hw : ∀ y, width K (.cons d l) y = width K d y + (layerWidth K l (y - d.length) -
      (ends K b).length) := fun y => rfl
    have h₁ : ((Quiver.Path.cons d l).length : ℝ) = d.length + 1 := Nat.cast_succ _
    rcases hm with hm | ⟨m, hm, rfl⟩
    · refine (in_of_mem_marks d hm).mono ?_
      rintro _ ⟨z, ⟨hz, hz', hz''⟩, rfl⟩
      refine mem_image_of_mem _ ⟨hz, hz'.trans (le_of_eq ?_), hz''.1, hz''.2.trans ?_⟩
      · have : layerWidth K l (z.im - d.length) = (ends K b).length :=
          layerWidth_of_nonpos K l (by linarith [hz''.2])
        rw [hw, this, sub_self, add_zero]
      · rw [h₁]
        exact (lt_add_one _).le
    · refine Mark.in_map.2 ((in_of_mem_layerMarks K l hm).mono ?_)
      rintro _ ⟨z, ⟨hz, hz', hz''⟩, rfl⟩
      refine ⟨z + ⟨0, d.length⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩
      · simpa using hz
      · rw [hw, width_of_ge K d (by simpa using hz''.1)]
        simpa using hz'
      · have : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
        simpa using add_nonneg hz''.1 this
      · rw [h₁]
        simpa [add_comm] using hz''.2

end CategoryTheory.PivotalCategoryB.GraphMarks
