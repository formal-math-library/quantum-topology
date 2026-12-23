/-
Deformations of a part of a drawing.
-/
import Canon.Lemmas.PlaneMaps.Deform.Slack

/-!
# Deformations of a part of a drawing

A part of a drawing is replaced by another one, which is a deformation of it in a rectangle. What
lies beside the part is moved away first, and room is made above and below it.

## Main definitions

* `GraphMarks.LocallyDeforms`: one drawing between two rows is deformed to another in a rectangle.

## Main results

* `GraphMarks.LocallyDeforms.deforms`: such a deformation is possible inside any drawing.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

theorem image_eq_self {φ : OnePoint ℂ → OnePoint ℂ} {S : Set (OnePoint ℂ)} {M : Set (Mark obj)}
    (hM : ∀ m ∈ M, m.In S) (h : ∀ x ∈ S, φ x = x) : Mark.map φ '' M = M :=
  (image_congr fun m hm => (hM m hm).map_eq_self h).trans (image_id' M)

theorem image_eq_shift {φ : OnePoint ℂ → OnePoint ℂ} {S : Set (OnePoint ℂ)} {M : Set (Mark obj)}
    {z : ℂ} (hM : ∀ m ∈ M, m.In S) (h : EqOn φ (OnePoint.map (· + z)) S) :
    Mark.map φ '' M = shift z M :=
  image_congr fun m hm => (hM m hm).map_congr h

/-- A deformation of the sphere moved by a translation. -/
theorem exists_translate {φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hφ : (Homeomorph.refl _).IsotopicB φ)
    (z : ℂ) : ∃ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB ψ ∧
      ∀ x, ψ (OnePoint.map (· + z) x) = OnePoint.map (· + z) (φ x) := by
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ := (Homeomorph.addRight z).onePointCongr
  refine ⟨_, hφ.refl_conj e, fun x => ?_⟩
  have : ∀ x, e x = OnePoint.map (· + z) x := fun x => rfl
  simp [← this]

theorem image_shift {φ ψ : OnePoint ℂ → OnePoint ℂ} {z : ℂ}
    (h : ∀ x, ψ (OnePoint.map (· + z) x) = OnePoint.map (· + z) (φ x)) (M : Set (Mark obj)) :
    Mark.map ψ '' shift z M = shift z (Mark.map φ '' M) := by
  rw [shift, shift, image_image, image_image]
  refine image_congr fun m _ => ?_
  rw [m.map_map, m.map_map]
  exact congrArg (Mark.map · m) (funext h)

theorem image_symm {φ : OnePoint ℂ ≃ₜ OnePoint ℂ} {M M' : Set (Mark obj)}
    (h : Mark.map φ '' M = M') : Mark.map φ.symm '' M' = M := by
  rw [← h, image_image]
  refine (image_congr fun m _ => ?_).trans (image_id' M)
  rw [m.map_map, φ.symm_comp_self, m.map_id]

theorem image_trans (φ ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) (M : Set (Mark obj)) :
    Mark.map (φ.trans ψ) '' M = Mark.map ψ '' (Mark.map φ '' M) := by
  rw [image_image]
  exact image_congr fun m _ => (m.map_map φ ψ).symm

/-- The points above a height. -/
def above (h : ℝ) : Set (OnePoint ℂ) :=
  (fun z : ℂ => (z : OnePoint ℂ)) '' {z | h ≤ z.im}

theorem in_above_of_mem_shift {M : Set (Mark obj)} {h y : ℝ} (hM : ∀ m ∈ M, m.In (above h))
    {m : Mark obj} (hm : m ∈ shift ⟨0, y⟩ M) : m.In (above (h + y)) := by
  obtain ⟨m, hm, rfl⟩ := hm
  refine Mark.in_map.2 ((hM m hm).mono ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z + ⟨0, y⟩, by simpa using hz, rfl⟩

theorem in_above_of_mem_upright {a : List (L × Bool)} {h y y' : ℝ} (hy : h ≤ y) {m : Mark obj}
    (hm : m ∈ upright a y y') : m.In (above h) := by
  obtain ⟨i, e, he, hm⟩ := hm
  exact in_of_mem_pathMarks (S := above h) (fun s hs => ⟨⟨i, s⟩, hy.trans hs.1.le, rfl⟩) hm

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

theorem in_above_of_mem_marks {a b : Drawings K} (d : a ⟶ b) {m : Mark obj} (hm : m ∈ marks K d) :
    m.In (above 0) :=
  (in_of_mem_marks K d hm).mono (image_mono fun _ hz => hz.2.2.1)

/-- The marks of a drawing with room below and above it. -/
noncomputable def roomMarks {a b : Drawings K} (d : a ⟶ b) (c c' : ℝ) : Set (Mark obj) :=
  upright (ends K a) 0 c ∪ shift ⟨0, c⟩ (marks K d) ∪
    upright (ends K b) (c + d.length) (c + d.length + c')

/-- There is room above and below a part of a drawing. -/
theorem deforms_room {a b : Drawings K} (pre : drawingRow K [] ⟶ a) (d : a ⟶ b)
    (post : b ⟶ drawingRow K []) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    Deforms (marks K (pre ≫ d ≫ post)) (marks K pre ∪ shift ⟨0, pre.length⟩ (roomMarks K d c c') ∪
      shift ⟨0, pre.length + (c + d.length + c')⟩ (marks K post)) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_slack K (a := drawingRow K []) rfl (pre ≫ d) hc'
  obtain ⟨ψ, hψ, h₃, h₄⟩ := exists_slack K (a := drawingRow K []) rfl pre hc
  refine ⟨φ.trans ψ, hφ.trans_homeomorph hψ, ?_⟩
  have hl : ((pre ≫ d).length : ℝ) = pre.length + d.length := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (Quiver.Path.length_comp pre d)
  rw [hl] at h₁ h₂
  have hφ' : EqOn φ (OnePoint.map (· + ⟨0, c'⟩)) (above (pre.length + d.length)) := by
    rintro _ ⟨z, hz, rfl⟩
    refine (h₂ z.re z.im hz).trans (congrArg _ (Complex.ext ?_ ?_)) <;> simp
  have hψ' : EqOn ψ (OnePoint.map (· + ⟨0, c⟩)) (above pre.length) := by
    rintro _ ⟨z, hz, rfl⟩
    refine (h₄ z.re z.im hz).trans (congrArg _ (Complex.ext ?_ ?_)) <;> simp
  have e₁ : marks K (pre ≫ d ≫ post) = marks K (pre ≫ d) ∪
      shift ⟨0, pre.length + d.length⟩ (marks K post) := by
    rw [← Category.assoc, marks_comp, hl]
  have e₃ : ∀ x y : ℝ, (⟨0, x⟩ + ⟨0, y⟩ : ℂ) = ⟨0, x + y⟩ := fun x y =>
    Complex.ext (by simp) (by simp)
  have hpost : ∀ m ∈ shift ⟨0, pre.length + d.length⟩ (marks K post),
      m.In (above (pre.length + d.length)) := fun m hm => by
    simpa using in_above_of_mem_shift (fun m hm => in_above_of_mem_marks K post hm) hm
  have hpost' : ∀ m ∈ shift ⟨0, c'⟩ (shift ⟨0, pre.length + d.length⟩ (marks K post)),
      m.In (above pre.length) := fun m hm => by
    refine (in_above_of_mem_shift hpost hm).mono (image_mono fun z hz => ?_)
    have : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
    exact (by linarith : (pre.length : ℝ) ≤ pre.length + d.length + c').trans hz
  have hd : ∀ m ∈ shift ⟨0, pre.length⟩ (marks K d), m.In (above pre.length) := fun m hm => by
    simpa using in_above_of_mem_shift (fun m hm => in_above_of_mem_marks K d hm) hm
  have hb : ∀ m ∈ upright (obj := obj) (ends K b) (pre.length + d.length)
      (pre.length + d.length + c'), m.In (above pre.length) := fun m hm =>
    in_above_of_mem_upright (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm
  rw [e₁, image_trans, image_union, h₁, image_eq_shift hpost hφ', marks_comp, image_union,
    image_union, image_union, h₃, image_eq_shift hd hψ', image_eq_shift hb hψ', image_eq_shift
    hpost' hψ',
    roomMarks, shift_union, shift_union, shift_upright, shift_upright, shift_upright, shift_shift,
    shift_shift, shift_shift, shift_shift, e₃, e₃, e₃, e₃]
  simp only [union_assoc]
  exact congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) (congrArg₂ (upright _) (by ring) (by ring))
    (congrArg₂ (· ∪ ·) (congrArg (fun h => shift ⟨0, h⟩ _) (by ring))
      (congrArg₂ (· ∪ ·) (congrArg₂ (upright _) (by ring) (by ring))
        (congrArg (fun h => shift ⟨0, h⟩ _) (by ring)))))

/-- A deformation of a part of a drawing with room is a deformation of the drawing. -/
theorem deforms_of_room {a b : Drawings K} (pre : drawingRow K [] ⟶ a) {d d' : a ⟶ b}
    (post : b ⟶ drawingRow K []) {c₁ c₂ c₁' c₂' : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₁' : 0 ≤ c₁')
    (h₂' : 0 ≤ c₂') (h : c₁ + d.length + c₂ = c₁' + d'.length + c₂') {φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hφ : (Homeomorph.refl _).IsotopicB φ)
    (hφ₁ : ∀ x y : ℝ, y ≤ 0 ∨ c₁ + d.length + c₂ ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ))
    (hφ₂ : Mark.map φ '' roomMarks K d c₁ c₂ = roomMarks K d' c₁' c₂') :
    Deforms (marks K (pre ≫ d ≫ post)) (marks K (pre ≫ d' ≫ post)) := by
  refine (deforms_room K pre d post h₁ h₂).trans
    (Deforms.trans ?_ (deforms_room K pre d' post h₁' h₂').symm)
  obtain ⟨ψ, hψ, hψ₁⟩ := exists_translate hφ ⟨0, pre.length⟩
  have hψ₂ : ∀ x y : ℝ, y ≤ pre.length ∨ pre.length + (c₁ + d.length + c₂) ≤ y →
      ψ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x y hy => by
    have h₃ := hψ₁ (⟨x, y - pre.length⟩ : ℂ)
    rw [hφ₁ x _ (hy.imp sub_nonpos.2 le_sub_iff_add_le'.2)] at h₃
    have h₄ : OnePoint.map (· + ⟨0, pre.length⟩) ((⟨x, y - pre.length⟩ : ℂ) : OnePoint ℂ) =
        (⟨x, y⟩ : ℂ) := congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp) (by simp))
    rwa [h₄] at h₃
  refine ⟨ψ, hψ, ?_⟩
  rw [image_union, image_union, image_shift hψ₁, hφ₂, ← h]
  refine congrArg₂ (· ∪ ·) (congrArg (· ∪ _) ?_) ?_
  · refine image_eq_self (fun m hm => in_of_mem_marks K pre hm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hψ₂ z.re z.im (.inl hz.2.2.2)
  · refine image_eq_self (fun m hm => in_above_of_mem_shift
      (fun m hm => in_above_of_mem_marks K post hm) hm) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hψ₂ z.re z.im (.inr (by simpa using hz))

/-! ### Strands beside a part of a drawing -/

omit [PivotalCategoryB C] in
theorem upright_append (p a q : List (L × Bool)) (y y' : ℝ) :
    upright (obj := obj) (p ++ (a ++ q)) y y' = upright p y y' ∪ shift ⟨p.length, 0⟩
      (upright a y y' ∪ rowMarks q (fun j => graph fun _ => a.length + j) y y') := by
  simp only [upright]
  rw [rowMarks_append, rowMarks_append, shift_union, shift_graph, shift_graph]
  refine congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) ?_ ?_)
  · simp [add_comm]
  · simp [add_comm]

theorem roomMarks_beside {a b : Drawings K} (d : a ⟶ b) (p q : List (L × Bool)) {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    roomMarks K ((leftStrands p).map ((rightStrands q).map d)) c c' =
      upright p 0 (c + d.length + c') ∪ shift ⟨p.length, 0⟩ (roomMarks K d c c' ∪
        rowMarks q (fun j => graph fun y => width K d (y - c) + j) 0 (c + d.length + c')) := by
  have hl : ((leftStrands p).map ((rightStrands q).map d)).length = d.length :=
    (length_left K p _).trans (length_right K q d)
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have h₁ : upright (obj := obj) (ends K ((leftStrands p).obj ((rightStrands q).obj a))) 0 c = _ :=
    upright_append p (ends K a) q 0 c
  have h₂ : upright (obj := obj) (ends K ((leftStrands p).obj ((rightStrands q).obj b)))
      (c + d.length) (c + d.length + c') = _ := upright_append p (ends K b) q _ _
  have h₃ : shift ⟨0, c⟩ (marks K ((leftStrands p).map ((rightStrands q).map d))) =
      upright p c (c + d.length) ∪ shift ⟨p.length, 0⟩ (shift ⟨0, c⟩ (marks K d) ∪
        rowMarks q (fun j => graph fun y => width K d (y - c) + j) c (c + d.length)) := by
    rw [marks_left, marks_right, length_right, shift_union, shift_upright, shift_shift,
      add_comm (⟨p.length, 0⟩ : ℂ), ← shift_shift, shift_union, shift_graph]
    simp only [zero_add, add_zero, add_comm (d.length : ℝ) c]
  have h₄ : rowMarks (obj := obj) q (fun j => graph fun _ => (ends K a).length + j) 0 c =
      rowMarks q (fun j => graph fun y => width K d (y - c) + j) 0 c :=
    rowMarks_congr fun i _ y hy => by simp only [graph, width_of_nonpos K d (sub_nonpos.2 hy.2)]
  have h₅ : rowMarks (obj := obj) q (fun j => graph fun _ => (ends K b).length + j) (c + d.length)
      (c + d.length + c') = rowMarks q (fun j => graph fun y => width K d (y - c) + j)
        (c + d.length) (c + d.length + c') :=
    rowMarks_congr fun i _ y hy => by simp only [graph, width_of_ge K d (le_sub_iff_add_le'.2 hy.1)]
  have h₆ := rowMarks_union (obj := obj) q (fun j => graph fun y => width K d (y - c) + j) hc
    (le_add_of_nonneg_right hd)
  have h₇ := rowMarks_union (obj := obj) q (fun j => graph fun y => width K d (y - c) + j)
    (add_nonneg hc hd) (le_add_of_nonneg_right hc')
  have h₈ := upright_union (obj := obj) p hc (le_add_of_nonneg_right hd)
  have h₉ := upright_union (obj := obj) p (add_nonneg hc hd) (le_add_of_nonneg_right hc')
  rw [roomMarks, hl, h₁, h₂, h₃, h₄, h₅, ← h₉, ← h₈, ← h₇, ← h₆, roomMarks]
  simp only [shift_union]
  ac_rfl

theorem in_of_mem_roomMarks {a b : Drawings K} (d : a ⟶ b) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    {m : Mark obj} (hm : m ∈ roomMarks K d c c') :
    m.In (leftOf (fun y => width K d (y - c)) 0 (c + d.length + c')) := by
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  rcases hm with (⟨i, e, he, hm⟩ | ⟨m, hm, rfl⟩) | ⟨i, e, he, hm⟩
  · refine in_of_mem_pathMarks (S := leftOf _ _ _)
      (fun y hy => ⟨⟨i, y⟩, ⟨Nat.cast_nonneg i, ?_, hy.1.le, ?_⟩, rfl⟩) hm
    · have : (i : ℝ) + 1 ≤ (ends K a).length := by
        exact_mod_cast (List.getElem?_eq_some_iff.1 he).1
      rw [width_of_nonpos K d (sub_nonpos.2 hy.2.le)]
      exact le_sub_iff_add_le.2 this
    · linarith [hy.2]
  · refine Mark.in_map.2 ((in_of_mem_marks K d hm).mono ?_)
    rintro _ ⟨z, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
    refine ⟨z + ⟨0, c⟩, ⟨by simpa using h₁, by simpa using h₂, ?_, ?_⟩, rfl⟩
    · simpa using add_nonneg h₃ hc
    · simp only [Complex.add_im]
      linarith
  · refine in_of_mem_pathMarks (S := leftOf _ _ _)
      (fun y hy => ⟨⟨i, y⟩, ⟨Nat.cast_nonneg i, ?_, ?_, hy.2.le⟩, rfl⟩) hm
    · have : (i : ℝ) + 1 ≤ (ends K b).length := by
        exact_mod_cast (List.getElem?_eq_some_iff.1 he).1
      rw [width_of_ge K d (le_sub_iff_add_le'.2 hy.1.le)]
      exact le_sub_iff_add_le.2 this
    · linarith [hy.1]

theorem roomMarks_add_one {a b : Drawings K} (d : a ⟶ b) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    roomMarks K d (1 + c) (c' + 1) = upright (ends K a) 0 1 ∪ shift ⟨0, 1⟩ (roomMarks K d c c') ∪
      upright (ends K b) (1 + (c + d.length + c')) (2 + (c + d.length + c')) := by
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have h₁ := upright_union (obj := obj) (ends K a) zero_le_one (le_add_of_nonneg_right hc)
  have h₂ := upright_union (obj := obj) (ends K b) (y := 1 + c + d.length)
    (y' := 1 + (c + d.length + c')) (y'' := 1 + c + d.length + (c' + 1)) (by linarith) (by linarith)
  have h₃ : (⟨0, c⟩ + ⟨0, 1⟩ : ℂ) = ⟨0, 1 + c⟩ := Complex.ext (by simp) (by simp [add_comm])
  rw [roomMarks, ← h₁, ← h₂, roomMarks, shift_union, shift_union, shift_upright, shift_upright,
    shift_shift, h₃]
  simp only [union_assoc]
  exact congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) (congrArg₂ (upright _) (by ring) (by ring))
    (congrArg₂ (· ∪ ·) rfl (congrArg₂ (· ∪ ·) (congrArg₂ (upright _) (by ring) (by ring))
      (congrArg₂ (upright _) (by ring) (by ring)))))

/-- A part of a drawing with room below and above it is deformed to another, without any motion
outside a rectangle. -/
def LocallyDeforms {a b : Drawings K} (d d' : a ⟶ b) : Prop :=
  ∃ (c₁ c₂ c₁' c₂' N : ℝ) (φ : OnePoint ℂ ≃ₜ OnePoint ℂ), 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₁' ∧ 0 ≤ c₂' ∧
    c₁ + d.length + c₂ = c₁' + d'.length + c₂' ∧ (Homeomorph.refl _).IsotopicB φ ∧
    (∀ x y : ℝ, x ≤ -1 ∨ N ≤ x ∨ y ≤ 0 ∨ c₁ + d.length + c₂ ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
    Mark.map φ '' roomMarks K d c₁ c₂ = roomMarks K d' c₁' c₂'

/-- The marks of a drawing between strands below it and above it, whose first end is at `W y` at the
height `y`. -/
noncomputable def sideMarks {r s : Drawings K} (e : r ⟶ s) (W : ℝ → ℝ) (x h H : ℝ) :
    Set (Mark obj) :=
  rowMarks (ends K r) (fun j => graph fun y => W y + j) 0 h ∪ shift ⟨x, h⟩ (marks K e) ∪
    rowMarks (ends K s) (fun j => graph fun y => W y + j) (h + e.length) H

theorem sideMarks_id (q : List (L × Bool)) (W : ℝ → ℝ) (x : ℝ) {h H : ℝ} (hh : 0 ≤ h)
    (hH : h ≤ H) : sideMarks K (𝟙 (drawingRow K q)) W x h H =
      rowMarks q (fun j => graph fun y => W y + j) 0 H := by
  have h₁ : h + ((𝟙 (drawingRow K q) : drawingRow K q ⟶ _).length : ℝ) = h :=
    (congrArg (h + ·) Nat.cast_zero).trans (add_zero h)
  have h₂ : shift ⟨x, h⟩ (marks K (𝟙 (drawingRow K q))) = ∅ := image_empty _
  rw [sideMarks, h₁, h₂, union_empty]
  exact rowMarks_union _ _ hh hH

/-- What is on the right of a part of a drawing is moved away from it. -/
theorem exists_clear {a b r s : Drawings K} (d : a ⟶ b) (e : r ⟶ s) {c c' h w : ℝ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') {N E : ℝ} (hN : ∀ y, width K d y ≤ N) (hE : ∀ y, width K e y ≤ E) {t : ℝ → ℝ}
    (ht : Continuous t) (ht' : ∀ y, t y ∈ Icc (0 : ℝ) 1)
    (hw : ∀ y ∈ Icc h (h + e.length), width K d (y - c) = w ∧ t y = 1) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ -1 ∨ N + E + 1 ≤ x ∨ t y = 0 → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      Mark.map φ '' (roomMarks K d c c' ∪
          sideMarks K e (fun y => width K d (y - c)) w h (c + d.length + c')) =
        roomMarks K d c c' ∪ sideMarks K e (fun y => (1 - t y) * width K d (y - c) + t y * N) N h
          (c + d.length + c') := by
  have hw' := continuous_width K d
  have h₀ : ∀ y, 0 ≤ N - width K d y := fun y => sub_nonneg.2 (hN y)
  have h₁ : ∀ y, 0 ≤ t y * (N - width K d (y - c)) := fun y => mul_nonneg (ht' y).1 (h₀ _)
  have h₂ : ∀ y, t y * (N - width K d (y - c)) ≤ N - width K d (y - c) := fun y =>
    mul_le_of_le_one_left (h₀ _) (ht' y).2
  have hE' : 0 ≤ E := (width_nonneg K e 0).trans (hE 0)
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := Homeomorph.exists_slide (l := fun y => width K d (y - c) - 1)
    (a := fun y => width K d (y - c)) (b := fun y => width K d (y - c) + E)
    (r := fun _ => N + E + 1) (δ := fun y => t y * (N - width K d (y - c))) (C := N)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (fun y => by linarith)
    (fun y => by linarith [hN (y - c)]) (fun y => by linarith [h₁ y])
    (fun y => by linarith [h₂ y]) fun y => by
      rw [abs_of_nonneg (h₁ y)]
      linarith [h₂ y, width_nonneg K d (y - c)]
  have h₃ : ∀ (r : List (L × Bool)) (y y' : ℝ), (r.length : ℝ) ≤ E →
      Mark.map φ '' rowMarks (obj := obj) r (fun j => graph fun y => width K d (y - c) + j) y y' =
        rowMarks r (fun j => graph fun y => (1 - t y) * width K d (y - c) + t y * N + j) y y' :=
    fun r y y' hr => image_rowMarks (OrderIso.refl ℝ) fun j hj y _ => by
      have hj' : (j : ℝ) ≤ r.length := by exact_mod_cast hj.le
      refine (hφ₂ _ y (by simp) (by linarith)).trans (congrArg _ (Complex.ext ?_ rfl))
      simp
      ring
  refine ⟨φ, hφ, fun x y hx => hφ₁ x y ?_, ?_⟩
  · rcases hx with hx | hx | hx
    · exact .inl (by linarith [width_nonneg K d (y - c)])
    · exact .inr (.inl hx)
    · exact .inr (.inr (by simp [hx]))
  · rw [image_union, sideMarks, image_union, image_union, h₃ _ _ _ (by
        rw [← width_of_nonpos K e le_rfl]
        exact hE 0), h₃ _ _ _ (by
        rw [← width_of_ge K e le_rfl]
        exact hE _)]
    refine congrArg₂ (· ∪ ·) (image_eq_self (fun m hm => in_of_mem_roomMarks K d hc hc' hm) ?_)
      (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) rfl ?_) rfl)
    · rintro _ ⟨z, hz, rfl⟩
      exact hφ₁ z.re z.im (.inl hz.2.1)
    · have h₄ : (⟨N, h⟩ : ℂ) = ⟨w, h⟩ + ⟨N - w, 0⟩ := Complex.ext (by simp) (by simp)
      rw [h₄, ← shift_shift]
      refine image_eq_shift (S := (↑) '' {z : ℂ | w ≤ z.re ∧ z.re ≤ w + E ∧
        z.im ∈ Icc h (h + e.length)}) ?_ ?_
      · rintro _ ⟨m, hm, rfl⟩
        refine Mark.in_map.2 ((in_of_mem_marks K e hm).mono ?_)
        rintro _ ⟨z, ⟨hz₁, hz₂, hz₃, hz₄⟩, rfl⟩
        refine ⟨z + ⟨w, h⟩, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
          simp only [Complex.add_re, Complex.add_im] <;> linarith [hE z.im]
      · rintro _ ⟨z, ⟨hz₁, hz₂, hz₃⟩, rfl⟩
        obtain ⟨h₅, h₆⟩ := hw z.im hz₃
        refine (hφ₂ z.re z.im (by linarith) (by linarith)).trans
          (congrArg _ (Complex.ext ?_ ?_)) <;> simp [h₅, h₆]

/-- **A deformation in a rectangle is possible inside any drawing.** -/
theorem LocallyDeforms.deforms {a b : Drawings K} {d d' : a ⟶ b} (h : LocallyDeforms K d d')
    (p q : List (L × Bool))
    (pre : drawingRow K [] ⟶ (leftStrands p).obj ((rightStrands q).obj a))
    (post : (leftStrands p).obj ((rightStrands q).obj b) ⟶ drawingRow K []) :
    Deforms (marks K (pre ≫ (leftStrands p).map ((rightStrands q).map d) ≫ post))
      (marks K (pre ≫ (leftStrands p).map ((rightStrands q).map d') ≫ post)) := by
  obtain ⟨c₁, c₂, c₁', c₂', N, φ, h₁, h₂, h₁', h₂', hH, hφ, hφ₁, hφ₂⟩ := h
  obtain ⟨M, hM⟩ := exists_width_le K d
  obtain ⟨M', hM'⟩ := exists_width_le K d'
  have hd : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  have hd' : (0 : ℝ) ≤ d'.length := Nat.cast_nonneg _
  have hr := continuous_ramp
  let t : ℝ → ℝ := fun y => ramp y * ramp (c₁ + d.length + c₂ + 2 - y)
  have ht : Continuous t := by fun_prop
  have ht' : ∀ y, t y ∈ Icc (0 : ℝ) 1 := fun y => ⟨mul_nonneg (ramp_mem _).1 (ramp_mem _).1,
    mul_le_one₀ (ramp_mem _).2 (ramp_mem _).1 (ramp_mem _).2⟩
  have ht₀ : ∀ y, y ≤ 0 ∨ c₁ + d.length + c₂ + 2 ≤ y → t y = 0 := fun y hy => by
    rcases hy with hy | hy
    · simp only [t, ramp_of_nonpos hy, zero_mul]
    · simp only [t, ramp_of_nonpos (sub_nonpos.2 hy), mul_zero]
  have ht₁ : ∀ y, 1 ≤ y → y ≤ c₁ + d.length + c₂ + 1 → t y = 1 := fun y hy hy' => by
    simp only [t, ramp_of_one_le hy, ramp_of_one_le (by linarith : 1 ≤ c₁ + d.length + c₂ + 2 - y),
      mul_one]
  have hq : ∀ y ∈ Icc (1 : ℝ) (1 + (𝟙 (drawingRow K q) : drawingRow K q ⟶ _).length), y = 1 :=
    fun y hy => le_antisymm
      (hy.2.trans_eq ((congrArg (1 + ·) Nat.cast_zero).trans (add_zero 1))) hy.1
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := exists_clear K d (𝟙 (drawingRow K q)) (c := 1 + c₁) (c' := c₂ + 1)
    (h := 1) (w := width K d (1 - (1 + c₁))) (by linarith) (by linarith) (N := max N (max M M'))
    (fun y => (hM y).trans (by simp)) (fun y => le_rfl) ht ht'
    fun y hy => by rw [hq y hy]; exact ⟨rfl, ht₁ 1 le_rfl (by linarith)⟩
  obtain ⟨σ', hσ', hσ₁', hσ₂'⟩ := exists_clear K d' (𝟙 (drawingRow K q)) (c := 1 + c₁')
    (c' := c₂' + 1) (h := 1) (w := width K d' (1 - (1 + c₁'))) (by linarith) (by linarith)
    (N := max N (max M M')) (fun y => (hM' y).trans (by simp)) (fun y => le_rfl) ht ht'
    fun y hy => by rw [hq y hy]; exact ⟨rfl, ht₁ 1 le_rfl (by linarith)⟩
  rw [sideMarks_id K q _ _ zero_le_one (by linarith),
    sideMarks_id K q _ _ zero_le_one (by linarith)] at hσ₂ hσ₂'
  obtain ⟨ψ, hψ, hψ₁⟩ := exists_translate hφ ⟨0, 1⟩
  have hψ₂ : ∀ x y : ℝ, x ≤ -1 ∨ N ≤ x ∨ y ≤ 1 ∨ c₁ + d.length + c₂ + 1 ≤ y →
      ψ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x y hy => by
    have h₃ := hψ₁ (⟨x, y - 1⟩ : ℂ)
    rw [hφ₁ x _ (hy.imp_right (Or.imp_right (Or.imp sub_nonpos.2 le_sub_iff_add_le.2)))] at h₃
    have h₄ : OnePoint.map (· + ⟨0, 1⟩) ((⟨x, y - 1⟩ : ℂ) : OnePoint ℂ) = (⟨x, y⟩ : ℂ) :=
      congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp) (by simp))
    rwa [h₄] at h₃
  have e₁ : Mark.map ψ '' roomMarks K d (1 + c₁) (c₂ + 1) = roomMarks K d' (1 + c₁') (c₂' + 1) := by
    have h₃ : ∀ (a : List (L × Bool)) (y y' : ℝ), y' ≤ 1 ∨ c₁ + d.length + c₂ + 1 ≤ y →
        Mark.map ψ '' upright (obj := obj) a y y' = upright a y y' := fun a y y' hy =>
      image_rowMarks (OrderIso.refl ℝ) fun i _ s hs => hψ₂ _ _ (.inr (.inr
        (hy.imp hs.2.trans fun h => h.trans hs.1)))
    rw [roomMarks_add_one K d h₁ h₂, roomMarks_add_one K d' h₁' h₂', image_union, image_union,
      image_shift hψ₁, hφ₂, h₃ _ _ _ (.inl le_rfl), h₃ _ _ _ (.inr (by linarith)), hH]
  have e₂ : Mark.map ψ '' rowMarks (obj := obj) q (fun j => graph fun y =>
      (1 - t y) * width K d (y - (1 + c₁)) + t y * max N (max M M') + j) 0
        (1 + c₁ + d.length + (c₂ + 1)) = rowMarks q (fun j => graph fun y =>
          (1 - t y) * width K d' (y - (1 + c₁')) + t y * max N (max M M') + j) 0
            (1 + c₁' + d'.length + (c₂' + 1)) := by
    have h₃ : 1 + c₁' + d'.length + (c₂' + 1) = 1 + c₁ + d.length + (c₂ + 1) := by linarith
    rw [h₃]
    refine image_rowMarks (OrderIso.refl ℝ) fun j _ y hy => ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rcases le_total y 1 with h | h
    · refine (hψ₂ _ _ (.inr (.inr (.inl h)))).trans (congrArg _ (Complex.ext ?_ rfl))
      simp [width_of_nonpos K d (by linarith : y - (1 + c₁) ≤ 0),
        width_of_nonpos K d' (by linarith : y - (1 + c₁') ≤ 0)]
    rcases le_total (c₁ + d.length + c₂ + 1) y with h' | h'
    · refine (hψ₂ _ _ (.inr (.inr (.inr h')))).trans (congrArg _ (Complex.ext ?_ rfl))
      simp [width_of_ge K d (by linarith : d.length ≤ y - (1 + c₁)),
        width_of_ge K d' (by linarith : d'.length ≤ y - (1 + c₁'))]
    · refine (hψ₂ _ _ (.inr (.inl ?_))).trans (congrArg _ (Complex.ext ?_ rfl))
      · dsimp only
        rw [ht₁ y h h']
        linarith [le_max_left N (max M M')]
      · simp [ht₁ y h h']
  have hΨ : ∀ x y : ℝ, x ≤ -1 ∨ y ≤ 0 ∨ c₁ + d.length + c₂ + 2 ≤ y →
      (σ.trans (ψ.trans σ'.symm)) (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x y h => by
    have h₃ : x ≤ -1 ∨ t y = 0 := h.imp_right (ht₀ y)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hσ₁ x y (h₃.imp_right .inr), hψ₂ x y,
      σ'.symm_apply_eq, hσ₁' x y (h₃.imp_right .inr)]
    exact h.imp_right fun h => .inr (h.imp (fun h => by linarith) fun h => by linarith)
  obtain ⟨Φ, hΦ, hΦ₁⟩ := exists_translate
    (hσ.trans_homeomorph (hψ.trans_homeomorph hσ'.refl_symm)) ⟨p.length, 0⟩
  have hΦ₂ : ∀ x y : ℝ, x + 1 ≤ p.length ∨ y ≤ 0 ∨ c₁ + d.length + c₂ + 2 ≤ y →
      Φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ) := fun x y h => by
    have h₃ := hΦ₁ (⟨x - p.length, y⟩ : ℂ)
    rw [hΨ _ y (h.imp_left fun h => by linarith)] at h₃
    have h₄ : OnePoint.map (· + ⟨p.length, 0⟩) ((⟨x - p.length, y⟩ : ℂ) : OnePoint ℂ) =
        (⟨x, y⟩ : ℂ) := congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp) (by simp))
    rwa [h₄] at h₃
  have hl : ∀ d : a ⟶ b, ((leftStrands p).map ((rightStrands q).map d)).length = d.length :=
    fun d => (length_left K p _).trans (length_right K q d)
  refine deforms_of_room K pre post (c₁ := 1 + c₁) (c₂ := c₂ + 1) (c₁' := 1 + c₁') (c₂' := c₂' + 1)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ hΦ
    (fun x y h => hΦ₂ x y (.inr ?_)) ?_
  · rw [hl, hl]
    linarith
  · rw [hl] at h
    exact h.imp_right fun h => by linarith
  · rw [roomMarks_beside K d p q (by linarith) (by linarith),
      roomMarks_beside K d' p q (by linarith) (by linarith), image_union, image_shift hΦ₁,
      image_trans, image_trans, hσ₂, image_union, e₁, e₂, image_symm hσ₂']
    rw [show 1 + c₁' + d'.length + (c₂' + 1) = 1 + c₁ + d.length + (c₂ + 1) by linarith]
    refine congrArg (· ∪ _) (image_rowMarks (OrderIso.refl ℝ) fun i hi y _ => hΦ₂ _ y (.inl ?_))
    have hi' : (i : ℝ) + 1 ≤ p.length := by exact_mod_cast hi
    exact hi'

end CategoryTheory.PivotalCategoryB.GraphMarks
