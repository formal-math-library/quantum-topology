/-
Strands with corners and the moves of a corner.
-/
import Canon.Lemmas.PlaneMaps.Deform.Context

/-!
# Strands with corners

The corners of a strand are cut off one after the other, each in a convex polygon that no other
strand enters. So a zigzag is straightened.

## Main results

* `GraphMarks.exists_cut`: a corner is cut off.
* `GraphMarks.locallyDeforms_zigzag`, `GraphMarks.locallyDeforms_zigzag'`: a zigzag is deformed to a
  vertical strand.
-/

open CategoryTheory MonoidalCategory StringDiagram Filter Set Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB.GraphMarks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C}

/-- The marks of a straight strand between two points, in this order when it runs up. -/
noncomputable def segMarks (e : L × Bool) (A B : ℂ) : Set (Mark obj) :=
  pathMarks e (line A B) 0 1

theorem segMarks_not {A B : ℂ} (h : A ≠ B) (c : L) (b : Bool) :
    segMarks (obj := obj) (c, !b) A B = segMarks (c, b) B A := by
  rw [segMarks, segMarks, pathMarks_line h, pathMarks_line h.symm]
  cases b <;> rfl

theorem segMarks_union (e : L × Bool) {A B D : ℂ} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : B = AffineMap.lineMap A D s) :
    segMarks (obj := obj) e A B ∪ segMarks e B D = segMarks e A D := by
  have h₁ : line A B = line A D ∘ OrderIso.mulLeft₀ s hs.1 := funext fun r => by
    simp only [line, h, Function.comp_apply, OrderIso.mulLeft₀_apply]
    rw [AffineMap.lineMap_lineMap_right, mul_comm]
  have h₂ : line B D = line A D ∘ (OrderIso.mulLeft₀ (1 - s) (sub_pos.2 hs.2)).trans
      (OrderIso.addRight s) := funext fun r => by
    simp only [line, h, Function.comp_apply]
    congr 1
    simp [AffineMap.lineMap_apply]
    ring
  have h₃ : (OrderIso.mulLeft₀ (1 - s) (sub_pos.2 hs.2)).trans (OrderIso.addRight s) 0 = s := by
    simp
  have h₄ : (OrderIso.mulLeft₀ (1 - s) (sub_pos.2 hs.2)).trans (OrderIso.addRight s) 1 = 1 := by
    simp
  rw [segMarks, segMarks, h₁, h₂, pathMarks_comp, pathMarks_comp, h₃, h₄, OrderIso.mulLeft₀_apply,
    OrderIso.mulLeft₀_apply, mul_zero, mul_one, pathMarks_union _ _ hs.1.le hs.2.le]
  rfl

theorem rowMarks_cons (e : L × Bool) (a : List (L × Bool)) (γ : ℕ → ℝ → OnePoint ℂ) (y y' : ℝ) :
    rowMarks (obj := obj) (e :: a) γ y y' =
      pathMarks e (γ 0) y y' ∪ rowMarks a (fun i => γ (i + 1)) y y' := by
  have h := rowMarks_append (obj := obj) [e] a γ y y'
  rw [rowMarks_singleton] at h
  simpa only [List.singleton_append, List.length_singleton, add_comm 1] using h

/-- A map that fixes the points outside a convex polygon fixes a segment on the other side of one of
its edges. -/
theorem map_line_eq_self {φ : OnePoint ℂ → OnePoint ℂ} {c : ℂ} {P : List (ℝ × ℝ)}
    (h : ∀ z : ℂ, (∃ p ∈ P, Homeomorph.side c p z ≤ 0) → φ z = z) {A B : ℂ}
    (hAB : ∃ p ∈ P, Homeomorph.side c p A ≤ 0 ∧ Homeomorph.side c p B ≤ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : φ (line A B s) = line A B s := by
  obtain ⟨p, hp, hA, hB⟩ := hAB
  refine h _ ⟨p, hp, ?_⟩
  rw [Homeomorph.side_lineMap]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hA)
    (mul_nonpos_of_nonneg_of_nonpos hs.1 hB)

/-- **A corner is cut off** a strand inside a convex polygon. -/
theorem exists_cut {A c B : ℂ} (P : List (ℝ × ℝ)) (h : ∀ p ∈ P, 0 ≤ Homeomorph.side c p A ∧
      0 ≤ Homeomorph.side c p B ∧ 0 < Homeomorph.side c p A + Homeomorph.side c p B)
    (hA : ∃ p ∈ P, Homeomorph.side c p A = 0) (hB : ∃ p ∈ P, Homeomorph.side c p B = 0) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, φ (line A c s) = line A B (1 / 2 * s)) ∧
      (∀ e : L × Bool, Mark.map φ '' (segMarks (obj := obj) e A c ∪ segMarks e c B) =
        segMarks e A B) ∧
      (∀ (e : L × Bool) (A' B' : ℂ),
        (∃ p ∈ P, Homeomorph.side c p A' ≤ 0 ∧ Homeomorph.side c p B' ≤ 0) →
          Mark.map φ '' segMarks (obj := obj) e A' B' = segMarks e A' B') ∧
      ∀ z : ℂ, (∃ p ∈ P, Homeomorph.side c p z ≤ 0) → φ z = z := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := Homeomorph.exists_vertexMove c (AffineMap.lineMap A B (1 / 2 : ℝ)) P
    fun p hp => by
      rw [Homeomorph.side_lineMap]
      linarith [(h p hp).2.2]
  have h₃ : ∀ s ∈ Icc (0 : ℝ) 1, φ (line A c s) = line A (AffineMap.lineMap A B (1 / 2 : ℝ)) s :=
    fun s hs => by
      simp only [line]
      rw [← AffineMap.lineMap_apply_one_sub c A,
        ← AffineMap.lineMap_apply_one_sub (AffineMap.lineMap A B (1 / 2 : ℝ)) A]
      exact h₁ A (fun p hp => (h p hp).1) hA _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨φ, hφ, fun s hs => ?_, fun e => ?_, fun e A' B' h => ?_, h₂⟩
  · rw [h₃ s hs, line, line, AffineMap.lineMap_lineMap_right, mul_comm]
  · rw [image_union, segMarks, segMarks, image_pathMarks, image_pathMarks,
      ← segMarks_union e (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) rfl]
    exact congrArg₂ (· ∪ ·) (pathMarks_congr h₃ e)
      (pathMarks_congr (h₁ B (fun p hp => (h p hp).2.1) hB) e)
  · rw [segMarks, image_pathMarks]
    exact pathMarks_congr (fun s hs => map_line_eq_self h₂ h hs) e

/-- A strand with two turning points is straightened. -/
theorem exists_straighten :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ -1 ∨ 6 ≤ x ∨ y ≤ 0 ∨ 2 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      ∀ e : L × Bool, Mark.map φ '' (segMarks (obj := obj) e ⟨0, 0⟩ ⟨2, 1⟩ ∪
        (segMarks e ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪
          (segMarks e ⟨1, 3 / 2⟩ ⟨1, 1⟩ ∪ segMarks e ⟨1, 1⟩ ⟨0, 1 / 2⟩)) ∪
        segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩) = segMarks e ⟨0, 0⟩ ⟨0, 2⟩ := by
  obtain ⟨φ₁, hφ₁, -, h₁, h₂, h₃⟩ := exists_cut (obj := obj) (A := ⟨1, 3 / 2⟩) (c := ⟨1, 1⟩)
    (B := ⟨0, 1 / 2⟩) [(-1, 4), (-2, -2), (4 / 3, -2 / 3)] (by norm_num [Homeomorph.side])
    (by norm_num [Homeomorph.side]) (by norm_num [Homeomorph.side])
  obtain ⟨φ₂, hφ₂, -, h₄, h₅, h₆⟩ := exists_cut (obj := obj) (A := ⟨2, 1⟩) (c := ⟨1, 3 / 2⟩)
    (B := ⟨0, 1 / 2⟩) [(-3 / 7, 8 / 7), (-2, -2), (4, -3)] (by norm_num [Homeomorph.side])
    (by norm_num [Homeomorph.side]) (by norm_num [Homeomorph.side])
  obtain ⟨φ₃, hφ₃, -, h₇, h₈, h₉⟩ := exists_cut (obj := obj) (A := ⟨0, 0⟩) (c := ⟨2, 1⟩)
    (B := ⟨0, 1 / 2⟩) [(-1 / 2, 2), (0, 1), (1, -2), (0, -2)] (by norm_num [Homeomorph.side])
    (by norm_num [Homeomorph.side]) (by norm_num [Homeomorph.side])
  refine ⟨φ₁.trans (φ₂.trans φ₃), hφ₁.trans_homeomorph (hφ₂.trans_homeomorph hφ₃), fun x y h => ?_,
    fun e => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h₃ ⟨x, y⟩, h₆ ⟨x, y⟩, h₉ ⟨x, y⟩] <;>
      by_contra hP <;> norm_num [Homeomorph.side] at hP <;> rcases h with h | h | h | h <;> linarith
  · have k₁ : Mark.map φ₁ '' (segMarks (obj := obj) e ⟨0, 0⟩ ⟨2, 1⟩ ∪
          (segMarks e ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪
            (segMarks e ⟨1, 3 / 2⟩ ⟨1, 1⟩ ∪ segMarks e ⟨1, 1⟩ ⟨0, 1 / 2⟩)) ∪
          segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩) =
        segMarks e ⟨0, 0⟩ ⟨2, 1⟩ ∪
          (segMarks e ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪ segMarks e ⟨1, 3 / 2⟩ ⟨0, 1 / 2⟩) ∪
          segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩ := by
      rw [image_union, image_union, image_union, h₁,
        h₂ e ⟨0, 0⟩ ⟨2, 1⟩ (by norm_num [Homeomorph.side]),
        h₂ e ⟨2, 1⟩ ⟨1, 3 / 2⟩ (by norm_num [Homeomorph.side]),
        h₂ e ⟨0, 1 / 2⟩ ⟨0, 2⟩ (by norm_num [Homeomorph.side])]
    have k₂ : Mark.map φ₂ '' (segMarks (obj := obj) e ⟨0, 0⟩ ⟨2, 1⟩ ∪
          (segMarks e ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪ segMarks e ⟨1, 3 / 2⟩ ⟨0, 1 / 2⟩) ∪
          segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩) =
        segMarks e ⟨0, 0⟩ ⟨2, 1⟩ ∪ segMarks e ⟨2, 1⟩ ⟨0, 1 / 2⟩ ∪
          segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩ := by
      rw [image_union, image_union, h₄, h₅ e ⟨0, 0⟩ ⟨2, 1⟩ (by norm_num [Homeomorph.side]),
        h₅ e ⟨0, 1 / 2⟩ ⟨0, 2⟩ (by norm_num [Homeomorph.side])]
    have k₃ := segMarks_union (obj := obj) e (A := ⟨0, 0⟩) (B := ⟨0, 1 / 2⟩) (D := ⟨0, 2⟩)
      (s := 1 / 4) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
        (by norm_num [AffineMap.lineMap_apply]))
    rw [image_trans, image_trans, k₁, k₂, image_union, h₇,
      h₈ e ⟨0, 1 / 2⟩ ⟨0, 2⟩ (by norm_num [Homeomorph.side]), k₃]

/-- The second form of this, seen in a mirror. -/
theorem exists_straighten' :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ -1 ∨ 6 ≤ x ∨ y ≤ 0 ∨ 2 ≤ y → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      ∀ e : L × Bool, Mark.map φ '' (segMarks (obj := obj) e ⟨0, 2⟩ ⟨2, 1⟩ ∪
        (segMarks e ⟨2, 1⟩ ⟨1, 1 / 2⟩ ∪
          (segMarks e ⟨1, 1 / 2⟩ ⟨1, 1⟩ ∪ segMarks e ⟨1, 1⟩ ⟨0, 3 / 2⟩)) ∪
        segMarks e ⟨0, 3 / 2⟩ ⟨0, 0⟩) = segMarks e ⟨0, 2⟩ ⟨0, 0⟩ := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_straighten (obj := obj)
  let ρ : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    (Complex.conjLIE.toHomeomorph.trans (Homeomorph.addRight ⟨0, 2⟩)).onePointCongr
  have hρ : ∀ x y : ℝ, ρ (⟨x, y⟩ : ℂ) = (⟨x, 2 - y⟩ : ℂ) := fun x y =>
    congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp) (by simp; ring))
  have hρ' : ∀ x y : ℝ, ρ.symm (⟨x, y⟩ : ℂ) = (⟨x, 2 - y⟩ : ℂ) := fun x y => by
    rw [ρ.symm_apply_eq, hρ, sub_sub_cancel]
  have hρ'' : ∀ (e : L × Bool) (a b a' b' : ℝ),
      Mark.map ρ '' segMarks (obj := obj) e ⟨a, b⟩ ⟨a', b'⟩ =
        segMarks e ⟨a, 2 - b⟩ ⟨a', 2 - b'⟩ := fun e a b a' b' => by
    rw [segMarks, image_pathMarks]
    refine pathMarks_congr (fun s _ => ?_) e
    have h : (AffineMap.lineMap (⟨a, b⟩ : ℂ) ⟨a', b'⟩ s : ℂ) =
        ⟨a + s * (a' - a), b + s * (b' - b)⟩ :=
      Complex.ext (by simp [AffineMap.lineMap_apply, add_comm])
        (by simp [AffineMap.lineMap_apply, add_comm])
    simp only [Function.comp_apply, line]
    rw [h, hρ]
    refine congrArg _ (Complex.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply] <;> ring
  refine ⟨_, hφ.refl_conj ρ, fun x y h => ?_, fun e => ?_⟩
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hρ', h₁, hρ, sub_sub_cancel]
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (by linarith)))
    · exact .inr (.inr (.inl (by linarith)))
  · have h₃ : Mark.map ρ '' (segMarks (obj := obj) e ⟨0, 0⟩ ⟨2, 1⟩ ∪ (segMarks e ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪
        (segMarks e ⟨1, 3 / 2⟩ ⟨1, 1⟩ ∪ segMarks e ⟨1, 1⟩ ⟨0, 1 / 2⟩)) ∪
          segMarks e ⟨0, 1 / 2⟩ ⟨0, 2⟩) = segMarks (obj := obj) e ⟨0, 2⟩ ⟨2, 1⟩ ∪
            (segMarks e ⟨2, 1⟩ ⟨1, 1 / 2⟩ ∪ (segMarks e ⟨1, 1 / 2⟩ ⟨1, 1⟩ ∪
              segMarks e ⟨1, 1⟩ ⟨0, 3 / 2⟩)) ∪ segMarks e ⟨0, 3 / 2⟩ ⟨0, 0⟩ := by
      simp only [image_union, hρ'']
      norm_num
    rw [image_trans, image_trans, image_symm h₃, h₂, hρ'']
    norm_num

variable (K : Empty → SignedCoupon obj) [PivotalCategoryB C]

/-- The marks of a layer at the height `h` by straight strands. -/
theorem shift_layerMarks {a b : List (L × Bool)}
    (l : @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ a b) (h : ℝ) :
    shift ⟨0, h⟩ (layerMarks K l) =
      rowMarks a (fun i => line ⟨i, h⟩
        ⟨midPlace l.1.1.length (pieceDom K l.1.2.1).length i, h + 1 / 2⟩) 0 1 ∪
      rowMarks b (fun i => line ⟨midPlace l.1.1.length (pieceCod K l.1.2.1).length i, h + 1 / 2⟩
        ⟨i, h + 1⟩) 0 1 ∪ shift ⟨0, h⟩ (pieceMarks K l.1.1.length l.1.2.1) := by
  have h₁ : ∀ (i j : ℕ), (⟨i, h⟩ : ℂ) ≠ ⟨j, h + 1 / 2⟩ := fun i j e => by
    simpa using congrArg Complex.im e
  have h₂ : ∀ (i j : ℕ), (⟨i, h + 1 / 2⟩ : ℂ) ≠ ⟨j, h + 1⟩ := fun i j e => by
    have := congrArg Complex.im e
    norm_num at this
  rw [rowMarks_line fun i _ => h₁ _ _, rowMarks_line fun i _ => h₂ _ _, ← shift_rowMarks_lower,
    ← shift_rowMarks_upper, ← shift_union, ← shift_union]
  rfl

omit [PivotalCategoryB C] in
theorem shift_zero (M : Set (Mark obj)) : shift ⟨0, 0⟩ M = M := by
  have h : OnePoint.map (· + (⟨0, 0⟩ : ℂ)) = id :=
    (congrArg OnePoint.map (funext add_zero)).trans OnePoint.map_id
  rw [shift, h, funext Mark.map_id, image_id']

theorem shift_pieceMarks_inr (z : ℂ) (p : ℕ) (x : (L × Bool × Bool) ⊕ Empty) :
    shift z (pieceMarks K p (.inr x)) = ∅ :=
  image_empty _

omit [PivotalCategoryB C] in
theorem upright_self (a : List (L × Bool)) (y : ℝ) : upright (obj := obj) a y y = ∅ :=
  rowMarks_self a _ y

/-- The marks of a zigzag. -/
theorem zigzag_marks (x : L) (b : Bool) :
    roomMarks K ((rightStrands [(x, b)]).map (cupRight K x b) ≫
        (leftStrands [(x, b)]).map (capLeft K x b) : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)])
      0 0 = segMarks (x, b) ⟨0, 0⟩ ⟨2, 1⟩ ∪ (segMarks (x, b) ⟨2, 1⟩ ⟨1, 3 / 2⟩ ∪
        (segMarks (x, b) ⟨1, 3 / 2⟩ ⟨1, 1⟩ ∪ segMarks (x, b) ⟨1, 1⟩ ⟨0, 1 / 2⟩)) ∪
          segMarks (x, b) ⟨0, 1 / 2⟩ ⟨0, 2⟩ := by
  have h₁ : marks K ((rightStrands [(x, b)]).map (cupRight K x b) ≫
        (leftStrands [(x, b)]).map (capLeft K x b) :
          drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) =
      ∅ ∪ shift ⟨0, (0 : ℕ)⟩ (layerMarks K (rightStrandsHom [(x, b)]
        (⟨([], .inr (.inl (x, b, false)), []), rfl, rfl⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [] [(x, b), (x, !b)]))) ∪
      shift ⟨0, (1 : ℕ)⟩ (layerMarks K (leftStrandsHom [(x, b)]
        (⟨([], .inr (.inl (x, !b, true)), []), by cases b <;> rfl, rfl⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [(x, !b), (x, b)] []))) := rfl
  have h₂ := segMarks_union (obj := obj) (x, b) (A := ⟨0, 0⟩) (B := ⟨1, 1 / 2⟩) (D := ⟨2, 1⟩)
    (s := 1 / 2) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₃ := segMarks_union (obj := obj) (x, b) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 1⟩) (D := ⟨0, 3 / 2⟩)
    (s := 1 / 2) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₄ := segMarks_union (obj := obj) (x, b) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 3 / 2⟩) (D := ⟨0, 2⟩)
    (s := 2 / 3) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₅ := segMarks_not (obj := obj) (A := ⟨1, 1⟩) (B := ⟨1, 3 / 2⟩) (by norm_num) x b
  have h₆ := segMarks_not (obj := obj) (A := ⟨0, 1 / 2⟩) (B := ⟨1, 1⟩) (by norm_num) x b
  rw [roomMarks, h₁, shift_layerMarks, shift_layerMarks, ← h₂, ← h₄, ← h₃, ← h₅, ← h₆]
  simp only [leftStrandsHom, rightStrandsHom, pieceDom, pieceCod, Sum.elim_inr, Sum.elim_inl,
    cond_true, cond_false, List.nil_append, List.cons_append, rowMarks_cons, rowMarks_nil,
    List.length_nil, List.length_cons, shift_pieceMarks_inr, add_zero, upright_self, segMarks,
    union_empty, empty_union]
  norm_num [midPlace]
  rw [shift_zero]
  ac_rfl

/-- The marks of the other zigzag. -/
theorem zigzag_marks' (x : L) (b : Bool) :
    roomMarks K ((leftStrands [(x, b)]).map (cupLeft K x b) ≫
        (rightStrands [(x, b)]).map (capRight K x b) :
          drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) 0 0 =
      segMarks (x, !b) ⟨0, 2⟩ ⟨2, 1⟩ ∪ (segMarks (x, !b) ⟨2, 1⟩ ⟨1, 1 / 2⟩ ∪
        (segMarks (x, !b) ⟨1, 1 / 2⟩ ⟨1, 1⟩ ∪ segMarks (x, !b) ⟨1, 1⟩ ⟨0, 3 / 2⟩)) ∪
          segMarks (x, !b) ⟨0, 3 / 2⟩ ⟨0, 0⟩ := by
  have h₁ : marks K ((leftStrands [(x, b)]).map (cupLeft K x b) ≫
        (rightStrands [(x, b)]).map (capRight K x b) :
          drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]) =
      ∅ ∪ shift ⟨0, (0 : ℕ)⟩ (layerMarks K (leftStrandsHom [(x, b)]
        (⟨([], .inr (.inl (x, !b, false)), []), rfl, by cases b <;> rfl⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [] [(x, !b), (x, b)]))) ∪
      shift ⟨0, (1 : ℕ)⟩ (layerMarks K (rightStrandsHom [(x, b)]
        (⟨([], .inr (.inl (x, b, true)), []), rfl, rfl⟩ :
          @Quiver.Hom (Rows (pieceDom K) (pieceCod K)) _ [(x, b), (x, !b)] []))) := rfl
  have h₂ := segMarks_union (obj := obj) (x, !b) (A := ⟨0, 2⟩) (B := ⟨1, 3 / 2⟩) (D := ⟨2, 1⟩)
    (s := 1 / 2) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₃ := segMarks_union (obj := obj) (x, !b) (A := ⟨0, 3 / 2⟩) (B := ⟨0, 1⟩) (D := ⟨0, 1 / 2⟩)
    (s := 1 / 2) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₄ := segMarks_union (obj := obj) (x, !b) (A := ⟨0, 3 / 2⟩) (B := ⟨0, 1 / 2⟩) (D := ⟨0, 0⟩)
    (s := 2 / 3) (by norm_num) (Complex.ext (by norm_num [AffineMap.lineMap_apply])
      (by norm_num [AffineMap.lineMap_apply]))
  have h₅ := segMarks_not (obj := obj) (A := ⟨0, 2⟩) (B := ⟨1, 3 / 2⟩) (by norm_num) x b
  have h₆ := segMarks_not (obj := obj) (A := ⟨1, 3 / 2⟩) (B := ⟨2, 1⟩) (by norm_num) x b
  have h₇ := segMarks_not (obj := obj) (A := ⟨2, 1⟩) (B := ⟨1, 1 / 2⟩) (by norm_num) x b
  have h₈ := segMarks_not (obj := obj) (A := ⟨0, 3 / 2⟩) (B := ⟨0, 1⟩) (by norm_num) x b
  have h₉ := segMarks_not (obj := obj) (A := ⟨0, 1⟩) (B := ⟨0, 1 / 2⟩) (by norm_num) x b
  have h₀ := segMarks_not (obj := obj) (A := ⟨0, 1 / 2⟩) (B := ⟨0, 0⟩) (by norm_num) x b
  rw [roomMarks, h₁, shift_layerMarks, shift_layerMarks, ← h₂, ← h₄, ← h₃, h₅, h₆, h₇, h₈, h₉, h₀]
  simp only [leftStrandsHom, rightStrandsHom, pieceDom, pieceCod, Sum.elim_inr, Sum.elim_inl,
    cond_true, cond_false, List.nil_append, List.cons_append, rowMarks_cons, rowMarks_nil,
    List.length_nil, List.length_cons, shift_pieceMarks_inr, add_zero, upright_self, segMarks,
    union_empty, empty_union]
  norm_num [midPlace]
  rw [shift_zero]
  ac_rfl

omit [PivotalCategoryB C] in
theorem upright_eq (e : L × Bool) : upright (obj := obj) [e] 0 2 = segMarks e ⟨0, 0⟩ ⟨0, 2⟩ := by
  have h : line ⟨0, 0⟩ ⟨0, 2⟩ = graph (fun _ => (0 : ℕ)) ∘ OrderIso.mulLeft₀ 2 two_pos :=
    funext fun s => congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.ext (by simp [AffineMap.lineMap_apply])
      (by simp [AffineMap.lineMap_apply, mul_comm]))
  rw [segMarks, h, pathMarks_comp, upright, rowMarks_singleton]
  simp

theorem roomMarks_id (q : List (L × Bool)) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    roomMarks K (𝟙 (drawingRow K q)) c c' = upright q 0 (c + c') := by
  have h₁ : c + ((𝟙 (drawingRow K q) : drawingRow K q ⟶ _).length : ℝ) = c :=
    (congrArg (c + ·) Nat.cast_zero).trans (add_zero c)
  have h₂ : shift ⟨0, c⟩ (marks K (𝟙 (drawingRow K q))) = ∅ := image_empty _
  rw [roomMarks, h₁, h₂, union_empty]
  exact upright_union _ hc (le_add_of_nonneg_right hc')

/-- **A zigzag is straightened.** -/
theorem locallyDeforms_zigzag (x : L) (b : Bool) :
    LocallyDeforms K ((rightStrands [(x, b)]).map (cupRight K x b) ≫
      (leftStrands [(x, b)]).map (capLeft K x b) : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)])
      (𝟙 _) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_straighten (obj := obj)
  have h₃ : 0 + (((rightStrands [(x, b)]).map (cupRight K x b) ≫ (leftStrands [(x, b)]).map
      (capLeft K x b) : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]).length : ℝ) + 0 = 2 :=
    (add_zero _).trans ((zero_add _).trans Nat.cast_two)
  refine ⟨0, 0, 2, 0, 6, φ, le_rfl, le_rfl, zero_le_two, le_rfl, ?_, hφ, fun x y h => h₁ x y ?_, ?_⟩
  · exact h₃.trans (((add_zero _).trans ((congrArg (2 + ·) Nat.cast_zero).trans (add_zero _))).symm)
  · rwa [h₃] at h
  · rw [zigzag_marks, h₂, roomMarks_id K _ zero_le_two le_rfl, add_zero, upright_eq]

/-- **The other zigzag is straightened.** -/
theorem locallyDeforms_zigzag' (x : L) (b : Bool) :
    LocallyDeforms K ((leftStrands [(x, b)]).map (cupLeft K x b) ≫
      (rightStrands [(x, b)]).map (capRight K x b) : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)])
      (𝟙 _) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_straighten' (obj := obj)
  have h₃ : 0 + (((leftStrands [(x, b)]).map (cupLeft K x b) ≫ (rightStrands [(x, b)]).map
      (capRight K x b) : drawingRow K [(x, b)] ⟶ drawingRow K [(x, b)]).length : ℝ) + 0 = 2 :=
    (add_zero _).trans ((zero_add _).trans Nat.cast_two)
  refine ⟨0, 0, 2, 0, 6, φ, le_rfl, le_rfl, zero_le_two, le_rfl, ?_, hφ, fun x y h => h₁ x y ?_, ?_⟩
  · exact h₃.trans (((add_zero _).trans ((congrArg (2 + ·) Nat.cast_zero).trans (add_zero _))).symm)
  · rwa [h₃] at h
  · rw [zigzag_marks', h₂, roomMarks_id K _ zero_le_two le_rfl, add_zero, upright_eq,
      segMarks_not (by norm_num)]

end CategoryTheory.PivotalCategoryB.GraphMarks
