/-
Markov's theorem for polygonal links: two sawteeth on one negative edge.
-/
import Canon.Lemmas.PLMarkov.Sawtooth
import Canon.Lemmas.PLMarkov.SawtoothExists

/-!
# Two sawteeth on one negative edge

Let `E` be a Markov relation (`PolyLink.MarkovRel`) and let `Q` be an embedded polygonal link
with exactly one negative edge `A B`.  A sawtooth step replaces the edge by a sawtooth and gives
a positive link.  This file proves that the results of any two sawtooth steps are `E`-related:
`PolyLink.MarkovRel.of_sawStep`.

The proof moves teeth one at a time.

* **Splitting** (`MarkovRel.split_right`, `MarkovRel.split_left`): a tooth `u D w` and the two
  teeth `u D m`, `m D₂ w` over the pieces of its base give related links, if the triangle
  `m D₂ w` is free and the edge `D m` is positive.  With the triangle `D m w`, the first link
  arises from the link `… u D m w …` by a triangle move and the second by a tooth, after a
  subdivision: this is a stabilisation.
* **Changing the apex** (`MarkovRel.change`): two free teeth over one base, whose triangles meet
  only in the base and whose apexes have different opposite points on the base, give related
  links: both are split at a point between the two opposite points.
* **Peeling** (`MarkovRel.peel`): a tooth may be replaced by a chain of fresh teeth over its
  base, one tooth at a time from both ends.
* **Refinement** (`MarkovRel.refine`, `MarkovRel.refine_saw`): a sawtooth may be replaced by a
  sawtooth of fresh teeth through all its base points.
* Two sawteeth are compared through a third one in general position to both, and each pair
  through a common refinement; these exist by `PolyLink.exists_isSawtooth`.

Chains of teeth over a piece of the line `A B` are lists of pairs (apex, parameter of the end
of the base): `PolyLink.IsChain`, with vertices `PolyLink.zig` and triangles `PolyLink.triSet`.
-/

namespace PolyLink

variable {n : ℕ}

/-! ### plane geometry of teeth -/

/-- `cross2` is affine in its second argument along a line. -/
theorem cross2_line (D A B : R3) (t : ℝ) :
    cross2 D (A + t • (B - A)) = (1 - t) * cross2 D A + t * cross2 D B := by
  simp only [cross2, lineMap_apply']; ring

/-- `cross2` is affine in its first argument along a line. -/
theorem cross2_line' (D A B : R3) (t : ℝ) :
    cross2 (A + t • (B - A)) D = (1 - t) * cross2 A D + t * cross2 B D := by
  simp only [cross2, lineMap_apply']; ring

/-- Lying in the open half-plane of a point is a symmetric relation. -/
theorem inHalfPlane_symm {A B D D' : R3} (h : InHalfPlane A B D D') : InHalfPlane A B D' D := by
  obtain ⟨s, t, ht, h⟩ := h
  refine ⟨-s / t, 1 / t, by positivity, ?_⟩
  rw [h, smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ ht.ne', one_smul,
    ← add_assoc, ← add_smul]
  have : -s / t + t⁻¹ * s = 0 := by field_simp; ring
  rw [this, zero_smul, zero_add]

/-- Two triangles with bases on the line `A B` and apexes in different half-planes bounded by
this line meet only in points of both bases. -/
theorem mem_segment_of_mem_triangle_of_not_inHalfPlane {A B D D' x y x' y' z : R3}
    (hD : ∀ t : ℝ, D ≠ A + t • (B - A)) (hD' : ∀ t : ℝ, D' ≠ A + t • (B - A))
    (hside : ¬ InHalfPlane A B D D')
    (hx : ∃ a : ℝ, x = A + a • (B - A)) (hy : ∃ a : ℝ, y = A + a • (B - A))
    (hx' : ∃ a : ℝ, x' = A + a • (B - A)) (hy' : ∃ a : ℝ, y' = A + a • (B - A))
    (hz : z ∈ triangle x y D) (hz' : z ∈ triangle x' y' D') :
    z ∈ segment ℝ x y ∧ z ∈ segment ℝ x' y' := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨a', rfl⟩ := hx'
  obtain ⟨b', rfl⟩ := hy'
  obtain ⟨p, q, c, hp, hq, hc, hsum, rfl⟩ := hz
  obtain ⟨p', q', c', hp', hq', hc', hsum', hz'⟩ := hz'
  -- the key vector identity
  have key : c' • (D' - A) = (p * a + q * b - p' * a' - q' * b') • (B - A) + c • (D - A) := by
    have hp1 : p = 1 - q - c := by linarith
    have hp1' : p' = 1 - q' - c' := by linarith
    have h0 : p • (A + a • (B - A)) + q • (A + b • (B - A)) + c • D
        - (p' • (A + a' • (B - A)) + q' • (A + b' • (B - A)) + c' • D') = 0 := by
      rw [hz', sub_self]
    have h1 : c' • (D' - A) - ((p * a + q * b - p' * a' - q' * b') • (B - A) + c • (D - A))
        = -(p • (A + a • (B - A)) + q • (A + b • (B - A)) + c • D
        - (p' • (A + a' • (B - A)) + q' • (A + b' • (B - A)) + c' • D')) := by
      subst hp1 hp1'
      module
    rw [h0, neg_zero, sub_eq_zero] at h1
    exact h1
  have hc0 : c = 0 := by
    by_contra hcne
    have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hcne)
    rcases hc'.eq_or_lt with hc'0 | hc'pos
    · -- `D` on the line
      rw [← hc'0, zero_smul] at key
      apply hD (-(p * a + q * b - p' * a' - q' * b') / c)
      have : c • (D - A) = c • ((-(p * a + q * b - p' * a' - q' * b') / c) • (B - A)) := by
        rw [smul_smul, mul_div_cancel₀ _ hcne, neg_smul]
        exact eq_neg_of_add_eq_zero_right key.symm
      have := smul_right_injective _ hcne this
      rw [← this]; abel
    · apply hside
      refine ⟨(p * a + q * b - p' * a' - q' * b') / c', c / c', by positivity, ?_⟩
      have : c' • (D' - A) = c' • (((p * a + q * b - p' * a' - q' * b') / c') • (B - A)
          + (c / c') • (D - A)) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc'pos.ne',
          mul_div_cancel₀ _ hc'pos.ne']
        exact key
      exact smul_right_injective _ hc'pos.ne' this
  have hc'0 : c' = 0 := by
    by_contra hcne
    rw [hc0, zero_smul, add_zero] at key
    apply hD' ((p * a + q * b - p' * a' - q' * b') / c')
    have : c' • (D' - A) = c' • (((p * a + q * b - p' * a' - q' * b') / c') • (B - A)) := by
      rw [smul_smul, mul_div_cancel₀ _ hcne]
      exact key
    have := smul_right_injective _ hcne this
    rw [← this]; abel
  constructor
  · subst hc0
    exact ⟨p, q, hp, hq, by linarith, by simp⟩
  · subst hc'0
    rw [hz']
    exact ⟨p', q', hp', hq', by linarith, by simp⟩

/-! ### more triangle lemmas -/

/-- A triangle is convex. -/
theorem convex_triangle (A B C : R3) : Convex ℝ (triangle A B C) := by
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ y ⟨a', b', c', ha', hb', hc', hsum', rfl⟩ s t hs ht hst
  refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity,
    by positivity, ?_, by module⟩
  have : s * a + t * a' + (s * b + t * b') + (s * c + t * c')
      = s * (a + b + c) + t * (a' + b' + c') := by ring
  rw [this, hsum, hsum', mul_one, mul_one, hst]

/-- The first corner of a triangle lies in it. -/
theorem left_mem_triangle (A B C : R3) : A ∈ triangle A B C :=
  ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩

/-- The second corner of a triangle lies in it. -/
theorem right_mem_triangle (A B C : R3) : B ∈ triangle A B C :=
  ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩

/-- The third corner of a triangle lies in it. -/
theorem apex_mem_triangle (A B C : R3) : C ∈ triangle A B C :=
  ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩

/-- A triangle with vertices in a triangle lies in it. -/
theorem triangle_subset {A B C X Y Z : R3} (hX : X ∈ triangle A B C) (hY : Y ∈ triangle A B C)
    (hZ : Z ∈ triangle A B C) : triangle X Y Z ⊆ triangle A B C := by
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  have h := (convex_triangle A B C).sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![X, Y, Z]) (by intro i _; fin_cases i <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, hsum])
    (by intro i _; fin_cases i <;> simp [hX, hY, hZ])
  simpa [Fin.sum_univ_three] using h

/-- A point off the line `A B` together with `A ≠ B`: the vectors to the point and to `B` are
linearly independent. -/
theorem eq_zero_of_off_line {A B D : R3} (hAB : A ≠ B) (hD : ∀ t : ℝ, D ≠ A + t • (B - A))
    {α β : ℝ} (h : α • (D - A) + β • (B - A) = 0) : α = 0 ∧ β = 0 := by
  have hα : α = 0 := by
    by_contra hα
    apply hD (-β / α)
    have : α • (D - A) = α • ((-β / α) • (B - A)) := by
      rw [smul_smul, mul_div_cancel₀ _ hα, neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    have := smul_right_injective _ hα this
    rw [← this]; abel
  refine ⟨hα, ?_⟩
  rw [hα, zero_smul, zero_add] at h
  rcases smul_eq_zero.1 h with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h).symm hAB

/-- A triangle with base on the line `A B` and apex off the line meets the line only in its
base. -/
theorem mem_segment_of_mem_triangle_of_mem_line {A B D x y z : R3} (hAB : A ≠ B)
    (hD : ∀ t : ℝ, D ≠ A + t • (B - A))
    (hx : ∃ a : ℝ, x = A + a • (B - A)) (hy : ∃ a : ℝ, y = A + a • (B - A))
    (hz : z ∈ triangle x y D) (hzl : ∃ r : ℝ, z = A + r • (B - A)) : z ∈ segment ℝ x y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨p, q, c, hp, hq, hc, hsum, rfl⟩ := hz
  obtain ⟨r, hr⟩ := hzl
  have key : c • (D - A) + (p * a + q * b - r) • (B - A) = 0 := by
    have hp1 : p = 1 - q - c := by linarith
    have h0 : p • (A + a • (B - A)) + q • (A + b • (B - A)) + c • D - (A + r • (B - A)) = 0 := by
      rw [hr, sub_self]
    rw [← h0]
    subst hp1
    module
  have hc0 := (eq_zero_of_off_line hAB hD key).1
  subst hc0
  exact ⟨p, q, hp, hq, by linarith, by simp⟩

/-- In a tooth triangle `u w D` cut along the segment from the apex to a base point `m ≠ u`, the
right part `D w m` meets the left edge `u D` only in the apex. -/
theorem eq_apex_of_mem_triangle_right {u w D z : R3} {s : ℝ} (huw : u ≠ w)
    (hD : ∀ t : ℝ, D ≠ u + t • (w - u)) (hs : 0 < s)
    (hz : z ∈ triangle D w (u + s • (w - u))) (hzs : z ∈ segment ℝ u D) : z = D := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hz
  obtain ⟨r, hr0, hr1, hzr⟩ := mem_segment_iff.1 hzs
  have key : (a - r) • (D - u) + (b + c * s) • (w - u) = 0 := by
    have ha1 : a = 1 - b - c := by linarith
    have h0 : a • D + b • w + c • (u + s • (w - u)) - (u + r • (D - u)) = 0 := by
      rw [hzr, sub_self]
    rw [← h0]
    subst ha1
    module
  have h2 := (eq_zero_of_off_line huw hD key).2
  have hcs : 0 ≤ c * s := mul_nonneg hc hs.le
  have hb0 : b = 0 := by linarith
  have hc0 : c = 0 := by
    have : c * s = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hs.ne'
  have ha1 : a = 1 := by linarith
  subst hb0 hc0 ha1
  simp

/-- In a tooth triangle `u w D` cut along the segment from the apex to a base point `m ≠ w`, the
left part `u D m` meets the right edge `D w` only in the apex. -/
theorem eq_apex_of_mem_triangle_left {u w D z : R3} {s : ℝ} (huw : u ≠ w)
    (hD : ∀ t : ℝ, D ≠ u + t • (w - u)) (hs : s < 1)
    (hz : z ∈ triangle u D (u + s • (w - u))) (hzs : z ∈ segment ℝ D w) : z = D := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hz
  obtain ⟨r, hr0, hr1, hzr⟩ := mem_segment_iff.1 hzs
  -- `z = D + r (w - D)`: coefficient of `w - u` is `r` on the right and `c s` on the left
  have key : (b - (1 - r)) • (D - u) + (c * s - r) • (w - u) = 0 := by
    have ha1 : a = 1 - b - c := by linarith
    have h0 : a • u + b • D + c • (u + s • (w - u)) - (D + r • (w - D)) = 0 := by
      rw [hzr, sub_self]
    rw [← h0]
    subst ha1
    module
  obtain ⟨h1, h2⟩ := eq_zero_of_off_line huw hD key
  -- `b = 1 - r`, `c s = r`, `a + b + c = 1`, so `a + c (1 - s) = 0`
  have hcs : 0 ≤ c * (1 - s) := mul_nonneg hc (by linarith)
  have hc0 : c = 0 := by
    have : c * (1 - s) = 0 := by nlinarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  have ha0 : a = 0 := by nlinarith
  have hb1 : b = 1 := by linarith
  subst hc0 ha0 hb1
  simp

/-- A point of the line `A B` other than `B` is off the line through `B` and a point `D` off the
line `A B`. -/
theorem off_line_right {A B D : R3} (hD : ∀ t : ℝ, D ≠ A + t • (B - A)) {s : ℝ} (hs : s ≠ 1)
    (hAB : A ≠ B) (t : ℝ) : A + s • (B - A) ≠ D + t • (B - D) := by
  intro h
  by_cases ht : t = 1
  · subst ht
    have h1 : (1 - s) • (B - A) = 0 := by
      have : (1 - s) • (B - A) = (D + (1 : ℝ) • (B - D)) - (A + s • (B - A)) := by module
      rw [this, h, sub_self]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact hs (by linarith)
    · exact hAB (sub_eq_zero.1 h2).symm
  · apply hD ((s - t) / (1 - t))
    have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have : (1 - t) • D = (1 - t) • (A + ((s - t) / (1 - t)) • (B - A)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h1t]
      have : (1 - t) • D = (D + t • (B - D)) - t • B := by module
      rw [this, ← h]
      module
    exact smul_right_injective _ h1t this

/-- A point of the line `A B` other than `A` is off the line through `A`... mirrored version:
the point `A + s (B - A)`, `s ≠ 0`, is off the line through `A` and `D`. -/
theorem off_line_left {A B D : R3} (hD : ∀ t : ℝ, D ≠ A + t • (B - A)) {s : ℝ} (hs : s ≠ 0)
    (hAB : A ≠ B) (t : ℝ) : A + s • (B - A) ≠ A + t • (D - A) := by
  intro h
  have h1 : (-t) • (D - A) + s • (B - A) = 0 := by
    have : (-t) • (D - A) + s • (B - A) = (A + s • (B - A)) - (A + t • (D - A)) := by module
    rw [this, h, sub_self]
  exact hs (eq_zero_of_off_line hAB hD h1).2

/-! ### rotation of vertex lists -/

/-- The relation `E` between embedded positive polygons. -/
def ERel (E : PolyLink n → PolyLink n → Prop) (X Y : PolyLink n) : Prop :=
  X.Embedded ∧ Positive X ∧ Y.Embedded ∧ Positive Y ∧ E X Y

/-- The relation between embedded positive links is symmetric. -/
theorem ERel.symm {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E) {X Y : PolyLink n}
    (h : ERel E X Y) : ERel E Y X :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, hE.symm h.2.2.2.2⟩

/-- The relation between embedded positive links is transitive. -/
theorem ERel.trans {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E) {X Y Z : PolyLink n}
    (h : ERel E X Y) (h' : ERel E Y Z) : ERel E X Z :=
  ⟨h.1, h.2.1, h'.2.2.1, h'.2.2.2.1, hE.trans h.2.2.2.2 h'.2.2.2.2⟩

/-- The second link of a related pair may be rotated. -/
theorem ERel.rot_right {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {X Y Y' : PolyLink n} (h : ERel E X Y) (hr : Y.Rot Y') : ERel E X Y' :=
  ⟨h.1, h.2.1, hr.embedded h.2.2.1, hr.positive h.2.2.2.1,
    hE.trans h.2.2.2.2 (hE.rot h.2.2.1 h.2.2.2.1 hr)⟩

/-- The first link of a related pair may be rotated. -/
theorem ERel.rot_left {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {X X' Y : PolyLink n} (h : ERel E X Y) (hr : X.Rot X') : ERel E X' Y :=
  (ERel.rot_right hE (ERel.symm hE h) hr).symm hE

/-- Rotating the list of the updated component. -/
theorem rot_update_append (P : PolyLink n) (i : Fin n) (L₁ X : List R3) :
    Rot (Function.update P i (X ++ L₁)) (Function.update P i (L₁ ++ X)) :=
  rot_update P i List.isRotated_append

/-! ### SPLIT -/

section Split

variable {E : PolyLink n → PolyLink n → Prop}

/-- SPLIT, right form, with the vertex lists rotated. -/
theorem MarkovRel.split_right_core (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D₂ m : R3} {s : ℝ} {l : List R3}
    (hrot : (P₀ i).IsRotated (u :: w :: l))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hs0 : 0 < s) (hs1 : s < 1) (hmdef : m = u + s • (w - u)) (hDm : 0 < cross2 D m)
    (hE₁ : 0 < cross2 m D₂) (hE₂ : 0 < cross2 D₂ w)
    (hEfree : ∀ z ∈ triangle m w D₂, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle m w D₂ → z ∈ segment ℝ m w) :
    ERel E (Function.update P₀ i (u :: D :: w :: l))
      (Function.update P₀ i (m :: D₂ :: w :: (l ++ [u] ++ [D]))) := by
  have huwe : (u, w) ∈ P₀.edges := mem_edges_of_isRotated hrot
  have huw_ne : u ≠ w := hP₀.fst_ne_snd (e := (u, w)) huwe
  have hDoff : ∀ t : ℝ, D ≠ u + t • (w - u) := ne_line_of_cross2 huw.le hD₁ hD₂
  have hm_seg : m ∈ segment ℝ u w := mem_segment_iff.2 ⟨s, hs0.le, hs1.le, hmdef⟩
  have hmw : cross2 m w < 0 := by
    rw [hmdef, cross2_line', cross2_self, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (by linarith) huw
  -- the polygon with the tooth
  obtain ⟨P, hPdef⟩ : ∃ P : PolyLink n, P = Function.update P₀ i (u :: D :: w :: l) := ⟨_, rfl⟩
  rw [← hPdef]
  have hP : P.Embedded := by
    rw [hPdef]; exact hP₀.insert_of_triangle hrot hDoff hDfree
  have hPedges : ∀ e, e ∈ P.edges ↔ e = (u, D) ∨ e = (D, w) ∨ (e ∈ P₀.edges ∧ e ≠ (u, w)) := by
    intro e; rw [hPdef]; exact mem_edges_insert hP₀ hrot D
  have hPpos : Positive P := by
    intro e he
    rcases (hPedges e).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hD₁
    · exact hD₂
    · exact hpos e he' hne
  have hPi : P i = u :: D :: w :: l := by rw [hPdef, Function.update_self]
  have hrotP : (P i).IsRotated (D :: w :: (l ++ [u])) := by
    rw [hPi]; exact ⟨1, by simp [List.rotate_cons_succ]⟩
  have hPcar : P.carrier ⊆ P₀.carrier ∪ (segment ℝ u D ∪ segment ℝ D w) := by
    rw [hPdef]; exact carrier_insert_subset hP₀ hrot D
  -- the triangle move at `m`
  have hsub : triangle D w m ⊆ triangle u w D :=
    triangle_subset (apex_mem_triangle u w D) (right_mem_triangle u w D)
      (segment_subset_triangle u w D hm_seg)
  have hmoff : ∀ t : ℝ, m ≠ D + t • (w - D) := by
    intro t; rw [hmdef]; exact off_line_right hDoff hs1.ne huw_ne t
  have hTri : ∀ z ∈ triangle D w m, z ∈ P.carrier → z ∈ segment ℝ D w := by
    rintro z hz ⟨e, he, hze⟩
    rcases (hPedges e).1 he with rfl | rfl | ⟨he', hne⟩
    · rw [hmdef] at hz
      rw [eq_apex_of_mem_triangle_right huw_ne hDoff hs0 hz hze]
      exact left_mem_segment ℝ D w
    · exact hze
    · have h1 := hDfree z (hsub hz) ⟨e, he', hze⟩
      have h2 := hP₀.inter (u, w) huwe e he' (Ne.symm hne) z h1 hze
      rcases h2.1 with h3 | h3
      · exfalso
        have h3' : z = u := h3
        subst h3'
        rw [hmdef] at hz
        have := eq_apex_of_mem_triangle_right huw_ne hDoff hs0 hz (left_mem_segment ℝ z D)
        exact hDoff 0 (by rw [zero_smul, add_zero]; exact this.symm)
      · have h3' : z = w := h3
        rw [h3']
        exact right_mem_segment ℝ D w
  obtain ⟨P₁, hP₁def⟩ : ∃ P₁ : PolyLink n, P₁ = Function.update P i (D :: m :: w :: (l ++ [u])) :=
    ⟨_, rfl⟩
  have hTM : TriMove P P₁ := ⟨i, D, w, m, l ++ [u], hrotP, hmoff, hTri, hP₁def⟩
  have hP₁ : P₁.Embedded := by
    rw [hP₁def]; exact hP.insert_of_triangle hrotP hmoff hTri
  have hP₁edges : ∀ e, e ∈ P₁.edges ↔ e = (D, m) ∨ e = (m, w) ∨ (e ∈ P.edges ∧ e ≠ (D, w)) := by
    intro e; rw [hP₁def]; exact mem_edges_insert hP hrotP m
  have hP₁i : P₁ i = D :: m :: w :: (l ++ [u]) := by rw [hP₁def, Function.update_self]
  have hrotP₁ : (P₁ i).IsRotated (m :: w :: (l ++ [u] ++ [D])) := by
    rw [hP₁i]; exact ⟨1, by simp [List.rotate_cons_succ]⟩
  have hP₁car : P₁.carrier ⊆ P.carrier ∪ (segment ℝ D m ∪ segment ℝ m w) := by
    rw [hP₁def]; exact carrier_insert_subset hP hrotP m
  -- the tooth on `m w`
  have hD₂off : ∀ t : ℝ, D₂ ≠ m + t • (w - m) := ne_line_of_cross2 hmw.le hE₁ hE₂
  have hD₂off' : ∀ t : ℝ, D₂ ≠ u + t • (w - u) := by
    intro t ht
    apply hD₂off ((t - s) / (1 - s))
    rw [ht, hmdef]
    have h1s : (1 - s) ≠ 0 := by linarith
    have : w - (u + s • (w - u)) = (1 - s) • (w - u) := by module
    rw [this, smul_smul, div_mul_cancel₀ _ h1s]
    module
  have hfree₂ : ∀ z ∈ triangle m w D₂, z ∈ P₁.carrier → z ∈ segment ℝ m w := by
    intro z hz hzc
    have hin : z ∈ triangle u w D → z ∈ segment ℝ m w := fun hzT => hdisj z hzT hz
    rcases hP₁car hzc with hzc | hzc | hzc
    · rcases hPcar hzc with hzc | hzc | hzc
      · have h1 := hEfree z hz hzc
        obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 h1
        exact mem_segment_of_mem_triangle_of_mem_line huw_ne hD₂off' ⟨s, hmdef⟩ ⟨1, by simp⟩ hz
          ⟨r, hr⟩
      · exact hin (segment_left_subset_triangle u w D hzc)
      · exact hin (segment_right_subset_triangle u w D hzc)
    · exact hin ((convex_triangle u w D).segment_subset (apex_mem_triangle u w D)
        (segment_subset_triangle u w D hm_seg) hzc)
    · exact hzc
  obtain ⟨P₂, hP₂def⟩ :
      ∃ P₂ : PolyLink n, P₂ = Function.update P₁ i (m :: D₂ :: w :: (l ++ [u] ++ [D])) :=
    ⟨_, rfl⟩
  have hTooth : Tooth P₁ P₂ :=
    ⟨i, m, w, D₂, l ++ [u] ++ [D], hrotP₁, hmw, hE₁, hE₂, hfree₂, hP₂def⟩
  have hP₂ : P₂.Embedded := by
    rw [hP₂def]; exact hP₁.insert_of_triangle hrotP₁ hD₂off hfree₂
  have hP₂pos : Positive P₂ := by
    intro e he
    rw [hP₂def] at he
    rcases (mem_edges_insert hP₁ hrotP₁ D₂).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hE₁
    · exact hE₂
    · rcases (hP₁edges e).1 he' with rfl | rfl | ⟨he'', -⟩
      · exact hDm
      · exact absurd rfl hne
      · exact hPpos e he''
  have h1 : E P P₂ := hE.stab hP hPpos hTM hTooth hP₂pos
  have hP₂eq : P₂ = Function.update P₀ i (m :: D₂ :: w :: (l ++ [u] ++ [D])) := by
    rw [hP₂def, hP₁def, hPdef, Function.update_idem, Function.update_idem]
  rw [← hP₂eq]
  exact ⟨hP, hPpos, hP₂, hP₂pos, h1⟩

/-- **SPLIT, right form.**  A tooth `u D w` and a point `m` of its base beyond the point opposite
to the apex (`0 < cross2 D m`): the tooth may be replaced by the teeth `u D m` and `m D₂ w`,
for every tooth `m D₂ w` free of the polygon and on another side of the base line. -/
theorem MarkovRel.split_right (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D₂ m : R3} {s : ℝ} {L₁ L₂ : List R3}
    (hP₀i : (P₀ i).IsRotated (L₁ ++ u :: w :: L₂))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hs0 : 0 < s) (hs1 : s < 1) (hmdef : m = u + s • (w - u)) (hDm : 0 < cross2 D m)
    (hE₁ : 0 < cross2 m D₂) (hE₂ : 0 < cross2 D₂ w)
    (hEfree : ∀ z ∈ triangle m w D₂, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle m w D₂ → z ∈ segment ℝ m w) :
    ERel E (Function.update P₀ i (L₁ ++ u :: D :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D :: m :: D₂ :: w :: L₂)) := by
  have h := hE.split_right_core hP₀ (isRotated_mid hP₀i) hpos huw hD₁ hD₂ hDfree hs0 hs1 hmdef
    hDm hE₁ hE₂ hEfree hdisj
  have e1 : u :: D :: w :: (L₂ ++ L₁) = (u :: D :: w :: L₂) ++ L₁ := by simp
  have e2 : m :: D₂ :: w :: (L₂ ++ L₁ ++ [u] ++ [D]) = (m :: D₂ :: w :: L₂) ++ (L₁ ++ [u, D]) := by
    simp
  have e3 : L₁ ++ u :: D :: m :: D₂ :: w :: L₂ = (L₁ ++ [u, D]) ++ (m :: D₂ :: w :: L₂) := by
    simp
  rw [e1, e2] at h
  rw [e3]
  exact (h.rot_left hE (rot_update_append P₀ i L₁ _)).rot_right hE
    (rot_update_append P₀ i _ _)

/-- **SPLIT, left form.**  A tooth `u D w` and a point `m` of its base before the point opposite
to the apex (`cross2 D m < 0`): the tooth may be replaced by the teeth `u D₁ m` and `m D w`,
for every tooth `u D₁ m` free of the polygon and on another side of the base line. -/
theorem MarkovRel.split_left_core (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D₁ m : R3} {s : ℝ} {l : List R3}
    (hrot : (P₀ i).IsRotated (u :: w :: l))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hs0 : 0 < s) (hs1 : s < 1) (hmdef : m = u + s • (w - u)) (hDm : cross2 D m < 0)
    (hE₁ : 0 < cross2 u D₁) (hE₂ : 0 < cross2 D₁ m)
    (hEfree : ∀ z ∈ triangle u m D₁, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle u m D₁ → z ∈ segment ℝ u m) :
    ERel E (Function.update P₀ i (u :: D :: w :: l))
      (Function.update P₀ i (u :: D₁ :: m :: D :: w :: l)) := by
  have huwe : (u, w) ∈ P₀.edges := mem_edges_of_isRotated hrot
  have huw_ne : u ≠ w := hP₀.fst_ne_snd (e := (u, w)) huwe
  have hDoff : ∀ t : ℝ, D ≠ u + t • (w - u) := ne_line_of_cross2 huw.le hD₁ hD₂
  have hm_seg : m ∈ segment ℝ u w := mem_segment_iff.2 ⟨s, hs0.le, hs1.le, hmdef⟩
  have hum : cross2 u m < 0 := by
    rw [hmdef, cross2_line_right]
    exact mul_neg_of_pos_of_neg hs0 huw
  -- the polygon with the tooth
  obtain ⟨P, hPdef⟩ : ∃ P : PolyLink n, P = Function.update P₀ i (u :: D :: w :: l) := ⟨_, rfl⟩
  rw [← hPdef]
  have hP : P.Embedded := by
    rw [hPdef]; exact hP₀.insert_of_triangle hrot hDoff hDfree
  have hPedges : ∀ e, e ∈ P.edges ↔ e = (u, D) ∨ e = (D, w) ∨ (e ∈ P₀.edges ∧ e ≠ (u, w)) := by
    intro e; rw [hPdef]; exact mem_edges_insert hP₀ hrot D
  have hPpos : Positive P := by
    intro e he
    rcases (hPedges e).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hD₁
    · exact hD₂
    · exact hpos e he' hne
  have hPi : P i = u :: D :: w :: l := by rw [hPdef, Function.update_self]
  have hrotP : (P i).IsRotated (u :: D :: (w :: l)) := by rw [hPi]
  have hPcar : P.carrier ⊆ P₀.carrier ∪ (segment ℝ u D ∪ segment ℝ D w) := by
    rw [hPdef]; exact carrier_insert_subset hP₀ hrot D
  -- the triangle move at `m`
  have hsub : triangle u D m ⊆ triangle u w D :=
    triangle_subset (left_mem_triangle u w D) (apex_mem_triangle u w D)
      (segment_subset_triangle u w D hm_seg)
  have hmoff : ∀ t : ℝ, m ≠ u + t • (D - u) := by
    intro t; rw [hmdef]; exact off_line_left hDoff hs0.ne' huw_ne t
  have hTri : ∀ z ∈ triangle u D m, z ∈ P.carrier → z ∈ segment ℝ u D := by
    rintro z hz ⟨e, he, hze⟩
    rcases (hPedges e).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hze
    · rw [hmdef] at hz
      rw [eq_apex_of_mem_triangle_left huw_ne hDoff hs1 hz hze]
      exact right_mem_segment ℝ u D
    · have h1 := hDfree z (hsub hz) ⟨e, he', hze⟩
      have h2 := hP₀.inter (u, w) huwe e he' (Ne.symm hne) z h1 hze
      rcases h2.1 with h3 | h3
      · have h3' : z = u := h3
        rw [h3']
        exact left_mem_segment ℝ u D
      · exfalso
        have h3' : z = w := h3
        subst h3'
        rw [hmdef] at hz
        have := eq_apex_of_mem_triangle_left huw_ne hDoff hs1 hz (right_mem_segment ℝ D z)
        exact hDoff 1 (by rw [one_smul, add_sub_cancel]; exact this.symm)
  obtain ⟨P₁, hP₁def⟩ : ∃ P₁ : PolyLink n, P₁ = Function.update P i (u :: m :: D :: w :: l) :=
    ⟨_, rfl⟩
  have hTM : TriMove P P₁ := ⟨i, u, D, m, w :: l, hrotP, hmoff, hTri, hP₁def⟩
  have hP₁ : P₁.Embedded := by
    rw [hP₁def]; exact hP.insert_of_triangle hrotP hmoff hTri
  have hP₁edges : ∀ e, e ∈ P₁.edges ↔ e = (u, m) ∨ e = (m, D) ∨ (e ∈ P.edges ∧ e ≠ (u, D)) := by
    intro e; rw [hP₁def]; exact mem_edges_insert hP hrotP m
  have hP₁i : P₁ i = u :: m :: D :: w :: l := by rw [hP₁def, Function.update_self]
  have hrotP₁ : (P₁ i).IsRotated (u :: m :: (D :: w :: l)) := by rw [hP₁i]
  have hP₁car : P₁.carrier ⊆ P.carrier ∪ (segment ℝ u m ∪ segment ℝ m D) := by
    rw [hP₁def]; exact carrier_insert_subset hP hrotP m
  -- the tooth on `u m`
  have hD₁off : ∀ t : ℝ, D₁ ≠ u + t • (m - u) := ne_line_of_cross2 hum.le hE₁ hE₂
  have hD₁off' : ∀ t : ℝ, D₁ ≠ u + t • (w - u) := by
    intro t ht
    apply hD₁off (t / s)
    rw [ht, hmdef]
    have : u + s • (w - u) - u = s • (w - u) := by module
    rw [this, smul_smul, div_mul_cancel₀ _ hs0.ne']
  have hfree₂ : ∀ z ∈ triangle u m D₁, z ∈ P₁.carrier → z ∈ segment ℝ u m := by
    intro z hz hzc
    have hin : z ∈ triangle u w D → z ∈ segment ℝ u m := fun hzT => hdisj z hzT hz
    rcases hP₁car hzc with hzc | hzc | hzc
    · rcases hPcar hzc with hzc | hzc | hzc
      · have h1 := hEfree z hz hzc
        obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 h1
        exact mem_segment_of_mem_triangle_of_mem_line huw_ne hD₁off' ⟨0, by simp⟩ ⟨s, hmdef⟩ hz
          ⟨r, hr⟩
      · exact hin (segment_left_subset_triangle u w D hzc)
      · exact hin (segment_right_subset_triangle u w D hzc)
    · exact hzc
    · exact hin ((convex_triangle u w D).segment_subset
        (segment_subset_triangle u w D hm_seg) (apex_mem_triangle u w D) hzc)
  obtain ⟨P₂, hP₂def⟩ :
      ∃ P₂ : PolyLink n, P₂ = Function.update P₁ i (u :: D₁ :: m :: D :: w :: l) := ⟨_, rfl⟩
  have hTooth : Tooth P₁ P₂ :=
    ⟨i, u, m, D₁, D :: w :: l, hrotP₁, hum, hE₁, hE₂, hfree₂, hP₂def⟩
  have hP₂ : P₂.Embedded := by
    rw [hP₂def]; exact hP₁.insert_of_triangle hrotP₁ hD₁off hfree₂
  have hP₂pos : Positive P₂ := by
    intro e he
    rw [hP₂def] at he
    rcases (mem_edges_insert hP₁ hrotP₁ D₁).1 he with rfl | rfl | ⟨he', hne⟩
    · exact hE₁
    · exact hE₂
    · rcases (hP₁edges e).1 he' with rfl | rfl | ⟨he'', -⟩
      · exact absurd rfl hne
      · rw [cross2_antisymm]; linarith
      · exact hPpos e he''
  have h1 : E P P₂ := hE.stab hP hPpos hTM hTooth hP₂pos
  have hP₂eq : P₂ = Function.update P₀ i (u :: D₁ :: m :: D :: w :: l) := by
    rw [hP₂def, hP₁def, hPdef, Function.update_idem, Function.update_idem]
  rw [← hP₂eq]
  exact ⟨hP, hPpos, hP₂, hP₂pos, h1⟩

/-- **Splitting a tooth from the left**, for an edge in the middle of a vertex list: the tooth
`u D w` and the teeth `u D₁ m`, `m D w` over the two pieces of its base give related links. -/
theorem MarkovRel.split_left (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D₁ m : R3} {s : ℝ} {L₁ L₂ : List R3}
    (hP₀i : (P₀ i).IsRotated (L₁ ++ u :: w :: L₂))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hs0 : 0 < s) (hs1 : s < 1) (hmdef : m = u + s • (w - u)) (hDm : cross2 D m < 0)
    (hE₁ : 0 < cross2 u D₁) (hE₂ : 0 < cross2 D₁ m)
    (hEfree : ∀ z ∈ triangle u m D₁, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle u m D₁ → z ∈ segment ℝ u m) :
    ERel E (Function.update P₀ i (L₁ ++ u :: D :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D₁ :: m :: D :: w :: L₂)) := by
  have h := hE.split_left_core hP₀ (isRotated_mid hP₀i) hpos huw hD₁ hD₂ hDfree hs0 hs1 hmdef
    hDm hE₁ hE₂ hEfree hdisj
  have e1 : u :: D :: w :: (L₂ ++ L₁) = (u :: D :: w :: L₂) ++ L₁ := by simp
  have e2 : u :: D₁ :: m :: D :: w :: (L₂ ++ L₁) = (u :: D₁ :: m :: D :: w :: L₂) ++ L₁ := by
    simp
  rw [e1, e2] at h
  exact (h.rot_left hE (rot_update_append P₀ i L₁ _)).rot_right hE
    (rot_update_append P₀ i _ _)

/-- CHANGE of apex, one order of the two points of the base opposite to the apexes. -/
theorem MarkovRel.change_aux (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D' : R3} {L₁ L₂ : List R3}
    (hP₀i : (P₀ i).IsRotated (L₁ ++ u :: w :: L₂))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hD'₁ : 0 < cross2 u D') (hD'₂ : 0 < cross2 D' w)
    (hD'free : ∀ z ∈ triangle u w D', z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle u w D' → z ∈ segment ℝ u w)
    (hlt : cross2 u D * cross2 D' w < cross2 u D' * cross2 D w) :
    ERel E (Function.update P₀ i (L₁ ++ u :: D :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D' :: w :: L₂)) := by
  have huw_ne : u ≠ w := hP₀.fst_ne_snd (e := (u, w)) (mem_edges_of_isRotated (isRotated_mid hP₀i))
  have hDoff : ∀ t : ℝ, D ≠ u + t • (w - u) := ne_line_of_cross2 huw.le hD₁ hD₂
  have hD'off : ∀ t : ℝ, D' ≠ u + t • (w - u) := ne_line_of_cross2 huw.le hD'₁ hD'₂
  obtain ⟨a, ha⟩ : ∃ a, a = cross2 u D := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = cross2 D w := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = cross2 u D' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = cross2 D' w := ⟨_, rfl⟩
  rw [← ha, ← hb, ← ha', ← hb'] at hlt
  have ha0 : 0 < a := ha ▸ hD₁
  have hb0 : 0 < b := hb ▸ hD₂
  have ha'0 : 0 < a' := ha' ▸ hD'₁
  have hb'0 : 0 < b' := hb' ▸ hD'₂
  have hpp : a / (a + b) < a' / (a' + b') := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  obtain ⟨s, hsdef⟩ : ∃ s, s = (a / (a + b) + a' / (a' + b')) / 2 := ⟨_, rfl⟩
  have hs_gt : a / (a + b) < s := by rw [hsdef]; linarith
  have hs_lt : s < a' / (a' + b') := by rw [hsdef]; linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs_gt
  have hs1 : s < 1 := lt_of_lt_of_le hs_lt ((div_le_one (by positivity)).2 (by linarith))
  have hDm : 0 < cross2 D (u + s • (w - u)) := by
    rw [cross2_line, cross2_antisymm u D, ← ha, ← hb]
    have h1 : a < s * (a + b) := (div_lt_iff₀ (by positivity)).1 hs_gt
    nlinarith
  have hD'm : cross2 D' (u + s • (w - u)) < 0 := by
    rw [cross2_line, cross2_antisymm u D', ← ha', ← hb']
    have h1 : s * (a' + b') < a' := (lt_div_iff₀ (by positivity)).1 hs_lt
    nlinarith
  have hm_seg : u + s • (w - u) ∈ segment ℝ u w := mem_segment_iff.2 ⟨s, hs0.le, hs1.le, rfl⟩
  have hsubD' : triangle (u + s • (w - u)) w D' ⊆ triangle u w D' :=
    triangle_subset (segment_subset_triangle u w D' hm_seg)
      (right_mem_triangle u w D') (apex_mem_triangle u w D')
  have hsubD : triangle u (u + s • (w - u)) D ⊆ triangle u w D :=
    triangle_subset (left_mem_triangle u w D)
      (segment_subset_triangle u w D hm_seg) (apex_mem_triangle u w D)
  have h1 : ERel E (Function.update P₀ i (L₁ ++ u :: D :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D :: (u + s • (w - u)) :: D' :: w :: L₂)) := by
    refine hE.split_right hP₀ hP₀i hpos huw hD₁ hD₂ hDfree hs0 hs1 rfl hDm ?_ hD'₂ ?_ ?_
    · rw [cross2_antisymm]; linarith
    · intro z hz
      exact hD'free z (hsubD' hz)
    · intro z hz hz'
      obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 (hdisj z hz (hsubD' hz'))
      exact mem_segment_of_mem_triangle_of_mem_line huw_ne hD'off ⟨s, rfl⟩ ⟨1, by simp⟩ hz'
        ⟨r, hr⟩
  have h2 : ERel E (Function.update P₀ i (L₁ ++ u :: D' :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D :: (u + s • (w - u)) :: D' :: w :: L₂)) := by
    refine hE.split_left hP₀ hP₀i hpos huw hD'₁ hD'₂ hD'free hs0 hs1 rfl hD'm hD₁ hDm ?_ ?_
    · intro z hz
      exact hDfree z (hsubD hz)
    · intro z hz hz'
      obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 (hdisj z (hsubD hz') hz)
      exact mem_segment_of_mem_triangle_of_mem_line huw_ne hDoff ⟨0, by simp⟩ ⟨s, rfl⟩ hz'
        ⟨r, hr⟩
  exact h1.trans hE (h2.symm hE)

/-- **CHANGE of apex.**  Two teeth on the same base, both free of the polygon, that meet only
in the base and whose apexes have different opposite points on the base, give related
polygons. -/
theorem MarkovRel.change (hE : MarkovRel E) {P₀ : PolyLink n} (hP₀ : P₀.Embedded)
    {i : Fin n} {u w D D' : R3} {L₁ L₂ : List R3}
    (hP₀i : (P₀ i).IsRotated (L₁ ++ u :: w :: L₂))
    (hpos : ∀ e ∈ P₀.edges, e ≠ (u, w) → 0 < cross2 e.1 e.2)
    (huw : cross2 u w < 0) (hD₁ : 0 < cross2 u D) (hD₂ : 0 < cross2 D w)
    (hDfree : ∀ z ∈ triangle u w D, z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hD'₁ : 0 < cross2 u D') (hD'₂ : 0 < cross2 D' w)
    (hD'free : ∀ z ∈ triangle u w D', z ∈ P₀.carrier → z ∈ segment ℝ u w)
    (hdisj : ∀ z ∈ triangle u w D, z ∈ triangle u w D' → z ∈ segment ℝ u w)
    (hne : cross2 u D * cross2 D' w ≠ cross2 u D' * cross2 D w) :
    ERel E (Function.update P₀ i (L₁ ++ u :: D :: w :: L₂))
      (Function.update P₀ i (L₁ ++ u :: D' :: w :: L₂)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hE.change_aux hP₀ hP₀i hpos huw hD₁ hD₂ hDfree hD'₁ hD'₂ hD'free hdisj hlt
  · exact (hE.change_aux hP₀ hP₀i hpos huw hD'₁ hD'₂ hD'free hD₁ hD₂ hDfree
      (fun z hz hz' => hdisj z hz' hz) hgt).symm hE

end Split

/-- The edges after a vertex `C` is put into the edge `u w` in the middle of a vertex list. -/
theorem mem_edges_insert_mid {P : PolyLink n} {i : Fin n} {u w : R3} {L₁ L₂ : List R3}
    (hP : P.Embedded) (hPi : (P i).IsRotated (L₁ ++ u :: w :: L₂)) (C : R3) {e : R3 × R3} :
    e ∈ edges (Function.update P i (L₁ ++ u :: C :: w :: L₂)) ↔
      e = (u, C) ∨ e = (C, w) ∨ (e ∈ P.edges ∧ e ≠ (u, w)) := by
  rw [edges_insert_mid hP hPi C]
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, or_assoc]

/-! ### chains of teeth over a line -/

section Chain

variable (A B : R3)

/-- The point of the line `A B` with parameter `t`: `AffineMap.lineMap A B t`, in the form in
which the computations use it (`lineMap_eq_pt`). -/
def pt (t : ℝ) : R3 := A + t • (B - A)

/-- A point of the line through two points of the line `A B` is a point of the line `A B`. -/
theorem pt_eq_add (s t σ : ℝ) :
    pt A B s + σ • (pt A B t - pt A B s) = pt A B (s + σ * (t - s)) := by
  simp only [pt]; module

/-- A point of the line `A B`, seen from two other points of the line. -/
theorem pt_between {s t e : ℝ} (hse : s ≠ e) :
    pt A B t = pt A B s + ((t - s) / (e - s)) • (pt A B e - pt A B s) := by
  rw [pt_eq_add, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hse))]
  congr 1; ring

/-- A piece of the line `A B` turns about the axis as the segment `A B` does. -/
theorem cross2_pt_pt (s t : ℝ) : cross2 (pt A B s) (pt A B t) = (t - s) * cross2 A B := by
  simp only [pt, cross2, lineMap_apply']; ring

/-- The function `cross2 D` is affine along the line `A B`. -/
theorem cross2_right_pt (D : R3) (t : ℝ) :
    cross2 D (pt A B t) = (1 - t) * cross2 D A + t * cross2 D B := cross2_line D A B t

/-- Points of the line `A B` with parameters `s < t < e`: the second lies strictly between the
others. -/
theorem pt_mem_openSegment {s t e : ℝ} (hst : s < t) (hte : t < e) :
    pt A B t ∈ openSegment ℝ (pt A B s) (pt A B e) := by
  refine mem_openSegment_iff.2 ⟨(t - s) / (e - s), div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith)).2 (by linarith), pt_between A B (by linarith)⟩

/-- Points of the line `A B` with parameters `s ≤ t ≤ e`: the second lies between the others. -/
theorem pt_mem_segment {s t e : ℝ} (hst : s ≤ t) (hte : t ≤ e) (hse : s < e) :
    pt A B t ∈ segment ℝ (pt A B s) (pt A B e) := by
  refine mem_segment_iff.2 ⟨(t - s) / (e - s), div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).2 (by linarith), pt_between A B (by linarith)⟩

variable {A B}

/-- A point off the line through two different points of the line `A B` is off the line `A B`. -/
theorem off_line_of_off_pt {D : R3} {s t : ℝ} (hst : s ≠ t)
    (hD : ∀ τ : ℝ, D ≠ pt A B s + τ • (pt A B t - pt A B s)) (τ : ℝ) : D ≠ A + τ • (B - A) := by
  intro h
  apply hD ((τ - s) / (t - s))
  rw [pt_eq_add, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hst)), h, pt]
  congr 2; ring

/-- A point off the line `A B` is off the line through two points of the line `A B`. -/
theorem off_pt_of_off_line {D : R3} (s t : ℝ)
    (hD : ∀ τ : ℝ, D ≠ A + τ • (B - A)) (τ : ℝ) : D ≠ pt A B s + τ • (pt A B t - pt A B s) := by
  rw [pt_eq_add]
  exact hD _

/-- The apex of a tooth over the line `A B` is off the line. -/
theorem off_line_of_tooth_pt (hAB : cross2 A B < 0) {D : R3} {s t : ℝ} (hst : s < t)
    (h₁ : 0 < cross2 (pt A B s) D) (h₂ : 0 < cross2 D (pt A B t)) (τ : ℝ) :
    D ≠ A + τ • (B - A) := by
  refine off_line_of_off_pt hst.ne (ne_line_of_cross2 (le_of_lt ?_) h₁ h₂) τ
  rw [cross2_pt_pt]
  exact mul_neg_of_pos_of_neg (by linarith) hAB

/-- Different parameters give different points of the line `A B`. -/
theorem pt_ne_of_ne (hAB : A ≠ B) {s t : ℝ} (hst : s ≠ t) : pt A B s ≠ pt A B t := by
  intro h
  have h1 : (s - t) • (B - A) = 0 := by
    have : (s - t) • (B - A) = pt A B s - pt A B t := by simp only [pt]; module
    rw [this, h, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact hst (by linarith)
  · exact hAB (sub_eq_zero.1 h2).symm

variable (A B)

/-- The vertices put in by a chain of teeth: each tooth contributes its apex and the end point
of its base. -/
def zig : List (R3 × ℝ) → List R3
  | [] => []
  | (D, t) :: F => D :: pt A B t :: zig F

/-- The empty chain puts in no vertices. -/
@[simp] theorem zig_nil : zig A B [] = [] := rfl

/-- The vertices put in by a chain, one tooth at a time. -/
@[simp] theorem zig_cons (D : R3) (t : ℝ) (F : List (R3 × ℝ)) :
    zig A B ((D, t) :: F) = D :: pt A B t :: zig A B F := rfl

/-- The vertices put in by two chains one after the other. -/
theorem zig_append (F G : List (R3 × ℝ)) : zig A B (F ++ G) = zig A B F ++ zig A B G := by
  induction F with
  | nil => simp
  | cons a F ih => obtain ⟨D, t⟩ := a; simp [ih]

/-- `IsChain A B s F e`: the list `F` of teeth (apex, parameter of the end of the base) is a
chain over the line `A B` from the parameter `s` to the parameter `e`: the parameters increase
and the two upper edges of every tooth run counterclockwise. -/
inductive IsChain : ℝ → List (R3 × ℝ) → ℝ → Prop
  | nil (s : ℝ) : IsChain s [] s
  | cons {s t e : ℝ} {D : R3} {F : List (R3 × ℝ)} : s < t → 0 < cross2 (pt A B s) D →
      0 < cross2 D (pt A B t) → IsChain t F e → IsChain s ((D, t) :: F) e

variable {A B}

/-- A chain ends at or after its start. -/
theorem IsChain.le {s e : ℝ} {F : List (R3 × ℝ)} (h : IsChain A B s F e) : s ≤ e := by
  induction h with
  | nil s => exact le_rfl
  | cons hst _ _ _ ih => linarith

/-- A nonempty chain ends after its start. -/
theorem IsChain.lt {s e : ℝ} {F : List (R3 × ℝ)} (h : IsChain A B s F e) (hF : F ≠ []) :
    s < e := by
  cases h with
  | nil s => exact absurd rfl hF
  | cons hst _ _ h' => exact lt_of_lt_of_le hst h'.le

/-- The empty chain ends at its start. -/
theorem IsChain.eq_of_nil {s e : ℝ} (h : IsChain A B s [] e) : s = e := by
  cases h; rfl

/-- A chain can be cut into an initial and a final chain. -/
theorem IsChain.of_append {F G : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s (F ++ G) e →
    ∃ t, IsChain A B s F t ∧ IsChain A B t G e := by
  induction F with
  | nil => intro s e h; exact ⟨s, IsChain.nil s, h⟩
  | cons a F ih =>
    intro s e h
    cases h with
    | cons hst h₁ h₂ h' =>
      obtain ⟨t', hF, hG⟩ := ih h'
      exact ⟨t', IsChain.cons hst h₁ h₂ hF, hG⟩

/-- The parameters of a chain lie after its start and up to its end. -/
theorem IsChain.mem_bounds {F : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s F e →
    ∀ {D : R3} {t : ℝ}, (D, t) ∈ F → s < t ∧ t ≤ e := by
  induction F with
  | nil => intro s e _ D t h; simp at h
  | cons a F ih =>
    intro s e h D t hmem
    cases h with
    | cons hst h₁ h₂ h' =>
      rcases List.mem_cons.1 hmem with h0 | h0
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0
        exact ⟨hst, h'.le⟩
      · have := ih h' h0
        exact ⟨lt_trans hst this.1, this.2⟩

/-- A chain can be cut at every end point of a base. -/
theorem IsChain.split_at {F : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s F e →
    ∀ {D : R3} {t : ℝ}, (D, t) ∈ F →
    ∃ F₁ F₂, F = F₁ ++ F₂ ∧ F₁ ≠ [] ∧ IsChain A B s F₁ t ∧ IsChain A B t F₂ e := by
  induction F with
  | nil => intro s e _ D t h; simp at h
  | cons a F ih =>
    intro s e h D t hmem
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      rcases List.mem_cons.1 hmem with h0 | h0
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h0
        exact ⟨[(D, t)], F, rfl, by simp, IsChain.cons hst h₁ h₂ (IsChain.nil t), h'⟩
      · obtain ⟨F₁, F₂, rfl, -, hF₁, hF₂⟩ := ih h' h0
        exact ⟨(D₀, t₀) :: F₁, F₂, rfl, by simp, IsChain.cons hst h₁ h₂ hF₁, hF₂⟩

/-- The vertices of a nonempty chain end with the end point of the chain. -/
theorem IsChain.zig_eq {F : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s F e → F ≠ [] →
    ∃ Z, zig A B F = Z ++ [pt A B e] := by
  induction F with
  | nil => intro s e _ h; exact absurd rfl h
  | cons a F ih =>
    intro s e h _
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      by_cases hF : F = []
      · subst hF
        have := h'.eq_of_nil
        subst this
        exact ⟨[D₀], by simp⟩
      · obtain ⟨Z, hZ⟩ := ih h' hF
        exact ⟨D₀ :: pt A B t₀ :: Z, by simp [hZ]⟩

end Chain

/-! ### freeness of chains -/

section Free

variable (A B : R3)

/-- Two sets meet only in points of the line `A B`. -/
def LineDisj (X Y : Set R3) : Prop := ∀ z ∈ X, z ∈ Y → ∃ r : ℝ, z = A + r • (B - A)

/-- The union of the triangles of the chain `F` from `s`. -/
def triSet : ℝ → List (R3 × ℝ) → Set R3
  | _, [] => ∅
  | s, (D, t) :: F => triangle (pt A B s) (pt A B t) D ∪ triSet t F

/-- The triangle `x y D` meets the polygon `P` only in points of the line `A B`. -/
def Free (P : PolyLink n) (x y D : R3) : Prop := LineDisj A B (triangle x y D) P.carrier

/-- All triangles of the chain `F` from `s` meet the polygon only in points of the line `A B`. -/
def FreeIn (P : PolyLink n) (s : ℝ) (F : List (R3 × ℝ)) : Prop :=
  LineDisj A B (triSet A B s F) P.carrier

/-- The triangles of the chain `F` from `s` meet each other only in points of the line `A B`. -/
def Disj : ℝ → List (R3 × ℝ) → Prop
  | _, [] => True
  | s, (D, t) :: F => LineDisj A B (triangle (pt A B s) (pt A B t) D) (triSet A B t F) ∧ Disj t F

variable {A B}

/-- Meeting only on the line is a symmetric relation. -/
theorem LineDisj.symm {X Y : Set R3} (h : LineDisj A B X Y) : LineDisj A B Y X :=
  fun z hz hz' => h z hz' hz

/-- Smaller sets meet only on the line when larger sets do. -/
theorem LineDisj.mono {X Y X' Y' : Set R3} (h : LineDisj A B X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    LineDisj A B X' Y' := fun z hz hz' => h z (hX hz) (hY hz')

/-- A union meets a set only on the line when both parts do. -/
theorem LineDisj.union_left {X Y Z : Set R3} (h₁ : LineDisj A B X Z) (h₂ : LineDisj A B Y Z) :
    LineDisj A B (X ∪ Y) Z := by
  rintro z (hz | hz) hz'
  · exact h₁ z hz hz'
  · exact h₂ z hz hz'

/-- A set meets a union only on the line when it meets both parts only there. -/
theorem LineDisj.union_right {X Y Z : Set R3} (h₁ : LineDisj A B Z X) (h₂ : LineDisj A B Z Y) :
    LineDisj A B Z (X ∪ Y) := (h₁.symm.union_left h₂.symm).symm

/-- A union meets a set only on the line exactly when both parts do. -/
theorem lineDisj_union_left_iff {X Y Z : Set R3} :
    LineDisj A B (X ∪ Y) Z ↔ LineDisj A B X Z ∧ LineDisj A B Y Z :=
  ⟨fun h => ⟨h.mono Set.subset_union_left le_rfl, h.mono Set.subset_union_right le_rfl⟩,
    fun h => h.1.union_left h.2⟩

/-- A set meets a union only on the line exactly when it meets both parts only there. -/
theorem lineDisj_union_right_iff {X Y Z : Set R3} :
    LineDisj A B Z (X ∪ Y) ↔ LineDisj A B Z X ∧ LineDisj A B Z Y :=
  ⟨fun h => ⟨h.mono le_rfl Set.subset_union_left, h.mono le_rfl Set.subset_union_right⟩,
    fun h => h.1.union_right h.2⟩

/-- The empty set meets every set only on the line. -/
theorem lineDisj_empty_left (Y : Set R3) : LineDisj A B ∅ Y := fun _ hz => absurd hz (by simp)

/-- Every set meets the empty set only on the line. -/
theorem lineDisj_empty_right (X : Set R3) : LineDisj A B X ∅ := fun _ _ hz => absurd hz (by simp)

/-- A point between two points of the line `A B` lies on the line. -/
theorem on_line_of_mem_segment {x y z : R3} (hx : ∃ a : ℝ, x = A + a • (B - A))
    (hy : ∃ a : ℝ, y = A + a • (B - A)) (hz : z ∈ segment ℝ x y) :
    ∃ r : ℝ, z = A + r • (B - A) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hz
  refine ⟨p * a + q * b, ?_⟩
  have : p = 1 - q := by linarith
  subst this
  module

/-- Triangles with bases on the line and apexes on different sides of it meet only on the
line. -/
theorem lineDisj_triangle_of_not_inHalfPlane {D D' x y x' y' : R3}
    (hD : ∀ t : ℝ, D ≠ A + t • (B - A)) (hD' : ∀ t : ℝ, D' ≠ A + t • (B - A))
    (hside : ¬ InHalfPlane A B D D')
    (hx : ∃ a : ℝ, x = A + a • (B - A)) (hy : ∃ a : ℝ, y = A + a • (B - A))
    (hx' : ∃ a : ℝ, x' = A + a • (B - A)) (hy' : ∃ a : ℝ, y' = A + a • (B - A)) :
    LineDisj A B (triangle x y D) (triangle x' y' D') := fun _ hz hz' =>
  on_line_of_mem_segment hx hy
    (mem_segment_of_mem_triangle_of_not_inHalfPlane hD hD' hside hx hy hx' hy' hz hz').1

/-- The triangles of two chains one after the other. -/
theorem triSet_append {F G : List (R3 × ℝ)} : ∀ {s t : ℝ}, IsChain A B s F t →
    triSet A B s (F ++ G) = triSet A B s F ∪ triSet A B t G := by
  induction F with
  | nil => intro s t h; have := h.eq_of_nil; subst this; simp [triSet]
  | cons a F ih =>
    intro s t h
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      simp only [List.cons_append, triSet]
      rw [ih h', Set.union_assoc]

/-- The triangles of two chains one after the other meet only on the line exactly when those of
each chain do and the triangles of one meet those of the other only on the line. -/
theorem disj_append {F G : List (R3 × ℝ)} : ∀ {s t : ℝ}, IsChain A B s F t →
    (Disj A B s (F ++ G) ↔
      Disj A B s F ∧ Disj A B t G ∧ LineDisj A B (triSet A B s F) (triSet A B t G)) := by
  induction F with
  | nil =>
    intro s t h
    have := h.eq_of_nil
    subst this
    simp [Disj, triSet, lineDisj_empty_left]
  | cons a F ih =>
    intro s t h
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      simp only [List.cons_append, Disj, triSet]
      rw [ih h', triSet_append h', lineDisj_union_right_iff, lineDisj_union_left_iff]
      tauto

/-- Triangles of two chains whose apexes lie on different sides of the line meet only on the
line. -/
theorem lineDisj_triSet_of_sides (hAB : cross2 A B < 0) {F : List (R3 × ℝ)} :
    ∀ {s e : ℝ} {X : Set R3}, IsChain A B s F e →
      (∀ D ∈ F.map Prod.fst, (∀ t : ℝ, D ≠ A + t • (B - A)) →
        LineDisj A B (triangle (pt A B 0) (pt A B 0) D) X ∧
        ∀ s' t', LineDisj A B (triangle (pt A B s') (pt A B t') D) X) →
      LineDisj A B (triSet A B s F) X := by
  induction F with
  | nil => intro s e X _ _; exact lineDisj_empty_left X
  | cons a F ih =>
    intro s e X h hX
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      refine LineDisj.union_left ((hX D₀ (by simp) (off_line_of_tooth_pt hAB hst h₁ h₂)).2 s t₀)
        (ih h' fun D hD => hX D ?_)
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr hD

/-- The triangles of two chains all of whose apexes lie on different sides of the line meet
only on the line. -/
theorem lineDisj_triSet_triSet (hAB : cross2 A B < 0) {F G : List (R3 × ℝ)} {s e s' e' : ℝ}
    (hF : IsChain A B s F e) (hG : IsChain A B s' G e')
    (hside : ∀ D ∈ F.map Prod.fst, ∀ D' ∈ G.map Prod.fst, ¬ InHalfPlane A B D D') :
    LineDisj A B (triSet A B s F) (triSet A B s' G) := by
  refine lineDisj_triSet_of_sides hAB hF fun D hD hDoff => ?_
  have key : ∀ σ τ : ℝ, LineDisj A B (triangle (pt A B σ) (pt A B τ) D) (triSet A B s' G) := by
    intro σ τ
    refine (lineDisj_triSet_of_sides hAB hG fun D' hD' hD'off => ?_).symm
    have key' : ∀ σ' τ' : ℝ, LineDisj A B (triangle (pt A B σ') (pt A B τ') D')
        (triangle (pt A B σ) (pt A B τ) D) := fun σ' τ' =>
      lineDisj_triangle_of_not_inHalfPlane hD'off hDoff (fun h => hside D hD D' hD' (inHalfPlane_symm h))
        ⟨σ', rfl⟩ ⟨τ', rfl⟩ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨key' 0 0, key'⟩
  exact ⟨key 0 0, key⟩

/-- A chain that is free with respect to a link is free with respect to a link whose point set
lies in that of the first and a set that the triangles of the chain meet only on the line. -/
theorem FreeIn.mono {P P' : PolyLink n} {X : Set R3} {F : List (R3 × ℝ)} {s : ℝ}
    (h : FreeIn A B P s F) (hcar : P'.carrier ⊆ P.carrier ∪ X)
    (hX : LineDisj A B (triSet A B s F) X) : FreeIn A B P' s F := by
  intro z hz hzc
  rcases hcar hzc with hzc | hzc
  · exact h z hz hzc
  · exact hX z hz hzc

/-- A triangle that is free with respect to a link is free with respect to a link whose point
set lies in that of the first and a set that the triangle meets only on the line. -/
theorem Free.mono {P P' : PolyLink n} {X : Set R3} {x y D : R3}
    (h : Free A B P x y D) (hcar : P'.carrier ⊆ P.carrier ∪ X)
    (hX : LineDisj A B (triangle x y D) X) : Free A B P' x y D := by
  intro z hz hzc
  rcases hcar hzc with hzc | hzc
  · exact h z hz hzc
  · exact hX z hz hzc

/-- A chain is free exactly when its first triangle and the rest of the chain are free. -/
theorem freeIn_cons {P : PolyLink n} {s t : ℝ} {D : R3} {F : List (R3 × ℝ)} :
    FreeIn A B P s ((D, t) :: F) ↔ Free A B P (pt A B s) (pt A B t) D ∧ FreeIn A B P t F := by
  simp only [FreeIn, Free, triSet, lineDisj_union_left_iff]

/-- Two chains one after the other are free exactly when each of them is free. -/
theorem freeIn_append {P : PolyLink n} {F G : List (R3 × ℝ)} {s t : ℝ}
    (h : IsChain A B s F t) :
    FreeIn A B P s (F ++ G) ↔ FreeIn A B P s F ∧ FreeIn A B P t G := by
  simp only [FreeIn, triSet_append h, lineDisj_union_left_iff]

/-- From freeness with respect to the line to freeness with respect to the base. -/
theorem Free.mem_segment {P : PolyLink n} {D : R3} {s t : ℝ} (hAB : A ≠ B)
    (hD : ∀ τ : ℝ, D ≠ A + τ • (B - A)) (hfree : Free A B P (pt A B s) (pt A B t) D) :
    ∀ z ∈ triangle (pt A B s) (pt A B t) D, z ∈ P.carrier →
      z ∈ segment ℝ (pt A B s) (pt A B t) := fun z hz hzc =>
  mem_segment_of_mem_triangle_of_mem_line hAB hD ⟨s, rfl⟩ ⟨t, rfl⟩ hz (hfree z hz hzc)

end Free

/-! ### putting a chain into a polygon -/

section Resolve

variable {A B : R3}

/-- An embedded polygon with the edge from `pt s` to `pt e` has no edge from `pt s` to a point
in between. -/
theorem Embedded.notMem_edges_pt_left {P₀ : PolyLink n} (hP₀ : P₀.Embedded) (hne : A ≠ B)
    {s t e : ℝ} (h : (pt A B s, pt A B e) ∈ P₀.edges) (hst : s < t) (hte : t < e) :
    (pt A B s, pt A B t) ∉ P₀.edges := by
  intro h'
  have hne' : ((pt A B s, pt A B t) : R3 × R3) ≠ (pt A B s, pt A B e) := fun h0 =>
    pt_ne_of_ne hne hte.ne (Prod.mk.inj h0).2
  have := hP₀.inter _ h' _ h hne' (pt A B t) (right_mem_segment ℝ _ _)
    (pt_mem_segment A B hst.le hte.le (hst.trans hte))
  rcases this.2 with h1 | h1
  · exact pt_ne_of_ne hne hst.ne h1.symm
  · exact pt_ne_of_ne hne hte.ne h1

/-- An embedded polygon with the edge from `pt s` to `pt e` has no edge from a point in between
to `pt e`. -/
theorem Embedded.notMem_edges_pt_right {P₀ : PolyLink n} (hP₀ : P₀.Embedded) (hne : A ≠ B)
    {s t e : ℝ} (h : (pt A B s, pt A B e) ∈ P₀.edges) (hst : s < t) (hte : t < e) :
    (pt A B t, pt A B e) ∉ P₀.edges := by
  intro h'
  have hne' : ((pt A B t, pt A B e) : R3 × R3) ≠ (pt A B s, pt A B e) := fun h0 =>
    pt_ne_of_ne hne hst.ne (Prod.mk.inj h0).1.symm
  have := hP₀.inter _ h' _ h hne' (pt A B t) (left_mem_segment ℝ _ _)
    (pt_mem_segment A B hst.le hte.le (hst.trans hte))
  rcases this.2 with h1 | h1
  · exact pt_ne_of_ne hne hst.ne h1.symm
  · exact pt_ne_of_ne hne hte.ne h1

/-- **Putting a chain of free teeth into a polygon.**  The result is embedded, its new edges are
positive, its points are points of the old polygon or of the triangles, and it keeps all edges
but the base. -/
theorem resolve_spec (hAB : cross2 A B < 0) (hne : A ≠ B) (F : List (R3 × ℝ)) :
    ∀ {P₀ : PolyLink n} {i : Fin n} {L₁ L₂ : List R3} {s e : ℝ}, P₀.Embedded →
      (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂) →
      IsChain A B s F e → F ≠ [] → FreeIn A B P₀ s F → Disj A B s F →
      Embedded (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B F ++ L₂)))) ∧
      (∀ e' ∈ edges (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B F ++ L₂)))),
        (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) ∨ 0 < cross2 e'.1 e'.2) ∧
      carrier (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B F ++ L₂)))) ⊆
        P₀.carrier ∪ triSet A B s F ∧
      (∀ e' ∈ P₀.edges, e' ≠ (pt A B s, pt A B e) →
        e' ∈ edges (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B F ++ L₂))))) := by
  induction F with
  | nil => intro _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons a F ih =>
    intro P₀ i L₁ L₂ s e hP₀ hP₀i hch _ hfree hdisj
    obtain ⟨D, t⟩ := a
    cases hch with
    | cons hst h₁ h₂ h' =>
    have hDoff := off_line_of_tooth_pt hAB hst h₁ h₂
    obtain ⟨hfD, hfF⟩ := freeIn_cons.1 hfree
    obtain ⟨hdD, hdF⟩ := hdisj
    by_cases hF : F = []
    · subst hF
      have := h'.eq_of_nil
      subst this
      -- a single tooth
      have hT := hfD.mem_segment hne hDoff
      have hemb := hP₀.insert_mid_of_triangle hP₀i (off_pt_of_off_line s t hDoff) hT
      simp only [zig_cons, zig_nil, List.cons_append, List.nil_append]
      refine ⟨hemb, ?_, ?_, ?_⟩
      · intro e' he'
        rcases (mem_edges_insert_mid hP₀ hP₀i D).1 he' with rfl | rfl | ⟨h1, h2⟩
        · exact Or.inr h₁
        · exact Or.inr h₂
        · exact Or.inl ⟨h1, h2⟩
      · refine (carrier_insert_mid_subset hP₀ hP₀i D).trans (Set.union_subset_union le_rfl ?_)
        simp only [triSet, Set.union_empty]
        exact Set.union_subset (segment_left_subset_triangle _ _ _)
          (segment_right_subset_triangle _ _ _)
      · intro e' he' hne'
        exact (mem_edges_insert_mid hP₀ hP₀i D).2 (Or.inr (Or.inr ⟨he', hne'⟩))
    · have hte : t < e := h'.lt hF
      -- subdivide at `pt t`
      have hmem : pt A B t ∈ openSegment ℝ (pt A B s) (pt A B e) :=
        pt_mem_openSegment A B hst hte
      obtain ⟨Ps, hPsdef⟩ : ∃ Ps : PolyLink n, Ps =
          Function.update P₀ i (L₁ ++ pt A B s :: pt A B t :: pt A B e :: L₂) := ⟨_, rfl⟩
      have hPs : Ps.Embedded := by
        rw [hPsdef]; exact hP₀.insert_mid_of_mem_openSegment hP₀i hmem
      have hPscar : Ps.carrier = P₀.carrier := by
        rw [hPsdef]
        exact carrier_insert_mid_of_mem_segment hP₀ hP₀i (openSegment_subset_segment _ _ _ hmem)
      have hPsedges : ∀ e', e' ∈ Ps.edges ↔ e' = (pt A B s, pt A B t) ∨
          e' = (pt A B t, pt A B e) ∨ (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) := by
        intro e'; rw [hPsdef]; exact mem_edges_insert_mid hP₀ hP₀i _
      have hPsi : (Ps i).IsRotated (L₁ ++ pt A B s :: pt A B t :: (pt A B e :: L₂)) := by
        rw [hPsdef, Function.update_self]
      -- the first tooth
      have hT : ∀ z ∈ triangle (pt A B s) (pt A B t) D, z ∈ Ps.carrier →
          z ∈ segment ℝ (pt A B s) (pt A B t) := by
        rw [hPscar]; exact hfD.mem_segment hne hDoff
      obtain ⟨P₁, hP₁def⟩ : ∃ P₁ : PolyLink n, P₁ =
          Function.update Ps i (L₁ ++ pt A B s :: D :: pt A B t :: (pt A B e :: L₂)) := ⟨_, rfl⟩
      have hP₁ : P₁.Embedded := by
        rw [hP₁def]
        exact hPs.insert_mid_of_triangle hPsi (off_pt_of_off_line s t hDoff) hT
      have hP₁car : P₁.carrier ⊆ P₀.carrier ∪ triangle (pt A B s) (pt A B t) D := by
        rw [hP₁def, ← hPscar]
        refine (carrier_insert_mid_subset hPs hPsi D).trans (Set.union_subset_union le_rfl ?_)
        exact Set.union_subset (segment_left_subset_triangle _ _ _)
          (segment_right_subset_triangle _ _ _)
      have hP₁edges : ∀ e', e' ∈ P₁.edges ↔ e' = (pt A B s, D) ∨ e' = (D, pt A B t) ∨
          (e' ∈ Ps.edges ∧ e' ≠ (pt A B s, pt A B t)) := by
        intro e'; rw [hP₁def]; exact mem_edges_insert_mid hPs hPsi _
      have hP₁i : (P₁ i).IsRotated ((L₁ ++ [pt A B s, D]) ++ pt A B t :: pt A B e :: L₂) := by
        have h : P₁ i = (L₁ ++ [pt A B s, D]) ++ pt A B t :: pt A B e :: L₂ := by
          rw [hP₁def, Function.update_self]; simp
        rw [h]
      have hfree₁ : FreeIn A B P₁ t F := hfF.mono hP₁car hdD.symm
      obtain ⟨hemb, hedg, hcar, hkeep⟩ := ih hP₁ hP₁i h' hF hfree₁ hdF
      have heq : Function.update P₁ i (L₁ ++ [pt A B s, D] ++ (pt A B t :: (zig A B F ++ L₂)))
          = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B ((D, t) :: F) ++ L₂))) := by
        rw [hP₁def, hPsdef, Function.update_idem, Function.update_idem]; simp
      rw [heq] at hemb hedg hcar hkeep
      have hbase : (pt A B s, pt A B e) ∈ P₀.edges := mem_edges_of_isRotated (isRotated_mid hP₀i)
      refine ⟨hemb, ?_, hcar.trans ?_, ?_⟩
      rotate_left 2
      · intro e' he' hne'
        refine hkeep e' ((hP₁edges e').2 (Or.inr (Or.inr ⟨(hPsedges e').2
          (Or.inr (Or.inr ⟨he', hne'⟩)), ?_⟩))) ?_
        · rintro rfl
          exact hP₀.notMem_edges_pt_left hne hbase hst hte he'
        · rintro rfl
          exact hP₀.notMem_edges_pt_right hne hbase hst hte he'
      · intro e' he'
        rcases hedg e' he' with ⟨h1, h2⟩ | h1
        · rcases (hP₁edges e').1 h1 with rfl | rfl | ⟨h3, h4⟩
          · exact Or.inr h₁
          · exact Or.inr h₂
          · rcases (hPsedges e').1 h3 with rfl | rfl | ⟨h5, h6⟩
            · exact absurd rfl h4
            · exact absurd rfl h2
            · exact Or.inl ⟨h5, h6⟩
        · exact Or.inr h1
      · simp only [triSet]
        rintro z (hz | hz)
        · rcases hP₁car hz with hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
        · exact Or.inr (Or.inr hz)

/-- A chain that is free with respect to a link is free with respect to every link with the
same point set. -/
theorem FreeIn.of_carrier_eq {P P' : PolyLink n} {s : ℝ} {F : List (R3 × ℝ)}
    (h : FreeIn A B P s F) (hcar : P'.carrier = P.carrier) : FreeIn A B P' s F :=
  h.mono (X := ∅) (by rw [hcar]; exact Set.subset_union_left) (lineDisj_empty_right _)

/-- Subdividing the base at `pt t` and putting a chain on the right part. -/
theorem resolve_right (hAB : cross2 A B < 0) (hne : A ≠ B) {P₀ : PolyLink n} {i : Fin n}
    {L₁ L₂ : List R3} {s t e : ℝ} (hP₀ : P₀.Embedded)
    (hP₀i : (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂)) (hst : s < t) (hte : t < e)
    {F : List (R3 × ℝ)} (hF : IsChain A B t F e) (hFne : F ≠ []) (hfree : FreeIn A B P₀ t F)
    (hdisj : Disj A B t F) :
    Embedded (Function.update P₀ i (L₁ ++ (pt A B s :: pt A B t :: (zig A B F ++ L₂)))) ∧
    (∀ e' ∈ edges (Function.update P₀ i (L₁ ++ (pt A B s :: pt A B t :: (zig A B F ++ L₂)))),
      e' = (pt A B s, pt A B t) ∨ (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) ∨
        0 < cross2 e'.1 e'.2) ∧
    carrier (Function.update P₀ i (L₁ ++ (pt A B s :: pt A B t :: (zig A B F ++ L₂)))) ⊆
      P₀.carrier ∪ triSet A B t F := by
  have hmem : pt A B t ∈ openSegment ℝ (pt A B s) (pt A B e) := pt_mem_openSegment A B hst hte
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : PolyLink n, Ps =
      Function.update P₀ i (L₁ ++ pt A B s :: pt A B t :: pt A B e :: L₂) := ⟨_, rfl⟩
  have hPs : Ps.Embedded := by
    rw [hPsdef]; exact hP₀.insert_mid_of_mem_openSegment hP₀i hmem
  have hPscar : Ps.carrier = P₀.carrier := by
    rw [hPsdef]
    exact carrier_insert_mid_of_mem_segment hP₀ hP₀i (openSegment_subset_segment _ _ _ hmem)
  have hPsedges : ∀ e', e' ∈ Ps.edges ↔ e' = (pt A B s, pt A B t) ∨
      e' = (pt A B t, pt A B e) ∨ (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) := by
    intro e'; rw [hPsdef]; exact mem_edges_insert_mid hP₀ hP₀i _
  have hPsi : (Ps i).IsRotated ((L₁ ++ [pt A B s]) ++ pt A B t :: pt A B e :: L₂) := by
    have h : Ps i = (L₁ ++ [pt A B s]) ++ pt A B t :: pt A B e :: L₂ := by
      rw [hPsdef, Function.update_self]; simp
    rw [h]
  obtain ⟨hemb, hedg, hcar, -⟩ := resolve_spec hAB hne F hPs hPsi hF hFne
    (hfree.of_carrier_eq hPscar) hdisj
  have heq : Function.update Ps i (L₁ ++ [pt A B s] ++ (pt A B t :: (zig A B F ++ L₂)))
      = Function.update P₀ i (L₁ ++ (pt A B s :: pt A B t :: (zig A B F ++ L₂))) := by
    rw [hPsdef, Function.update_idem]; simp
  rw [heq] at hemb hedg hcar
  refine ⟨hemb, ?_, by rwa [hPscar] at hcar⟩
  intro e' he'
  rcases hedg e' he' with ⟨h1, h2⟩ | h1
  · rcases (hPsedges e').1 h1 with rfl | rfl | h3
    · exact Or.inl rfl
    · exact absurd rfl h2
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h1)

/-- Subdividing the base at `pt t` and putting a chain on the left part. -/
theorem resolve_left (hAB : cross2 A B < 0) (hne : A ≠ B) {P₀ : PolyLink n} {i : Fin n}
    {L₁ L₂ : List R3} {s t e : ℝ} (hP₀ : P₀.Embedded)
    (hP₀i : (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂)) (hst : s < t) (hte : t < e)
    {G : List (R3 × ℝ)} (hG : IsChain A B s G t) (hGne : G ≠ []) (hfree : FreeIn A B P₀ s G)
    (hdisj : Disj A B s G) :
    Embedded (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ pt A B e :: L₂)))) ∧
    (∀ e' ∈ edges (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ pt A B e :: L₂)))),
      e' = (pt A B t, pt A B e) ∨ (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) ∨
        0 < cross2 e'.1 e'.2) ∧
    carrier (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ pt A B e :: L₂)))) ⊆
      P₀.carrier ∪ triSet A B s G := by
  have hmem : pt A B t ∈ openSegment ℝ (pt A B s) (pt A B e) := pt_mem_openSegment A B hst hte
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : PolyLink n, Ps =
      Function.update P₀ i (L₁ ++ pt A B s :: pt A B t :: pt A B e :: L₂) := ⟨_, rfl⟩
  have hPs : Ps.Embedded := by
    rw [hPsdef]; exact hP₀.insert_mid_of_mem_openSegment hP₀i hmem
  have hPscar : Ps.carrier = P₀.carrier := by
    rw [hPsdef]
    exact carrier_insert_mid_of_mem_segment hP₀ hP₀i (openSegment_subset_segment _ _ _ hmem)
  have hPsedges : ∀ e', e' ∈ Ps.edges ↔ e' = (pt A B s, pt A B t) ∨
      e' = (pt A B t, pt A B e) ∨ (e' ∈ P₀.edges ∧ e' ≠ (pt A B s, pt A B e)) := by
    intro e'; rw [hPsdef]; exact mem_edges_insert_mid hP₀ hP₀i _
  have hPsi : (Ps i).IsRotated (L₁ ++ pt A B s :: pt A B t :: (pt A B e :: L₂)) := by
    rw [hPsdef, Function.update_self]
  obtain ⟨hemb, hedg, hcar, -⟩ := resolve_spec hAB hne G hPs hPsi hG hGne
    (hfree.of_carrier_eq hPscar) hdisj
  have heq : Function.update Ps i (L₁ ++ (pt A B s :: (zig A B G ++ pt A B e :: L₂)))
      = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ pt A B e :: L₂))) := by
    rw [hPsdef, Function.update_idem]
  rw [heq] at hemb hedg hcar
  refine ⟨hemb, ?_, by rwa [hPscar] at hcar⟩
  intro e' he'
  rcases hedg e' he' with ⟨h1, h2⟩ | h1
  · rcases (hPsedges e').1 h1 with rfl | rfl | h3
    · exact absurd rfl h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h1)

end Resolve

/-! ### peeling a tooth -/

section Peel

variable {A B : R3} {E : PolyLink n → PolyLink n → Prop}

/-- A nonempty chain has a tooth that ends at the end of the chain. -/
theorem IsChain.exists_mem_end {F : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s F e → F ≠ [] →
    ∃ D, (D, e) ∈ F := by
  induction F with
  | nil => intro s e _ h; exact absurd rfl h
  | cons a F ih =>
    intro s e h _
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      by_cases hF : F = []
      · subst hF
        have := h'.eq_of_nil
        subst this
        exact ⟨D₀, by simp⟩
      · obtain ⟨D, hD⟩ := ih h' hF
        exact ⟨D, List.mem_cons_of_mem _ hD⟩

/-- The two apexes have different opposite points on the line `A B`. -/
def Opp (A B D D' : R3) : Prop :=
  ∀ τ : ℝ, cross2 D (pt A B τ) = 0 → cross2 D' (pt A B τ) ≠ 0

/-- Two apexes with different opposite points on the line: the cross ratios of the turning
numbers of their upper edges over one base differ. -/
theorem opp_ne {D D' : R3} {s e : ℝ} (h₁ : 0 < cross2 (pt A B s) D)
    (h₂ : 0 < cross2 D (pt A B e)) (hopp : Opp A B D D') :
    cross2 (pt A B s) D * cross2 D' (pt A B e) ≠ cross2 (pt A B s) D' * cross2 D (pt A B e) := by
  intro heq
  obtain ⟨a, ha⟩ : ∃ a, a = cross2 (pt A B s) D := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = cross2 D (pt A B e) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = cross2 (pt A B s) D' := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = cross2 D' (pt A B e) := ⟨_, rfl⟩
  rw [← ha, ← hb, ← ha', ← hb'] at heq
  have ha0 : 0 < a := ha ▸ h₁
  have hb0 : 0 < b := hb ▸ h₂
  have hab : a + b ≠ 0 := by positivity
  have h0 : cross2 D (pt A B (s + a / (a + b) * (e - s))) = 0 := by
    rw [← pt_eq_add, cross2_line, cross2_antisymm (pt A B s) D, ← ha, ← hb]
    field_simp
    ring
  have h0' : cross2 D' (pt A B (s + a / (a + b) * (e - s))) = 0 := by
    rw [← pt_eq_add, cross2_line, cross2_antisymm (pt A B s) D', ← ha', ← hb']
    field_simp
    linear_combination heq
  exact hopp _ h0 h0'

/-- Along the line `A B`, from a point before the point opposite to `D` to a point after it, the
function `cross2 D` increases. -/
theorem cross2_pt_mono {D : R3} {s e t t' : ℝ} (hse : s < e) (hs : cross2 D (pt A B s) < 0)
    (he : 0 < cross2 D (pt A B e)) (htt' : t ≤ t') :
    cross2 D (pt A B t) ≤ cross2 D (pt A B t') := by
  rw [cross2_right_pt] at hs he ⊢
  rw [cross2_right_pt]
  have h1 : 0 < (e - s) * (cross2 D B - cross2 D A) := by nlinarith
  have h2 : 0 < cross2 D B - cross2 D A := by
    by_contra h
    have : (e - s) * (cross2 D B - cross2 D A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.1 h)
    linarith
  nlinarith

/-- **Peeling from the right.**  A tooth `D` over the base from `pt s` to `pt e` and a chain of
fresh teeth over the same base all of whose inner base points lie beyond the point opposite to
`D`: the tooth may be replaced by the chain. -/
theorem MarkovRel.peel_right (hE : MarkovRel E) (hAB : cross2 A B < 0) (hne : A ≠ B)
    (G : List (R3 × ℝ)) :
    ∀ {P₀ : PolyLink n} {i : Fin n} {L₁ L₂ : List R3} {s e : ℝ} {D : R3}, P₀.Embedded →
      (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂) →
      (∀ e' ∈ P₀.edges, e' ≠ (pt A B s, pt A B e) → 0 < cross2 e'.1 e'.2) →
      s < e → 0 < cross2 (pt A B s) D → 0 < cross2 D (pt A B e) →
      Free A B P₀ (pt A B s) (pt A B e) D →
      IsChain A B s G e → G ≠ [] → FreeIn A B P₀ s G → Disj A B s G →
      LineDisj A B (triangle (pt A B s) (pt A B e) D) (triSet A B s G) →
      (∀ D' t, (D', t) ∈ G → t ≠ e → 0 < cross2 D (pt A B t)) →
      (∀ D' ∈ G.map Prod.fst, Opp A B D D') →
      ERel E (Function.update P₀ i (L₁ ++ (pt A B s :: D :: pt A B e :: L₂)))
        (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ L₂)))) := by
  induction G using List.reverseRecOn with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | append_singleton G a ih =>
    intro P₀ i L₁ L₂ s e D hP₀ hP₀i hpos hse hD₁ hD₂ hDfree hch _ hfree hdisj hDG hgen hopp
    obtain ⟨D', t'⟩ := a
    obtain ⟨t, hG, hlast⟩ := hch.of_append
    cases hlast with
    | cons htt' h₁ h₂ hnil =>
    have := hnil.eq_of_nil
    subst this
    have hDoff := off_line_of_tooth_pt hAB hse hD₁ hD₂
    have hD'off := off_line_of_tooth_pt hAB htt' h₁ h₂
    have huw : cross2 (pt A B s) (pt A B t') < 0 := by
      rw [cross2_pt_pt]; exact mul_neg_of_pos_of_neg (by linarith) hAB
    have hDT := hDfree.mem_segment hne hDoff
    have htri : triSet A B s (G ++ [(D', t')])
        = triSet A B s G ∪ triangle (pt A B t) (pt A B t') D' := by
      rw [triSet_append hG]; simp [triSet]
    rw [htri] at hDG
    obtain ⟨hDG₁, hDG₂⟩ := lineDisj_union_right_iff.1 hDG
    obtain ⟨hfG, hfl⟩ := (freeIn_append hG).1 hfree
    have hfD' : Free A B P₀ (pt A B t) (pt A B t') D' := (freeIn_cons.1 hfl).1
    obtain ⟨hdG, -, hdGD'⟩ := (disj_append hG).1 hdisj
    by_cases hGnil : G = []
    · -- CHANGE of apex
      subst hGnil
      have := hG.eq_of_nil
      subst this
      simp only [List.nil_append, zig_cons, zig_nil, List.cons_append]
      refine hE.change hP₀ hP₀i hpos huw hD₁ hD₂ hDT h₁ h₂ (hfD'.mem_segment hne hD'off) ?_
        (opp_ne hD₁ hD₂ (hopp D' (by simp)))
      intro z hz hz'
      exact mem_segment_of_mem_triangle_of_mem_line hne hDoff ⟨s, rfl⟩ ⟨t', rfl⟩ hz
        (hDG₂ z hz hz')
    · have hst : s < t := hG.lt hGnil
      obtain ⟨D₀, hD₀⟩ := hG.exists_mem_end hGnil
      have hDm : 0 < cross2 D (pt A B t) := hgen D₀ t (by simp [hD₀]) htt'.ne
      -- SPLIT at `pt t`
      have hσ0 : 0 < (t - s) / (t' - s) := div_pos (by linarith) (by linarith)
      have hσ1 : (t - s) / (t' - s) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hm : pt A B t = pt A B s + ((t - s) / (t' - s)) • (pt A B t' - pt A B s) :=
        pt_between A B hse.ne
      have hseg : segment ℝ (pt A B t) (pt A B t') ⊆ segment ℝ (pt A B s) (pt A B t') :=
        (convex_segment _ _).segment_subset (pt_mem_segment A B hst.le htt'.le hse)
          (right_mem_segment ℝ _ _)
      have h1 : ERel E (Function.update P₀ i (L₁ ++ pt A B s :: D :: pt A B t' :: L₂))
          (Function.update P₀ i (L₁ ++ pt A B s :: D :: pt A B t :: D' :: pt A B t' :: L₂)) := by
        refine hE.split_right hP₀ hP₀i hpos huw hD₁ hD₂ hDT hσ0 hσ1 hm hDm h₁ h₂ ?_ ?_
        · intro z hz hzc
          exact hseg (hfD'.mem_segment hne hD'off z hz hzc)
        · intro z hz hz'
          exact mem_segment_of_mem_triangle_of_mem_line hne hD'off ⟨t, rfl⟩ ⟨t', rfl⟩ hz'
            (hDG₂ z hz hz')
      -- the new context
      obtain ⟨hemb, hedg, hcar⟩ := resolve_right hAB hne hP₀ hP₀i hst htt' (F := [(D', t')])
        (IsChain.cons htt' h₁ h₂ (IsChain.nil t')) (by simp) hfl
        (by simp [Disj, triSet, lineDisj_empty_right])
      obtain ⟨P₀', hP₀'def⟩ : ∃ P₀' : PolyLink n, P₀' = Function.update P₀ i
          (L₁ ++ (pt A B s :: pt A B t :: (zig A B [(D', t')] ++ L₂))) := ⟨_, rfl⟩
      rw [← hP₀'def] at hemb hedg hcar
      have hP₀'i : (P₀' i).IsRotated (L₁ ++ pt A B s :: pt A B t :: (D' :: pt A B t' :: L₂)) := by
        have h : P₀' i = L₁ ++ pt A B s :: pt A B t :: (D' :: pt A B t' :: L₂) := by
          rw [hP₀'def, Function.update_self]; simp
        rw [h]
      have hpos' : ∀ e' ∈ P₀'.edges, e' ≠ (pt A B s, pt A B t) → 0 < cross2 e'.1 e'.2 := by
        intro e' he' hne'
        rcases hedg e' he' with h | ⟨h, h'⟩ | h
        · exact absurd h hne'
        · exact hpos e' h h'
        · exact h
      have hsub : triangle (pt A B s) (pt A B t) D ⊆ triangle (pt A B s) (pt A B t') D :=
        triangle_subset (left_mem_triangle _ _ _)
          (segment_subset_triangle _ _ _ (pt_mem_segment A B hst.le htt'.le hse))
          (apex_mem_triangle _ _ _)
      have hDfree' : Free A B P₀' (pt A B s) (pt A B t) D :=
        Free.mono (LineDisj.mono hDfree hsub le_rfl) hcar
          (by simpa [triSet] using hDG₂.mono hsub le_rfl)
      have h2 := ih hemb hP₀'i hpos' hst hD₁ hDm hDfree' hG hGnil (hfG.mono hcar hdGD') hdG
        (hDG₁.mono hsub le_rfl)
        (fun D'' t'' hmem hne'' => hgen D'' t'' (List.mem_append_left _ hmem)
          (by have := (hG.mem_bounds hmem).2; intro h; rw [h] at this; linarith))
        (fun D'' hD'' => hopp D'' (by
          rw [List.map_append]; exact List.mem_append_left _ hD''))
      have e1 : Function.update P₀' i (L₁ ++ (pt A B s :: D :: pt A B t :: D' :: pt A B t' :: L₂))
          = Function.update P₀ i (L₁ ++ pt A B s :: D :: pt A B t :: D' :: pt A B t' :: L₂) := by
        rw [hP₀'def, Function.update_idem]
      have e2 : Function.update P₀' i (L₁ ++ (pt A B s :: (zig A B G ++ D' :: pt A B t' :: L₂)))
          = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B (G ++ [(D', t')]) ++ L₂))) := by
        rw [hP₀'def, Function.update_idem, zig_append]; simp
      rw [e1, e2] at h2
      exact h1.trans hE h2

/-- **Peeling a tooth.**  A tooth `D` over the base from `pt s` to `pt e` and a chain of fresh
teeth over the same base, none of whose inner base points is the point opposite to `D`: the
tooth may be replaced by the chain. -/
theorem MarkovRel.peel (hE : MarkovRel E) (hAB : cross2 A B < 0) (hne : A ≠ B)
    (G : List (R3 × ℝ)) :
    ∀ {P₀ : PolyLink n} {i : Fin n} {L₁ L₂ : List R3} {s e : ℝ} {D : R3}, P₀.Embedded →
      (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂) →
      (∀ e' ∈ P₀.edges, e' ≠ (pt A B s, pt A B e) → 0 < cross2 e'.1 e'.2) →
      s < e → 0 < cross2 (pt A B s) D → 0 < cross2 D (pt A B e) →
      Free A B P₀ (pt A B s) (pt A B e) D →
      IsChain A B s G e → G ≠ [] → FreeIn A B P₀ s G → Disj A B s G →
      LineDisj A B (triangle (pt A B s) (pt A B e) D) (triSet A B s G) →
      (∀ D' t, (D', t) ∈ G → t ≠ e → cross2 D (pt A B t) ≠ 0) →
      (∀ D' ∈ G.map Prod.fst, Opp A B D D') →
      ERel E (Function.update P₀ i (L₁ ++ (pt A B s :: D :: pt A B e :: L₂)))
        (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ L₂)))) := by
  induction G with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons a G ih =>
    intro P₀ i L₁ L₂ s e D hP₀ hP₀i hpos hse hD₁ hD₂ hDfree hch hGne hfree hdisj hDG hgen hopp
    obtain ⟨D', t⟩ := a
    by_cases hpos_t : ∀ D'' t'', (D'', t'') ∈ (D', t) :: G → t'' ≠ e → 0 < cross2 D (pt A B t'')
    · exact hE.peel_right hAB hne _ hP₀ hP₀i hpos hse hD₁ hD₂ hDfree hch hGne hfree hdisj hDG
        hpos_t hopp
    · have hch' := hch
      cases hch with
      | cons hst h₁ h₂ h' =>
      have hDs : cross2 D (pt A B s) < 0 := by rw [cross2_antisymm]; linarith
      have hneg : cross2 D (pt A B t) < 0 ∧ t < e := by
        by_contra hcon
        apply hpos_t
        intro D'' t'' hmem hne''
        have htt'' : t ≤ t'' := by
          rcases List.mem_cons.1 hmem with h0 | h0
          · rw [(Prod.mk.injEq .. ▸ h0 : D'' = D' ∧ t'' = t).2]
          · exact (h'.mem_bounds h0).1.le
        have hte'' : t'' < e := lt_of_le_of_ne (hch'.mem_bounds hmem).2 hne''
        have hte : t < e := lt_of_le_of_lt htt'' hte''
        have hgt : 0 < cross2 D (pt A B t) := by
          have h3 := hgen D' t (by simp) hte.ne
          rcases lt_or_gt_of_ne h3 with h4 | h4
          · exact absurd ⟨h4, hte⟩ hcon
          · exact h4
        exact lt_of_lt_of_le hgt (cross2_pt_mono hse hDs hD₂ htt'')
      obtain ⟨hDt, hte⟩ := hneg
      have hG : G ≠ [] := by
        rintro rfl
        exact hte.ne h'.eq_of_nil
      have hDoff := off_line_of_tooth_pt hAB hse hD₁ hD₂
      have hD'off := off_line_of_tooth_pt hAB hst h₁ h₂
      have huw : cross2 (pt A B s) (pt A B e) < 0 := by
        rw [cross2_pt_pt]; exact mul_neg_of_pos_of_neg (by linarith) hAB
      have hDT := hDfree.mem_segment hne hDoff
      obtain ⟨hfD', hfG⟩ := freeIn_cons.1 hfree
      obtain ⟨hdD', hdG⟩ := hdisj
      have hDG' : LineDisj A B (triangle (pt A B s) (pt A B e) D)
          (triangle (pt A B s) (pt A B t) D' ∪ triSet A B t G) := hDG
      obtain ⟨hDG₁, hDG₂⟩ := lineDisj_union_right_iff.1 hDG'
      -- SPLIT at `pt t`
      have hσ0 : 0 < (t - s) / (e - s) := div_pos (by linarith) (by linarith)
      have hσ1 : (t - s) / (e - s) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      have hm : pt A B t = pt A B s + ((t - s) / (e - s)) • (pt A B e - pt A B s) :=
        pt_between A B hse.ne
      have hseg : segment ℝ (pt A B s) (pt A B t) ⊆ segment ℝ (pt A B s) (pt A B e) :=
        (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
          (pt_mem_segment A B hst.le hte.le hse)
      have h1 : ERel E (Function.update P₀ i (L₁ ++ pt A B s :: D :: pt A B e :: L₂))
          (Function.update P₀ i (L₁ ++ pt A B s :: D' :: pt A B t :: D :: pt A B e :: L₂)) := by
        refine hE.split_left hP₀ hP₀i hpos huw hD₁ hD₂ hDT hσ0 hσ1 hm hDt h₁ h₂ ?_ ?_
        · intro z hz hzc
          exact hseg (hfD'.mem_segment hne hD'off z hz hzc)
        · intro z hz hz'
          exact mem_segment_of_mem_triangle_of_mem_line hne hD'off ⟨s, rfl⟩ ⟨t, rfl⟩ hz'
            (hDG₁ z hz hz')
      -- the new context
      have hfl : FreeIn A B P₀ s [(D', t)] :=
        freeIn_cons.2 ⟨hfD', lineDisj_empty_left _⟩
      obtain ⟨hemb, hedg, hcar⟩ := resolve_left hAB hne hP₀ hP₀i hst hte (G := [(D', t)])
        (IsChain.cons hst h₁ h₂ (IsChain.nil t)) (by simp) hfl
        (by simp [Disj, triSet, lineDisj_empty_right])
      obtain ⟨P₀', hP₀'def⟩ : ∃ P₀' : PolyLink n, P₀' = Function.update P₀ i
          (L₁ ++ (pt A B s :: (zig A B [(D', t)] ++ pt A B e :: L₂))) := ⟨_, rfl⟩
      rw [← hP₀'def] at hemb hedg hcar
      have hP₀'i : (P₀' i).IsRotated ((L₁ ++ [pt A B s, D']) ++ pt A B t :: pt A B e :: L₂) := by
        have h : P₀' i = (L₁ ++ [pt A B s, D']) ++ pt A B t :: pt A B e :: L₂ := by
          rw [hP₀'def, Function.update_self]; simp
        rw [h]
      have hpos' : ∀ e' ∈ P₀'.edges, e' ≠ (pt A B t, pt A B e) → 0 < cross2 e'.1 e'.2 := by
        intro e' he' hne'
        rcases hedg e' he' with h | ⟨h, h'⟩ | h
        · exact absurd h hne'
        · exact hpos e' h h'
        · exact h
      have hsub : triangle (pt A B t) (pt A B e) D ⊆ triangle (pt A B s) (pt A B e) D :=
        triangle_subset (segment_subset_triangle _ _ _ (pt_mem_segment A B hst.le hte.le hse))
          (right_mem_triangle _ _ _) (apex_mem_triangle _ _ _)
      have hDfree' : Free A B P₀' (pt A B t) (pt A B e) D :=
        Free.mono (LineDisj.mono hDfree hsub le_rfl) hcar
          (by simpa [triSet] using hDG₁.mono hsub le_rfl)
      have hD₁' : 0 < cross2 (pt A B t) D := by rw [cross2_antisymm]; linarith
      have h2 := ih hemb hP₀'i hpos' hte hD₁' hD₂ hDfree' h' hG
        (hfG.mono hcar (by simpa [triSet] using hdD'.symm)) hdG (hDG₂.mono hsub le_rfl)
        (fun D'' t'' hmem hne'' => hgen D'' t'' (List.mem_cons_of_mem _ hmem) hne'')
        (fun D'' hD'' => hopp D'' (by
          rw [List.map_cons]; exact List.mem_cons_of_mem _ hD''))
      have e1 : Function.update P₀' i
          (L₁ ++ [pt A B s, D'] ++ (pt A B t :: D :: pt A B e :: L₂))
          = Function.update P₀ i (L₁ ++ pt A B s :: D' :: pt A B t :: D :: pt A B e :: L₂) := by
        rw [hP₀'def, Function.update_idem]; simp
      have e2 : Function.update P₀' i (L₁ ++ [pt A B s, D'] ++ (pt A B t :: (zig A B G ++ L₂)))
          = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B ((D', t) :: G) ++ L₂))) := by
        rw [hP₀'def, Function.update_idem]; simp
      rw [e1, e2] at h2
      exact h1.trans hE h2

end Peel

/-! ### refining a chain -/

section Refine

variable {A B : R3} {E : PolyLink n → PolyLink n → Prop}

/-- **Refinement.**  A chain `F` of free teeth and a chain `G` of fresh free teeth through all
base points of `F`, none of whose further base points is opposite to an apex of `F`: the two
chains give related polygons. -/
theorem MarkovRel.refine (hE : MarkovRel E) (hAB : cross2 A B < 0) (hne : A ≠ B)
    (F : List (R3 × ℝ)) :
    ∀ {P₀ : PolyLink n} {i : Fin n} {L₁ L₂ : List R3} {s e : ℝ} (G : List (R3 × ℝ)),
      P₀.Embedded → (P₀ i).IsRotated (L₁ ++ pt A B s :: pt A B e :: L₂) →
      (∀ e' ∈ P₀.edges, e' ≠ (pt A B s, pt A B e) → 0 < cross2 e'.1 e'.2) →
      IsChain A B s F e → F ≠ [] → FreeIn A B P₀ s F → Disj A B s F →
      IsChain A B s G e → FreeIn A B P₀ s G → Disj A B s G →
      LineDisj A B (triSet A B s F) (triSet A B s G) →
      (∀ D t, (D, t) ∈ F → ∃ D', (D', t) ∈ G) →
      (∀ D ∈ F.map Prod.fst, ∀ D' t, (D', t) ∈ G → t ∉ F.map Prod.snd →
        cross2 D (pt A B t) ≠ 0) →
      (∀ D ∈ F.map Prod.fst, ∀ D' ∈ G.map Prod.fst, Opp A B D D') →
      ERel E (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B F ++ L₂))))
        (Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B G ++ L₂)))) := by
  induction F with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons a F ih =>
    intro P₀ i L₁ L₂ s e G hP₀ hP₀i hpos hF _ hfF hdF hG hfG hdG hFG hthru hgen hopp
    obtain ⟨D, t⟩ := a
    cases hF with
    | cons hst h₁ h₂ h' =>
    obtain ⟨D', hD'⟩ := hthru D t (by simp)
    obtain ⟨G₁, G₂, rfl, hG₁ne, hG₁, hG₂⟩ := hG.split_at hD'
    obtain ⟨hfG₁, hfG₂⟩ := (freeIn_append hG₁).1 hfG
    obtain ⟨hdG₁, hdG₂, hdG₁₂⟩ := (disj_append hG₁).1 hdG
    obtain ⟨hfD, hfF'⟩ := freeIn_cons.1 hfF
    obtain ⟨hdD, hdF'⟩ := hdF
    have hFG' : LineDisj A B (triangle (pt A B s) (pt A B t) D ∪ triSet A B t F)
        (triSet A B s G₁ ∪ triSet A B t G₂) := by
      rw [← triSet_append hG₁]; exact hFG
    obtain ⟨hD_G, hF_G⟩ := lineDisj_union_left_iff.1 hFG'
    obtain ⟨hD_G₁, hD_G₂⟩ := lineDisj_union_right_iff.1 hD_G
    obtain ⟨hF_G₁, hF_G₂⟩ := lineDisj_union_right_iff.1 hF_G
    -- genericity for the first tooth
    have gen₁ : ∀ D'' t'', (D'', t'') ∈ G₁ → t'' ≠ t → cross2 D (pt A B t'') ≠ 0 := by
      intro D'' t'' hmem hne''
      refine hgen D (by simp) D'' t'' (List.mem_append_left _ hmem) ?_
      have hle : t'' ≤ t := (hG₁.mem_bounds hmem).2
      intro hin
      simp only [List.map_cons, List.mem_cons, List.mem_map, Prod.exists, exists_eq_right] at hin
      rcases hin with h0 | ⟨D₀, h0⟩
      · exact hne'' h0
      · have := (h'.mem_bounds h0).1
        linarith
    have opp₁ : ∀ D'' ∈ G₁.map Prod.fst, Opp A B D D'' := fun D'' hD'' =>
      hopp D (by simp) D'' (by rw [List.map_append]; exact List.mem_append_left _ hD'')
    by_cases hFnil : F = []
    · subst hFnil
      have := h'.eq_of_nil
      subst this
      have hG₂nil : G₂ = [] := by
        by_contra h
        exact lt_irrefl _ (hG₂.lt h)
      subst hG₂nil
      rw [List.append_nil]
      simp only [zig_cons, zig_nil, List.cons_append, List.nil_append]
      exact hE.peel hAB hne G₁ hP₀ hP₀i hpos hst h₁ h₂ hfD hG₁ hG₁ne hfG₁ hdG₁ hD_G₁ gen₁ opp₁
    · have hte : t < e := h'.lt hFnil
      -- Step 1: the rest of `F` in place, peel the first tooth
      obtain ⟨hemb₁, hedg₁, hcar₁⟩ := resolve_right hAB hne hP₀ hP₀i hst hte h' hFnil hfF' hdF'
      obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : PolyLink n, C₁ = Function.update P₀ i
          (L₁ ++ (pt A B s :: pt A B t :: (zig A B F ++ L₂))) := ⟨_, rfl⟩
      rw [← hC₁def] at hemb₁ hedg₁ hcar₁
      have hC₁i : (C₁ i).IsRotated (L₁ ++ pt A B s :: pt A B t :: (zig A B F ++ L₂)) := by
        rw [hC₁def, Function.update_self]
      have hpos₁ : ∀ e' ∈ C₁.edges, e' ≠ (pt A B s, pt A B t) → 0 < cross2 e'.1 e'.2 := by
        intro e' he' hne'
        rcases hedg₁ e' he' with h | ⟨h, h''⟩ | h
        · exact absurd h hne'
        · exact hpos e' h h''
        · exact h
      have step1 := hE.peel hAB hne G₁ hemb₁ hC₁i hpos₁ hst h₁ h₂ (Free.mono hfD hcar₁ hdD) hG₁
        hG₁ne (hfG₁.mono hcar₁ hF_G₁.symm) hdG₁ hD_G₁ gen₁ opp₁
      -- Step 2: the first part of `G` in place, refine the rest
      obtain ⟨hemb₂, hedg₂, hcar₂⟩ := resolve_left hAB hne hP₀ hP₀i hst hte hG₁ hG₁ne hfG₁ hdG₁
      obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : PolyLink n, C₂ = Function.update P₀ i
          (L₁ ++ (pt A B s :: (zig A B G₁ ++ pt A B e :: L₂))) := ⟨_, rfl⟩
      rw [← hC₂def] at hemb₂ hedg₂ hcar₂
      obtain ⟨Z, hZ⟩ := hG₁.zig_eq hG₁ne
      have hC₂i : (C₂ i).IsRotated ((L₁ ++ pt A B s :: Z) ++ pt A B t :: pt A B e :: L₂) := by
        have h : C₂ i = (L₁ ++ pt A B s :: Z) ++ pt A B t :: pt A B e :: L₂ := by
          rw [hC₂def, Function.update_self, hZ]; simp
        rw [h]
      have hpos₂ : ∀ e' ∈ C₂.edges, e' ≠ (pt A B t, pt A B e) → 0 < cross2 e'.1 e'.2 := by
        intro e' he' hne'
        rcases hedg₂ e' he' with h | ⟨h, h''⟩ | h
        · exact absurd h hne'
        · exact hpos e' h h''
        · exact h
      have thru₂ : ∀ D₀ t₀, (D₀, t₀) ∈ F → ∃ D'', (D'', t₀) ∈ G₂ := by
        intro D₀ t₀ hmem
        obtain ⟨D'', hD''⟩ := hthru D₀ t₀ (List.mem_cons_of_mem _ hmem)
        rcases List.mem_append.1 hD'' with h0 | h0
        · have h1 := (hG₁.mem_bounds h0).2
          have h2 := (h'.mem_bounds hmem).1
          linarith
        · exact ⟨D'', h0⟩
      have gen₂ : ∀ D₀ ∈ F.map Prod.fst, ∀ D'' t'', (D'', t'') ∈ G₂ → t'' ∉ F.map Prod.snd →
          cross2 D₀ (pt A B t'') ≠ 0 := by
        intro D₀ hD₀ D'' t'' hmem hnot
        refine hgen D₀ (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hD₀) D'' t''
          (List.mem_append_right _ hmem) ?_
        intro hin
        rw [List.map_cons, List.mem_cons] at hin
        rcases hin with h0 | h0
        · have := (hG₂.mem_bounds hmem).1
          simp only at h0
          linarith
        · exact hnot h0
      have opp₂ : ∀ D₀ ∈ F.map Prod.fst, ∀ D'' ∈ G₂.map Prod.fst, Opp A B D₀ D'' :=
        fun D₀ hD₀ D'' hD'' =>
          hopp D₀ (by rw [List.map_cons]; exact List.mem_cons_of_mem _ hD₀) D''
            (by rw [List.map_append]; exact List.mem_append_right _ hD'')
      have step2 := ih G₂ hemb₂ hC₂i hpos₂ h' hFnil (hfF'.mono hcar₂ hF_G₁) hdF' hG₂
        (hfG₂.mono hcar₂ hdG₁₂.symm) hdG₂ hF_G₂ thru₂ gen₂ opp₂
      -- glue
      have e1 : Function.update C₁ i (L₁ ++ (pt A B s :: D :: pt A B t :: (zig A B F ++ L₂)))
          = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B ((D, t) :: F) ++ L₂))) := by
        rw [hC₁def, Function.update_idem]; simp
      have e2 : Function.update C₁ i (L₁ ++ (pt A B s :: (zig A B G₁ ++ (zig A B F ++ L₂))))
          = Function.update C₂ i (L₁ ++ pt A B s :: Z ++ (pt A B t :: (zig A B F ++ L₂))) := by
        rw [hC₁def, hC₂def, Function.update_idem, Function.update_idem, hZ]; simp
      have e4 : Function.update C₂ i (L₁ ++ pt A B s :: Z ++ (pt A B t :: (zig A B G₂ ++ L₂)))
          = Function.update P₀ i (L₁ ++ (pt A B s :: (zig A B (G₁ ++ G₂) ++ L₂))) := by
        rw [hC₂def, Function.update_idem, zig_append, hZ]; simp
      rw [e1, e2] at step1
      rw [e4] at step2
      exact step1.trans hE step2

end Refine

/-! ### sawteeth as chains -/

section Bridge

variable {A B : R3}

/-- The points of the line `A B`, as values of `AffineMap.lineMap`. -/
theorem lineMap_eq_pt (A B : R3) (t : ℝ) : AffineMap.lineMap A B t = pt A B t := by
  rw [AffineMap.lineMap_apply, pt]
  simp [add_comm]

/-- The point of the line `A B` with parameter `0` is `A`. -/
@[simp] theorem pt_zero (A B : R3) : pt A B 0 = A := by simp [pt]

/-- The point of the line `A B` with parameter `1` is `B`. -/
@[simp] theorem pt_one (A B : R3) : pt A B 1 = B := by simp [pt]

/-- The vertices of the chain of a sawtooth. -/
theorem zig_append_last (A B : R3) (ts : List (R3 × ℝ)) (D : R3) :
    zig A B (ts ++ [(D, 1)]) = sawInner A B ts D ++ [B] := by
  induction ts with
  | nil => simp [sawInner]
  | cons p ts ih => obtain ⟨D', t⟩ := p; simp [sawInner, ih, lineMap_eq_pt]

/-- The teeth of a sawtooth form a chain. -/
theorem isChain_of_sawTeeth {D : R3} : ∀ (ts : List (R3 × ℝ)) {s : ℝ}, s < 1 →
    (∀ p ∈ ts, s < p.2 ∧ p.2 < 1) → (ts.map Prod.snd).Pairwise (· < ·) →
    (∀ T ∈ sawTeeth A B (pt A B s) ts D, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2) →
    IsChain A B s (ts ++ [(D, 1)]) 1 := by
  intro ts
  induction ts with
  | nil =>
    intro s hs _ _ hpos
    have := hpos (pt A B s, D, B) (by simp [sawTeeth])
    exact IsChain.cons hs this.1 (by rw [pt_one]; exact this.2) (IsChain.nil 1)
  | cons p ts ih =>
    intro s hs hmem hsort hpos
    obtain ⟨D', t⟩ := p
    have h1 := hmem (D', t) (by simp)
    have hhead := hpos (pt A B s, D', pt A B t) (by simp [sawTeeth, lineMap_eq_pt])
    rw [List.map_cons, List.pairwise_cons] at hsort
    refine IsChain.cons h1.1 hhead.1 hhead.2 (ih h1.2 (fun q hq => ⟨?_, (hmem q
      (List.mem_cons_of_mem _ hq)).2⟩) hsort.2 fun T hT => hpos T ?_)
    · exact hsort.1 q.2 (List.mem_map_of_mem hq)
    · simp only [sawTeeth, lineMap_eq_pt, List.mem_cons]
      exact Or.inr hT

/-- A point of a triangle of the chain of a sawtooth lies in the triangle of one of its teeth,
whose base points lie on the line. -/
theorem exists_tooth_of_mem_triSet {D : R3} : ∀ (ts : List (R3 × ℝ)) {s : ℝ} {z : R3},
    z ∈ triSet A B s (ts ++ [(D, 1)]) →
    ∃ T ∈ sawTeeth A B (pt A B s) ts D, z ∈ triangle T.1 T.2.2 T.2.1 ∧
      ∃ σ τ : ℝ, T.1 = pt A B σ ∧ T.2.2 = pt A B τ := by
  intro ts
  induction ts with
  | nil =>
    intro s z hz
    refine ⟨(pt A B s, D, B), by simp [sawTeeth], ?_, s, 1, rfl, by simp⟩
    simpa [triSet] using hz
  | cons p ts ih =>
    intro s z hz
    obtain ⟨D', t⟩ := p
    simp only [List.cons_append, triSet] at hz
    rcases hz with hz | hz
    · exact ⟨(pt A B s, D', pt A B t), by simp [sawTeeth, lineMap_eq_pt], hz, s, t, rfl, rfl⟩
    · obtain ⟨T, hT, hzT, hσ⟩ := ih hz
      refine ⟨T, ?_, hzT, hσ⟩
      simp only [sawTeeth, lineMap_eq_pt, List.mem_cons]
      exact Or.inr hT

/-- The triangles of a sawtooth meet each other only on the line. -/
theorem disj_of_sawTeeth {D : R3} : ∀ (ts : List (R3 × ℝ)) {s : ℝ},
    ((sawTeeth A B (pt A B s) ts D).Pairwise fun T T' =>
      ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
        x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2) →
    Disj A B s (ts ++ [(D, 1)]) := by
  intro ts
  induction ts with
  | nil =>
    intro s _
    simp [Disj, triSet, lineDisj_empty_right]
  | cons p ts ih =>
    intro s hpair
    obtain ⟨D', t⟩ := p
    simp only [sawTeeth, lineMap_eq_pt, List.pairwise_cons] at hpair
    refine ⟨?_, ih hpair.2⟩
    intro z hz hz'
    obtain ⟨T, hT, hzT, -⟩ := exists_tooth_of_mem_triSet ts hz'
    exact on_line_of_mem_segment ⟨s, rfl⟩ ⟨t, rfl⟩ (hpair.1 T hT z hz hzT).1

/-- **A sawtooth is a chain of free teeth.** -/
theorem IsSawtooth.toChain {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (h : IsSawtooth Q A B ts D) :
    IsChain A B 0 (ts ++ [(D, 1)]) 1 ∧ FreeIn A B Q 0 (ts ++ [(D, 1)]) ∧
      Disj A B 0 (ts ++ [(D, 1)]) := by
  have hpos := h.pos
  have hfree := h.free
  have hdisj := h.disjoint
  rw [← pt_zero A B] at hpos hfree hdisj
  refine ⟨isChain_of_sawTeeth ts zero_lt_one (fun p hp => h.mem_Ioo p hp) h.sorted
    (by simpa using hpos), ?_, disj_of_sawTeeth ts (by simpa using hdisj)⟩
  intro z hz hzc
  obtain ⟨T, hT, hzT, σ, τ, hσ, hτ⟩ := exists_tooth_of_mem_triSet ts hz
  have := hfree T (by simpa using hT) z hzT hzc
  rw [hσ, hτ] at this
  exact on_line_of_mem_segment ⟨σ, rfl⟩ ⟨τ, rfl⟩ this

end Bridge

/-! ### the point opposite to an apex -/

section Top

variable {A B : R3} {E : PolyLink n → PolyLink n → Prop}

/-- The parameter of the point of the line `A B` opposite to `D` with respect to the axis. -/
noncomputable def opp (A B D : R3) : ℝ := cross2 D A / (cross2 D A - cross2 D B)

/-- The only point of the line `A B` opposite to the apex of a tooth. -/
theorem eq_opp_of_cross2_eq_zero {D : R3} {s t τ : ℝ} (h₁ : 0 < cross2 (pt A B s) D)
    (h₂ : 0 < cross2 D (pt A B t)) (h : cross2 D (pt A B τ) = 0) : τ = opp A B D := by
  rw [cross2_antisymm, cross2_right_pt] at h₁
  rw [cross2_right_pt] at h₂ h
  have hab : cross2 D A - cross2 D B ≠ 0 := by
    intro h0
    have : cross2 D A = cross2 D B := by linarith
    rw [this] at h₁ h₂
    linarith
  rw [opp, eq_div_iff hab]
  linarith

/-- An apex of a chain is the apex of a tooth. -/
theorem IsChain.apex_spec {F : List (R3 × ℝ)} : ∀ {s e : ℝ}, IsChain A B s F e →
    ∀ {D : R3}, D ∈ F.map Prod.fst →
    ∃ s' t' : ℝ, 0 < cross2 (pt A B s') D ∧ 0 < cross2 D (pt A B t') := by
  induction F with
  | nil => intro s e _ D h; simp at h
  | cons a F ih =>
    intro s e h D hD
    cases h with
    | @cons _ t₀ _ D₀ _ hst h₁ h₂ h' =>
      rw [List.map_cons, List.mem_cons] at hD
      rcases hD with rfl | hD
      · exact ⟨s, t₀, h₁, h₂⟩
      · exact ih h' hD

/-- An apex of a sawtooth is the apex of a tooth. -/
theorem IsSawtooth.apex_spec {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (h : IsSawtooth Q A B ts D) {D₀ : R3} (hD₀ : D₀ ∈ D :: ts.map Prod.fst) :
    ∃ s' t' : ℝ, 0 < cross2 (pt A B s') D₀ ∧ 0 < cross2 D₀ (pt A B t') := by
  refine h.toChain.1.apex_spec ?_
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  rcases List.mem_cons.1 hD₀ with h0 | h0
  · exact Or.inr h0
  · exact Or.inl h0

/-- A point of the line that is not the point opposite to an apex of a sawtooth. -/
theorem IsSawtooth.cross2_ne_zero {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (h : IsSawtooth Q A B ts D) {D₀ : R3} (hD₀ : D₀ ∈ D :: ts.map Prod.fst) {τ : ℝ}
    (hτ : τ ≠ opp A B D₀) : cross2 D₀ (pt A B τ) ≠ 0 := by
  obtain ⟨s', t', h₁, h₂⟩ := h.apex_spec hD₀
  exact fun h0 => hτ (eq_opp_of_cross2_eq_zero h₁ h₂ h0)

/-- An apex off the plane through the axis and the point opposite to an apex of a sawtooth. -/
theorem IsSawtooth.opp_of_cross2_ne_zero {Q : PolyLink n} {ts : List (R3 × ℝ)} {D : R3}
    (h : IsSawtooth Q A B ts D) {D₀ : R3} (hD₀ : D₀ ∈ D :: ts.map Prod.fst) {D' : R3}
    (hD' : cross2 D' (pt A B (opp A B D₀)) ≠ 0) : Opp A B D₀ D' := by
  obtain ⟨s', t', h₁, h₂⟩ := h.apex_spec hD₀
  intro τ hτ
  rw [eq_opp_of_cross2_eq_zero h₁ h₂ hτ]
  exact hD'

/-- **Refinement of sawteeth.**  Two sawteeth on the only negative edge of a link, the second
through all base points of the first, its apexes on other sides of the line than those of the
first, no further base point and no apex in a plane through the axis and the point opposite to
an apex of the first: the two sawtooth steps give related links. -/
theorem MarkovRel.refine_saw (hE : MarkovRel E) (hAB : cross2 A B < 0) {Q : PolyLink n}
    {i : Fin n} {l : List R3} (hQ : Q.Embedded) (hrot : (Q i).IsRotated (A :: B :: l))
    (hpos : ∀ e ∈ Q.edges, e ≠ (A, B) → 0 < cross2 e.1 e.2)
    {ts ts₂ : List (R3 × ℝ)} {D D₂ : R3} (hs : IsSawtooth Q A B ts D)
    (hs₂ : IsSawtooth Q A B ts₂ D₂)
    (hthru : ∀ τ ∈ ts.map Prod.snd, τ ∈ ts₂.map Prod.snd)
    (hside : ∀ D₀ ∈ D :: ts.map Prod.fst, ∀ D' ∈ D₂ :: ts₂.map Prod.fst, ¬ InHalfPlane A B D₀ D')
    (hgen : ∀ D₀ ∈ D :: ts.map Prod.fst, ∀ τ ∈ ts₂.map Prod.snd, τ ∉ ts.map Prod.snd →
      cross2 D₀ (pt A B τ) ≠ 0)
    (hopp : ∀ D₀ ∈ D :: ts.map Prod.fst, ∀ D' ∈ D₂ :: ts₂.map Prod.fst,
      cross2 D' (pt A B (opp A B D₀)) ≠ 0) :
    ERel E (Function.update Q i (A :: (sawInner A B ts D ++ B :: l)))
      (Function.update Q i (A :: (sawInner A B ts₂ D₂ ++ B :: l))) := by
  have hne : A ≠ B := hQ.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated hrot)
  obtain ⟨hF, hfF, hdF⟩ := hs.toChain
  obtain ⟨hG, hfG, hdG⟩ := hs₂.toChain
  have hrot' : (Q i).IsRotated ([] ++ pt A B 0 :: pt A B 1 :: l) := by simpa using hrot
  have hpos' : ∀ e' ∈ Q.edges, e' ≠ (pt A B 0, pt A B 1) → 0 < cross2 e'.1 e'.2 := by
    simpa using hpos
  have mem_fst : ∀ {ts : List (R3 × ℝ)} {D D₀ : R3}, D₀ ∈ (ts ++ [(D, (1 : ℝ))]).map Prod.fst →
      D₀ ∈ D :: ts.map Prod.fst := by
    intro ts D D₀ h
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ h
    · exact h ▸ List.mem_cons_self
  have key := hE.refine hAB hne (ts ++ [(D, 1)]) (ts₂ ++ [(D₂, 1)]) hQ hrot' hpos' hF (by simp)
    hfF hdF hG hfG hdG ?_ ?_ ?_ ?_
  · simpa [zig_append_last] using key
  · exact lineDisj_triSet_triSet hAB hF hG fun D₀ hD₀ D' hD' =>
      hside D₀ (mem_fst hD₀) D' (mem_fst hD')
  · intro D₀ t hmem
    rcases List.mem_append.1 hmem with h | h
    · have := hthru t (List.mem_map_of_mem (f := Prod.snd) h)
      obtain ⟨⟨D', t'⟩, h1, h2⟩ := List.mem_map.1 this
      simp only at h2
      subst h2
      exact ⟨D', List.mem_append_left _ h1⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨D₂, by simp⟩
  · intro D₀ hD₀ D' t hmem hnot
    rcases List.mem_append.1 hmem with h | h
    · refine hgen D₀ (mem_fst hD₀) t (List.mem_map_of_mem (f := Prod.snd) h) fun h' => hnot ?_
      rw [List.map_append]
      exact List.mem_append_left _ h'
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact absurd (by simp) hnot
  · intro D₀ hD₀ D' hD'
    exact hs.opp_of_cross2_ne_zero (mem_fst hD₀) (hopp D₀ (mem_fst hD₀) D' (mem_fst hD'))

/-- **Existence of sawteeth** on the edge `A B` of the link `Q`, in the form in which it is
used: there are sawteeth with prescribed base points, all further base points off a finite set,
and all apexes off finitely many open half-planes bounded by the line `A B` and off finitely
many planes through the axis. -/
def SawExists (Q : PolyLink n) (A B : R3) : Prop :=
  ∀ (pts avoid ps : List ℝ) (Ds : List R3), (∀ τ ∈ pts, τ ∈ Set.Ioo (0 : ℝ) 1) →
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A B ts D ∧
      (∀ τ ∈ pts, τ ∈ ts.map Prod.snd) ∧
      (∀ τ ∈ ts.map Prod.snd, τ ∉ pts → τ ∉ avoid) ∧
      ∀ D' ∈ D :: ts.map Prod.fst, (∀ D₀ ∈ Ds, ¬ InHalfPlane A B D₀ D') ∧
        ∀ τ ∈ ps, cross2 D' (AffineMap.lineMap A B τ) ≠ 0

/-- **Two sawteeth in general position to each other.**  Two sawteeth on the only negative edge
of a link, no base point of one of them opposite to an apex of the other: the two sawtooth steps
give related links.  (Both are refined by a third sawtooth through all their base points.) -/
theorem MarkovRel.of_sawtooth_of_cross2_ne_zero (hE : MarkovRel E) (hAB : cross2 A B < 0)
    {Q : PolyLink n} {i : Fin n} {l : List R3} (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l))
    (hpos : ∀ e ∈ Q.edges, e ≠ (A, B) → 0 < cross2 e.1 e.2) (hex : SawExists Q A B)
    {ts ts₁ : List (R3 × ℝ)} {D D₁ : R3} (hs : IsSawtooth Q A B ts D)
    (hs₁ : IsSawtooth Q A B ts₁ D₁)
    (h₁ : ∀ D₀ ∈ D :: ts.map Prod.fst, ∀ τ ∈ ts₁.map Prod.snd, cross2 D₀ (pt A B τ) ≠ 0)
    (h₂ : ∀ D₀ ∈ D₁ :: ts₁.map Prod.fst, ∀ τ ∈ ts.map Prod.snd, cross2 D₀ (pt A B τ) ≠ 0) :
    ERel E (Function.update Q i (A :: (sawInner A B ts D ++ B :: l)))
      (Function.update Q i (A :: (sawInner A B ts₁ D₁ ++ B :: l))) := by
  obtain ⟨Ds, hDs⟩ : ∃ Ds : List R3, Ds = (D :: ts.map Prod.fst) ++ (D₁ :: ts₁.map Prod.fst) :=
    ⟨_, rfl⟩
  have hmemL : ∀ D₀ ∈ D :: ts.map Prod.fst, D₀ ∈ Ds := fun D₀ h => by
    rw [hDs]; exact List.mem_append_left _ h
  have hmemR : ∀ D₀ ∈ D₁ :: ts₁.map Prod.fst, D₀ ∈ Ds := fun D₀ h => by
    rw [hDs]; exact List.mem_append_right _ h
  have hpts : ∀ τ ∈ ts.map Prod.snd ++ ts₁.map Prod.snd, τ ∈ Set.Ioo (0 : ℝ) 1 := by
    intro τ hτ
    rcases List.mem_append.1 hτ with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact hs.mem_Ioo p hp
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact hs₁.mem_Ioo p hp
  obtain ⟨ts₂, D₂, hs₂, hthru, hav, hap⟩ :=
    hex (ts.map Prod.snd ++ ts₁.map Prod.snd) (Ds.map (opp A B)) (Ds.map (opp A B)) Ds hpts
  have r1 := hE.refine_saw hAB hQ hrot hpos hs hs₂
    (fun τ hτ => hthru τ (List.mem_append_left _ hτ))
    (fun D₀ hD₀ D' hD' => (hap D' hD').1 D₀ (hmemL D₀ hD₀))
    (fun D₀ hD₀ τ hτ hnot => by
      by_cases hτ₁ : τ ∈ ts₁.map Prod.snd
      · exact h₁ D₀ hD₀ τ hτ₁
      · refine hs.cross2_ne_zero hD₀ fun h0 => hav τ hτ ?_ ?_
        · rw [List.mem_append]
          exact fun h => h.elim hnot hτ₁
        · rw [h0]
          exact List.mem_map_of_mem (hmemL D₀ hD₀))
    (fun D₀ hD₀ D' hD' => by
      rw [← lineMap_eq_pt]
      exact (hap D' hD').2 _ (List.mem_map_of_mem (hmemL D₀ hD₀)))
  have r2 := hE.refine_saw hAB hQ hrot hpos hs₁ hs₂
    (fun τ hτ => hthru τ (List.mem_append_right _ hτ))
    (fun D₀ hD₀ D' hD' => (hap D' hD').1 D₀ (hmemR D₀ hD₀))
    (fun D₀ hD₀ τ hτ hnot => by
      by_cases hτ₁ : τ ∈ ts.map Prod.snd
      · exact h₂ D₀ hD₀ τ hτ₁
      · refine hs₁.cross2_ne_zero hD₀ fun h0 => hav τ hτ ?_ ?_
        · rw [List.mem_append]
          exact fun h => h.elim hτ₁ hnot
        · rw [h0]
          exact List.mem_map_of_mem (hmemR D₀ hD₀))
    (fun D₀ hD₀ D' hD' => by
      rw [← lineMap_eq_pt]
      exact (hap D' hD').2 _ (List.mem_map_of_mem (hmemR D₀ hD₀)))
  exact r1.trans hE (r2.symm hE)

/-- Two rotations of a list without repetitions that start with the same element are equal. -/
theorem eq_of_isRotated_cons {α : Type*} {a : α} {l l' : List α} (hnd : (a :: l).Nodup)
    (h : (a :: l).IsRotated (a :: l')) : l = l' := by
  obtain ⟨k, hk⟩ := h
  have hlen : 0 < (a :: l).length := by simp
  have hm : k % (a :: l).length < (a :: l).length := Nat.mod_lt _ hlen
  rw [← List.rotate_mod] at hk
  have h1 : ((a :: l).rotate (k % (a :: l).length)).head? = (a :: l)[k % (a :: l).length]? :=
    List.head?_rotate hm
  rw [hk, List.head?_cons, List.getElem?_eq_getElem hm] at h1
  have h2 : (a :: l)[k % (a :: l).length] = (a :: l)[0] := by
    rw [← Option.some.inj h1]; rfl
  have h3 : k % (a :: l).length = 0 := (hnd.getElem_inj_iff).1 h2
  rw [h3, List.rotate_zero] at hk
  exact List.tail_eq_of_cons_eq hk

/-- Sawteeth exist on the negative edges of a link none of whose edges lies in a plane through
the axis. -/
theorem sawExists {Q : PolyLink n} (hg : Q.AxisGeneric) (hAB : cross2 A B < 0) :
    SawExists Q A B := by
  classical
  intro pts avoid ps Ds hpts
  obtain ⟨ts, D, h1, h2, h3, h4⟩ := exists_isSawtooth (Q := Q) hAB (fun e he _ _ => hg e he)
    pts.toFinset avoid.toFinset ps.toFinset (by simpa using hpts) Ds.toFinset isClosed_empty
    (by simp)
  refine ⟨ts, D, h1, by simpa using h2, by simpa using h3, fun D' hD' => ?_⟩
  obtain ⟨h5, h6, -⟩ := h4 D' hD'
  exact ⟨fun D₀ hD₀ => h5 D₀ (by simpa using hD₀), fun τ hτ => h6 τ (by simpa using hτ)⟩

/-- **Two sawtooth steps on the only negative edge.**  Let `Q` be an embedded link none of whose
edges lies in a plane through the axis.  Two sawtooth steps on `Q` with positive results give
related links: the results of all resolutions of a link with one negative edge are related. -/
theorem MarkovRel.of_sawStep (hE : MarkovRel E) {Q R R' : PolyLink n} (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) (h : Q.SawStep R) (h' : Q.SawStep R') (hR : R.Positive)
    (hR' : R'.Positive) : E R R' := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := h
  obtain ⟨i', A', B', l', ts', D', hrot', hAB', hs', rfl⟩ := h'
  -- the other edges of `Q` are positive
  have hpos : ∀ e ∈ Q.edges, e ≠ (A, B) → 0 < cross2 e.1 e.2 := by
    intro e he hne
    apply hR
    rw [hs.edges_update hQ hrot hAB]
    exact Or.inr ⟨he, hne⟩
  have hpos' : ∀ e ∈ Q.edges, e ≠ (A', B') → 0 < cross2 e.1 e.2 := by
    intro e he hne
    apply hR'
    rw [hs'.edges_update hQ hrot' hAB']
    exact Or.inr ⟨he, hne⟩
  -- so both steps are on the same edge
  have heq : (A, B) = (A', B') := by
    by_contra hne
    have := hpos' (A, B) (mem_edges_of_isRotated hrot) hne
    simp only at this
    linarith
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ heq
  have hii' : i = i' := by
    by_contra hne
    exact hQ.disjoint i i' hne A (hrot.mem_iff.2 (by simp)) (hrot'.mem_iff.2 (by simp))
  subst hii'
  have hll' : l = l' := by
    have hnd : (A :: B :: l).Nodup := hrot.nodup_iff.1 (hQ.nodup i)
    have := eq_of_isRotated_cons hnd (hrot.symm.trans hrot')
    exact List.tail_eq_of_cons_eq this
  subst hll'
  have hex : SawExists Q A B := sawExists hg hAB
  -- a third sawtooth in general position to both
  obtain ⟨ts₁, D₁, hs₁, -, hav, hap⟩ := hex []
    (((D :: ts.map Prod.fst) ++ (D' :: ts'.map Prod.fst)).map (opp A B))
    (ts.map Prod.snd ++ ts'.map Prod.snd) [] (by simp)
  have r1 := hE.of_sawtooth_of_cross2_ne_zero hAB hQ hrot hpos hex hs hs₁
    (fun D₀ hD₀ τ hτ => hs.cross2_ne_zero hD₀ fun h0 => hav τ hτ (by simp) (by
      rw [h0]
      exact List.mem_map_of_mem (List.mem_append_left _ hD₀)))
    (fun D₀ hD₀ τ hτ => by
      rw [← lineMap_eq_pt]
      exact (hap D₀ hD₀).2 τ (List.mem_append_left _ hτ))
  have r2 := hE.of_sawtooth_of_cross2_ne_zero hAB hQ hrot hpos hex hs' hs₁
    (fun D₀ hD₀ τ hτ => hs'.cross2_ne_zero hD₀ fun h0 => hav τ hτ (by simp) (by
      rw [h0]
      exact List.mem_map_of_mem (List.mem_append_right _ hD₀)))
    (fun D₀ hD₀ τ hτ => by
      rw [← lineMap_eq_pt]
      exact (hap D₀ hD₀).2 τ (List.mem_append_right _ hτ))
  exact (r1.trans hE (r2.symm hE)).2.2.2.2

end Top

end PolyLink
