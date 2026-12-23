/-
Markov's theorem for polygonal links: the normal form of a stabilisation and its two triangles.
-/
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.PLMarkov.OneEdge

/-!
# The normal form of a stabilisation

A stabilisation of a positive embedded polygonal link `P` is a triangle move `P → P₁` followed by
a tooth `P₁ → P₂` with a positive result (the field `stab` of `PolyLink.MarkovRel`).

* `PolyLink.exists_stab_normalForm`: the triangle move replaces an edge `A B` by `A C`, `C B`;
  exactly one of the two new edges is negative, and the tooth is on it: the result is
  `… A C D B …` (tooth on `C B`) or `… A D C B …` (tooth on `A C`).
* `PolyLink.mem_segment_of_mem_triangle_of_mem_tooth_right`: with the tooth on `C B`, the
  triangle of the move and the triangle of the tooth meet only in their common edge.  (The
  stabilisations with the tooth on `A C` are mirror images of these, see
  `Canon/Lemmas/PLMarkov/Mirror.lean`.)
* `PolyLink.mem_edges_stab_right`: the edges of the result.
* `PolyLink.mem_of_mem_triangle_of_mem_carrier_stab_right`: the triangle of the move meets the
  result only in the new edge that stays and in the far end point of the other.
* `PolyLink.mem_of_mem_tooth_of_mem_carrier_stab_right`: the triangle of the tooth meets the
  result only in the two upper edges of the tooth.
* `PolyLink.exists_axisPt_tooth`: the axis pierces the triangle of a tooth;
  `PolyLink.notMem_of_mem_triangle_of_pos_weights`: from the point where it does, every point of
  the triangle is seen without a point of the link in between.
* `PolyLink.false_of_isStrands_visible_stab_right`,
  `PolyLink.eq_or_eq_of_isStrands_tether_stab_right`: the same facts for the strands
  (`Braid.IsStrands`) of the result of a stabilisation with the tooth on `C B`.
-/

namespace PolyLink

variable {n : ℕ}

/-- **The normal form of a stabilisation.**  A triangle move on a positive embedded link followed
by a tooth with a positive result: the triangle move replaces an edge `A B` by `A C`, `C B`, and
the tooth replaces either the edge `C B` or the edge `A C`, which is the only negative edge in
between. -/
theorem exists_stab_normalForm {P P₁ P₂ : PolyLink n} (hP : P.Embedded) (hpos : P.Positive)
    (h₁ : P.TriMove P₁) (h₂ : P₁.Tooth P₂) (hpos₂ : P₂.Positive) :
    ∃ (i : Fin n) (A B C D : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧ 0 < cross2 A B ∧
      (∀ t : ℝ, C ≠ A + t • (B - A)) ∧
      (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
      P₁ = Function.update P i (A :: C :: B :: l) ∧ P₁.Embedded ∧ P₂.Embedded ∧
      ((0 < cross2 A C ∧ cross2 C B < 0 ∧ 0 < cross2 C D ∧ 0 < cross2 D B ∧
          (∀ x ∈ triangle C B D, x ∈ P₁.carrier → x ∈ segment ℝ C B) ∧
          P₂.Rot (Function.update P i (A :: C :: D :: B :: l))) ∨
        (cross2 A C < 0 ∧ 0 < cross2 C B ∧ 0 < cross2 A D ∧ 0 < cross2 D C ∧
          (∀ x ∈ triangle A C D, x ∈ P₁.carrier → x ∈ segment ℝ A C) ∧
          P₂ = Function.update P i (A :: D :: C :: B :: l))) := by
  obtain ⟨i, A, B, C, l, hrot, hC, hfree, rfl⟩ := h₁
  obtain ⟨i', A', B', D, l', hrot', hA'B', hA'D, hDB', hfree', rfl⟩ := h₂
  have hP₁ : Embedded (Function.update P i (A :: C :: B :: l)) :=
    hP.insert_of_triangle hrot hC hfree
  have hAB : 0 < cross2 A B := hpos (A, B) (mem_edges_of_isRotated hrot)
  have hP₂ : Embedded (Function.update (Function.update P i (A :: C :: B :: l)) i'
      (A' :: D :: B' :: l')) :=
    hP₁.insert_of_triangle hrot' (ne_line_of_cross2 hA'B'.le hA'D hDB') hfree'
  have hAC : A ≠ C := fun h => hC 0 (by simp [h])
  have hP₁i : Function.update P i (A :: C :: B :: l) i = A :: C :: B :: l :=
    Function.update_self ..
  have hnd : (A :: C :: B :: l).Nodup := hP₁i ▸ hP₁.nodup i
  -- the edges of `P₁` other than `A' B'` are positive
  have hpos₁ : ∀ e ∈ edges (Function.update P i (A :: C :: B :: l)), e ≠ (A', B') →
      0 < cross2 e.1 e.2 := fun e he hne =>
    hpos₂ e ((mem_edges_insert hP₁ hrot' D).2 (Or.inr (Or.inr ⟨he, hne⟩)))
  have hmem : (A', B') ∈ edges (Function.update P i (A :: C :: B :: l)) :=
    mem_edges_of_isRotated hrot'
  have hACmem : (A, C) ∈ edges (Function.update P i (A :: C :: B :: l)) :=
    (mem_edges_insert hP hrot C).2 (Or.inl rfl)
  have hCBmem : (C, B) ∈ edges (Function.update P i (A :: C :: B :: l)) :=
    (mem_edges_insert hP hrot C).2 (Or.inr (Or.inl rfl))
  refine ⟨i, A, B, C, D, l, hrot, hAB, hC, hfree, rfl, hP₁, hP₂, ?_⟩
  rcases (mem_edges_insert hP hrot C).1 hmem with h | h | ⟨h, -⟩
  · -- the tooth is on `A C`
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    have hii' : i' = i := by
      by_contra hne
      refine hP₁.disjoint i' i hne A' (hrot'.mem_iff.2 (by simp)) ?_
      rw [hP₁i]
      simp
    subst hii'
    have hl' : l' = B :: l := by
      rw [hP₁i] at hrot'
      exact (List.tail_eq_of_cons_eq (eq_of_isRotated_cons hnd hrot')).symm
    subst hl'
    refine Or.inr ⟨hA'B', hpos₁ (B', B) hCBmem fun h => hAC (congrArg Prod.fst h).symm, hA'D, hDB',
      hfree', ?_⟩
    rw [Function.update_idem]
  · -- the tooth is on `C B`
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    have hii' : i' = i := by
      by_contra hne
      refine hP₁.disjoint i' i hne A' (hrot'.mem_iff.2 (by simp)) ?_
      rw [hP₁i]
      simp
    subst hii'
    have hl' : l' = l ++ [A] := by
      rw [hP₁i] at hrot'
      have h1 : (A' :: B' :: (l ++ [A])).IsRotated (A' :: B' :: l') :=
        (List.isRotated_concat A (A' :: B' :: l)).trans hrot'
      have hnd' : (A' :: B' :: (l ++ [A])).Nodup :=
        (List.isRotated_concat A (A' :: B' :: l)).symm.nodup_iff.1 hnd
      exact (List.tail_eq_of_cons_eq (eq_of_isRotated_cons hnd' h1)).symm
    subst hl'
    refine Or.inl ⟨hpos₁ (A, A') hACmem fun h => hAC (congrArg Prod.fst h), hA'B', hA'D, hDB',
      hfree', ?_⟩
    rw [Function.update_idem]
    exact rot_update P _ (List.isRotated_concat A (A' :: D :: B' :: l))
  · exact absurd (hpos _ h) (not_lt.2 hA'B'.le)

/-! ### The triangles of a stabilisation -/

/-- The triangle `A B C` is the triangle `C B A`. -/
theorem mem_triangle_swap₁₃ {A B C x : R3} (h : x ∈ triangle A B C) : x ∈ triangle C B A := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := h
  exact ⟨c, b, a, hc, hb, ha, by linarith, by abel⟩

/-- The triangle `A B C` is the triangle `B A C`. -/
theorem mem_triangle_swap₁₂ {A B C x : R3} (h : x ∈ triangle A B C) : x ∈ triangle B A C := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := h
  exact ⟨b, a, c, hb, ha, hc, by linarith, by abel⟩

/-- **The cone at the start of a base.**  A point `V` in the open half-plane of `D` bounded by
the line `X Y`, where `V` and `Y` lie on the same side of `X` about the axis and `D` on the other
side: the segment from `X` to `V` starts inside the triangle `X Y D`. -/
theorem exists_mem_triangle_of_inHalfPlane {X Y D V : R3} (hXV : 0 < cross2 X V * cross2 X Y)
    (hXD : cross2 X D * cross2 X Y < 0) (h : InHalfPlane X Y D V) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ X + ε • (V - X) ∈ triangle X Y D := by
  obtain ⟨a, b, hb, h⟩ := h
  have hV : V = X + (a • (Y - X) + b • (D - X)) := by rw [← h]; abel
  have hcr : cross2 X V = a * cross2 X Y + b * cross2 X D := by
    rw [hV]
    simp only [cross2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have ha : 0 < a := by
    have h1 : 0 < a * cross2 X Y ^ 2 + b * (cross2 X D * cross2 X Y) := by
      rw [hcr] at hXV
      nlinarith
    have h2 : b * (cross2 X D * cross2 X Y) < 0 := mul_neg_of_pos_of_neg hb hXD
    have h3 : 0 < a * cross2 X Y ^ 2 := by linarith
    by_contra hneg
    have : a * cross2 X Y ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hpos : 0 < 1 + a + b := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε * (1 + a + b) = 1 := ⟨1 / (1 + a + b), by field_simp⟩
  have hε0 : 0 < ε := by
    by_contra hneg
    have : ε * (1 + a + b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hpos.le
    linarith
  refine ⟨ε, hε0, by nlinarith, 1 - ε * a - ε * b, ε * a, ε * b, by nlinarith, by positivity,
    by positivity, by ring, ?_⟩
  rw [h]
  module

/-- A point off the line `A B` and the points `A ≠ B`: then `A` is off the line `C B`. -/
theorem ne_line_left_of_ne_line {A B C : R3} (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) :
    ∀ t : ℝ, A ≠ C + t • (B - C) := by
  intro t h
  by_cases ht : t = 1
  · subst ht
    apply hAB
    rw [h]
    module
  · apply hC (-t / (1 - t))
    have h1 : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    have : (1 - t) • C = (1 - t) • (A + (-t / (1 - t)) • (B - A)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h1]
      have : (1 - t) • C = (C + t • (B - C)) - t • B := by module
      rw [this, ← h]
      module
    exact smul_right_injective _ h1 this

/-- A point off the line `X Y` is off the same line with the other direction. -/
theorem ne_line_swap {X Y D : R3} (hD : ∀ t : ℝ, D ≠ X + t • (Y - X)) :
    ∀ t : ℝ, D ≠ Y + t • (X - Y) := by
  intro t h
  apply hD (1 - t)
  rw [h]
  module

/-- Two segments from one point, the second to a point off the line of the first, meet only in
this point. -/
theorem eq_of_mem_segment_of_mem_segment {X Y D x : R3} (hXY : X ≠ Y)
    (hD : ∀ t : ℝ, D ≠ X + t • (Y - X)) (h₁ : x ∈ segment ℝ X D) (h₂ : x ∈ segment ℝ X Y) :
    x = X := by
  obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 h₁
  obtain ⟨r', -, -, hr'⟩ := mem_segment_iff.1 h₂
  have key : r • (D - X) + (-r') • (Y - X) = 0 := by
    have : r • (D - X) + (-r') • (Y - X) = (X + r • (D - X)) - (X + r' • (Y - X)) := by module
    rw [this, ← hr, ← hr', sub_self]
  have hr0 := (eq_zero_of_off_line hXY hD key).1
  rw [hr, hr0, zero_smul, add_zero]

section Stab

variable {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}

/-- **The move triangle and the tooth on `C B`.**  After a triangle move that replaces the edge
`A B` of an embedded link by a positive edge `A C` and a negative edge `C B`, the triangle of a
tooth on `C B` meets the triangle of the move only in points of the edge `C B`: the segment from
`C` to `A` would otherwise start inside the triangle of the tooth. -/
theorem mem_segment_of_mem_triangle_of_mem_tooth_right (hP : P.Embedded)
    (hrot : (P i).IsRotated (A :: B :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    {x : R3} (hx : x ∈ triangle A B C) (hx' : x ∈ triangle C B D) : x ∈ segment ℝ C B := by
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated hrot)
  have hAoff : ∀ t : ℝ, A ≠ C + t • (B - C) := ne_line_left_of_ne_line hAB hC
  have hDoff : ∀ t : ℝ, D ≠ C + t • (B - C) := ne_line_of_cross2 hCB.le hCD hDB
  have hside : ¬ InHalfPlane C B A D := by
    intro h
    have h1 : 0 < cross2 C A * cross2 C B := by
      rw [cross2_antisymm A C]
      nlinarith
    obtain ⟨ε, hε0, hε1, hz⟩ := exists_mem_triangle_of_inHalfPlane h1
      (mul_neg_of_pos_of_neg hCD hCB) (inHalfPlane_symm h)
    have hzc : C + ε • (A - C) ∈ carrier (Function.update P i (A :: C :: B :: l)) := by
      refine segment_subset_carrier (e := (A, C))
        ((mem_edges_insert hP hrot C).2 (Or.inl rfl)) ?_
      rw [segment_symm]
      exact mem_segment_iff.2 ⟨ε, hε0.le, hε1, rfl⟩
    obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 (hT _ hz hzc)
    apply hAoff (r / ε)
    have : ε • A = ε • (C + (r / ε) • (B - C)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hε0.ne']
      have : ε • A = (C + ε • (A - C)) - C + ε • C := by module
      rw [this, hr]
      module
    exact smul_right_injective _ hε0.ne' this
  exact (mem_segment_of_mem_triangle_of_not_inHalfPlane hAoff hDoff hside ⟨0, by simp⟩
    ⟨1, by simp⟩ ⟨0, by simp⟩ ⟨1, by simp⟩ (mem_triangle_swap₁₃ hx) hx').1

/-- The edges of the link after a triangle move on `A B` and a tooth on the new edge `C B`. -/
theorem mem_edges_stab_right (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) {e : R3 × R3} :
    e ∈ edges (Function.update P i (A :: C :: D :: B :: l)) ↔
      e = (A, C) ∨ e = (C, D) ∨ e = (D, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
  have hP₁ : Embedded (Function.update P i (A :: C :: B :: l)) :=
    hP.insert_of_triangle hrot hC hfree
  have hAC : A ≠ C := fun h => hC 0 (by simp [h])
  have hrot₁ : (Function.update P i (A :: C :: B :: l) i).IsRotated ([A] ++ C :: B :: l) := by
    rw [Function.update_self]
    rfl
  have h := mem_edges_insert_mid hP₁ hrot₁ D (e := e)
  rw [Function.update_idem] at h
  have h' : e ∈ edges (Function.update P i (A :: C :: D :: B :: l)) ↔
      e = (C, D) ∨ e = (D, B) ∨ e ∈ edges (Function.update P i (A :: C :: B :: l)) ∧ e ≠ (C, B) :=
    h
  rw [h', mem_edges_insert hP hrot C]
  constructor
  · rintro (h | h | ⟨h | h | h, h'⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact absurd h h'
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · refine Or.inr (Or.inr ⟨Or.inl h, ?_⟩)
      rw [h]
      exact fun h => hAC (congrArg Prod.fst h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨Or.inr (Or.inr h), ?_⟩)
      rintro rfl
      obtain ⟨t, -, -, ht⟩ := mem_segment_iff.1
        (hfree C (apex_mem_triangle A B C) (left_mem_carrier h.1))
      exact hC t ht

/-- **The move triangle after a stabilisation with the tooth on `C B`**: it meets the link only
in the edge `A C` and in the vertex `B`. -/
theorem mem_of_mem_triangle_of_mem_carrier_stab_right (hP : P.Embedded)
    (hrot : (P i).IsRotated (A :: B :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    {x : R3} (hx : x ∈ triangle A B C)
    (hxc : x ∈ carrier (Function.update P i (A :: C :: D :: B :: l))) :
    x ∈ segment ℝ A C ∨ x = B := by
  have hCBne : C ≠ B := fun h => by rw [h, cross2_self] at hCB; exact lt_irrefl _ hCB
  have hDoff : ∀ t : ℝ, D ≠ C + t • (B - C) := ne_line_of_cross2 hCB.le hCD hDB
  obtain ⟨e, he, hxe⟩ := hxc
  rcases (mem_edges_stab_right hP hrot hC hfree).1 he with rfl | rfl | rfl | ⟨he', hne⟩
  · exact Or.inl hxe
  · have h1 := mem_segment_of_mem_triangle_of_mem_tooth_right hP hrot hC hAC hCB hCD hDB hT hx
      (segment_left_subset_triangle C B D hxe)
    rw [eq_of_mem_segment_of_mem_segment hCBne hDoff hxe h1]
    exact Or.inl (right_mem_segment ℝ A C)
  · have h1 := mem_segment_of_mem_triangle_of_mem_tooth_right hP hrot hC hAC hCB hCD hDB hT hx
      (segment_right_subset_triangle C B D hxe)
    refine Or.inr (eq_of_mem_segment_of_mem_segment hCBne.symm (ne_line_swap hDoff) ?_ ?_)
    · rw [segment_symm]; exact hxe
    · rw [segment_symm]; exact h1
  · have h1 := hfree x hx ⟨e, he', hxe⟩
    rcases (hP.inter e he' (A, B) (mem_edges_of_isRotated hrot) hne x hxe h1).2 with h2 | h2
    · exact Or.inl (h2 ▸ left_mem_segment ℝ A C)
    · exact Or.inr h2

/-- **The tooth triangle after a stabilisation with the tooth on `C B`**: it meets the link only
in its two upper edges. -/
theorem mem_of_mem_tooth_of_mem_carrier_stab_right (hP : P.Embedded)
    (hrot : (P i).IsRotated (A :: B :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    {x : R3} (hx : x ∈ triangle C B D)
    (hxc : x ∈ carrier (Function.update P i (A :: C :: D :: B :: l))) :
    x ∈ segment ℝ C D ∨ x ∈ segment ℝ D B := by
  have hP₁ : Embedded (Function.update P i (A :: C :: B :: l)) :=
    hP.insert_of_triangle hrot hC hfree
  have hCB₁ : (C, B) ∈ edges (Function.update P i (A :: C :: B :: l)) :=
    (mem_edges_insert hP hrot C).2 (Or.inr (Or.inl rfl))
  have hAC : A ≠ C := fun h => hC 0 (by simp [h])
  have key : ∀ e ∈ edges (Function.update P i (A :: C :: B :: l)), e ≠ (C, B) →
      x ∈ segment ℝ e.1 e.2 → x ∈ segment ℝ C D ∨ x ∈ segment ℝ D B := by
    intro e he hne hxe
    have h1 := hT x hx ⟨e, he, hxe⟩
    rcases (hP₁.inter e he (C, B) hCB₁ hne x hxe h1).2 with h2 | h2
    · exact Or.inl (h2 ▸ left_mem_segment ℝ C D)
    · exact Or.inr (h2 ▸ right_mem_segment ℝ D B)
  obtain ⟨e, he, hxe⟩ := hxc
  rcases (mem_edges_stab_right hP hrot hC hfree).1 he with rfl | rfl | rfl | ⟨he', hne⟩
  · exact key (A, C) ((mem_edges_insert hP hrot C).2 (Or.inl rfl))
      (fun h => hAC (congrArg Prod.fst h)) hxe
  · exact Or.inl hxe
  · exact Or.inr hxe
  · refine key e ((mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨he', hne⟩))) ?_ hxe
    rintro rfl
    obtain ⟨t, -, -, ht⟩ := mem_segment_iff.1
      (hfree C (apex_mem_triangle A B C) (left_mem_carrier he'))
    exact hC t ht

end Stab

section Geometry

open Braid

/-! ### Seeing a tooth from its axis point -/

/-- **The axis pierces a tooth.**  A point of the axis lies in the interior of the triangle of
a tooth: it is a combination of the three corners with positive weights. -/
theorem exists_axisPt_eq_of_tooth {X Y D : R3} (hXY : cross2 X Y < 0) (hXD : 0 < cross2 X D)
    (hDY : 0 < cross2 D Y) :
    ∃ q a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ axisPt q = a • X + b • Y + c • D := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = cross2 D Y + cross2 X D - cross2 X Y := ⟨_, rfl⟩
  have hSpos : 0 < S := by linarith
  refine ⟨(cross2 D Y / S) * X 2 + (cross2 X D / S) * Y 2 + (-cross2 X Y / S) * D 2,
    cross2 D Y / S, cross2 X D / S, -cross2 X Y / S, by positivity, by positivity,
    div_pos (by linarith) hSpos, ?_, ?_⟩
  · field_simp
    linarith
  · ext i
    fin_cases i
    · simp only [axisPt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
      simp only [cross2]
      field_simp
      ring
    · simp only [axisPt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
      simp only [cross2]
      field_simp
      ring
    · simp [axisPt]

/-- A point of a triangle with positive weights at the first two corners lies on neither of the
two edges at the third corner. -/
theorem notMem_segment_of_pos_weights {X Y D : R3} (hXY : X ≠ Y)
    (hD : ∀ t : ℝ, D ≠ X + t • (Y - X)) {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsum : α + β + γ = 1) :
    α • X + β • Y + γ • D ∉ segment ℝ X D ∧ α • X + β • Y + γ • D ∉ segment ℝ D Y := by
  have hα1 : α = 1 - β - γ := by linarith
  constructor
  · intro h
    obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 h
    have key : (γ - r) • (D - X) + β • (Y - X) = 0 := by
      have : (γ - r) • (D - X) + β • (Y - X) = (α • X + β • Y + γ • D) - (X + r • (D - X)) := by
        subst hα1
        module
      rw [this, ← hr, sub_self]
    exact hβ.ne' (eq_zero_of_off_line hXY hD key).2
  · intro h
    obtain ⟨r, -, -, hr⟩ := mem_segment_iff.1 h
    have key : (γ - (1 - r)) • (D - X) + (β - r) • (Y - X) = 0 := by
      have : (γ - (1 - r)) • (D - X) + (β - r) • (Y - X) =
          (α • X + β • Y + γ • D) - (D + r • (Y - D)) := by
        subst hα1
        module
      rw [this, ← hr, sub_self]
    obtain ⟨h1, h2⟩ := eq_zero_of_off_line hXY hD key
    linarith

/-- **Seeing a tooth from a point inside.**  Let the triangle `X Y D` meet a set `K` only in
points of its edges `X D` and `D Y`, and let `Q₀` be a point of the triangle with positive
weights at the three corners.  Then no point of `K` lies on a segment from `Q₀` to a point `y` of
the triangle, except perhaps `y` itself. -/
theorem notMem_of_mem_triangle_of_pos_weights {X Y D Q₀ : R3} {K : Set R3} (hXY : X ≠ Y)
    (hD : ∀ t : ℝ, D ≠ X + t • (Y - X))
    (hK : ∀ x ∈ triangle X Y D, x ∈ K → x ∈ segment ℝ X D ∨ x ∈ segment ℝ D Y)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hQ : Q₀ = a • X + b • Y + c • D) {y : R3} (hy : y ∈ triangle X Y D) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) : Q₀ + s • (y - Q₀) ∉ K := by
  obtain ⟨a', b', c', ha', hb', hc', hsum', rfl⟩ := hy
  have hx : Q₀ + s • (a' • X + b' • Y + c' • D - Q₀) =
      ((1 - s) * a + s * a') • X + ((1 - s) * b + s * b') • Y + ((1 - s) * c + s * c') • D := by
    rw [hQ]
    module
  have h1s : 0 < 1 - s := by linarith
  have hα : 0 < (1 - s) * a + s * a' := by
    have := mul_pos h1s ha
    have := mul_nonneg hs0 ha'
    linarith
  have hβ : 0 < (1 - s) * b + s * b' := by
    have := mul_pos h1s hb
    have := mul_nonneg hs0 hb'
    linarith
  have hγ : 0 ≤ (1 - s) * c + s * c' := by
    have := mul_pos h1s hc
    have := mul_nonneg hs0 hc'
    linarith
  have hsum : (1 - s) * a + s * a' + ((1 - s) * b + s * b') + ((1 - s) * c + s * c') = 1 := by
    have e : (1 - s) * a + s * a' + ((1 - s) * b + s * b') + ((1 - s) * c + s * c') =
        (1 - s) * (a + b + c) + s * (a' + b' + c') := by ring
    rw [e, habc, hsum']
    ring
  rw [hx]
  intro hmem
  have hnot := notMem_segment_of_pos_weights hXY hD hα hβ hsum
  rcases hK _ ⟨_, _, _, hα.le, hβ.le, hγ, hsum, rfl⟩ hmem with h | h
  · exact hnot.1 h
  · exact hnot.2 h

/-! ### Cylindrical coordinates -/

/-- A point on the segment from a point of the axis to a point of a half-plane through the
axis, in cylindrical coordinates. -/
theorem axisPt_add_smul_cyl (q c ρ ζ θ : ℝ) :
    axisPt q + c • (ClosedBraid.cyl (ρ, ζ) θ - axisPt q) =
      ClosedBraid.cyl (c * ρ, q + c * (ζ - q)) θ := by
  refine ext3 ?_ ?_ ?_
  · simp [ClosedBraid.cyl, axisPt]
    ring
  · simp [ClosedBraid.cyl, axisPt]
    ring
  · simp [ClosedBraid.cyl, axisPt]

/-- A point on the segment between two points of a half-plane through the axis, in cylindrical
coordinates. -/
theorem cyl_add_smul_cyl (c ρ₁ ζ₁ ρ₂ ζ₂ θ : ℝ) :
    ClosedBraid.cyl (ρ₁, ζ₁) θ + c • (ClosedBraid.cyl (ρ₂, ζ₂) θ - ClosedBraid.cyl (ρ₁, ζ₁) θ) =
      ClosedBraid.cyl ((1 - c) * ρ₁ + c * ρ₂, (1 - c) * ζ₁ + c * ζ₂) θ := by
  refine ext3 ?_ ?_ ?_
  · simp [ClosedBraid.cyl]
    ring
  · simp [ClosedBraid.cyl]
    ring
  · simp [ClosedBraid.cyl]
    ring

/-! ### The strands of the result of a stabilisation -/

/-- **The axis pierces a tooth**, in the coordinates of the plane of the tooth. -/
theorem exists_axisPt_tooth {C B D : R3} (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D)
    (hDB : 0 < cross2 D B) :
    ∃ q β γ : ℝ, 0 < β ∧ 0 < γ ∧ β + γ < 1 ∧ axisPt q = C + β • (B - C) + γ • (D - C) := by
  obtain ⟨q, a, b, c, ha, hb, hc, hsum, h⟩ := exists_axisPt_eq_of_tooth hCB hCD hDB
  refine ⟨q, b, c, hb, hc, by linarith, ?_⟩
  rw [h]
  have : a = 1 - b - c := by linarith
  subst this
  module

section Strands

variable {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3} {m : ℕ}
  {r z : Fin (m + 1) → ℝ → ℝ}

/-- **Seeing the tooth from its axis point**, for the strands of the result of a stabilisation
with the tooth on `C B`: no strand passes strictly between the axis point of the tooth and a
point of an edge of the triangle of the tooth in the same half-plane. -/
theorem false_of_isStrands_visible_stab_right (hP : P.Embedded)
    (hrot : (P i).IsRotated (A :: B :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    (hS : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r z)
    {q β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hβγ : β + γ < 1)
    (hq : axisPt q = C + β • (B - C) + γ • (D - C)) {ρ ζ θ : ℝ}
    (hy : ClosedBraid.cyl (ρ, ζ) θ ∈ segment ℝ C D ∪ segment ℝ D B ∪ segment ℝ C B)
    (b : Fin (m + 1)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hr : r b θ = c * ρ)
    (hz : z b θ - q = c * (ζ - q)) : False := by
  have hCBne : C ≠ B := fun h => by rw [h, cross2_self] at hCB; exact lt_irrefl _ hCB
  have hDoff : ∀ t : ℝ, D ≠ C + t • (B - C) := ne_line_of_cross2 hCB.le hCD hDB
  have hyT : ClosedBraid.cyl (ρ, ζ) θ ∈ triangle C B D := by
    rcases hy with (hy | hy) | hy
    · exact segment_left_subset_triangle C B D hy
    · exact segment_right_subset_triangle C B D hy
    · exact segment_subset_triangle C B D hy
  have hq' : axisPt q = (1 - β - γ) • C + β • B + γ • D := by
    rw [hq]
    module
  have hmem : ClosedBraid.cyl (r b θ, z b θ) θ ∈
      carrier (Function.update P i (A :: C :: D :: B :: l)) :=
    (hS.mem_iff θ _ _ (hS.radius_pos b θ)).2 ⟨b, rfl, rfl⟩
  have hpt : ClosedBraid.cyl (r b θ, z b θ) θ =
      axisPt q + c • (ClosedBraid.cyl (ρ, ζ) θ - axisPt q) := by
    rw [axisPt_add_smul_cyl, hr]
    congr 2
    linarith
  rw [hpt] at hmem
  exact notMem_of_mem_triangle_of_pos_weights hCBne hDoff
    (fun x hx hxc => mem_of_mem_tooth_of_mem_carrier_stab_right hP hrot hC hfree hT hx hxc)
    (by linarith) hβ hγ (by ring) hq' hyT hc0.le hc1 hmem

/-- **The tethers**, for the strands of the result of a stabilisation with the tooth on `C B`:
a strand that passes through the segment from the point of the edge `A C` in a half-plane to a
point of the triangle of the move in the same half-plane passes through the point of `A C` or
through `B`. -/
theorem eq_or_eq_of_isStrands_tether_stab_right (hP : P.Embedded)
    (hrot : (P i).IsRotated (A :: B :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0) (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    (hT : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    (hS : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r z)
    {ρ₁ ζ₁ ρ₂ ζ₂ θ : ℝ} (hx : ClosedBraid.cyl (ρ₁, ζ₁) θ ∈ segment ℝ A C)
    (hκ : ClosedBraid.cyl (ρ₂, ζ₂) θ ∈ triangle A B C) (h0 : 0 < ρ₁)
    (b : Fin (m + 1)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr : r b θ = (1 - c) * ρ₁ + c * ρ₂)
    (hz : z b θ = (1 - c) * ζ₁ + c * ζ₂) :
    (r b θ = ρ₁ ∧ z b θ = ζ₁) ∨ ClosedBraid.cyl (r b θ, z b θ) θ = B := by
  have hmem : ClosedBraid.cyl (r b θ, z b θ) θ ∈
      carrier (Function.update P i (A :: C :: D :: B :: l)) :=
    (hS.mem_iff θ _ _ (hS.radius_pos b θ)).2 ⟨b, rfl, rfl⟩
  have hpt : ClosedBraid.cyl (r b θ, z b θ) θ = ClosedBraid.cyl (ρ₁, ζ₁) θ +
      c • (ClosedBraid.cyl (ρ₂, ζ₂) θ - ClosedBraid.cyl (ρ₁, ζ₁) θ) := by
    rw [cyl_add_smul_cyl, hr, hz]
  have htri : ClosedBraid.cyl (r b θ, z b θ) θ ∈ triangle A B C := by
    rw [hpt]
    have h1 := convex_triangle A B C (segment_left_subset_triangle A B C hx) hκ
      (sub_nonneg.2 hc1) hc0 (by ring)
    have e : (1 - c) • ClosedBraid.cyl (ρ₁, ζ₁) θ + c • ClosedBraid.cyl (ρ₂, ζ₂) θ =
        ClosedBraid.cyl (ρ₁, ζ₁) θ +
          c • (ClosedBraid.cyl (ρ₂, ζ₂) θ - ClosedBraid.cyl (ρ₁, ζ₁) θ) := by
      module
    rw [e] at h1
    exact h1
  rcases mem_of_mem_triangle_of_mem_carrier_stab_right hP hrot hC hfree hAC hCB hCD hDB hT htri
    hmem with h | h
  · left
    obtain ⟨-, -, h1, h2⟩ := eq_edge_of_mem_segment hAC (hS.radius_pos b θ) h
    obtain ⟨-, -, h3, h4⟩ := eq_edge_of_mem_segment hAC h0 hx
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · exact Or.inr h

end Strands

end Geometry

end PolyLink
