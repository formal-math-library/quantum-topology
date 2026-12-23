/-
Markov's theorem for polygonal links: the class of a link along a slide of one vertex.
-/
import Canon.Lemmas.PLMarkov.Class

/-!
# The class of a link along a slide

Let `E` be a Markov relation on polygonal links.  Two links have the same class
(`PolyLink.SameClass`) when the same links are `E`-related to resolutions of the two.

* `PolyLink.eq_of_locally_eq_off_finite`: a function on the unit interval that is locally
  constant off a finite set takes the same value at the two end points.
* `PolyLink.sameClass_of_slide`: along a slide of one vertex, the class at the two ends is the
  same if the class is locally constant on the parameters at which the link is in general
  position with respect to the axis.
* `PolyLink.mem_segment_of_mem_triangle_fst`, `PolyLink.mem_segment_of_mem_triangle_snd`: the
  triangles swept by the two edges at a sliding vertex meet the link only in these edges, when
  the two positions of the vertex and its neighbours are not coplanar.
* `PolyLink.slide_free_fst`, `PolyLink.slide_free_snd`, `PolyLink.embedded_update_lineMap_lineMap`:
  the same for two parameters of a slide; the link with both positions of the vertex is embedded.
-/

open Set

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-- A function on the unit interval that is locally constant off a finite set, which contains
neither end point, takes the same value at the two end points. -/
theorem eq_of_locally_eq_off_finite {α : Type*} (c : ℝ → α) {Z : Set ℝ} (hZ : Z.Finite)
    (h0 : (0 : ℝ) ∉ Z) (h1 : (1 : ℝ) ∉ Z)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      |τ - t| < ε → |τ' - t| < ε → τ ∉ Z → τ' ∉ Z → c τ = c τ') : c 0 = c 1 := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the complement of `Z` is dense in the interval
  have hdense : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ τ ∈ Icc (0 : ℝ) 1, |τ - t| < ε ∧ τ ∉ Z := by
    intro t ht ε hε
    have hlt : max 0 (t - ε) < min 1 (t + ε) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, add_pos_of_nonneg_of_pos ht.1 hε⟩, sub_lt_iff_lt_add.2
          (lt_add_of_le_of_pos ht.2 hε),
          lt_add_of_lt_of_nonneg
          (sub_lt_self _ hε) hε.le⟩
    obtain ⟨τ, hτ, hτZ⟩ := ((Ioo_infinite hlt).sdiff hZ).nonempty
    have h2 := (le_max_left 0 (t - ε)).trans_lt hτ.1
    have h3 := (le_max_right 0 (t - ε)).trans_lt hτ.1
    have h4 := hτ.2.trans_le (min_le_left 1 (t + ε))
    have h5 := hτ.2.trans_le (min_le_right 1 (t + ε))
    exact ⟨τ, ⟨h2.le, h4.le⟩, abs_lt.2 ⟨lt_sub_iff_add_lt'.2 h3, sub_lt_iff_lt_add'.2 h5⟩, hτZ⟩
  by_contra hne
  let u : Set ℝ := {t | ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| < ε → τ ∉ Z → c τ = c 0}
  let v : Set ℝ := {t | ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - t| < ε → τ ∉ Z → c τ ≠ c 0}
  have htri : ∀ {τ t t' ε : ℝ}, dist t' t < ε / 2 → |τ - t'| < ε / 2 → |τ - t| < ε := by
    intro τ t t' ε h2 h3
    rw [Real.dist_eq] at h2
    have h4 : τ - t = (τ - t') + (t' - t) := by ring
    rw [h4]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have hu : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, h⟩
    exact ⟨ε / 2, by positivity, fun t' ht' => ⟨ε / 2, by positivity,
      fun τ hτ hτt hτZ => h τ hτ (htri (Metric.mem_ball.1 ht') hτt) hτZ⟩⟩
  have hv : IsOpen v := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ε, hε, h⟩
    exact ⟨ε / 2, by positivity, fun t' ht' => ⟨ε / 2, by positivity,
      fun τ hτ hτt hτZ => h τ hτ (htri (Metric.mem_ball.1 ht') hτt) hτZ⟩⟩
  have huv : Icc (0 : ℝ) 1 ⊆ u ∪ v := by
    intro t ht
    obtain ⟨ε, hε, h⟩ := hloc t ht
    obtain ⟨τ₀, hτ₀, hτ₀t, hτ₀Z⟩ := hdense t ht ε hε
    by_cases hc : c τ₀ = c 0
    · exact Or.inl ⟨ε, hε, fun τ hτ hτt hτZ => (h τ hτ τ₀ hτ₀ hτt hτ₀t hτZ hτ₀Z).trans hc⟩
    · exact Or.inr ⟨ε, hε, fun τ hτ hτt hτZ => by
        rw [h τ hτ τ₀ hτ₀ hτt hτ₀t hτZ hτ₀Z]
        exact hc⟩
  have h0u : (0 : ℝ) ∈ u := by
    obtain ⟨ε, hε, h⟩ := hloc 0 h01
    exact ⟨ε, hε, fun τ hτ hτt hτZ => h τ hτ 0 h01 hτt (by simpa using hε) hτZ h0⟩
  have h1v : (1 : ℝ) ∈ v := by
    obtain ⟨ε, hε, h⟩ := hloc 1 h11
    refine ⟨ε, hε, fun τ hτ hτt hτZ => ?_⟩
    rw [h τ hτ 1 h11 hτt (by simpa using hε) hτZ h1]
    exact fun h => hne h.symm
  obtain ⟨t, ht, ⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ :=
    isPreconnected_Icc u v hu hv huv ⟨0, h01, h0u⟩ ⟨1, h11, h1v⟩
  obtain ⟨τ, hτ, hτt, hτZ⟩ := hdense t ht (min ε₁ ε₂) (lt_min hε₁ hε₂)
  exact h₂ τ hτ (lt_of_lt_of_le hτt (min_le_right _ _)) hτZ
    (h₁ τ hτ (lt_of_lt_of_le hτt (min_le_left _ _)) hτZ)

/-! ### Slides -/

/-- The turning of a segment about the axis is an affine function of its end point along a
line. -/
theorem cross2_lineMap_snd (A V V' : R3) (τ : ℝ) :
    cross2 A (AffineMap.lineMap V V' τ) = (1 - τ) * cross2 A V + τ * cross2 A V' := by
  rw [lineMap_eq]
  simp only [cross2, lineMap_apply']
  ring

/-- The turning of a segment about the axis is an affine function of its starting point along a
line. -/
theorem cross2_lineMap_fst (V V' B : R3) (τ : ℝ) :
    cross2 (AffineMap.lineMap V V' τ) B = (1 - τ) * cross2 V B + τ * cross2 V' B := by
  rw [lineMap_eq]
  simp only [cross2, lineMap_apply']
  ring

/-- The edges of a link one of whose components has the vertex list `A :: W :: B :: l`. -/
theorem mem_edges_update_cons₃ (Q : PolyLink n) (i : Fin n) (A W B : R3) (l : List R3)
    {e : R3 × R3} :
    e ∈ edges (Function.update Q i (A :: W :: B :: l)) ↔
      e = (A, W) ∨ e = (W, B) ∨ e ∈ (B :: l).zip (l ++ [A]) ∨
        ∃ j, j ≠ i ∧ e ∈ edgeList (Q j) := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, edgeList_cons_cons_cons] at hj
      rcases List.mem_cons.1 hj with h | hj
      · exact Or.inl h
      rcases List.mem_cons.1 hj with h | hj
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl hj))
    · rw [Function.update_of_ne hji] at hj
      exact Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩))
  · rintro (rfl | rfl | h | ⟨j, hji, hj⟩)
    · exact ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
    · exact ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
    · refine ⟨i, ?_⟩
      rw [Function.update_self, edgeList_cons_cons_cons]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

/-- A link one of whose components has the vertex list `A :: W :: B :: l` is in general position
with respect to the axis exactly when the two edges at `W` and the other edges are. -/
theorem axisGeneric_update_cons₃ (Q : PolyLink n) (i : Fin n) (A W B : R3) (l : List R3) :
    AxisGeneric (Function.update Q i (A :: W :: B :: l)) ↔
      cross2 A W ≠ 0 ∧ cross2 W B ≠ 0 ∧ (∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0) ∧
        ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0 := by
  constructor
  · intro h
    exact ⟨h (A, W) ((mem_edges_update_cons₃ Q i A W B l).2 (Or.inl rfl)),
      h (W, B) ((mem_edges_update_cons₃ Q i A W B l).2 (Or.inr (Or.inl rfl))),
      fun e he => h e ((mem_edges_update_cons₃ Q i A W B l).2 (Or.inr (Or.inr (Or.inl he)))),
      fun j hj e he =>
        h e ((mem_edges_update_cons₃ Q i A W B l).2 (Or.inr (Or.inr (Or.inr ⟨j, hj, he⟩))))⟩
  · rintro ⟨h1, h2, h3, h4⟩ e he
    rcases (mem_edges_update_cons₃ Q i A W B l).1 he with rfl | rfl | he | ⟨j, hj, he⟩
    · exact h1
    · exact h2
    · exact h3 e he
    · exact h4 j hj e he

/-- **Connectedness of a slide.**  One vertex of a link slides from `V` to `V'` between its
neighbours `A` and `B`, and the links at the two ends are in general position with respect to
the axis.  If the class is locally constant on the parameters at which the link is in general
position, then the links at the two ends have the same class. -/
theorem sameClass_of_slide {Q : PolyLink n} {i : Fin n} {A V V' B : R3} {l : List R3}
    (h0 : AxisGeneric (Function.update Q i (A :: V :: B :: l)))
    (h1 : AxisGeneric (Function.update Q i (A :: V' :: B :: l)))
    (hloc : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      |τ - τ₀| < ε → |τ' - τ₀| < ε →
      AxisGeneric (Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l)) →
      AxisGeneric (Function.update Q i (A :: AffineMap.lineMap V V' τ' :: B :: l)) →
      SameClass E (Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l))
        (Function.update Q i (A :: AffineMap.lineMap V V' τ' :: B :: l))) :
    SameClass E (Function.update Q i (A :: V :: B :: l))
      (Function.update Q i (A :: V' :: B :: l)) := by
  set F : ℝ → PolyLink n := fun τ =>
    Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l) with hF
  have hF0 : F 0 = Function.update Q i (A :: V :: B :: l) := by
    simp only [hF, AffineMap.lineMap_apply_zero]
  have hF1 : F 1 = Function.update Q i (A :: V' :: B :: l) := by
    simp only [hF, AffineMap.lineMap_apply_one]
  rw [axisGeneric_update_cons₃] at h0 h1
  -- the parameters at which the link is not in general position
  have hZ : {τ : ℝ | ¬ AxisGeneric (F τ)}.Finite := by
    have hsub : {τ : ℝ | ¬ AxisGeneric (F τ)} ⊆
        {τ : ℝ | (1 - τ) * cross2 A V + τ * cross2 A V' = 0} ∪
          {τ : ℝ | (1 - τ) * cross2 V B + τ * cross2 V' B = 0} := by
      intro τ hτ
      by_contra hτ'
      simp only [mem_union, mem_ofPred_eq, not_or] at hτ'
      refine hτ ((axisGeneric_update_cons₃ Q i A _ B l).2 ⟨?_, ?_, h0.2.2.1, h0.2.2.2⟩)
      · rw [cross2_lineMap_snd]
        exact hτ'.1
      · rw [cross2_lineMap_fst]
        exact hτ'.2
    have hfin : ∀ a b : ℝ, a ≠ 0 → {τ : ℝ | (1 - τ) * a + τ * b = 0}.Finite := by
      intro a b ha
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      simp only [mem_ofPred_eq] at hs ht
      have hab : b - a ≠ 0 := by
        intro hab
        have : (1 - s) * a + s * b = a := by
          have hb : b = a := sub_eq_zero.1 hab
          rw [hb]; ring
        exact ha (le_antisymm (this.ge.trans_eq hs) (hs.symm.trans_le this.le))
      have h2 : (s - t) * (b - a) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 hab
    exact ((hfin _ _ h0.1).union (hfin _ _ h0.2.1)).subset hsub
  have key := eq_of_locally_eq_off_finite (fun τ => {R₀ | Class E (F τ) R₀}) hZ
    (by
      simp only [mem_ofPred_eq, not_not, hF0]
      exact (axisGeneric_update_cons₃ Q i A V B l).2 h0)
    (by
      simp only [mem_ofPred_eq, not_not, hF1]
      exact (axisGeneric_update_cons₃ Q i A V' B l).2 h1)
    (by
      intro t ht
      obtain ⟨ε, hε, h⟩ := hloc t ht
      refine ⟨ε, hε, fun τ hτ τ' hτ' hτt hτ't hτZ hτ'Z => ?_⟩
      simp only [mem_ofPred_eq, not_not] at hτZ hτ'Z
      exact sameClass_iff.1 (h τ hτ τ' hτ' hτt hτ't hτZ hτ'Z))
  rw [← hF0, ← hF1]
  exact sameClass_iff.2 key

/-! ### Swept triangles -/

/-- A point of the triangle `A X Y` lies on a segment from `A` to a point of the segment
`X Y`. -/
theorem exists_mem_segment_lineMap_of_mem_triangle {A X Y x : R3} (hx : x ∈ triangle A X Y) :
    ∃ u ∈ Icc (0 : ℝ) 1, x ∈ segment ℝ A (AffineMap.lineMap X Y u) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := hx
  rcases eq_or_lt_of_le (add_nonneg hb hc) with h0 | h0
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [hb0, hc0, ha1, one_smul, zero_smul, zero_smul, add_zero, add_zero]
    exact left_mem_segment ℝ _ _
  · refine ⟨c / (b + c), ⟨div_nonneg hc h0.le, (div_le_one h0).2 (le_add_of_nonneg_left hb)⟩,
      a, b + c, ha, h0.le, by linarith, ?_⟩
    rw [lineMap_eq, smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']
    module

/-- The determinant of four points along a line through the second and third. -/
theorem vol_lineMap (A V V' B : R3) (s s' : ℝ) :
    Config.vol A (AffineMap.lineMap V V' s) (AffineMap.lineMap V V' s') B =
      (s' - s) * Config.vol A V V' B := by
  rw [lineMap_eq, lineMap_eq]
  simp only [Config.vol, lineMap_apply']
  ring

/-- If `A`, `X`, `Y`, `B` are not coplanar, the segment `X B` meets the triangle `A X Y` only in
`X`. -/
theorem eq_of_mem_triangle_of_mem_segment_right {A X Y B x : R3} (hvol : Config.vol A X Y B ≠ 0)
    (hx : x ∈ triangle A X Y) (hx' : x ∈ segment ℝ X B) : x = X := by
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := hx
  obtain ⟨t, ht0, ht1, hxt⟩ := mem_segment_iff.1 hx'
  have hb' : b = 1 - a - c := by linarith
  have h0 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 0
  have h1 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 1
  have h2 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1 h2
  rw [hb'] at h0 h1 h2
  have key : t * Config.vol A X Y B = 0 := by
    simp only [Config.vol]
    linear_combination
      (-((X 1 - A 1) * (Y 2 - X 2) - (X 2 - A 2) * (Y 1 - X 1))) * h0 +
      (-((X 2 - A 2) * (Y 0 - X 0) - (X 0 - A 0) * (Y 2 - X 2))) * h1 +
      (-((X 0 - A 0) * (Y 1 - X 1) - (X 1 - A 1) * (Y 0 - X 0))) * h2
  have ht : t = 0 := (mul_eq_zero.1 key).resolve_right hvol
  rw [hxt, ht, zero_smul, add_zero]

/-- If `A`, `X`, `Y`, `B` are not coplanar, the segment `A X` meets the triangle `X B Y` only in
`X`. -/
theorem eq_of_mem_triangle_of_mem_segment_left {A X Y B x : R3} (hvol : Config.vol A X Y B ≠ 0)
    (hx : x ∈ triangle X B Y) (hx' : x ∈ segment ℝ A X) : x = X := by
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := hx
  obtain ⟨t, ht0, ht1, hxt⟩ := mem_segment_iff.1 hx'
  have ha' : a = 1 - b - c := by linarith
  have h0 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 0
  have h1 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 1
  have h2 := congrFun (congrArg (fun p : R3 => (p : Fin 3 → ℝ)) hxt) 2
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1 h2
  rw [ha'] at h0 h1 h2
  have key : (1 - t) * Config.vol A X Y B = 0 := by
    simp only [Config.vol]
    linear_combination
      ((Y 1 - X 1) * (B 2 - X 2) - (Y 2 - X 2) * (B 1 - X 1)) * h0 +
      ((Y 2 - X 2) * (B 0 - X 0) - (Y 0 - X 0) * (B 2 - X 2)) * h1 +
      ((Y 0 - X 0) * (B 1 - X 1) - (Y 1 - X 1) * (B 0 - X 0)) * h2
  have ht : t = 1 := by linarith [(mul_eq_zero.1 key).resolve_right hvol]
  rw [hxt, ht]
  module

/-- A point of the triangle `X B Y` lies on a segment from a point of the segment `X Y` to
`B`. -/
theorem exists_mem_segment_lineMap_of_mem_triangle' {X B Y x : R3} (hx : x ∈ triangle X B Y) :
    ∃ u ∈ Icc (0 : ℝ) 1, x ∈ segment ℝ (AffineMap.lineMap X Y u) B := by
  obtain ⟨a, b, c, ha, hb, hc, habc, rfl⟩ := hx
  rcases eq_or_lt_of_le (add_nonneg ha hc) with h0 | h0
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have hb1 : b = 1 := by linarith
    refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [ha0, hc0, hb1, one_smul, zero_smul, zero_smul, add_zero, zero_add]
    exact right_mem_segment ℝ _ _
  · refine ⟨c / (a + c), ⟨div_nonneg hc h0.le, (div_le_one h0).2 (le_add_of_nonneg_left ha)⟩,
      a + c, b, h0.le, hb, by linarith, ?_⟩
    rw [lineMap_eq, smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']
    module

section Sweep

variable {Q : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}

/-- In an embedded link with a component `A :: W :: B :: l`, an edge other than the two edges at
`W` does not have `W` as an end point, does not start at `A` and does not end at `B`. -/
theorem ne_of_mem_rest {W : R3} (hemb : Embedded (Function.update Q i (A :: W :: B :: l)))
    {e : R3 × R3} (he : e ∈ (B :: l).zip (l ++ [A]) ∨ ∃ j, j ≠ i ∧ e ∈ edgeList (Q j)) :
    e.1 ≠ W ∧ e.2 ≠ W ∧ e.1 ≠ A ∧ e.2 ≠ B := by
  have hnd : (A :: W :: B :: l).Nodup := by
    have := hemb.nodup i
    rwa [Function.update_self] at this
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons] at hnd
  obtain ⟨hA, hW, hB, -⟩ := hnd
  rcases he with he | ⟨j, hj, he⟩
  · have h1 := (List.of_mem_zip he).1
    have h2 := (List.of_mem_zip he).2
    rw [List.mem_append, List.mem_singleton] at h2
    refine ⟨fun h => hW (h ▸ h1), fun h => ?_, fun h => hA ?_, fun h => ?_⟩
    · rcases h2 with h2 | h2
      · exact hW (List.mem_cons_of_mem _ (h ▸ h2))
      · exact hA (by rw [← h2, h]; exact List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (h ▸ h1)
    · rcases h2 with h2 | h2
      · exact hB (h ▸ h2)
      · exact hA (by rw [← h2, h]; simp)
  · have h1 := fst_mem_of_mem_edgeList he
    have h2 := snd_mem_of_mem_edgeList he
    have hd : ∀ v ∈ A :: W :: B :: l, v ∉ Q j := by
      intro v hv
      have := hemb.disjoint i j (Ne.symm hj) v (by rwa [Function.update_self])
      rwa [Function.update_of_ne hj] at this
    exact ⟨fun h => hd W (by simp) (h ▸ h1), fun h => hd W (by simp) (h ▸ h2),
      fun h => hd A (by simp) (h ▸ h1), fun h => hd B (by simp) (h ▸ h2)⟩

/-- **Swept triangle, first edge.**  A vertex slides from `X` to `Y` between its neighbours `A`
and `B` through embedded links, and the four points are not coplanar.  Then the triangle
`A X Y` meets the link with the vertex at `X` only in points of the edge `A X`. -/
theorem mem_segment_of_mem_triangle_fst {X Y : R3}
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1,
      Embedded (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)))
    (hvol : Config.vol A X Y B ≠ 0) {x : R3} (hx : x ∈ triangle A X Y)
    (hxc : x ∈ carrier (Function.update Q i (A :: X :: B :: l))) : x ∈ segment ℝ A X := by
  obtain ⟨e, he, hxe⟩ := hxc
  rcases (mem_edges_update_cons₃ Q i A X B l).1 he with rfl | rfl | he'
  · exact hxe
  · rw [eq_of_mem_triangle_of_mem_segment_right hvol hx hxe]
    exact right_mem_segment ℝ A X
  · obtain ⟨u, hu, hxu⟩ := exists_mem_segment_lineMap_of_mem_triangle hx
    have hF := hemb u hu
    obtain ⟨h1, h2, h3, -⟩ := ne_of_mem_rest hF he'
    have he1 : e ∈ edges (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)) :=
      (mem_edges_update_cons₃ Q i A _ B l).2 (Or.inr (Or.inr he'))
    have he2 : (A, AffineMap.lineMap X Y u) ∈
        edges (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)) :=
      (mem_edges_update_cons₃ Q i A _ B l).2 (Or.inl rfl)
    have hne : (A, AffineMap.lineMap X Y u) ≠ e := fun h => h3 (by rw [← h])
    have hint := hF.inter _ he2 e he1 hne x hxu hxe
    rcases hint.1 with h | h
    · rw [h]
      exact left_mem_segment ℝ A X
    · rcases hint.2 with h' | h'
      · exact absurd (h'.symm.trans h) h1
      · exact absurd (h'.symm.trans h) h2

/-- **Swept triangle, second edge.**  A vertex slides from `X` to `Y` between its neighbours `A`
and `B` through embedded links, and the four points are not coplanar.  Then the triangle
`X B Y` meets the link with the vertex at `X` only in points of the edge `X B`. -/
theorem mem_segment_of_mem_triangle_snd {X Y : R3}
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1,
      Embedded (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)))
    (hvol : Config.vol A X Y B ≠ 0) {x : R3} (hx : x ∈ triangle X B Y)
    (hxc : x ∈ carrier (Function.update Q i (A :: X :: B :: l))) : x ∈ segment ℝ X B := by
  obtain ⟨e, he, hxe⟩ := hxc
  rcases (mem_edges_update_cons₃ Q i A X B l).1 he with rfl | rfl | he'
  · rw [eq_of_mem_triangle_of_mem_segment_left hvol hx hxe]
    exact left_mem_segment ℝ X B
  · exact hxe
  · obtain ⟨u, hu, hxu⟩ := exists_mem_segment_lineMap_of_mem_triangle' hx
    have hF := hemb u hu
    obtain ⟨h1, h2, -, h4⟩ := ne_of_mem_rest hF he'
    have he1 : e ∈ edges (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)) :=
      (mem_edges_update_cons₃ Q i A _ B l).2 (Or.inr (Or.inr he'))
    have he2 : (AffineMap.lineMap X Y u, B) ∈
        edges (Function.update Q i (A :: AffineMap.lineMap X Y u :: B :: l)) :=
      (mem_edges_update_cons₃ Q i A _ B l).2 (Or.inr (Or.inl rfl))
    have hne : (AffineMap.lineMap X Y u, B) ≠ e := fun h => h4 (by rw [← h])
    have hint := hF.inter _ he2 e he1 hne x hxu hxe
    rcases hint.1 with h | h
    · rcases hint.2 with h' | h'
      · exact absurd (h'.symm.trans h) h1
      · exact absurd (h'.symm.trans h) h2
    · rw [h]
      exact right_mem_segment ℝ X B

end Sweep

/-! ### The links of a slide -/

section SlideGeometry

variable {Q : PolyLink n} {i : Fin n} {A V V' B : R3} {l : List R3}

/-- A point of the segment between two points of a line, in terms of the parameters. -/
theorem lineMap_lineMap_eq (V V' : R3) (p q u : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap V V' p) (AffineMap.lineMap V V' q) u =
      AffineMap.lineMap V V' (AffineMap.lineMap p q u) := by
  rw [lineMap_eq, lineMap_eq, lineMap_eq, lineMap_eq, AffineMap.lineMap_apply_ring']
  module

/-- A piece of a slide is a slide. -/
theorem embedded_lineMap_lineMap
    (hemb : ∀ τ ∈ Icc (0 : ℝ) 1,
      Embedded (Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l)))
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∀ u ∈ Icc (0 : ℝ) 1, Embedded (Function.update Q i
      (A :: AffineMap.lineMap (AffineMap.lineMap V V' p) (AffineMap.lineMap V V' q) u ::
        B :: l)) := by
  intro u hu
  rw [lineMap_lineMap_eq]
  refine hemb _ ?_
  rw [AffineMap.lineMap_apply_ring']
  constructor
  · nlinarith [hu.1, hu.2, hp.1, hq.1]
  · nlinarith [hu.1, hu.2, hp.2, hq.2]

/-- A point of the line through `A` and `X` is coplanar with `A`, `X` and any point. -/
theorem vol_line_fst (A X B : R3) (t : ℝ) : Config.vol A X (A + t • (X - A)) B = 0 := by
  simp only [Config.vol, lineMap_apply']
  ring

/-- A point of the line through `X` and `B` is coplanar with `X`, `B` and any point. -/
theorem vol_line_snd (A X B : R3) (t : ℝ) : Config.vol A X (X + t • (B - X)) B = 0 := by
  simp only [Config.vol, lineMap_apply']
  ring

/-- Two positions of the sliding vertex and the neighbours are not coplanar. -/
theorem vol_lineMap_ne_zero (hvol : Config.vol A V V' B ≠ 0) {p q : ℝ} (hpq : p ≠ q) :
    Config.vol A (AffineMap.lineMap V V' p) (AffineMap.lineMap V V' q) B ≠ 0 := by
  rw [vol_lineMap]
  exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hpq)) hvol

/-- A second position of the sliding vertex is off the line of the first edge. -/
theorem slide_ne_line_fst (hvol : Config.vol A V V' B ≠ 0) {p q : ℝ} (hpq : p ≠ q) (t : ℝ) :
    AffineMap.lineMap V V' q ≠ A + t • (AffineMap.lineMap V V' p - A) := by
  intro h
  have := vol_lineMap_ne_zero hvol hpq
  rw [h, vol_line_fst] at this
  exact this rfl

/-- A second position of the sliding vertex is off the line of the second edge. -/
theorem slide_ne_line_snd (hvol : Config.vol A V V' B ≠ 0) {p q : ℝ} (hpq : p ≠ q) (t : ℝ) :
    AffineMap.lineMap V V' q ≠
      AffineMap.lineMap V V' p + t • (B - AffineMap.lineMap V V' p) := by
  intro h
  have := vol_lineMap_ne_zero hvol hpq
  rw [h, vol_line_snd] at this
  exact this rfl

variable (hemb : ∀ τ ∈ Icc (0 : ℝ) 1,
  Embedded (Function.update Q i (A :: AffineMap.lineMap V V' τ :: B :: l)))
  (hvol : Config.vol A V V' B ≠ 0)

include hemb hvol

/-- The triangle swept by the first edge at the sliding vertex between two positions meets the
link at the first position only in that edge. -/
theorem slide_free_fst {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≠ q)
    {x : R3} (hx : x ∈ triangle A (AffineMap.lineMap V V' p) (AffineMap.lineMap V V' q))
    (hxc : x ∈ carrier (Function.update Q i (A :: AffineMap.lineMap V V' p :: B :: l))) :
    x ∈ segment ℝ A (AffineMap.lineMap V V' p) :=
  mem_segment_of_mem_triangle_fst (embedded_lineMap_lineMap hemb hp hq)
    (vol_lineMap_ne_zero hvol hpq) hx hxc

/-- The triangle swept by the second edge at the sliding vertex between two positions meets the
link at the first position only in that edge. -/
theorem slide_free_snd {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≠ q)
    {x : R3} (hx : x ∈ triangle (AffineMap.lineMap V V' p) B (AffineMap.lineMap V V' q))
    (hxc : x ∈ carrier (Function.update Q i (A :: AffineMap.lineMap V V' p :: B :: l))) :
    x ∈ segment ℝ (AffineMap.lineMap V V' p) B :=
  mem_segment_of_mem_triangle_snd (embedded_lineMap_lineMap hemb hp hq)
    (vol_lineMap_ne_zero hvol hpq) hx hxc

/-- The link with two positions of the sliding vertex, one after the other, is embedded. -/
theorem embedded_update_lineMap_lineMap {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≠ q) :
    Embedded (Function.update Q i
      (A :: AffineMap.lineMap V V' p :: AffineMap.lineMap V V' q :: B :: l)) := by
  have h1 := (hemb q hq).insert_of_triangle (i := i) (A := A) (B := AffineMap.lineMap V V' q)
    (C := AffineMap.lineMap V V' p) (l := B :: l) (by rw [Function.update_self])
    (slide_ne_line_fst hvol (Ne.symm hpq))
    (fun x hx hxc => slide_free_fst hemb hvol hq hp (Ne.symm hpq) hx hxc)
  rwa [Function.update_idem] at h1

end SlideGeometry

end PolyLink
