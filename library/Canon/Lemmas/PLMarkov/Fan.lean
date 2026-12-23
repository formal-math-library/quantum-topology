/-
Markov's theorem for polygonal links: the fan of stabilisations along a sawtooth.
-/
import Canon.Lemmas.PLMarkov.Sawtooth

/-!
# The fan of stabilisations

Let a triangle move replace a positive edge `A B` of a link by a positive and a negative edge,
and let a sawtooth be given on the negative edge whose teeth meet the triangle of the move only in
their bases.  Then the link with the sawtooth arises from the original link by a chain of
stabilisation steps, one for each tooth: the segments from the far vertex of the move to the base
points of the sawtooth cut the triangle of the move into a fan of thin triangles, and each step is
a triangle move across one of them, followed by one tooth.

* `PolyLink.StabStep`: a triangle move followed by a tooth and a rotation of the vertex lists,
  between links in general position with respect to the axis with the same negative edges.
* `PolyLink.stabStep_left`, `PolyLink.stabStep_right`: a stabilisation step in the middle of a
  vertex list, with the edges of the result.
* `PolyLink.fan_right`: the chain of stabilisation steps when the negative edge is `C B`.
* `PolyLink.fan_left`: the chain of stabilisation steps when the negative edge is `A C`.
* `PolyLink.IsSawtooth.fan_of_apex_right`, `PolyLink.IsSawtooth.fan_of_apex_left`: the condition
  on the teeth holds when no apex lies in the open half-plane of the far vertex through the line
  of the negative edge.
* `PolyLink.MarkovRel.of_stabChain`: a chain of stabilisation steps that starts at a positive
  link ends at a related positive link.
-/

open Set

namespace PolyLink

variable {n : ℕ}

/-- A stabilisation step between links in general position with respect to the axis: a triangle
move followed by a tooth and a rotation of the vertex lists, with the same negative edges before
and after. -/
def StabStep (P P₂ : PolyLink n) : Prop :=
  P.Embedded ∧ P.AxisGeneric ∧ P₂.Embedded ∧ P₂.AxisGeneric ∧ P₂.negEdges = P.negEdges ∧
    ∃ P₁ P₂' : PolyLink n, P.TriMove P₁ ∧ P₁.Tooth P₂' ∧ P₂'.Rot P₂

/-- A vertex put into an edge of a link, with an embedded result, is not a vertex of the
link. -/
theorem Embedded.notMem_of_insert_mid {S : PolyLink n} {i : Fin n} {pre post : List R3}
    {U W Y : R3} (hrot : (S i).IsRotated (pre ++ U :: W :: post))
    (h : Embedded (Function.update S i (pre ++ U :: Y :: W :: post))) (j : Fin n) : Y ∉ S j := by
  intro hY
  by_cases hj : j = i
  · subst hj
    have h1 : Y ∈ pre ++ U :: W :: post := hrot.mem_iff.1 hY
    have h2 := h.nodup j
    rw [Function.update_self, List.nodup_append] at h2
    obtain ⟨-, h3, h4⟩ := h2
    simp only [List.nodup_cons, List.mem_cons, not_or] at h3
    rcases List.mem_append.1 h1 with h5 | h5
    · exact h4 Y h5 Y (by simp) rfl
    · simp only [List.mem_cons] at h5
      rcases h5 with h5 | h5 | h5
      · exact h3.1.1 h5.symm
      · exact h3.2.1.1 h5
      · exact h3.2.1.2 h5
  · have h1 : Y ∈ Function.update S i (pre ++ U :: Y :: W :: post) i := by
      rw [Function.update_self]
      simp
    have h2 : Y ∈ Function.update S i (pre ++ U :: Y :: W :: post) j := by
      rw [Function.update_of_ne hj]
      exact hY
    exact h.disjoint i j (Ne.symm hj) Y h1 h2

section Step

variable {S : PolyLink n} {i : Fin n} {pre post : List R3} {U W Y D : R3}

/-- The bookkeeping of edges in a stabilisation step. -/
theorem stab_edges_aux {α : Type*} {E : Set α} {a b c g k : α} (h1 : ∀ e ∈ E, e ≠ k)
    (h2 : c ≠ k) :
    {a, b} ∪ (({k, c} ∪ (E \ {g})) \ {k}) = {a, b, c} ∪ (E \ {g}) := by
  ext e
  have h5 := h1 e
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_sdiff]
  by_cases e1 : e = a <;> by_cases e2 : e = b <;> by_cases e3 : e = c <;>
    by_cases e4 : e = k <;> by_cases e5 : e ∈ E <;> simp_all

/-- A stabilisation step in the middle of a vertex list, with the negative new edge first: the
positive edge `U W` is replaced by `U Y`, `Y W`, and the negative edge `U Y` by the tooth
`U D Y`. -/
theorem stabStep_left (hS : S.Embedded) (hg : S.AxisGeneric)
    (hrot : (S i).IsRotated (pre ++ U :: W :: post)) (hUW : 0 < cross2 U W)
    (hUY : cross2 U Y < 0) (hYW : 0 < cross2 Y W) (hUD : 0 < cross2 U D) (hDY : 0 < cross2 D Y)
    (hline : ∀ t : ℝ, Y ≠ U + t • (W - U))
    (hfree : ∀ x ∈ triangle U W Y, x ∈ S.carrier → x ∈ segment ℝ U W)
    (htooth : ∀ x ∈ triangle U Y D,
      x ∈ carrier (Function.update S i (pre ++ U :: Y :: W :: post)) → x ∈ segment ℝ U Y) :
    StabStep S (Function.update S i (pre ++ U :: D :: Y :: W :: post)) ∧
      edges (Function.update S i (pre ++ U :: D :: Y :: W :: post)) =
        {(U, D), (D, Y), (Y, W)} ∪ (S.edges \ {(U, W)}) := by
  set S₁ : PolyLink n := Function.update S i (pre ++ U :: Y :: W :: post) with hS₁def
  have hS₁ : S₁.Embedded := hS.insert_mid_of_triangle hrot hline hfree
  have hS₁edges : S₁.edges = {(U, Y), (Y, W)} ∪ (S.edges \ {(U, W)}) := edges_insert_mid hS hrot Y
  have hrot₁ : (S₁ i).IsRotated (pre ++ U :: Y :: (W :: post)) := by
    rw [hS₁def, Function.update_self]
  have hlineD : ∀ t : ℝ, D ≠ U + t • (Y - U) := ne_line_of_cross2 hUY.le hUD hDY
  set S₂ : PolyLink n := Function.update S i (pre ++ U :: D :: Y :: W :: post) with hS₂def
  have hS₂' : S₂ = Function.update S₁ i (pre ++ U :: D :: Y :: (W :: post)) := by
    rw [hS₂def, hS₁def, Function.update_idem]
  have hS₂ : S₂.Embedded := by
    rw [hS₂']
    exact hS₁.insert_mid_of_triangle hrot₁ hlineD htooth
  have hYU : Y ≠ U := by
    rintro rfl
    rw [cross2_self] at hUY
    exact lt_irrefl _ hUY
  have hnv : ∀ e ∈ S.edges, e ≠ (U, Y) := by
    rintro e ⟨j, hj⟩ rfl
    exact hS₁.notMem_of_insert_mid hrot j (snd_mem_of_mem_edgeList hj)
  have hS₂edges : S₂.edges = {(U, D), (D, Y), (Y, W)} ∪ (S.edges \ {(U, W)}) := by
    rw [hS₂', edges_insert_mid hS₁ hrot₁ D, hS₁edges]
    exact stab_edges_aux hnv (fun h => hYU (congrArg Prod.fst h))
  have hpos : ∀ e ∈ ({(U, D), (D, Y), (Y, W)} : Set (R3 × R3)), 0 < cross2 e.1 e.2 := by
    rintro e (rfl | rfl | rfl)
    · exact hUD
    · exact hDY
    · exact hYW
  have hS₂g : S₂.AxisGeneric := by
    intro e he
    rw [hS₂edges] at he
    rcases he with he | he
    · exact (hpos e he).ne'
    · exact hg e he.1
  have hneg : S₂.negEdges = S.negEdges := by
    ext e
    simp only [negEdges, mem_ofPred_eq, hS₂edges, mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨he | he, hlt⟩
      · exact absurd (hpos e he) (not_lt.2 hlt.le)
      · exact ⟨he.1, hlt⟩
    · rintro ⟨he, hlt⟩
      refine ⟨Or.inr ⟨he, ?_⟩, hlt⟩
      rintro rfl
      exact absurd hUW (not_lt.2 hlt.le)
  refine ⟨⟨hS, hg, hS₂, hS₂g, hneg,
    Function.update S i (U :: Y :: W :: (post ++ pre)),
    Function.update S i (U :: D :: Y :: W :: (post ++ pre)), ?_, ?_, ?_⟩, hS₂edges⟩
  · exact ⟨i, U, W, Y, post ++ pre, isRotated_mid hrot, hline, hfree, rfl⟩
  · refine ⟨i, U, Y, D, W :: (post ++ pre), ?_, hUY, hUD, hDY, ?_, ?_⟩
    · rw [Function.update_self]
    · rw [(rot_update_mid S i U Y W pre post).carrier_eq]
      exact htooth
    · rw [Function.update_idem]
  · exact rot_update_mid S i U D Y pre (W :: post)

/-- A stabilisation step in the middle of a vertex list, with the negative new edge last: the
positive edge `U W` is replaced by `U Y`, `Y W`, and the negative edge `Y W` by the tooth
`Y D W`. -/
theorem stabStep_right (hS : S.Embedded) (hg : S.AxisGeneric)
    (hrot : (S i).IsRotated (pre ++ U :: W :: post)) (hUW : 0 < cross2 U W)
    (hUY : 0 < cross2 U Y) (hYW : cross2 Y W < 0) (hYD : 0 < cross2 Y D) (hDW : 0 < cross2 D W)
    (hline : ∀ t : ℝ, Y ≠ U + t • (W - U))
    (hfree : ∀ x ∈ triangle U W Y, x ∈ S.carrier → x ∈ segment ℝ U W)
    (htooth : ∀ x ∈ triangle Y W D,
      x ∈ carrier (Function.update S i (pre ++ U :: Y :: W :: post)) → x ∈ segment ℝ Y W) :
    StabStep S (Function.update S i (pre ++ U :: Y :: D :: W :: post)) ∧
      edges (Function.update S i (pre ++ U :: Y :: D :: W :: post)) =
        {(U, Y), (Y, D), (D, W)} ∪ (S.edges \ {(U, W)}) := by
  set S₁ : PolyLink n := Function.update S i (pre ++ U :: Y :: W :: post) with hS₁def
  have hS₁ : S₁.Embedded := hS.insert_mid_of_triangle hrot hline hfree
  have hS₁edges : S₁.edges = {(U, Y), (Y, W)} ∪ (S.edges \ {(U, W)}) := edges_insert_mid hS hrot Y
  have hrot₁ : (S₁ i).IsRotated ((pre ++ [U]) ++ Y :: W :: post) := by
    rw [hS₁def, Function.update_self, List.append_assoc]
    exact List.IsRotated.refl _
  have hlineD : ∀ t : ℝ, D ≠ Y + t • (W - Y) := ne_line_of_cross2 hYW.le hYD hDW
  set S₂ : PolyLink n := Function.update S i (pre ++ U :: Y :: D :: W :: post) with hS₂def
  have hS₂' : S₂ = Function.update S₁ i ((pre ++ [U]) ++ Y :: D :: W :: post) := by
    rw [hS₂def, hS₁def, Function.update_idem, List.append_assoc]
    rfl
  have hS₂ : S₂.Embedded := by
    rw [hS₂']
    exact hS₁.insert_mid_of_triangle hrot₁ hlineD htooth
  have hYW' : Y ≠ W := by
    rintro rfl
    rw [cross2_self] at hYW
    exact lt_irrefl _ hYW
  have hnv : ∀ e ∈ S.edges, e ≠ (Y, W) := by
    rintro e ⟨j, hj⟩ rfl
    exact hS₁.notMem_of_insert_mid hrot j (fst_mem_of_mem_edgeList hj)
  have hS₂edges : S₂.edges = {(U, Y), (Y, D), (D, W)} ∪ (S.edges \ {(U, W)}) := by
    rw [hS₂', edges_insert_mid hS₁ hrot₁ D, hS₁edges]
    have h1 : ({(U, Y), (Y, W)} : Set (R3 × R3)) = {(Y, W), (U, Y)} := pair_comm _ _
    have h2 : ({(U, Y), (Y, D), (D, W)} : Set (R3 × R3)) = {(Y, D), (D, W), (U, Y)} := by
      ext e
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [h1, h2]
    exact stab_edges_aux hnv (fun h => hYW' (congrArg Prod.snd h))
  have hpos : ∀ e ∈ ({(U, Y), (Y, D), (D, W)} : Set (R3 × R3)), 0 < cross2 e.1 e.2 := by
    rintro e (rfl | rfl | rfl)
    · exact hUY
    · exact hYD
    · exact hDW
  have hS₂g : S₂.AxisGeneric := by
    intro e he
    rw [hS₂edges] at he
    rcases he with he | he
    · exact (hpos e he).ne'
    · exact hg e he.1
  have hneg : S₂.negEdges = S.negEdges := by
    ext e
    simp only [negEdges, mem_ofPred_eq, hS₂edges, mem_union, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨he | he, hlt⟩
      · exact absurd (hpos e he) (not_lt.2 hlt.le)
      · exact ⟨he.1, hlt⟩
    · rintro ⟨he, hlt⟩
      refine ⟨Or.inr ⟨he, ?_⟩, hlt⟩
      rintro rfl
      exact absurd hUW (not_lt.2 hlt.le)
  refine ⟨⟨hS, hg, hS₂, hS₂g, hneg,
    Function.update S i (U :: Y :: W :: (post ++ pre)),
    Function.update S i (Y :: D :: W :: ((post ++ pre) ++ [U])), ?_, ?_, ?_⟩, hS₂edges⟩
  · exact ⟨i, U, W, Y, post ++ pre, isRotated_mid hrot, hline, hfree, rfl⟩
  · refine ⟨i, Y, W, D, (post ++ pre) ++ [U], ?_, hYW, hYD, hDW, ?_, ?_⟩
    · rw [Function.update_self]
      exact List.isRotated_append (l := [U]) (l' := Y :: W :: (post ++ pre))
    · rw [(rot_update_mid S i U Y W pre post).carrier_eq]
      exact htooth
    · rw [Function.update_idem]
  · refine rot_update S i ?_
    have h := List.isRotated_append (l := Y :: D :: W :: post) (l' := pre ++ [U])
    simpa [List.append_assoc] using h

end Step

section Geometry

variable {A B C : R3}

/-- Two vectors from `A` to two points `B`, `C` that are not on a line with `A` are linearly
independent. -/
theorem eq_zero_of_smul_add_smul (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) {b c : ℝ}
    (h : b • (B - A) + c • (C - A) = 0) : b = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    by_contra hc
    apply hC (-b / c)
    have h1 : c • C = c • (A + (-b / c) • (B - A)) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hc]
      have h3 : c • C - (c • A + (-b) • (B - A)) = b • (B - A) + c • (C - A) := by module
      rw [← sub_eq_zero, h3, h]
    exact smul_right_injective _ hc h1
  subst hc
  rw [zero_smul, add_zero] at h
  rcases smul_eq_zero.1 h with h | h
  · exact ⟨h, rfl⟩
  · exact absurd (sub_eq_zero.1 h).symm hAB

/-- The coordinates of a point of the plane through `A`, `B`, `C` with respect to `B - A` and
`C - A` are unique. -/
theorem coords_unique (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) {b c b' c' : ℝ}
    (h : A + b • (B - A) + c • (C - A) = A + b' • (B - A) + c' • (C - A)) :
    b = b' ∧ c = c' := by
  have h1 : (b - b') • (B - A) + (c - c') • (C - A) = 0 := by
    have h2 : (b - b') • (B - A) + (c - c') • (C - A) =
        (A + b • (B - A) + c • (C - A)) - (A + b' • (B - A) + c' • (C - A)) := by module
    rw [h2, h, sub_self]
  obtain ⟨h2, h3⟩ := eq_zero_of_smul_add_smul hAB hC h1
  exact ⟨by linarith, by linarith⟩

/-- A point of the line through `C` and `B`, in the coordinates of the plane through `A`, `B`,
`C`. -/
theorem lineMap_right_coords (A B C : R3) (t : ℝ) :
    AffineMap.lineMap C B t = A + t • (B - A) + (1 - t) • (C - A) := by
  rw [lineMap_eq]
  module

/-- A point of the line through `A` and `C`, in the coordinates of the plane through `A`, `B`,
`C`. -/
theorem lineMap_left_coords (A B C : R3) (t : ℝ) :
    AffineMap.lineMap A C t = A + (0 : ℝ) • (B - A) + t • (C - A) := by
  rw [lineMap_eq]
  module

/-- A point of a triangle whose vertices are given in the coordinates of the plane through `A`,
`B`, `C`. -/
theorem exists_coords_of_mem_triangle {P₁ P₂ P₃ x : R3} {β₁ γ₁ β₂ γ₂ β₃ γ₃ : ℝ}
    (h₁ : P₁ = A + β₁ • (B - A) + γ₁ • (C - A)) (h₂ : P₂ = A + β₂ • (B - A) + γ₂ • (C - A))
    (h₃ : P₃ = A + β₃ • (B - A) + γ₃ • (C - A)) (hx : x ∈ triangle P₁ P₂ P₃) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = a • P₁ + b • P₂ + c • P₃ ∧
      x = A + (a * β₁ + b * β₂ + c * β₃) • (B - A) + (a * γ₁ + b * γ₂ + c * γ₃) • (C - A) := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  refine ⟨a, b, c, ha, hb, hc, hsum, rfl, ?_⟩
  have ha' : a = 1 - b - c := by linarith
  rw [h₁, h₂, h₃, ha']
  module

/-- A point with nonnegative coordinates of sum at most one is in the triangle `A B C`. -/
theorem mem_triangle_of_coords {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : β + γ ≤ 1) :
    A + β • (B - A) + γ • (C - A) ∈ triangle A B C :=
  ⟨1 - β - γ, β, γ, by linarith, hβ, hγ, by ring, by module⟩

/-- The coordinates of `A` itself. -/
theorem self_coords (A B C : R3) : A = A + (0 : ℝ) • (B - A) + (0 : ℝ) • (C - A) := by
  module

/-- The coordinates of `B`. -/
theorem right_coords (A B C : R3) : B = A + (1 : ℝ) • (B - A) + (0 : ℝ) • (C - A) := by
  module

/-! #### The fan from `A` over the edge `C B` -/

section Right

variable {t₀ t₁ : ℝ}

/-- A point of the line `C B` is off the line through `A` and another point of the line `C B`. -/
theorem fanR_line (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht : t₀ < t₁) (u : ℝ) :
    AffineMap.lineMap C B t₀ ≠ A + u • (AffineMap.lineMap C B t₁ - A) := by
  intro h
  rw [lineMap_right_coords A B C t₀, lineMap_right_coords A B C t₁] at h
  have h1 : A + u • (A + t₁ • (B - A) + (1 - t₁) • (C - A) - A) =
      A + (u * t₁) • (B - A) + (u * (1 - t₁)) • (C - A) := by module
  rw [h1] at h
  obtain ⟨h2, h3⟩ := coords_unique hAB hC h
  have hu : u = 1 := by linarith
  rw [hu] at h2
  linarith

/-- The triangle of the fan lies in the triangle `A B C`. -/
theorem fanR_subset (ht₀ : 0 ≤ t₀) (ht : t₀ < t₁) (ht₁ : t₁ ≤ 1) :
    triangle A (AffineMap.lineMap C B t₁) (AffineMap.lineMap C B t₀) ⊆ triangle A B C := by
  intro x hx
  obtain ⟨a, b, c, ha, hb, hc, hsum, -, rfl⟩ := exists_coords_of_mem_triangle (self_coords A B C)
    (lineMap_right_coords A B C t₁) (lineMap_right_coords A B C t₀) hx
  refine mem_triangle_of_coords ?_ ?_ ?_
  · have h1 : 0 ≤ b * t₁ := mul_nonneg hb (by linarith)
    have h2 : 0 ≤ c * t₀ := mul_nonneg hc ht₀
    linarith
  · have h1 : 0 ≤ b * (1 - t₁) := mul_nonneg hb (by linarith)
    have h2 : 0 ≤ c * (1 - t₀) := mul_nonneg hc (by linarith)
    linarith
  · have h3 : a * 0 + b * t₁ + c * t₀ + (a * 0 + b * (1 - t₁) + c * (1 - t₀)) = b + c := by ring
    linarith

/-- A point of the triangle of the fan on the segment `A B` is on the edge of the fan. -/
theorem fanR_mem_segment (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht : t₀ < t₁)
    (ht₁ : t₁ ≤ 1) {x : R3}
    (hx : x ∈ triangle A (AffineMap.lineMap C B t₁) (AffineMap.lineMap C B t₀))
    (hxAB : x ∈ segment ℝ A B) : x ∈ segment ℝ A (AffineMap.lineMap C B t₁) := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hx1, hx2⟩ := exists_coords_of_mem_triangle
    (self_coords A B C) (lineMap_right_coords A B C t₁) (lineMap_right_coords A B C t₀) hx
  obtain ⟨v, -, -, hv⟩ := mem_segment_iff.1 hxAB
  have hv' : x = A + v • (B - A) + (0 : ℝ) • (C - A) := by rw [hv]; module
  rw [hv'] at hx2
  obtain ⟨-, h3⟩ := coords_unique hAB hC hx2
  have h4 : 0 ≤ b * (1 - t₁) := mul_nonneg hb (by linarith)
  have h5 : 0 ≤ c * (1 - t₀) := mul_nonneg hc (by linarith)
  have h6 : c * (1 - t₀) = 0 := by linarith
  have hc0 : c = 0 := (mul_eq_zero.1 h6).resolve_right (by linarith)
  rw [hx1, hc0, zero_smul, add_zero]
  exact ⟨a, b, ha, hb, by linarith, rfl⟩

/-- A point of the triangle of the fan that lies on the line `C B` beyond the edge of the fan is
the end point of that edge. -/
theorem fanR_eq (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht : t₀ < t₁) {x : R3}
    (hx : x ∈ triangle A (AffineMap.lineMap C B t₁) (AffineMap.lineMap C B t₀)) {u : ℝ}
    (hu : t₁ ≤ u) (hxu : x = AffineMap.lineMap C B u) : x = AffineMap.lineMap C B t₁ := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hx1, hx2⟩ := exists_coords_of_mem_triangle
    (self_coords A B C) (lineMap_right_coords A B C t₁) (lineMap_right_coords A B C t₀) hx
  rw [hxu, lineMap_right_coords A B C u] at hx2
  obtain ⟨h2, h3⟩ := coords_unique hAB hC hx2
  have ha0 : a = 0 := by linarith
  have hc0 : c = 0 := by
    have h4 : c * (t₁ - t₀) ≤ 0 := by
      have h5 : b = 1 - c := by linarith
      rw [h5] at h2
      linarith
    have h6 : 0 ≤ c * (t₁ - t₀) := mul_nonneg hc (by linarith)
    exact (mul_eq_zero.1 (le_antisymm h4 h6)).resolve_right (by linarith)
  have hb1 : b = 1 := by linarith
  rw [hx1, ha0, hc0, hb1]
  simp

/-- `cross2` from `A` to a point of the line `C B`. -/
theorem cross2_lineMap_far_right (A B C : R3) (t : ℝ) :
    cross2 A (AffineMap.lineMap C B t) = (1 - t) * cross2 A C + t * cross2 A B := by
  rw [lineMap_eq]
  simp only [cross2, lineMap_apply']
  ring

end Right

/-! #### The fan from `B` over the edge `A C` -/

section Left

variable {t₀ t₁ : ℝ}

/-- A point of the line `A C` is off the line through `B` and another point of the line `A C`. -/
theorem fanL_line (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht : t₀ < t₁) (u : ℝ) :
    AffineMap.lineMap A C t₁ ≠
      AffineMap.lineMap A C t₀ + u • (B - AffineMap.lineMap A C t₀) := by
  intro h
  rw [lineMap_left_coords A B C t₁, lineMap_left_coords A B C t₀] at h
  have h1 : A + (0 : ℝ) • (B - A) + t₀ • (C - A) + u • (B - (A + (0 : ℝ) • (B - A) + t₀ • (C - A)))
      = A + u • (B - A) + ((1 - u) * t₀) • (C - A) := by module
  rw [h1] at h
  obtain ⟨h2, h3⟩ := coords_unique hAB hC h
  rw [← h2] at h3
  linarith

/-- The triangle of the fan lies in the triangle `A B C`. -/
theorem fanL_subset (ht₀ : 0 ≤ t₀) (ht : t₀ < t₁) (ht₁ : t₁ ≤ 1) :
    triangle (AffineMap.lineMap A C t₀) B (AffineMap.lineMap A C t₁) ⊆ triangle A B C := by
  intro x hx
  obtain ⟨a, b, c, ha, hb, hc, hsum, -, rfl⟩ := exists_coords_of_mem_triangle
    (lineMap_left_coords A B C t₀) (right_coords A B C) (lineMap_left_coords A B C t₁) hx
  refine mem_triangle_of_coords ?_ ?_ ?_
  · linarith
  · have h1 : 0 ≤ a * t₀ := mul_nonneg ha ht₀
    have h2 : 0 ≤ c * t₁ := mul_nonneg hc (by linarith)
    linarith
  · have h1 : a * t₀ ≤ a := by nlinarith
    have h2 : c * t₁ ≤ c := by nlinarith
    linarith

/-- A point of the triangle of the fan on the segment `A B` is on the edge of the fan. -/
theorem fanL_mem_segment (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht₀ : 0 ≤ t₀)
    (ht : t₀ < t₁) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A C t₀) B (AffineMap.lineMap A C t₁))
    (hxAB : x ∈ segment ℝ A B) : x ∈ segment ℝ (AffineMap.lineMap A C t₀) B := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hx1, hx2⟩ := exists_coords_of_mem_triangle
    (lineMap_left_coords A B C t₀) (right_coords A B C) (lineMap_left_coords A B C t₁) hx
  obtain ⟨v, -, -, hv⟩ := mem_segment_iff.1 hxAB
  have hv' : x = A + v • (B - A) + (0 : ℝ) • (C - A) := by rw [hv]; module
  rw [hv'] at hx2
  obtain ⟨-, h3⟩ := coords_unique hAB hC hx2
  have h4 : 0 ≤ a * t₀ := mul_nonneg ha ht₀
  have h5 : 0 ≤ c * t₁ := mul_nonneg hc (by linarith)
  have h6 : c * t₁ = 0 := by linarith
  have hc0 : c = 0 := (mul_eq_zero.1 h6).resolve_right (by linarith)
  rw [hx1, hc0, zero_smul, add_zero]
  exact ⟨a, b, ha, hb, by linarith, rfl⟩

/-- A point of the triangle of the fan that lies on the line `A C` before the edge of the fan is
the starting point of that edge. -/
theorem fanL_eq (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (ht : t₀ < t₁) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A C t₀) B (AffineMap.lineMap A C t₁)) {u : ℝ}
    (hu : u ≤ t₀) (hxu : x = AffineMap.lineMap A C u) : x = AffineMap.lineMap A C t₀ := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, hx1, hx2⟩ := exists_coords_of_mem_triangle
    (lineMap_left_coords A B C t₀) (right_coords A B C) (lineMap_left_coords A B C t₁) hx
  rw [hxu, lineMap_left_coords A B C u] at hx2
  obtain ⟨h2, h3⟩ := coords_unique hAB hC hx2
  have hb0 : b = 0 := by linarith
  have hc0 : c = 0 := by
    have h4 : c * (t₁ - t₀) ≤ 0 := by
      have h5 : a = 1 - c := by linarith
      rw [h5] at h3
      linarith
    have h6 : 0 ≤ c * (t₁ - t₀) := mul_nonneg hc (by linarith)
    exact (mul_eq_zero.1 (le_antisymm h4 h6)).resolve_right (by linarith)
  have ha1 : a = 1 := by linarith
  rw [hx1, ha1, hb0, hc0]
  simp

/-- `cross2` from a point of the line `A C` to `B`. -/
theorem cross2_lineMap_far_left (A B C : R3) (t : ℝ) :
    cross2 (AffineMap.lineMap A C t) B = (1 - t) * cross2 A B + t * cross2 C B := by
  rw [lineMap_eq]
  simp only [cross2, lineMap_apply']
  ring

end Left

/-- A point of a segment between two points of a line is a point of the line, with its parameter
between the parameters of the end points. -/
theorem exists_lineMap_of_mem_segment {A B x : R3} {s s' : ℝ} (h : s ≤ s')
    (hx : x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B s')) :
    ∃ u : ℝ, s ≤ u ∧ u ≤ s' ∧ x = AffineMap.lineMap A B u := by
  obtain ⟨v, hv0, hv1, rfl⟩ := mem_segment_iff.1 hx
  refine ⟨s + v * (s' - s), ?_, ?_, ?_⟩
  · have := mul_nonneg hv0 (sub_nonneg.2 h)
    linarith
  · have : v * (s' - s) ≤ 1 * (s' - s) := mul_le_mul_of_nonneg_right hv1 (sub_nonneg.2 h)
    linarith
  · rw [lineMap_eq, lineMap_eq, lineMap_eq]
    module

end Geometry

/-! ### Teeth of a sawtooth -/

/-- The base of every tooth of a sawtooth that starts at the point of parameter `t₀` is a piece
of the edge between two parameters in `[t₀, 1]`. -/
theorem sawTeeth_param {A B : R3} (D : R3) :
    ∀ (ts : List (R3 × ℝ)) (t₀ : ℝ), t₀ < 1 → (∀ p ∈ ts, t₀ < p.2) → (∀ p ∈ ts, p.2 < 1) →
      (ts.map Prod.snd).Pairwise (· < ·) →
      ∀ T ∈ sawTeeth A B (AffineMap.lineMap A B t₀) ts D, ∃ s s' : ℝ, t₀ ≤ s ∧ s < s' ∧ s' ≤ 1 ∧
        T.1 = AffineMap.lineMap A B s ∧ T.2.2 = AffineMap.lineMap A B s' := by
  intro ts
  induction ts with
  | nil =>
    intro t₀ ht₀ _ _ _ T hT
    simp only [sawTeeth, List.mem_singleton] at hT
    subst hT
    exact ⟨t₀, 1, le_rfl, ht₀, le_rfl, rfl, (AffineMap.lineMap_apply_one A B).symm⟩
  | cons p ts ih =>
    intro t₀ ht₀ hlt hlt1 hsorted T hT
    have hp : t₀ < p.2 := hlt p (by simp)
    have hp1 : p.2 < 1 := hlt1 p (by simp)
    simp only [sawTeeth, List.mem_cons] at hT
    rcases hT with rfl | hT
    · exact ⟨t₀, p.2, le_rfl, hp, hp1.le, rfl, rfl⟩
    · rw [List.map_cons, List.pairwise_cons] at hsorted
      obtain ⟨s, s', h1, h2, h3, h4, h5⟩ := ih p.2 hp1
        (fun q hq => hsorted.1 q.2 (List.mem_map_of_mem hq))
        (fun q hq => hlt1 q (List.mem_cons_of_mem _ hq)) hsorted.2 T hT
      exact ⟨s, s', by linarith, h2, h3, h4, h5⟩

/-- The union of the triangles of a list of teeth. -/
def teethRegion (teeth : List (R3 × R3 × R3)) : Set R3 :=
  {x | ∃ T ∈ teeth, x ∈ triangle T.1 T.2.2 T.2.1}

/-! ### The fan from the starting point of the old edge -/

section FanRight

variable {P : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}

/-- One step of the fan from `A`: the edge from `A` to the point of parameter `t₁` of the
negative edge `C B` is replaced by the edge from `A` to the point of parameter `t₀ < t₁` and a
tooth over the piece of `C B` between the two points. -/
theorem fan_right_step (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hAB : 0 < cross2 A B) (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0)
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    {S : PolyLink n} {post : List R3} {V : Set R3} {t₀ t₁ : ℝ} {D₁ : R3} (ht₀ : 0 ≤ t₀)
    (ht : t₀ < t₁) (ht₁ : t₁ ≤ 1) (hS : S.Embedded) (hSg : S.AxisGeneric)
    (hSrot : (S i).IsRotated (A :: AffineMap.lineMap C B t₁ :: post))
    (hSedges : ∀ e ∈ S.edges, e = (A, AffineMap.lineMap C B t₁) ∨
      (e ∈ P.edges ∧ e ≠ (A, B)) ∨ segment ℝ e.1 e.2 ⊆ V)
    (hV1 : ∀ x ∈ V, x ∈ triangle A B C → ∃ u : ℝ, t₁ ≤ u ∧ x = AffineMap.lineMap C B u)
    (hV2 : ∀ x ∈ triangle (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁) D₁, x ∈ V →
      x ∈ segment ℝ (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁))
    (hpos : 0 < cross2 (AffineMap.lineMap C B t₀) D₁ ∧ 0 < cross2 D₁ (AffineMap.lineMap C B t₁))
    (hfreeM : ∀ x ∈ triangle (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁) D₁,
      x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁))
    (hfan : ∀ x ∈ triangle (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁) D₁,
      x ∈ triangle A B C → x ∈ segment ℝ (AffineMap.lineMap C B t₀) (AffineMap.lineMap C B t₁)) :
    StabStep S (Function.update S i
        (A :: AffineMap.lineMap C B t₀ :: D₁ :: AffineMap.lineMap C B t₁ :: post)) ∧
      edges (Function.update S i
        (A :: AffineMap.lineMap C B t₀ :: D₁ :: AffineMap.lineMap C B t₁ :: post)) =
        {(A, AffineMap.lineMap C B t₀), (AffineMap.lineMap C B t₀, D₁),
          (D₁, AffineMap.lineMap C B t₁)} ∪ (S.edges \ {(A, AffineMap.lineMap C B t₁)}) := by
  have hABne : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated hrot)
  set X : R3 := AffineMap.lineMap C B t₀ with hX
  set W : R3 := AffineMap.lineMap C B t₁ with hW
  have hsub : triangle A W X ⊆ triangle A B C := fanR_subset ht₀ ht ht₁
  have hAW : 0 < cross2 A W := by
    rw [hW, cross2_lineMap_far_right]
    have h1 : 0 ≤ (1 - t₁) * cross2 A C := mul_nonneg (by linarith) hAC.le
    have h2 : 0 < t₁ * cross2 A B := mul_pos (by linarith) hAB
    linarith
  have hAX : 0 < cross2 A X := by
    rw [hX, cross2_lineMap_far_right]
    have h1 : 0 < (1 - t₀) * cross2 A C := mul_pos (by linarith) hAC
    have h2 : 0 ≤ t₀ * cross2 A B := mul_nonneg ht₀ hAB.le
    linarith
  have hXW : cross2 X W < 0 := by
    rw [hX, hW, cross2_lineMap_right C B t₁ (by linarith)]
    exact mul_neg_of_pos_of_neg (by linarith) hCB
  have hSrot' : (S i).IsRotated ([] ++ A :: W :: post) := hSrot
  have hfree' : ∀ x ∈ triangle A W X, x ∈ S.carrier → x ∈ segment ℝ A W := by
    rintro x hx ⟨e, he, hxe⟩
    rcases hSedges e he with rfl | ⟨heP, -⟩ | hV
    · exact hxe
    · exact fanR_mem_segment hABne hC ht ht₁ hx (hfree x (hsub hx) ⟨e, heP, hxe⟩)
    · obtain ⟨u, hu, hxu⟩ := hV1 x (hV hxe) (hsub hx)
      rw [fanR_eq hABne hC ht hx hu hxu]
      exact right_mem_segment ℝ _ _
  have htooth : ∀ x ∈ triangle X W D₁,
      x ∈ carrier (Function.update S i ([] ++ A :: X :: W :: post)) → x ∈ segment ℝ X W := by
    intro x hx hxc
    rcases carrier_insert_mid_subset hS hSrot' X hxc with ⟨e, he, hxe⟩ | hxe | hxe
    · rcases hSedges e he with rfl | ⟨heP, hne⟩ | hV
      · exact hfan x hx (hsub (segment_subset_triangle A W X hxe))
      · exact hfreeM x hx
          ⟨e, (mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨heP, hne⟩)), hxe⟩
      · exact hV2 x hx (hV hxe)
    · exact hfan x hx (hsub (segment_left_subset_triangle A W X hxe))
    · exact hxe
  exact stabStep_right (pre := []) hS hSg hSrot' hAW hAX hXW hpos.1 hpos.2
    (fanR_line hABne hC ht) hfree' htooth

/-- The fan from `A`, for the teeth of a sawtooth from the point of parameter `t₀` on. -/
theorem fan_right_aux (hP : P.Embedded) (hg : P.AxisGeneric)
    (hrot : (P i).IsRotated (A :: B :: l)) (hAB : 0 < cross2 A B) (hAC : 0 < cross2 A C)
    (hCB : cross2 C B < 0) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) (D : R3) :
    ∀ (ts : List (R3 × ℝ)) (t₀ : ℝ), 0 ≤ t₀ → t₀ < 1 → (∀ p ∈ ts, t₀ < p.2) →
      (∀ p ∈ ts, p.2 < 1) → (ts.map Prod.snd).Pairwise (· < ·) →
      TeethFree (carrier (Function.update P i (A :: C :: B :: l)))
        (sawTeeth C B (AffineMap.lineMap C B t₀) ts D) →
      (∀ T ∈ sawTeeth C B (AffineMap.lineMap C B t₀) ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ triangle A B C → x ∈ segment ℝ T.1 T.2.2) →
      Relation.ReflTransGen StabStep P (Function.update P i
          (A :: AffineMap.lineMap C B t₀ :: (sawInner C B ts D ++ B :: l))) ∧
        Embedded (Function.update P i
          (A :: AffineMap.lineMap C B t₀ :: (sawInner C B ts D ++ B :: l))) ∧
        AxisGeneric (Function.update P i
          (A :: AffineMap.lineMap C B t₀ :: (sawInner C B ts D ++ B :: l))) ∧
        ∀ e ∈ edges (Function.update P i
            (A :: AffineMap.lineMap C B t₀ :: (sawInner C B ts D ++ B :: l))),
          e = (A, AffineMap.lineMap C B t₀) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) ∨
            segment ℝ e.1 e.2 ⊆ teethRegion (sawTeeth C B (AffineMap.lineMap C B t₀) ts D) := by
  intro ts
  induction ts with
  | nil =>
    intro t₀ ht₀ ht₀1 _ _ _ hF hfan
    set X : R3 := AffineMap.lineMap C B t₀ with hX
    have hB : AffineMap.lineMap C B (1 : ℝ) = B := AffineMap.lineMap_apply_one C B
    have hmem : (X, D, B) ∈ sawTeeth C B X [] D := by simp [sawTeeth]
    have hrot1 : (P i).IsRotated (A :: AffineMap.lineMap C B (1 : ℝ) :: l) := by rwa [hB]
    have hPedges : ∀ e ∈ P.edges, e = (A, AffineMap.lineMap C B (1 : ℝ)) ∨
        (e ∈ P.edges ∧ e ≠ (A, B)) ∨ segment ℝ e.1 e.2 ⊆ (∅ : Set R3) := by
      intro e he
      by_cases h : e = (A, B)
      · exact Or.inl (by rw [hB]; exact h)
      · exact Or.inr (Or.inl ⟨he, h⟩)
    have h1 : 0 < cross2 X D ∧ 0 < cross2 D (AffineMap.lineMap C B (1 : ℝ)) := by
      rw [hB]
      exact hF.pos (X, D, B) hmem
    have h2 : ∀ x ∈ triangle X (AffineMap.lineMap C B (1 : ℝ)) D,
        x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
        x ∈ segment ℝ X (AffineMap.lineMap C B (1 : ℝ)) := by
      rw [hB]
      exact hF.free (X, D, B) hmem
    have h3 : ∀ x ∈ triangle X (AffineMap.lineMap C B (1 : ℝ)) D, x ∈ triangle A B C →
        x ∈ segment ℝ X (AffineMap.lineMap C B (1 : ℝ)) := by
      rw [hB]
      exact hfan (X, D, B) hmem
    have hstep := fan_right_step hP hrot hAB hAC hCB hC hfree (S := P) (post := l)
      (V := ∅) (t₀ := t₀) (t₁ := 1) (D₁ := D) ht₀ ht₀1 le_rfl hP hg hrot1 hPedges
      (fun x hx => absurd hx (notMem_empty x)) (fun x _ hx => absurd hx (notMem_empty x))
      h1 h2 h3
    rw [hB] at hstep
    obtain ⟨hstab, hedges⟩ := hstep
    have hlist : A :: X :: (sawInner C B [] D ++ B :: l) = A :: X :: D :: B :: l := by
      simp [sawInner]
    rw [hlist]
    refine ⟨Relation.ReflTransGen.single hstab, hstab.2.2.1, hstab.2.2.2.1, fun e he => ?_⟩
    rw [hedges] at he
    rcases he with (rfl | rfl | rfl) | he
    · exact Or.inl rfl
    · exact Or.inr (Or.inr fun x hx => ⟨(X, D, B), hmem, segment_left_subset_triangle X B D hx⟩)
    · exact Or.inr (Or.inr fun x hx => ⟨(X, D, B), hmem, segment_right_subset_triangle X B D hx⟩)
    · exact Or.inr (Or.inl ⟨he.1, he.2⟩)
  | cons p ts ih =>
    intro t₀ ht₀ ht₀1 hlt hlt1 hsorted hF hfan
    obtain ⟨D₁, t₁⟩ := p
    have ht₀₁ : t₀ < t₁ := hlt (D₁, t₁) (by simp)
    have ht₁ : t₁ < 1 := hlt1 (D₁, t₁) (by simp)
    set X : R3 := AffineMap.lineMap C B t₀ with hX
    set x₁ : R3 := AffineMap.lineMap C B t₁ with hx₁
    have hteeth : sawTeeth C B X ((D₁, t₁) :: ts) D = (X, D₁, x₁) :: sawTeeth C B x₁ ts D := rfl
    rw [hteeth] at hF hfan
    have hsorted' : (ts.map Prod.snd).Pairwise (· < ·) := by
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.2
    have hlt' : ∀ q ∈ ts, t₁ < q.2 := by
      intro q hq
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.1 q.2 (List.mem_map_of_mem hq)
    have hlt1' : ∀ q ∈ ts, q.2 < 1 := fun q hq => hlt1 q (List.mem_cons_of_mem _ hq)
    have hF' : TeethFree (carrier (Function.update P i (A :: C :: B :: l)))
        (sawTeeth C B x₁ ts D) :=
      ⟨fun T hT => hF.pos T (List.mem_cons_of_mem _ hT),
        fun T hT => hF.free T (List.mem_cons_of_mem _ hT), (List.pairwise_cons.1 hF.disjoint).2⟩
    obtain ⟨hchain, hR₀, hR₀g, hR₀edges⟩ := ih t₁ (by linarith) ht₁ hlt' hlt1' hsorted' hF'
      (fun T hT => hfan T (List.mem_cons_of_mem _ hT))
    set post : List R3 := sawInner C B ts D ++ B :: l with hpost
    set R₀ : PolyLink n := Function.update P i (A :: x₁ :: post) with hR₀def
    have hR₀rot : (R₀ i).IsRotated (A :: x₁ :: post) := by
      rw [hR₀def, Function.update_self]
    have hV1 : ∀ x ∈ teethRegion (sawTeeth C B x₁ ts D), x ∈ triangle A B C →
        ∃ u : ℝ, t₁ ≤ u ∧ x = AffineMap.lineMap C B u := by
      rintro x ⟨T, hT, hxT⟩ hxABC
      obtain ⟨s, s', h1, h2, -, h4, h5⟩ := sawTeeth_param D ts t₁ ht₁ hlt' hlt1' hsorted' T hT
      have hxs := hfan T (List.mem_cons_of_mem _ hT) x hxT hxABC
      rw [h4, h5] at hxs
      obtain ⟨u, hu, -, hxu⟩ := exists_lineMap_of_mem_segment h2.le hxs
      exact ⟨u, by linarith, hxu⟩
    have hV2 : ∀ x ∈ triangle X x₁ D₁, x ∈ teethRegion (sawTeeth C B x₁ ts D) →
        x ∈ segment ℝ X x₁ := by
      rintro x hx ⟨T, hT, hxT⟩
      exact ((List.pairwise_cons.1 hF.disjoint).1 T hT x hx hxT).1
    have hmem : (X, D₁, x₁) ∈ (X, D₁, x₁) :: sawTeeth C B x₁ ts D := List.mem_cons_self
    obtain ⟨hstab, hedges⟩ := fan_right_step hP hrot hAB hAC hCB hC hfree (S := R₀)
      (post := post) (V := teethRegion (sawTeeth C B x₁ ts D)) (t₀ := t₀) (t₁ := t₁) (D₁ := D₁)
      ht₀ ht₀₁ ht₁.le hR₀ hR₀g hR₀rot hR₀edges hV1 hV2 (hF.pos (X, D₁, x₁) hmem)
      (hF.free (X, D₁, x₁) hmem) (hfan (X, D₁, x₁) hmem)
    have hlist : Function.update R₀ i (A :: X :: D₁ :: x₁ :: post) =
        Function.update P i (A :: X :: (sawInner C B ((D₁, t₁) :: ts) D ++ B :: l)) := by
      rw [hR₀def, Function.update_idem]
      simp [sawInner, hpost, hx₁]
    rw [hlist] at hstab hedges
    refine ⟨hchain.tail hstab, hstab.2.2.1, hstab.2.2.2.1, fun e he => ?_⟩
    rw [hedges] at he
    rcases he with (rfl | rfl | rfl) | he
    · exact Or.inl rfl
    · exact Or.inr (Or.inr fun x hx => ⟨(X, D₁, x₁), hmem,
        segment_left_subset_triangle X x₁ D₁ hx⟩)
    · exact Or.inr (Or.inr fun x hx => ⟨(X, D₁, x₁), hmem,
        segment_right_subset_triangle X x₁ D₁ hx⟩)
    · rcases hR₀edges e he.1 with h | h | h
      · exact absurd h he.2
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr fun x hx => ?_)
        obtain ⟨T, hT, hxT⟩ := h hx
        exact ⟨T, List.mem_cons_of_mem _ hT, hxT⟩

/-- **The fan from the starting point of the old edge.**  A triangle move replaces the positive
edge `A B` of the link `P` by the positive edge `A C` and the negative edge `C B`, and a sawtooth
is given on `C B` whose teeth meet the triangle `A B C` only in points of their bases.  Then the
link with the sawtooth arises from `P` by stabilisation steps, one for each tooth. -/
theorem fan_right (hP : P.Embedded) (hg : P.AxisGeneric) (hrot : (P i).IsRotated (A :: B :: l))
    (hAB : 0 < cross2 A B) (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0)
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) {ts : List (R3 × ℝ)}
    {D : R3} (hs : IsSawtooth (Function.update P i (A :: C :: B :: l)) C B ts D)
    (hfan : ∀ T ∈ sawTeeth C B C ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle A B C →
      x ∈ segment ℝ T.1 T.2.2) :
    Relation.ReflTransGen StabStep P
      (Function.update P i (A :: C :: (sawInner C B ts D ++ B :: l))) := by
  have h0 : AffineMap.lineMap C B (0 : ℝ) = C := AffineMap.lineMap_apply_zero C B
  have h := fan_right_aux hP hg hrot hAB hAC hCB hC hfree D ts 0 le_rfl zero_lt_one
    (fun p hp => (hs.mem_Ioo p hp).1) (fun p hp => (hs.mem_Ioo p hp).2) hs.sorted
    (by rw [h0]; exact hs.teethFree) (by rw [h0]; exact hfan)
  rw [h0] at h
  exact h.1

end FanRight

/-! ### The fan from the end point of the old edge -/

section FanLeft

variable {P : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}

/-- One step of the fan from `B`: the edge from the point of parameter `t₀` of the negative edge
`A C` to `B` is replaced by a tooth over the piece of `A C` up to the point of parameter
`t₁ > t₀` and the edge from that point to `B`. -/
theorem fan_left_step (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hAB : 0 < cross2 A B) (hAC : cross2 A C < 0) (hCB : 0 < cross2 C B)
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    {S : PolyLink n} {pre : List R3} {V : Set R3} {t₀ t₁ : ℝ} {D₁ : R3} (ht₀ : 0 ≤ t₀)
    (ht : t₀ < t₁) (ht₁ : t₁ ≤ 1) (hS : S.Embedded) (hSg : S.AxisGeneric)
    (hSrot : (S i).IsRotated (pre ++ AffineMap.lineMap A C t₀ :: B :: l))
    (hSedges : ∀ e ∈ S.edges, e = (AffineMap.lineMap A C t₀, B) ∨
      (e ∈ P.edges ∧ e ≠ (A, B)) ∨ segment ℝ e.1 e.2 ⊆ V)
    (hV1 : ∀ x ∈ V, x ∈ triangle A B C → ∃ u : ℝ, u ≤ t₀ ∧ x = AffineMap.lineMap A C u)
    (hV2 : ∀ x ∈ triangle (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁) D₁, x ∈ V →
      x ∈ segment ℝ (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁))
    (hpos : 0 < cross2 (AffineMap.lineMap A C t₀) D₁ ∧ 0 < cross2 D₁ (AffineMap.lineMap A C t₁))
    (hfreeM : ∀ x ∈ triangle (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁) D₁,
      x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
      x ∈ segment ℝ (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁))
    (hfan : ∀ x ∈ triangle (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁) D₁,
      x ∈ triangle A B C → x ∈ segment ℝ (AffineMap.lineMap A C t₀) (AffineMap.lineMap A C t₁)) :
    StabStep S (Function.update S i
        (pre ++ AffineMap.lineMap A C t₀ :: D₁ :: AffineMap.lineMap A C t₁ :: B :: l)) ∧
      edges (Function.update S i
        (pre ++ AffineMap.lineMap A C t₀ :: D₁ :: AffineMap.lineMap A C t₁ :: B :: l)) =
        {(AffineMap.lineMap A C t₀, D₁), (D₁, AffineMap.lineMap A C t₁),
          (AffineMap.lineMap A C t₁, B)} ∪ (S.edges \ {(AffineMap.lineMap A C t₀, B)}) := by
  have hABne : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated hrot)
  set X : R3 := AffineMap.lineMap A C t₀ with hX
  set Y : R3 := AffineMap.lineMap A C t₁ with hY
  have hsub : triangle X B Y ⊆ triangle A B C := fanL_subset ht₀ ht ht₁
  have hXB : 0 < cross2 X B := by
    rw [hX, cross2_lineMap_far_left]
    have h1 : 0 < (1 - t₀) * cross2 A B := mul_pos (by linarith) hAB
    have h2 : 0 ≤ t₀ * cross2 C B := mul_nonneg ht₀ hCB.le
    linarith
  have hYB : 0 < cross2 Y B := by
    rw [hY, cross2_lineMap_far_left]
    have h1 : 0 ≤ (1 - t₁) * cross2 A B := mul_nonneg (by linarith) hAB.le
    have h2 : 0 < t₁ * cross2 C B := mul_pos (by linarith) hCB
    linarith
  have hXY : cross2 X Y < 0 := by
    rw [hX, hY, cross2_lineMap_right A C t₁ (by linarith)]
    exact mul_neg_of_pos_of_neg (by linarith) hAC
  have hfree' : ∀ x ∈ triangle X B Y, x ∈ S.carrier → x ∈ segment ℝ X B := by
    rintro x hx ⟨e, he, hxe⟩
    rcases hSedges e he with rfl | ⟨heP, -⟩ | hV
    · exact hxe
    · exact fanL_mem_segment hABne hC ht₀ ht hx (hfree x (hsub hx) ⟨e, heP, hxe⟩)
    · obtain ⟨u, hu, hxu⟩ := hV1 x (hV hxe) (hsub hx)
      rw [fanL_eq hABne hC ht hx hu hxu]
      exact left_mem_segment ℝ _ _
  have htooth : ∀ x ∈ triangle X Y D₁,
      x ∈ carrier (Function.update S i (pre ++ X :: Y :: B :: l)) → x ∈ segment ℝ X Y := by
    intro x hx hxc
    rcases carrier_insert_mid_subset hS hSrot Y hxc with ⟨e, he, hxe⟩ | hxe | hxe
    · rcases hSedges e he with rfl | ⟨heP, hne⟩ | hV
      · exact hfan x hx (hsub (segment_subset_triangle X B Y hxe))
      · exact hfreeM x hx
          ⟨e, (mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨heP, hne⟩)), hxe⟩
      · exact hV2 x hx (hV hxe)
    · exact hxe
    · exact hfan x hx (hsub (segment_right_subset_triangle X B Y hxe))
  exact stabStep_left hS hSg hSrot hXB hXY hYB hpos.1 hpos.2 (fanL_line hABne hC ht) hfree'
    htooth

/-- The fan from `B`, for the teeth of a sawtooth from the point of parameter `t₀` on. -/
theorem fan_left_aux (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hAB : 0 < cross2 A B) (hAC : cross2 A C < 0) (hCB : 0 < cross2 C B)
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) (D : R3) :
    ∀ (ts : List (R3 × ℝ)) (S : PolyLink n) (pre : List R3) (V : Set R3) (t₀ : ℝ), 0 ≤ t₀ →
      t₀ < 1 → (∀ p ∈ ts, t₀ < p.2) → (∀ p ∈ ts, p.2 < 1) →
      (ts.map Prod.snd).Pairwise (· < ·) → S.Embedded → S.AxisGeneric →
      (S i).IsRotated (pre ++ AffineMap.lineMap A C t₀ :: B :: l) →
      (∀ e ∈ S.edges, e = (AffineMap.lineMap A C t₀, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) ∨
        segment ℝ e.1 e.2 ⊆ V) →
      (∀ x ∈ V, x ∈ triangle A B C → ∃ u : ℝ, u ≤ t₀ ∧ x = AffineMap.lineMap A C u) →
      (∀ T ∈ sawTeeth A C (AffineMap.lineMap A C t₀) ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ V → x ∈ segment ℝ T.1 T.2.2) →
      TeethFree (carrier (Function.update P i (A :: C :: B :: l)))
        (sawTeeth A C (AffineMap.lineMap A C t₀) ts D) →
      (∀ T ∈ sawTeeth A C (AffineMap.lineMap A C t₀) ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ triangle A B C → x ∈ segment ℝ T.1 T.2.2) →
      Relation.ReflTransGen StabStep S (Function.update S i
        (pre ++ AffineMap.lineMap A C t₀ :: (sawInner A C ts D ++ C :: B :: l))) := by
  intro ts
  induction ts with
  | nil =>
    intro S pre V t₀ ht₀ ht₀1 _ _ _ hS hSg hSrot hSedges hV1 hV2 hF hfan
    set X : R3 := AffineMap.lineMap A C t₀ with hX
    have hC1 : AffineMap.lineMap A C (1 : ℝ) = C := AffineMap.lineMap_apply_one A C
    have hmem : (X, D, C) ∈ sawTeeth A C X [] D := by simp [sawTeeth]
    have h0 : ∀ x ∈ triangle X (AffineMap.lineMap A C (1 : ℝ)) D, x ∈ V →
        x ∈ segment ℝ X (AffineMap.lineMap A C (1 : ℝ)) := by
      rw [hC1]
      exact hV2 (X, D, C) hmem
    have h1 : 0 < cross2 X D ∧ 0 < cross2 D (AffineMap.lineMap A C (1 : ℝ)) := by
      rw [hC1]
      exact hF.pos (X, D, C) hmem
    have h2 : ∀ x ∈ triangle X (AffineMap.lineMap A C (1 : ℝ)) D,
        x ∈ carrier (Function.update P i (A :: C :: B :: l)) →
        x ∈ segment ℝ X (AffineMap.lineMap A C (1 : ℝ)) := by
      rw [hC1]
      exact hF.free (X, D, C) hmem
    have h3 : ∀ x ∈ triangle X (AffineMap.lineMap A C (1 : ℝ)) D, x ∈ triangle A B C →
        x ∈ segment ℝ X (AffineMap.lineMap A C (1 : ℝ)) := by
      rw [hC1]
      exact hfan (X, D, C) hmem
    have hstep := fan_left_step hP hrot hAB hAC hCB hC hfree (S := S) (pre := pre) (V := V)
      (t₀ := t₀) (t₁ := 1) (D₁ := D) ht₀ ht₀1 le_rfl hS hSg hSrot hSedges hV1 h0 h1 h2 h3
    rw [hC1] at hstep
    have hlist : pre ++ X :: (sawInner A C [] D ++ C :: B :: l) = pre ++ X :: D :: C :: B :: l := by
      simp [sawInner]
    rw [hlist]
    exact Relation.ReflTransGen.single hstep.1
  | cons p ts ih =>
    intro S pre V t₀ ht₀ ht₀1 hlt hlt1 hsorted hS hSg hSrot hSedges hV1 hV2 hF hfan
    obtain ⟨D₁, t₁⟩ := p
    have ht₀₁ : t₀ < t₁ := hlt (D₁, t₁) (by simp)
    have ht₁ : t₁ < 1 := hlt1 (D₁, t₁) (by simp)
    set X : R3 := AffineMap.lineMap A C t₀ with hX
    set x₁ : R3 := AffineMap.lineMap A C t₁ with hx₁
    have hteeth : sawTeeth A C X ((D₁, t₁) :: ts) D = (X, D₁, x₁) :: sawTeeth A C x₁ ts D := rfl
    rw [hteeth] at hF hfan hV2
    have hsorted' : (ts.map Prod.snd).Pairwise (· < ·) := by
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.2
    have hlt' : ∀ q ∈ ts, t₁ < q.2 := by
      intro q hq
      rw [List.map_cons, List.pairwise_cons] at hsorted
      exact hsorted.1 q.2 (List.mem_map_of_mem hq)
    have hlt1' : ∀ q ∈ ts, q.2 < 1 := fun q hq => hlt1 q (List.mem_cons_of_mem _ hq)
    have hmem : (X, D₁, x₁) ∈ (X, D₁, x₁) :: sawTeeth A C x₁ ts D := List.mem_cons_self
    obtain ⟨hstab, hedges⟩ := fan_left_step hP hrot hAB hAC hCB hC hfree (S := S) (pre := pre)
      (V := V) (t₀ := t₀) (t₁ := t₁) (D₁ := D₁) ht₀ ht₀₁ ht₁.le hS hSg hSrot hSedges hV1
      (hV2 (X, D₁, x₁) hmem) (hF.pos (X, D₁, x₁) hmem) (hF.free (X, D₁, x₁) hmem)
      (hfan (X, D₁, x₁) hmem)
    set S' : PolyLink n := Function.update S i (pre ++ X :: D₁ :: x₁ :: B :: l) with hS'def
    have hS'rot : (S' i).IsRotated ((pre ++ [X, D₁]) ++ x₁ :: B :: l) := by
      rw [hS'def, Function.update_self, List.append_assoc]
      exact List.IsRotated.refl _
    have hS'edges : ∀ e ∈ S'.edges, e = (x₁, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) ∨
        segment ℝ e.1 e.2 ⊆ V ∪ triangle X x₁ D₁ := by
      intro e he
      rw [hedges] at he
      rcases he with (rfl | rfl | rfl) | he
      · exact Or.inr (Or.inr fun x hx => Or.inr (segment_left_subset_triangle X x₁ D₁ hx))
      · exact Or.inr (Or.inr fun x hx => Or.inr (segment_right_subset_triangle X x₁ D₁ hx))
      · exact Or.inl rfl
      · rcases hSedges e he.1 with h | h | h
        · exact absurd h he.2
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr fun x hx => Or.inl (h hx))
    have hV1' : ∀ x ∈ V ∪ triangle X x₁ D₁, x ∈ triangle A B C →
        ∃ u : ℝ, u ≤ t₁ ∧ x = AffineMap.lineMap A C u := by
      rintro x (hx | hx) hxABC
      · obtain ⟨u, hu, hxu⟩ := hV1 x hx hxABC
        exact ⟨u, by linarith, hxu⟩
      · obtain ⟨u, -, hu, hxu⟩ := exists_lineMap_of_mem_segment ht₀₁.le
          (hfan (X, D₁, x₁) hmem x hx hxABC)
        exact ⟨u, hu, hxu⟩
    have hV2' : ∀ T ∈ sawTeeth A C x₁ ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1,
        x ∈ V ∪ triangle X x₁ D₁ → x ∈ segment ℝ T.1 T.2.2 := by
      rintro T hT x hxT (hx | hx)
      · exact hV2 T (List.mem_cons_of_mem _ hT) x hxT hx
      · exact ((List.pairwise_cons.1 hF.disjoint).1 T hT x hx hxT).2
    have hF' : TeethFree (carrier (Function.update P i (A :: C :: B :: l)))
        (sawTeeth A C x₁ ts D) :=
      ⟨fun T hT => hF.pos T (List.mem_cons_of_mem _ hT),
        fun T hT => hF.free T (List.mem_cons_of_mem _ hT), (List.pairwise_cons.1 hF.disjoint).2⟩
    have hrest := ih S' (pre ++ [X, D₁]) (V ∪ triangle X x₁ D₁) t₁ (by linarith) ht₁ hlt' hlt1'
      hsorted' hstab.2.2.1 hstab.2.2.2.1 hS'rot hS'edges hV1' hV2' hF'
      (fun T hT => hfan T (List.mem_cons_of_mem _ hT))
    have hlist : Function.update S' i
        ((pre ++ [X, D₁]) ++ x₁ :: (sawInner A C ts D ++ C :: B :: l)) =
        Function.update S i (pre ++ X :: (sawInner A C ((D₁, t₁) :: ts) D ++ C :: B :: l)) := by
      rw [hS'def, Function.update_idem]
      simp [sawInner, hx₁]
    rw [hlist] at hrest
    exact Relation.ReflTransGen.head hstab hrest

/-- **The fan from the end point of the old edge.**  A triangle move replaces the positive edge
`A B` of the link `P` by the negative edge `A C` and the positive edge `C B`, and a sawtooth is
given on `A C` whose teeth meet the triangle `A B C` only in points of their bases.  Then the
link with the sawtooth arises from `P` by stabilisation steps, one for each tooth. -/
theorem fan_left (hP : P.Embedded) (hg : P.AxisGeneric) (hrot : (P i).IsRotated (A :: B :: l))
    (hAB : 0 < cross2 A B) (hAC : cross2 A C < 0) (hCB : 0 < cross2 C B)
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) {ts : List (R3 × ℝ)}
    {D : R3} (hs : IsSawtooth (Function.update P i (A :: C :: B :: l)) A C ts D)
    (hfan : ∀ T ∈ sawTeeth A C A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle A B C →
      x ∈ segment ℝ T.1 T.2.2) :
    Relation.ReflTransGen StabStep P
      (Function.update P i (A :: (sawInner A C ts D ++ C :: B :: l))) := by
  have h0 : AffineMap.lineMap A C (0 : ℝ) = A := AffineMap.lineMap_apply_zero A C
  have hPedges : ∀ e ∈ P.edges, e = (AffineMap.lineMap A C (0 : ℝ), B) ∨
      (e ∈ P.edges ∧ e ≠ (A, B)) ∨ segment ℝ e.1 e.2 ⊆ (∅ : Set R3) := by
    intro e he
    by_cases h : e = (A, B)
    · exact Or.inl (by rw [h0]; exact h)
    · exact Or.inr (Or.inl ⟨he, h⟩)
  have h := fan_left_aux hP hrot hAB hAC hCB hC hfree D ts P [] ∅ 0 le_rfl zero_lt_one
    (fun p hp => (hs.mem_Ioo p hp).1) (fun p hp => (hs.mem_Ioo p hp).2) hs.sorted hP hg
    (by rw [h0]; exact hrot) hPedges (fun x hx => absurd hx (notMem_empty x))
    (fun T _ x _ hx => absurd hx (notMem_empty x)) (by rw [h0]; exact hs.teethFree)
    (by rw [h0]; exact hfan)
  rw [h0] at h
  exact h

end FanLeft

/-! ### Apexes off the half-plane of the far vertex -/

/-- The apex of every tooth of a sawtooth is one of the apexes of its data. -/
theorem sawTeeth_apex_mem {A B : R3} (D : R3) :
    ∀ (ts : List (R3 × ℝ)) (X : R3), ∀ T ∈ sawTeeth A B X ts D,
      T.2.1 ∈ D :: ts.map Prod.fst := by
  intro ts
  induction ts with
  | nil =>
    intro X T hT
    simp only [sawTeeth, List.mem_singleton] at hT
    subst hT
    simp
  | cons p ts ih =>
    intro X T hT
    simp only [sawTeeth, List.mem_cons] at hT
    rcases hT with rfl | hT
    · simp
    · have := ih _ T hT
      simp only [List.mem_cons, List.map_cons] at this ⊢
      tauto

/-- If the apexes of a sawtooth on the negative edge `X₀ Y₀` are not in the open half-plane of the
point `Z` through the line `X₀ Y₀`, then a point of the triangle of a tooth that lies in the closed
half-plane of `Z` is a point of the base of the tooth. -/
theorem IsSawtooth.mem_segment_of_apex {Q : PolyLink n} {X₀ Y₀ Z : R3} {ts : List (R3 × ℝ)}
    {D : R3} (hs : IsSawtooth Q X₀ Y₀ ts D) (hXY : cross2 X₀ Y₀ < 0)
    (hapex : ∀ D' ∈ D :: ts.map Prod.fst,
      ¬ ∃ s t : ℝ, 0 < t ∧ D' - X₀ = s • (Y₀ - X₀) + t • (Z - X₀))
    {T : R3 × R3 × R3} (hT : T ∈ sawTeeth X₀ Y₀ X₀ ts D) {x : R3}
    (hx : x ∈ triangle T.1 T.2.2 T.2.1) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hxβγ : x = X₀ + β • (Y₀ - X₀) + γ • (Z - X₀)) : x ∈ segment ℝ T.1 T.2.2 := by
  have h0 : AffineMap.lineMap X₀ Y₀ (0 : ℝ) = X₀ := AffineMap.lineMap_apply_zero X₀ Y₀
  have hT' : T ∈ sawTeeth X₀ Y₀ (AffineMap.lineMap X₀ Y₀ (0 : ℝ)) ts D := by rwa [h0]
  obtain ⟨s, s', hs0, hss', hs'1, hT1, hT2⟩ := sawTeeth_param D ts 0 zero_lt_one
    (fun p hp => (hs.mem_Ioo p hp).1) (fun p hp => (hs.mem_Ioo p hp).2) hs.sorted T hT'
  have hpos := hs.pos T hT
  have hbase : cross2 T.1 T.2.2 < 0 := by
    rw [hT1, hT2, cross2_lineMap_right X₀ Y₀ s' (by linarith)]
    exact mul_neg_of_pos_of_neg (by linarith) hXY
  have hline := ne_line_of_cross2 hbase.le hpos.1 hpos.2
  have hD := hapex T.2.1 (sawTeeth_apex_mem D ts X₀ T hT)
  obtain ⟨a, b, c, ha, hb, hc, hsum, hxabc⟩ := hx
  rcases hc.eq_or_lt with hc0 | hcpos
  · rw [hxabc, ← hc0, zero_smul, add_zero]
    exact ⟨a, b, ha, hb, by linarith, rfl⟩
  · exfalso
    have hT1' : T.1 = X₀ + s • (Y₀ - X₀) := by rw [hT1, lineMap_eq]
    have hT2' : T.2.2 = X₀ + s' • (Y₀ - X₀) := by rw [hT2, lineMap_eq]
    have key : c • (T.2.1 - X₀) = (β - a * s - b * s') • (Y₀ - X₀) + γ • (Z - X₀) := by
      have h1 : c • (T.2.1 - X₀) = (a • T.1 + b • T.2.2 + c • T.2.1) - a • T.1 - b • T.2.2
          - c • X₀ := by module
      rw [h1, ← hxabc, hxβγ, hT1', hT2']
      have ha' : a = 1 - b - c := by linarith
      rw [ha']
      module
    have key' : T.2.1 - X₀ = ((β - a * s - b * s') / c) • (Y₀ - X₀) + (γ / c) • (Z - X₀) := by
      have h2 : c • (T.2.1 - X₀) =
          c • (((β - a * s - b * s') / c) • (Y₀ - X₀) + (γ / c) • (Z - X₀)) := by
        rw [key, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hcpos.ne',
          mul_div_cancel₀ _ hcpos.ne']
      exact smul_right_injective _ hcpos.ne' h2
    rcases hγ.eq_or_lt with hγ0 | hγpos
    · apply hline (((β - a * s - b * s') / c - s) / (s' - s))
      have h3 : T.2.1 = X₀ + ((β - a * s - b * s') / c) • (Y₀ - X₀) := by
        have h4 : T.2.1 = X₀ + (T.2.1 - X₀) := by module
        rw [h4, key', ← hγ0, zero_div, zero_smul, add_zero]
      have hne : s' - s ≠ 0 := by linarith
      have h5 : T.2.2 - T.1 = (s' - s) • (Y₀ - X₀) := by
        rw [hT1', hT2']
        module
      rw [h5, smul_smul, div_mul_cancel₀ _ hne]
      nth_rewrite 1 [h3]
      rw [hT1']
      module
    · exact hD ⟨_, _, div_pos hγpos hcpos, key'⟩

/-- **Apexes off the half-plane of the far vertex, negative edge `C B`.**  If no apex of a
sawtooth on `C B` lies in the open half-plane of `A` through the line `C B`, every tooth meets
the triangle `A B C` only in points of its base: the hypothesis of `PolyLink.fan_right`. -/
theorem IsSawtooth.fan_of_apex_right {Q : PolyLink n} {A B C : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsSawtooth Q C B ts D) (hCB : cross2 C B < 0)
    (hapex : ∀ D' ∈ D :: ts.map Prod.fst,
      ¬ ∃ s t : ℝ, 0 < t ∧ D' - C = s • (B - C) + t • (A - C)) :
    ∀ T ∈ sawTeeth C B C ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle A B C →
      x ∈ segment ℝ T.1 T.2.2 := by
  rintro T hT x hx ⟨a, b, c, ha, -, -, hsum, rfl⟩
  refine hs.mem_segment_of_apex hCB hapex hT hx (β := b) (γ := a) ha ?_
  have hc' : c = 1 - a - b := by linarith
  rw [hc']
  module

/-- **Apexes off the half-plane of the far vertex, negative edge `A C`.**  If no apex of a
sawtooth on `A C` lies in the open half-plane of `B` through the line `A C`, every tooth meets
the triangle `A B C` only in points of its base: the hypothesis of `PolyLink.fan_left`. -/
theorem IsSawtooth.fan_of_apex_left {Q : PolyLink n} {A B C : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsSawtooth Q A C ts D) (hAC : cross2 A C < 0)
    (hapex : ∀ D' ∈ D :: ts.map Prod.fst,
      ¬ ∃ s t : ℝ, 0 < t ∧ D' - A = s • (C - A) + t • (B - A)) :
    ∀ T ∈ sawTeeth A C A ts D, ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle A B C →
      x ∈ segment ℝ T.1 T.2.2 := by
  rintro T hT x hx ⟨a, b, c, -, hb, -, hsum, rfl⟩
  refine hs.mem_segment_of_apex hAC hapex hT hx (β := c) (γ := b) hb ?_
  have ha' : a = 1 - b - c := by linarith
  rw [ha']
  module

/-! ### Stabilisation chains and Markov relations -/

/-- A stabilisation step from a positive link ends at a related positive link. -/
theorem StabStep.rel {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E) {P P₂ : PolyLink n}
    (h : StabStep P P₂) (hpos : P.Positive) : E P P₂ ∧ P₂.Positive := by
  obtain ⟨hP, hg, hP₂, hg₂, hneg, P₁, P₂', h₁, h₂, hrot⟩ := h
  have hpos₂ : P₂.Positive :=
    (negEdges_eq_empty_iff hg₂).1 (by rw [hneg]; exact (negEdges_eq_empty_iff hg).2 hpos)
  have hpos₂' : P₂'.Positive := hrot.symm.positive hpos₂
  have hP₂' : P₂'.Embedded := hrot.symm.embedded hP₂
  exact ⟨hE.trans (hE.stab hP hpos h₁ h₂ hpos₂') (hE.rot hP₂' hpos₂' hrot), hpos₂⟩

/-- A chain of stabilisation steps from a positive embedded link ends at a related positive
link. -/
theorem MarkovRel.of_stabChain {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {P P' : PolyLink n} (h : Relation.ReflTransGen StabStep P P') (hP : P.Embedded)
    (hpos : P.Positive) : E P P' ∧ P'.Positive := by
  induction h with
  | refl => exact ⟨hE.refl hP hpos, hpos⟩
  | tail _ hstep ih =>
    obtain ⟨h1, h2⟩ := hstep.rel hE ih.2
    exact ⟨hE.trans ih.1 h1, h2⟩

end PolyLink
