/-
The diagonal exchange of an ideal triangulation is unique up to isotopy.
-/
import Canon.Lemmas.Surface.IdealRealization.SquareIsotopy
import Canon.Lemmas.Surface.FlipSide

/-!
# Uniqueness of the diagonal exchange up to isotopy

The relation `Surface.IdealTriangulation.IsDiagonalExchange` asks that the new edge be an arc in
the square of the two faces which runs into its two corners off the old diagonal.  This file
shows that this determines the new triangulation up to isotopy, and that two exchanges in a row
at the same edge give back a triangulation isotopic to the first one.

## Main statements

* `Surface.IdealTriangulation.IsDiagonalExchange.isIsotopic`: two diagonal exchanges of the same
  triangulation at the same edge are isotopic, for the identity bijection of labels.
* `Surface.IdealTriangulation.IsDiagonalExchange.isIsotopic_twice`: a diagonal exchange of a
  diagonal exchange, at the same edge, is isotopic to the triangulation one started from.
* `Surface.IdealTriangulation.IsDiagonalExchange.isIsotopic_of_edgeSet_eq`: two triangulations
  with the same side labels and the same edges have isotopic diagonal exchanges, whatever the
  parametrisations of their faces.
-/

open Topology Metric Set

namespace Surface

namespace SquareChart

variable {F E : Type*} {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- A triangulation lies in its own squares. -/
theorem inSquare_self (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    InSquare T f₁ k₁ f₂ k₂ T f₁ k₁ f₂ k₂ :=
  ⟨hf, hd, rfl, fun _ _ => rfl, by
    rw [edgeSet_eq_image hf hd]
    exact image_subset_range _ _⟩

/-- The common edge of two faces accumulates at the corner `(-1, -1)` of their square. -/
theorem accumulates_cornerP (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    Accumulates T f₁ k₁ f₂ k₂ (T.edgeSet (T.side f₁ k₁)) cornerP := by
  intro ε hε
  have h0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have h1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have h2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have habs : |-1 + min (ε / 2) 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨z, hzx, hzy⟩ : ∃ z : Punctured, px z = -1 + min (ε / 2) 1 ∧
      py z = -1 + min (ε / 2) 1 :=
    ⟨mk (-1 + min (ε / 2) 1) (-1 + min (ε / 2) 1) habs.le habs.le fun h => habs.ne h.1, rfl, rfl⟩
  refine ⟨z, ?_, ?_⟩
  · show dist ((px z, py z) : ℝ × ℝ) ((-1, -1) : ℝ × ℝ) < ε
    rw [hzx, hzy, Prod.dist_eq, Real.dist_eq, max_self, abs_lt]
    constructor <;> linarith
  · rw [edgeSet_eq_image hf hd]
    exact ⟨z, ⟨⟨hzx ▸ habs, hzy ▸ habs⟩, hzx.trans hzy.symm⟩, rfl⟩

/-- The common edge of two faces accumulates at the corner `(1, 1)` of their square. -/
theorem accumulates_cornerR (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) :
    Accumulates T f₁ k₁ f₂ k₂ (T.edgeSet (T.side f₁ k₁)) cornerR := by
  intro ε hε
  have h0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have h1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
  have h2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
  have habs : |1 - min (ε / 2) 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨z, hzx, hzy⟩ : ∃ z : Punctured, px z = 1 - min (ε / 2) 1 ∧
      py z = 1 - min (ε / 2) 1 :=
    ⟨mk (1 - min (ε / 2) 1) (1 - min (ε / 2) 1) habs.le habs.le fun h => habs.ne h.1, rfl, rfl⟩
  refine ⟨z, ?_, ?_⟩
  · show dist ((px z, py z) : ℝ × ℝ) ((1, 1) : ℝ × ℝ) < ε
    rw [hzx, hzy, Prod.dist_eq, Real.dist_eq, max_self, abs_lt]
    constructor <;> linarith
  · rw [edgeSet_eq_image hf hd]
    exact ⟨z, ⟨⟨hzx ▸ habs, hzy ▸ habs⟩, hzx.trans hzy.symm⟩, rfl⟩

theorem cornerA_ne_cornerB : cornerA ≠ cornerB := fun h => by
  have := congrArg (fun w : Square => (w : ℝ × ℝ).1) h
  norm_num [cornerA, cornerB] at this

theorem cornerA_ne_cornerP : cornerA ≠ cornerP := fun h => by
  have := congrArg (fun w : Square => (w : ℝ × ℝ).2) h
  norm_num [cornerA, cornerP] at this

theorem cornerA_ne_cornerR : cornerA ≠ cornerR := fun h => by
  have := congrArg (fun w : Square => (w : ℝ × ℝ).1) h
  norm_num [cornerA, cornerR] at this

theorem cornerB_ne_cornerP : cornerB ≠ cornerP := fun h => by
  have := congrArg (fun w : Square => (w : ℝ × ℝ).1) h
  norm_num [cornerB, cornerP] at this

theorem cornerB_ne_cornerR : cornerB ≠ cornerR := fun h => by
  have := congrArg (fun w : Square => (w : ℝ × ℝ).2) h
  norm_num [cornerB, cornerR] at this

end SquareChart

namespace IdealTriangulation

open SquareChart

variable {F E : Type*} [DecidableEq F] {S : Type*} [TopologicalSpace S]
  {T T' T'' : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- A diagonal exchange between two different faces has the edges of the triangulation, except
for an arc in the square of the two faces. -/
theorem IsDiagonalExchange.inSquare (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂) :
    InSquare T f₁ k₁ f₂ k₂ T' f₁ k₁ f₂ k₂ := by
  obtain ⟨-, hd, hside, he, -, hnew⟩ := h
  refine ⟨hf, ?_, ?_, he, ?_⟩
  · rw [hside]
    exact DiagonalExchange.flipSide_diag hf hd
  · rw [hside]
    exact flipSide_fst T.side f₁ k₁ f₂ k₂ hf
  · rw [range_chart hf hd]
    exact (hnew hf).1

/-- The new diagonal of a diagonal exchange accumulates at the corner of the square opposite to
the old diagonal in the first face. -/
theorem IsDiagonalExchange.accumulates_cornerA (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hf : f₁ ≠ f₂) : Accumulates T f₁ k₁ f₂ k₂ (T'.edgeSet (T.side f₁ k₁)) cornerA := by
  intro ε hε
  obtain ⟨x, hx, hxm⟩ := (h.2.2.2.2.2 hf).2.1 (ε / 2) (by linarith)
  refine ⟨upper k₁ x, ?_, by rw [chart_upper]; exact hxm⟩
  have hs := idealTriangle_sum x.2 k₁
  have a0 := idealTriangle_nonneg x.2 k₁
  have b0 := idealTriangle_nonneg x.2 (k₁ + 1)
  show dist ((2 * (x : Fin 3 → ℝ) (k₁ + 1) - 1, 1 - 2 * (x : Fin 3 → ℝ) k₁) : ℝ × ℝ)
    ((-1, 1) : ℝ × ℝ) < ε
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The new diagonal of a diagonal exchange accumulates at the corner of the square opposite to
the old diagonal in the second face. -/
theorem IsDiagonalExchange.accumulates_cornerB (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (hf : f₁ ≠ f₂) : Accumulates T f₁ k₁ f₂ k₂ (T'.edgeSet (T.side f₁ k₁)) cornerB := by
  intro ε hε
  obtain ⟨x, hx, hxm⟩ := (h.2.2.2.2.2 hf).2.2 (ε / 2) (by linarith)
  refine ⟨lower k₂ x, ?_, by rw [chart_lower hf h.2.1]; exact hxm⟩
  have hs := idealTriangle_sum x.2 k₂
  have a0 := idealTriangle_nonneg x.2 k₂
  have b0 := idealTriangle_nonneg x.2 (k₂ + 1)
  show dist ((1 - 2 * (x : Fin 3 → ℝ) (k₂ + 1), 2 * (x : Fin 3 → ℝ) k₂ - 1) : ℝ × ℝ)
    ((1, -1) : ℝ × ℝ) < ε
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **The diagonal exchange is unique up to isotopy.**  Two ideal triangulations obtained from
the same ideal triangulation by the diagonal exchange at the same edge are isotopic, the edges
corresponding through the identity of labels. -/
theorem IsDiagonalExchange.isIsotopic (h' : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h'' : T.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) : T'.IsIsotopic T'' (Equiv.refl E) := by
  by_cases hf : f₁ = f₂
  · refine ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_⟩
    rw [Equiv.refl_apply]
    show id '' T'.edgeSet e = T''.edgeSet e
    rw [image_id]
    by_cases he : e = T.side f₁ k₁
    · rw [he, h'.2.2.2.2.1 hf, h''.2.2.2.2.1 hf]
    · rw [h'.2.2.2.1 e he, h''.2.2.2.1 e he]
  · exact isIsotopic_of_inSquare hf h'.2.1 (h'.inSquare hf) (h''.inSquare hf) cornerA_mem
      cornerB_mem cornerA_ne_cornerB (h'.accumulates_cornerA hf) (h'.accumulates_cornerB hf)
      (h''.accumulates_cornerA hf) (h''.accumulates_cornerB hf)

/-- **Two diagonal exchanges in a row give back the triangulation, up to isotopy.**  If `T'` is
obtained from `T` by the diagonal exchange at an edge, and `T''` from `T'` by the diagonal
exchange at the same edge, then `T''` is isotopic to `T`, the edges corresponding through the
identity of labels. -/
theorem IsDiagonalExchange.isIsotopic_twice (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂)
    (h' : T'.IsDiagonalExchange T'' f₁ k₁ f₂ k₂) : T.IsIsotopic T'' (Equiv.refl E) := by
  by_cases hf : f₁ = f₂
  · have hi : T'.side f₁ k₁ = T.side f₁ k₁ := by
      rw [h.2.2.1]
      simp [flipSide, hf]
    refine ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_⟩
    rw [Equiv.refl_apply]
    show id '' T.edgeSet e = T''.edgeSet e
    rw [image_id]
    by_cases he : e = T.side f₁ k₁
    · rw [he, ← hi, h'.2.2.2.2.1 hf, hi, h.2.2.2.2.1 hf]
    · rw [h'.2.2.2.1 e (hi ▸ he), h.2.2.2.1 e he]
  · have hd := h.2.1
    have hT' := h.inSquare hf
    have hi : T'.side f₁ k₁ = T.side f₁ k₁ := hT'.2.2.1
    have h2 := h'.inSquare hf
    have hT'' : InSquare T f₁ k₁ f₂ k₂ T'' f₁ k₁ f₂ k₂ :=
      ⟨hf, h2.2.1, h2.2.2.1.trans hi,
        fun e he => (h2.2.2.2.1 e (hi ▸ he)).trans (hT'.2.2.2.1 e he), by
          rw [← hT'.range_eq hf hd, ← hi]
          exact h2.2.2.2.2⟩
    obtain ⟨G, hGc, hG, hGchart⟩ := hT'.exists_homeomorph_square hf hd
    -- the corners of the old diagonal, seen from `T'`, are the corners off its diagonal
    have eA := hT'.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerA_mem
      (h.accumulates_cornerA hf)
    have eB := hT'.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerB_mem
      (h.accumulates_cornerB hf)
    have aA := (h'.accumulates_cornerA hf).map hGc hGchart
    have aB := (h'.accumulates_cornerB hf).map hGc hGchart
    rw [hi] at aA aB
    have hGA : G cornerA ∈ corners := hGc ▸ mem_image_of_mem G cornerA_mem
    have hGB : G cornerB ∈ corners := hGc ▸ mem_image_of_mem G cornerB_mem
    have hne : G cornerA ≠ G cornerB := fun h => cornerA_ne_cornerB (G.injective h)
    have hPR : ∀ w : Square, w ∈ corners → w ≠ G cornerP → w ≠ G cornerR →
        Accumulates T f₁ k₁ f₂ k₂ (T.edgeSet (T.side f₁ k₁)) w := by
      intro w hw h1 h2
      rcases eq_corner_of_mem hw with rfl | rfl | rfl | rfl
      · exact accumulates_cornerP hf hd
      · exact accumulates_cornerR hf hd
      · rcases eA with e | e
        · exact absurd e h1
        · exact absurd e h2
      · rcases eB with e | e
        · exact absurd e h1
        · exact absurd e h2
    have hA := hPR _ hGA (fun h => cornerA_ne_cornerP (G.injective h))
      fun h => cornerA_ne_cornerR (G.injective h)
    have hB := hPR _ hGB (fun h => cornerB_ne_cornerP (G.injective h))
      fun h => cornerB_ne_cornerR (G.injective h)
    exact isIsotopic_of_inSquare hf hd (inSquare_self hf hd) hT'' hGA hGB hne hA hB aA aB

/-- **The diagonal exchange depends only on the edges.**  If two ideal triangulations have the
same side labels and the same edges, as subsets of the surface, then a diagonal exchange of the
first and a diagonal exchange of the second at the same edge are isotopic, the edges
corresponding through the identity of labels.  The parametrisations of the faces of the two
triangulations may differ. -/
theorem IsDiagonalExchange.isIsotopic_of_edgeSet_eq {T₁ T₂ T₁' T₂' : IdealTriangulation S F E}
    (hs : T₂.side = T₁.side) (he : ∀ e, T₂.edgeSet e = T₁.edgeSet e)
    (h₁ : T₁.IsDiagonalExchange T₁' f₁ k₁ f₂ k₂) (h₂ : T₂.IsDiagonalExchange T₂' f₁ k₁ f₂ k₂) :
    T₁'.IsIsotopic T₂' (Equiv.refl E) := by
  have hi : T₂.side f₁ k₁ = T₁.side f₁ k₁ := by rw [hs]
  by_cases hf : f₁ = f₂
  · refine ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => ?_⟩
    rw [Equiv.refl_apply]
    show id '' T₁'.edgeSet e = T₂'.edgeSet e
    rw [image_id]
    by_cases hei : e = T₁.side f₁ k₁
    · rw [hei, h₁.2.2.2.2.1 hf, ← hi, h₂.2.2.2.2.1 hf, he]
    · rw [h₁.2.2.2.1 e hei, h₂.2.2.2.1 e (hi ▸ hei), he]
  · have hd := h₁.2.1
    have hT₂ : InSquare T₁ f₁ k₁ f₂ k₂ T₂ f₁ k₁ f₂ k₂ :=
      ⟨hf, h₂.2.1, hi, fun e _ => he e, by
        rw [he, edgeSet_eq_image hf hd]
        exact image_subset_range _ _⟩
    have hT₁' := h₁.inSquare hf
    have h2 := h₂.inSquare hf
    have hT₂' : InSquare T₁ f₁ k₁ f₂ k₂ T₂' f₁ k₁ f₂ k₂ :=
      ⟨hf, h2.2.1, h2.2.2.1.trans hi, fun e hne => (h2.2.2.2.1 e (hi ▸ hne)).trans (he e), by
        rw [← hT₂.range_eq hf hd, ← hi]
        exact h2.2.2.2.2⟩
    obtain ⟨G, hGc, hG, hGchart⟩ := hT₂.exists_homeomorph_square hf hd
    -- the comparison of the two parametrisations of the square keeps the ends of the diagonal
    have eP := hT₂.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerP_mem
      (by rw [he]; exact accumulates_cornerP hf hd)
    have eR := hT₂.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerR_mem
      (by rw [he]; exact accumulates_cornerR hf hd)
    have aA := (h₂.accumulates_cornerA hf).map hGc hGchart
    have aB := (h₂.accumulates_cornerB hf).map hGc hGchart
    rw [hi] at aA aB
    have hGA : G cornerA ∈ corners := hGc ▸ mem_image_of_mem G cornerA_mem
    have hGB : G cornerB ∈ corners := hGc ▸ mem_image_of_mem G cornerB_mem
    have hne : G cornerA ≠ G cornerB := fun h => cornerA_ne_cornerB (G.injective h)
    have hAB : ∀ w : Square, w ∈ corners → w ≠ cornerP → w ≠ cornerR →
        Accumulates T₁ f₁ k₁ f₂ k₂ (T₁'.edgeSet (T₁.side f₁ k₁)) w := by
      intro w hw h1 h2
      rcases eq_corner_of_mem hw with rfl | rfl | rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact h₁.accumulates_cornerA hf
      · exact h₁.accumulates_cornerB hf
    have hGAP : G cornerA ≠ cornerP := fun h => by
      rcases eP with e | e
      · exact cornerA_ne_cornerP (G.injective (h.trans e))
      · exact cornerA_ne_cornerR (G.injective (h.trans e))
    have hGAR : G cornerA ≠ cornerR := fun h => by
      rcases eR with e | e
      · exact cornerA_ne_cornerP (G.injective (h.trans e))
      · exact cornerA_ne_cornerR (G.injective (h.trans e))
    have hGBP : G cornerB ≠ cornerP := fun h => by
      rcases eP with e | e
      · exact cornerB_ne_cornerP (G.injective (h.trans e))
      · exact cornerB_ne_cornerR (G.injective (h.trans e))
    have hGBR : G cornerB ≠ cornerR := fun h => by
      rcases eR with e | e
      · exact cornerB_ne_cornerP (G.injective (h.trans e))
      · exact cornerB_ne_cornerR (G.injective (h.trans e))
    exact isIsotopic_of_inSquare hf hd hT₁' hT₂' hGA hGB hne (hAB _ hGA hGAP hGAR)
      (hAB _ hGB hGBP hGBR) aA aB

end IdealTriangulation

end Surface
