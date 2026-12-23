/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Surface.CornerGerm
import Canon.Lemmas.Surface.NormalCurve.Flip.Passages

/-!
# The sides of a square before and after a diagonal exchange

Two faces of an ideal triangulation with a common edge form a square, which is parametrised by the
plane square without its corners (`Surface.SquareChart.chart`). After a diagonal exchange the same
square is formed by the two new faces. Here it is determined which sides of the square belong to
which of the new faces: the two sides at one end of the old diagonal are sides of one new face, and
the two sides at its other end are sides of the other new face. A side is recognised by the letter
that a path transport reads when a curve enters the square through it.

## Main definitions

* `Surface.SquareChart.OnSide`: the points of the plane square on a side of the two faces.

## Main statements

* `Surface.IdealTriangulation.IsDiagonalExchange.sideLetter_eq`: a side of the square has the same
  letter before and after the diagonal exchange.
* `Surface.IdealTriangulation.IsDiagonalExchange.exists_fst_eq`: the sides at each end of the old
  diagonal are in one new face.
-/

open Set Filter Topology

namespace Surface

open SquareChart IdealTriangulation DiagonalExchange

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The point `z` of the plane square lies on the side `q` of the square of two faces. -/
def SquareChart.OnSide (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (z : Punctured)
    (q : F × Fin 3) : Prop :=
  q.1 = f₁ ∧ px z < py z ∧ (upperCoord k₁ z : Fin 3 → ℝ) (q.2 + 2) = 0 ∨
    q.1 = f₂ ∧ py z < px z ∧ (lowerCoord k₂ z : Fin 3 → ℝ) (q.2 + 2) = 0

variable {T : IdealTriangulation S F E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- The sides of the square are not on the common edge of the two faces. -/
theorem SquareChart.OnSide.side_ne (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {z : Punctured} {q : F × Fin 3} (h : OnSide f₁ k₁ f₂ k₂ z q) :
    T.side q.1 q.2 ≠ T.side f₁ k₁ := by
  obtain ⟨g, l⟩ := q
  refine SquareChart.side_ne hf hd (fun e => ?_) fun e => ?_ <;>
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  · rcases h with ⟨-, h1, h2⟩ | ⟨h0, -⟩
    · change tri l _ _ _ (l + 2) = 0 at h2
      rw [tri_add_two, max_eq_right h1.le, min_eq_left h1.le] at h2
      linarith
    · exact hf h0
  · rcases h with ⟨h0, -⟩ | ⟨-, h1, h2⟩
    · exact hf h0.symm
    · change tri l _ _ _ (l + 2) = 0 at h2
      rw [tri_add_two, max_eq_left h1.le, min_eq_right h1.le] at h2
      linarith

/-- A point on a side of the square lies on the edge of this side. -/
theorem SquareChart.OnSide.mem_edgeSet (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂)
    {z : Punctured} {q : F × Fin 3} (h : OnSide f₁ k₁ f₂ k₂ z q) :
    chart T f₁ k₁ f₂ k₂ z ∈ T.edgeSet (T.side q.1 q.2) := by
  obtain ⟨g, l⟩ := q
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · rw [chart_of_le h1.le]
    exact T.faceMap_mem_edgeSet h2
  · rw [chart_of_ge hf hd h1.le]
    exact T.faceMap_mem_edgeSet h2

/-- A curve that starts on a side of the square and then stays in the open square reads the value of
this side. -/
theorem SquareChart.OnSide.eventually_alongCurve_eq (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) {τ : PathTransport S (FreeGroup E)}
    (hτ : T.ReadsCrossings {e | e ≠ T.side f₁ k₁} τ) {c : ℝ → Punctured} (hc : Continuous c)
    (hin : ∀ s > 0, c s ∈ SquareChart.inner) {q : F × Fin 3} (h : OnSide f₁ k₁ f₂ k₂ (c 0) q) :
    ∀ᶠ δ in 𝓝[>] 0, τ.alongCurve ((continuous_chart hf hd).comp hc) 0 δ =
      T.sideValue τ q.1 q.2 := by
  have hside := h.side_ne hf hd
  have hend (δ : ℝ) (hδ : 0 < δ) (e : E) (he : e ≠ T.side f₁ k₁) :
      chart T f₁ k₁ f₂ k₂ (c δ) ∉ T.edgeSet e := fun h' =>
    (disjoint_image_inner_edgeSet hf hd he).le_bot ⟨⟨_, hin δ hδ, rfl⟩, h'⟩
  obtain ⟨g, l⟩ := q
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 <| mem_nhdsWithin_of_mem_nhds <|
      (isOpen_lt (continuous_px.comp hc) (continuous_py.comp hc)).mem_nhds h1
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
    refine alongCurve_eq_sideValue hτ.off hτ.on _ hside hδ.1.le
      (y := fun s => upperCoord k₁ (c s)) ?_ (fun s hs => ⟨Subtype.coe_prop _, ?_⟩) h2
      (hend δ hδ.1)
    · exact (continuous_subtype_val.comp ((continuous_upperCoord k₁).comp hc)).continuousOn
    · exact (chart_of_le (hsub ⟨hs.1, hs.2.trans hδ.2⟩).le).symm
  · obtain ⟨ε, hε, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 <| mem_nhdsWithin_of_mem_nhds <|
      (isOpen_lt (continuous_py.comp hc) (continuous_px.comp hc)).mem_nhds h1
    filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
    refine alongCurve_eq_sideValue hτ.off hτ.on _ hside hδ.1.le
      (y := fun s => lowerCoord k₂ (c s)) ?_ (fun s hs => ⟨Subtype.coe_prop _, ?_⟩) h2
      (hend δ hδ.1)
    · exact (continuous_subtype_val.comp ((continuous_lowerCoord k₂).comp hc)).continuousOn
    · exact (chart_of_ge hf hd (hsub ⟨hs.1, hs.2.trans hδ.2⟩).le).symm

section Sides

variable (f₁ f₂ k₁ k₂)

/-- The top of the plane square is the side that follows the diagonal in the first face. -/
theorem SquareChart.onSide_top {z : Punctured} (h : py z = 1) :
    OnSide f₁ k₁ f₂ k₂ z (f₁, k₁ + 1) := by
  have h1 : px z < py z := by
    refine lt_of_le_of_ne (h ▸ (px_mem z).2) fun e => not_corner z ?_
    rw [e, h, abs_one]
    exact ⟨rfl, rfl⟩
  refine .inl ⟨rfl, h1, ?_⟩
  rw [show k₁ + 1 + 2 = k₁ by rw [add_assoc]; exact add_eq_left.2 rfl]
  change tri k₁ _ _ _ k₁ = 0
  rw [tri_self, max_eq_right h1.le, h]
  norm_num

/-- The left of the plane square is the side that precedes the diagonal in the first face. -/
theorem SquareChart.onSide_left {z : Punctured} (h : px z = -1) :
    OnSide f₁ k₁ f₂ k₂ z (f₁, k₁ + 2) := by
  have h1 : px z < py z := by
    refine lt_of_le_of_ne (h ▸ (py_mem z).1) fun e => not_corner z ?_
    rw [← e, h, abs_neg, abs_one]
    exact ⟨rfl, rfl⟩
  refine .inl ⟨rfl, h1, ?_⟩
  rw [show k₁ + 2 + 2 = k₁ + 1 by rw [add_assoc]; rfl]
  change tri k₁ _ _ _ (k₁ + 1) = 0
  rw [tri_add_one, min_eq_left h1.le, h]
  norm_num

/-- The bottom of the plane square is the side that follows the diagonal in the second face. -/
theorem SquareChart.onSide_bottom {z : Punctured} (h : py z = -1) :
    OnSide f₁ k₁ f₂ k₂ z (f₂, k₂ + 1) := by
  have h1 : py z < px z := by
    refine lt_of_le_of_ne (h ▸ (px_mem z).1) fun e => not_corner z ?_
    rw [← e, h, abs_neg, abs_one]
    exact ⟨rfl, rfl⟩
  refine .inr ⟨rfl, h1, ?_⟩
  rw [show k₂ + 1 + 2 = k₂ by rw [add_assoc]; exact add_eq_left.2 rfl]
  change tri k₂ _ _ _ k₂ = 0
  rw [tri_self, min_eq_right h1.le, h]
  norm_num

/-- The right of the plane square is the side that precedes the diagonal in the second face. -/
theorem SquareChart.onSide_right {z : Punctured} (h : px z = 1) :
    OnSide f₁ k₁ f₂ k₂ z (f₂, k₂ + 2) := by
  have h1 : py z < px z := by
    refine lt_of_le_of_ne (h ▸ (py_mem z).2) fun e => not_corner z ?_
    rw [e, h, abs_one]
    exact ⟨rfl, rfl⟩
  refine .inr ⟨rfl, h1, ?_⟩
  rw [show k₂ + 2 + 2 = k₂ + 1 by rw [add_assoc]; rfl]
  change tri k₂ _ _ _ (k₂ + 1) = 0
  rw [tri_add_one, max_eq_left h1.le, h]
  norm_num

/-- Every point of the boundary of the plane square without corners lies on a side. -/
theorem SquareChart.exists_onSide {z : Punctured} (h : z ∉ SquareChart.inner) :
    ∃ q, OnSide f₁ k₁ f₂ k₂ z q := by
  have hx := px_mem z
  have hy := py_mem z
  by_cases h1 : py z = 1
  · exact ⟨_, onSide_top f₁ f₂ k₁ k₂ h1⟩
  by_cases h2 : px z = -1
  · exact ⟨_, onSide_left f₁ f₂ k₁ k₂ h2⟩
  by_cases h3 : py z = -1
  · exact ⟨_, onSide_bottom f₁ f₂ k₁ k₂ h3⟩
  by_cases h4 : px z = 1
  · exact ⟨_, onSide_right f₁ f₂ k₁ k₂ h4⟩
  · exact absurd ⟨abs_lt.2 ⟨lt_of_le_of_ne hx.1 (Ne.symm h2), lt_of_le_of_ne hx.2 h4⟩,
      abs_lt.2 ⟨lt_of_le_of_ne hy.1 (Ne.symm h3), lt_of_le_of_ne hy.2 h1⟩⟩ h

end Sides

/-- From every point of the plane square without corners there is a path into the open square. -/
theorem SquareChart.exists_path_inner (z : Punctured) :
    ∃ c : ℝ → Punctured, Continuous c ∧ c 0 = z ∧ ∀ s > 0, c s ∈ SquareChart.inner := by
  have hx := abs_le.2 (px_mem z)
  have hy := abs_le.2 (py_mem z)
  have hr (s : ℝ) : |max (1 - |s|) 0| ≤ 1 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg s]) zero_le_one
  have hle (s x : ℝ) (hx : |x| ≤ 1) : |max (1 - |s|) 0 * x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg x) (hr s)
  refine ⟨fun s => SquareChart.mk (max (1 - |s|) 0 * px z) (max (1 - |s|) 0 * py z)
    ((hle s _ hx).trans hx) ((hle s _ hy).trans hy) fun h => not_corner z
      ⟨le_antisymm hx (h.1 ▸ hle s _ hx), le_antisymm hy (h.2 ▸ hle s _ hy)⟩,
    continuous_mk (by fun_prop) (by fun_prop) _ _ _, SquareChart.ext ?_ ?_, fun s hs => ?_⟩
  · show max (1 - |(0 : ℝ)|) 0 * px z = px z
    simp
  · show max (1 - |(0 : ℝ)|) 0 * py z = py z
    simp
  · have h1 : |max (1 - |s|) 0| < 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith [abs_pos.2 hs.ne']) one_pos
    have h2 (x : ℝ) (hx : |x| ≤ 1) : |max (1 - |s|) 0 * x| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans_lt h1
    exact ⟨h2 _ hx, h2 _ hy⟩

/-- Every side of two faces that is not on their common edge is a side of the square, and it has a
point off the corners. -/
theorem SquareChart.exists_onSide_eq (hd : T.side f₁ k₁ = T.side f₂ k₂) {q : F × Fin 3}
    (hq : q.1 = f₁ ∨ q.1 = f₂) (hk : T.side q.1 q.2 ≠ T.side f₁ k₁) :
    ∃ w, w ∉ SquareChart.inner ∧ OnSide f₁ k₁ f₂ k₂ w q ∧
      ((q = (f₁, k₁ + 1) ∨ q = (f₂, k₂ + 2)) ∧ 0 < px w + py w ∨
        (q = (f₁, k₁ + 2) ∨ q = (f₂, k₂ + 1)) ∧ px w + py w < 0) := by
  have hin {w : Punctured} (h : |px w| = 1 ∨ |py w| = 1) : w ∉ SquareChart.inner := fun h' =>
    h.elim h'.1.ne h'.2.ne
  obtain ⟨g, l⟩ := q
  have h3 (k : Fin 3) (h : l ≠ k) : l = k + 1 ∨ l = k + 2 := by
    rcases fin_three_cases k l with h' | h' | h'
    exacts [absurd h' h, .inl h', .inr h']
  rcases hq with rfl | rfl
  · rcases h3 k₁ fun e => hk (e ▸ rfl) with rfl | rfl
    · let w := SquareChart.mk 0 1 (by simp) (by simp) (by simp)
      have h1 : py w = 1 := rfl
      exact ⟨w, hin (.inr (by simp [h1])), onSide_top _ f₂ k₁ k₂ h1, .inl ⟨.inl rfl,
        show (0 : ℝ) < 0 + 1 by norm_num⟩⟩
    · let w := SquareChart.mk (-1) 0 (by simp) (by simp) (by simp)
      have h1 : px w = -1 := rfl
      exact ⟨w, hin (.inl (by simp [h1])), onSide_left _ f₂ k₁ k₂ h1, .inr ⟨.inl rfl,
        show (-1 : ℝ) + 0 < 0 by norm_num⟩⟩
  · rcases h3 k₂ fun e => hk (e ▸ hd.symm) with rfl | rfl
    · let w := SquareChart.mk 0 (-1) (by simp) (by simp) (by simp)
      have h1 : py w = -1 := rfl
      exact ⟨w, hin (.inr (by simp [h1])), onSide_bottom f₁ _ k₁ k₂ h1, .inr ⟨.inr rfl,
        show (0 : ℝ) + -1 < 0 by norm_num⟩⟩
    · let w := SquareChart.mk 1 0 (by simp) (by simp) (by simp)
      have h1 : px w = 1 := rfl
      exact ⟨w, hin (.inl (by simp [h1])), onSide_right f₁ _ k₁ k₂ h1, .inl ⟨.inr rfl,
        show (0 : ℝ) < 1 + 0 by norm_num⟩⟩

variable [DecidableEq F] {T' : IdealTriangulation S F E} {τ : PathTransport S (FreeGroup E)}

/-- A side of the square has the same letter before and after the diagonal exchange. -/
theorem IdealTriangulation.IsDiagonalExchange.sideLetter_eq
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hτ : T.ReadsCrossings {e | e ≠ T.side f₁ k₁} τ)
    (hτ' : T'.ReadsCrossings {e | e ≠ T.side f₁ k₁} τ) {g : Punctured ≃ₜ Punctured}
    (hg : ∀ z, g z ∈ SquareChart.inner ↔ z ∈ SquareChart.inner)
    (hχ : ∀ z, chart T f₁ k₁ f₂ k₂ (g z) = chart T' f₁ k₁ f₂ k₂ z) {z : Punctured}
    {q q' : F × Fin 3} (hq : OnSide f₁ k₁ f₂ k₂ (g z) q) (hq' : OnSide f₁ k₁ f₂ k₂ z q') :
    T'.sideLetter τ q' = T.sideLetter τ q := by
  classical
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hk : T'.side f₁ k₁ = T.side f₁ k₁ := (h.inSquare hf).2.2.1
  have hside : T'.side q'.1 q'.2 = T.side q.1 q.2 := by
    have h1 := hq.mem_edgeSet hf hd
    rw [hχ, ← h.2.2.2.1 _ (hq.side_ne hf hd)] at h1
    exact eq_of_mem_edgeSet (hq'.mem_edgeSet hf hd') h1
  obtain ⟨c, hc, rfl, hin⟩ := SquareChart.exists_path_inner z
  have h1 := hq.eventually_alongCurve_eq hf hd hτ (c := g ∘ c) (g.continuous.comp hc)
    fun s hs => (hg _).2 (hin s hs)
  obtain ⟨δ, h1, h2⟩ := (h1.and (hq'.eventually_alongCurve_eq hf hd' (hk ▸ hτ') hc hin)).exists
  have h3 : T'.sideValue τ q'.1 q'.2 = T.sideValue τ q.1 q.2 := by
    rw [← h1, ← h2]
    exact τ.toFun_congr _ _ fun s => (hχ _).symm
  rw [sideLetter, sideLetter, hside, h3]

/-- A homeomorphism of the plane square that carries the ends of the diagonal `x = y` to those of
the other diagonal separates the sides at one end of the diagonal from those at the other end. -/
theorem SquareChart.exists_sign {G : Square ≃ₜ Square}
    (hG : ∀ w : Square, ‖(G w : ℝ × ℝ)‖ < 1 ↔ ‖(w : ℝ × ℝ)‖ < 1)
    (hends : (G cornerP = cornerA ∧ G cornerR = cornerB) ∨
      (G cornerP = cornerB ∧ G cornerR = cornerA)) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ w : Square, ‖(w : ℝ × ℝ)‖ = 1 →
      (0 < (w : ℝ × ℝ).1 + (w : ℝ × ℝ).2 →
        0 < ε * ((G.symm w : ℝ × ℝ).2 - (G.symm w : ℝ × ℝ).1)) ∧
      ((w : ℝ × ℝ).1 + (w : ℝ × ℝ).2 < 0 →
        ε * ((G.symm w : ℝ × ℝ).2 - (G.symm w : ℝ × ℝ).1) < 0) := by
  let φ (w : Square) : ℝ := (G.symm w : ℝ × ℝ).2 - (G.symm w : ℝ × ℝ).1
  have hφ : Continuous φ := by fun_prop
  have hnorm (w : Square) (hw : ‖(w : ℝ × ℝ)‖ = 1) : ‖(G.symm w : ℝ × ℝ)‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 (G.symm w).2) (not_lt.1 fun h => ?_)
    rw [← hG, G.apply_symm_apply] at h
    exact h.ne hw
  -- the function vanishes only at the two ends of the other diagonal
  have hne (w : Square) (hw : ‖(w : ℝ × ℝ)‖ = 1) (hs : (w : ℝ × ℝ).1 + (w : ℝ × ℝ).2 ≠ 0) :
      φ w ≠ 0 := by
    intro h
    have h1 : (G.symm w : ℝ × ℝ).2 = (G.symm w : ℝ × ℝ).1 := sub_eq_zero.1 h
    have h2 := hnorm w hw
    rw [Prod.norm_def, h1, max_self, Real.norm_eq_abs] at h2
    have h3 : G.symm w ∈ corners := ⟨h2, h1 ▸ h2⟩
    have h4 (v : Square) (hv : G.symm w = v) (hv' : G v = cornerA ∨ G v = cornerB) : False := by
      rw [← hv, G.apply_symm_apply] at hv'
      rcases hv' with rfl | rfl <;> norm_num [cornerA, cornerB] at hs
    rcases eq_corner_of_mem h3 with e | e | e | e
    · exact h4 _ e (hends.imp And.left And.left)
    · exact h4 _ e (hends.symm.imp And.right And.right)
    · rw [e] at h1
      norm_num [cornerA] at h1
    · rw [e] at h1
      norm_num [cornerB] at h1
  -- the sign is constant at each end of the diagonal
  have hseg (σ : ℝ) (V w : Square) (hσ : |σ| = 1) (hV : (V : ℝ × ℝ) = (σ, σ))
      (hw : ‖(w : ℝ × ℝ)‖ = 1) (hs : 0 < σ * ((w : ℝ × ℝ).1 + (w : ℝ × ℝ).2)) :
      0 < φ V * φ w := by
    let p (t : unitInterval) : Square := ⟨(1 - (t : ℝ)) • (w : ℝ × ℝ) + (t : ℝ) • (V : ℝ × ℝ),
      convex_closedBall 0 1 w.2 V.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩
    have hp : Continuous p := Continuous.subtype_mk (by fun_prop) _
    have hp₁ (t : unitInterval) : (p t : ℝ × ℝ).1 = (1 - t) * (w : ℝ × ℝ).1 + t * σ := by
      simp [p, hV]
    have hp₂ (t : unitInterval) : (p t : ℝ × ℝ).2 = (1 - t) * (w : ℝ × ℝ).2 + t * σ := by
      simp [p, hV]
    have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
    have hps (t : unitInterval) : (p t : ℝ × ℝ).1 + (p t : ℝ × ℝ).2 ≠ 0 := by
      intro h
      have h1 : (1 - t) * (σ * ((w : ℝ × ℝ).1 + (w : ℝ × ℝ).2)) + 2 * t * (σ * σ) = 0 := by
        rw [hp₁, hp₂] at h
        linear_combination σ * h
      rw [hσ2] at h1
      rcases t.2.1.eq_or_lt with h0 | h0
      · rw [← h0] at h1
        linarith
      · have := mul_nonneg (sub_nonneg.2 t.2.2) hs.le
        linarith
    have hle (x : ℝ × ℝ) : |x.1| ≤ ‖x‖ ∧ |x.2| ≤ ‖x‖ := ⟨norm_fst_le x, norm_snd_le x⟩
    have hp1 (t : unitInterval) : ‖(p t : ℝ × ℝ)‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 (p t).2) ?_
      have h1 := abs_le.1 (hw ▸ (hle w).1)
      have h2 := abs_le.1 (hw ▸ (hle w).2)
      have h3 : (w : ℝ × ℝ).1 = σ ∨ (w : ℝ × ℝ).2 = σ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hw
        rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
          rcases max_choice |(w : ℝ × ℝ).1| |(w : ℝ × ℝ).2| with h | h <;> rw [h] at hw <;>
          rcases (abs_eq zero_le_one).1 hw with h4 | h4 <;>
          first
          | exact .inl h4
          | exact .inr h4
          | (exfalso; linarith)
      rcases h3 with h3 | h3
      · refine le_trans (le_of_eq ?_) (hle _).1
        rw [hp₁, h3, show (1 - (t : ℝ)) * σ + t * σ = σ by ring, hσ]
      · refine le_trans (le_of_eq ?_) (hle _).2
        rw [hp₂, h3, show (1 - (t : ℝ)) * σ + t * σ = σ by ring, hσ]
    have h0 : p 0 = w := Subtype.ext (by simp [p])
    have h1 : p 1 = V := Subtype.ext (by simp [p])
    have h2 := hne _ (hp1 0) (hps 0)
    have h3 := hne _ (hp1 1) (hps 1)
    by_contra hcon
    have h4 : (0 : ℝ) ∈ range (φ ∘ p) := by
      rw [h0] at h2
      rw [h1] at h3
      rcases lt_or_gt_of_ne h2 with h5 | h5 <;> rcases lt_or_gt_of_ne h3 with h6 | h6
      · exact absurd (mul_pos_of_neg_of_neg h6 h5) hcon
      · exact mem_range_of_exists_le_of_exists_ge (hφ.comp hp) ⟨0, by simpa [h0] using h5.le⟩
          ⟨1, by simpa [h1] using h6.le⟩
      · exact mem_range_of_exists_le_of_exists_ge (hφ.comp hp) ⟨1, by simpa [h1] using h6.le⟩
          ⟨0, by simpa [h0] using h5.le⟩
      · exact absurd (mul_pos h6 h5) hcon
    obtain ⟨t, ht⟩ := h4
    exact hne _ (hp1 t) (hps t) ht
  have hR (w : Square) := hseg 1 cornerR w abs_one rfl
  have hP (w : Square) := hseg (-1) cornerP w (by simp) rfl
  -- the two signs are different
  have hRP : φ cornerR * φ cornerP < 0 := by
    have key (Q : Square) (hQ : ‖(Q : ℝ × ℝ)‖ = 1) (h1 : Q ≠ cornerP) (h2 : Q ≠ cornerR)
        (h3 : φ cornerR * ((Q : ℝ × ℝ).2 - (Q : ℝ × ℝ).1) < 0) : φ cornerR * φ cornerP < 0 := by
      have hw : ‖(G Q : ℝ × ℝ)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 (G Q).2) (not_lt.1 fun h => ((hG Q).1 h).ne hQ)
      have h4 : φ (G Q) = (Q : ℝ × ℝ).2 - (Q : ℝ × ℝ).1 := by
        simp only [φ, G.symm_apply_apply]
      rw [← h4] at h3
      rcases lt_trichotomy ((G Q : ℝ × ℝ).1 + (G Q : ℝ × ℝ).2) 0 with h | h | h
      · have h5 := hP _ hw (by linarith)
        by_contra h6
        nlinarith [mul_nonneg (not_lt.1 h6) (mul_self_nonneg (φ (G Q))),
          mul_neg_of_neg_of_pos h3 h5]
      · have h5 : (G Q : ℝ × ℝ).2 = -(G Q : ℝ × ℝ).1 := by linarith
        have h6 : |(G Q : ℝ × ℝ).1| = 1 := by
          rwa [Prod.norm_def, h5, norm_neg, max_self, Real.norm_eq_abs] at hw
        have h7 : G Q = cornerA ∨ G Q = cornerB := by
          rcases (abs_eq zero_le_one).1 h6 with e | e
          · exact .inr (Subtype.ext (Prod.ext e (by rw [h5, e]; rfl)))
          · exact .inl (Subtype.ext (Prod.ext e (by rw [h5, e, neg_neg]; rfl)))
        rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2] at h7
        · exact (h7.elim (fun h => h1 (G.injective h)) fun h => h2 (G.injective h)).elim
        · exact (h7.elim (fun h => h2 (G.injective h)) fun h => h1 (G.injective h)).elim
      · exact absurd (hR _ hw (by linarith)) h3.le.not_gt
    have h0 : φ cornerR ≠ 0 := hne _ (norm_of_mem_corners cornerR_mem) (by norm_num [cornerR])
    rcases lt_or_gt_of_ne h0 with h | h
    · refine key cornerA (norm_of_mem_corners cornerA_mem) cornerA_ne_cornerP cornerA_ne_cornerR
        (mul_neg_of_neg_of_pos h ?_)
      norm_num [cornerA]
    · refine key cornerB (norm_of_mem_corners cornerB_mem) cornerB_ne_cornerP cornerB_ne_cornerR
        (mul_neg_of_pos_of_neg h ?_)
      norm_num [cornerB]
  refine ⟨φ cornerR, fun h => ?_, fun w hw => ⟨fun h => hR w hw (by linarith), fun h => ?_⟩⟩
  · rw [h, zero_mul] at hRP
    exact hRP.false
  · have h1 := hP w hw (by linarith)
    change φ cornerR * φ w < 0
    by_contra h2
    have h3 := mul_nonneg (not_lt.1 h2) h1.le
    have h4 : φ w ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact h1.false
    have h5 := mul_neg_of_neg_of_pos hRP (mul_self_pos.2 h4)
    linarith

/-- **The faces of the square after a diagonal exchange.** The sides of the square at one end of the
old diagonal are the sides of one of the two new faces, and those at the other end are the sides of
the other new face. The sides are recognised by their letters. -/
theorem IdealTriangulation.IsDiagonalExchange.exists_fst_eq
    (h : T.IsDiagonalExchange T' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (hτ : T.ReadsCrossings {e | e ≠ T.side f₁ k₁} τ)
    (hτ' : T'.ReadsCrossings {e | e ≠ T.side f₁ k₁} τ) :
    ∃ g₁ g₂ : F, (g₁ = f₁ ∧ g₂ = f₂ ∨ g₁ = f₂ ∧ g₂ = f₁) ∧ ∀ q q' : F × Fin 3,
      T.side q.1 q.2 ≠ T.side f₁ k₁ → T'.sideLetter τ q' = T.sideLetter τ q →
        (q = (f₁, k₁ + 1) ∨ q = (f₂, k₂ + 2)) ∧ q'.1 = g₁ ∨
          (q = (f₁, k₁ + 2) ∨ q = (f₂, k₂ + 1)) ∧ q'.1 = g₂ ∨
            q.1 ≠ f₁ ∧ q.1 ≠ f₂ ∧ q'.1 ≠ f₁ ∧ q'.1 ≠ f₂ := by
  have hd := h.2.1
  have hd' := (h.inSquare hf).2.1
  have hk : T'.side f₁ k₁ = T.side f₁ k₁ := (h.inSquare hf).2.2.1
  obtain ⟨G, g, hg, hG, hχ, hends⟩ := ComplementaryLemmas.CornerGerm.exists_square h hf
  obtain ⟨ε, hε, hsign⟩ := SquareChart.exists_sign hG hends
  have hin (z : Punctured) : g z ∈ SquareChart.inner ↔ z ∈ SquareChart.inner := by
    rw [mem_inner_iff_norm_lt, hg, hG, mem_inner_iff_norm_lt]
  -- the place of a side of the old square in the new square
  have key (w : Punctured) (hw : w ∉ SquareChart.inner) (q q' : F × Fin 3)
      (hq : OnSide f₁ k₁ f₂ k₂ w q) (he : T'.sideLetter τ q' = T.sideLetter τ q) :
      OnSide f₁ k₁ f₂ k₂ (g.symm w) q' := by
    obtain ⟨q'', h1⟩ := SquareChart.exists_onSide f₁ f₂ k₁ k₂ (z := g.symm w) fun h1 => hw <| by
      rw [← g.apply_symm_apply w]
      exact (hin _).2 h1
    have h2 := h.sideLetter_eq hf hτ hτ' hin hχ (q := q) (by rwa [g.apply_symm_apply]) h1
    have h3 := hτ'.eq_of_sideLetter_eq (hk ▸ h1.side_ne hf hd') (h2.trans he.symm)
    rwa [← h3]
  obtain ⟨g₁, g₂, h12, hg₁₂⟩ : ∃ g₁ g₂ : F, (g₁ = f₁ ∧ g₂ = f₂ ∨ g₁ = f₂ ∧ g₂ = f₁) ∧
      ∀ w : Punctured, w ∉ SquareChart.inner → ∀ q q' : F × Fin 3, OnSide f₁ k₁ f₂ k₂ w q →
        T'.sideLetter τ q' = T.sideLetter τ q →
          (0 < px w + py w → q'.1 = g₁) ∧ (px w + py w < 0 → q'.1 = g₂) := by
    have hs (w : Punctured) (hw : w ∉ SquareChart.inner) :
        (0 < px w + py w → 0 < ε * (py (g.symm w) - px (g.symm w))) ∧
          (px w + py w < 0 → ε * (py (g.symm w) - px (g.symm w)) < 0) := by
      have h1 : G.symm w = g.symm w := by
        rw [G.symm_apply_eq, ← hg, g.apply_symm_apply]
      have h2 := hsign w <| le_antisymm (mem_closedBall_zero_iff.1 (w : Square).2)
        (not_lt.1 fun h => hw (mem_inner_iff_norm_lt.2 h))
      rwa [h1] at h2
    rcases lt_or_gt_of_ne hε with h0 | h0
    · refine ⟨f₂, f₁, .inr ⟨rfl, rfl⟩, fun w hw q q' hq he => ?_⟩
      have h1 := hs w hw
      rcases key w hw q q' hq he with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
      · exact ⟨fun h => absurd (h1.1 h) (by nlinarith), fun _ => h2⟩
      · exact ⟨fun _ => h2, fun h => absurd (h1.2 h) (by nlinarith)⟩
    · refine ⟨f₁, f₂, .inl ⟨rfl, rfl⟩, fun w hw q q' hq he => ?_⟩
      have h1 := hs w hw
      rcases key w hw q q' hq he with ⟨h2, h3, -⟩ | ⟨h2, h3, -⟩
      · exact ⟨fun _ => h2, fun h => absurd (h1.2 h) (by nlinarith)⟩
      · exact ⟨fun h => absurd (h1.1 h) (by nlinarith), fun _ => h2⟩
  refine ⟨g₁, g₂, h12, fun q q' hq he => ?_⟩
  by_cases h1 : q.1 = f₁ ∨ q.1 = f₂
  · obtain ⟨w, hw, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := SquareChart.exists_onSide_eq hd h1 hq
    · exact .inl ⟨h3, (hg₁₂ w hw q q' h2 he).1 h4⟩
    · exact .inr (.inl ⟨h3, (hg₁₂ w hw q q' h2 he).2 h4⟩)
  · have h2 : ¬ (q'.1 = f₁ ∨ q'.1 = f₂) := fun h2 => h1 <| by
      have h3 : T'.side q'.1 q'.2 = T.side q.1 q.2 := congrArg Prod.fst he
      obtain ⟨w, hw, h4, -⟩ := SquareChart.exists_onSide_eq hd' h2 (by rwa [h3, hk])
      obtain ⟨q'', h5⟩ := SquareChart.exists_onSide f₁ f₂ k₁ k₂ (z := g w) (mt (hin w).1 hw)
      have h6 := h.sideLetter_eq hf hτ hτ' hin hχ h5 h4
      rw [hτ.eq_of_sideLetter_eq hq (he.symm.trans h6)]
      exact h5.imp And.left And.left
    exact .inr (.inr ⟨fun e => h1 (.inl e), fun e => h1 (.inr e), fun e => h2 (.inl e),
      fun e => h2 (.inr e)⟩)

end Surface
