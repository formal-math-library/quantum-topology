/-
The unit interval triangulated by two edges: a subdivision of its triangulation by one edge.
-/
import Canon.Lemmas.Triangulation.PiecewiseLinear

/-!
# The unit interval with two edges

* `TriangulationB.twoEdges`: the complex on three vertices with the edges `{0, 1}` and
  `{1, 2}`.
* `TriangulationB.twoEdgesHomeomorph`: the homeomorphism from its realisation onto the unit
  interval that sends the vertices to `0`, `1 / 2` and `1` and is affine on each edge.
* `TriangulationB.twoEdgesToEdge`, `TriangulationB.edgeToFirstEdge`,
  `TriangulationB.edgeToSecondEdge`: the affine maps between the coordinates of the two
  edges and those of one edge that the transition maps agree with.
* `TriangulationB.isPLEquivalent_twoEdges_edge`: the triangulations of the unit interval by
  the two edges and by one edge are piecewise-linearly equivalent.
-/

open AbstractSimplicialComplex

namespace TriangulationB

/-- The complex on three vertices whose faces are the nonempty subsets of `{0, 1}` and of
`{1, 2}`: two edges with a common end point. -/
def twoEdges : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.imp (fun h => hts.trans h) fun h => hts.trans h⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by fin_cases v <;> simp⟩

/-- The faces of the complex of two edges. -/
theorem faces_twoEdges :
    twoEdges.faces = {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})} :=
  rfl

/-- The realisation of the complex of two edges: the points of the standard simplex whose
last or whose first coordinate vanishes. -/
theorem mem_realization_twoEdges {x : Fin 3 → ℝ} :
    x ∈ twoEdges.stdRealization ↔ x ∈ stdSimplex ℝ (Fin 3) ∧ (x 2 = 0 ∨ x 0 = 0) := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    refine ⟨hxs.1, hs.2.imp (fun h => hxs.2 2 fun h2 => ?_) fun h => hxs.2 0 fun h0 => ?_⟩
    · have := h h2
      simp at this
    · have := h h0
      simp at this
  · rintro ⟨hx, h2 | h0⟩
    · refine Set.mem_iUnion₂.2 ⟨{0, 1}, ⟨by simp, Or.inl subset_rfl⟩, hx, fun i hi => ?_⟩
      fin_cases i
      · simp at hi
      · simp at hi
      · exact h2
    · refine Set.mem_iUnion₂.2 ⟨{1, 2}, ⟨by simp, Or.inr subset_rfl⟩, hx, fun i hi => ?_⟩
      fin_cases i
      · exact h0
      · simp at hi
      · simp at hi

/-- The homeomorphism from the realisation of the complex of two edges onto the unit
interval that sends the point with barycentric coordinates `(x₀, x₁, x₂)` to `x₁ / 2 + x₂`:
the vertices go to `0`, `1 / 2` and `1`, and the map is affine on each edge. -/
noncomputable def twoEdgesHomeomorph : twoEdges.stdRealization ≃ₜ unitInterval where
  toFun x := ⟨x.1 1 / 2 + x.1 2, by
    have hx := (mem_realization_twoEdges.1 x.2).1
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.1 2
    have hs := hx.2
    rw [Fin.sum_univ_three] at hs
    constructor <;> linarith⟩
  invFun t := ⟨![max 0 (1 - 2 * (t : ℝ)), 1 - |1 - 2 * (t : ℝ)|, max 0 (2 * (t : ℝ) - 1)],
    mem_realization_twoEdges.2 (by
      have ht0 := t.2.1
      have ht1 := t.2.2
      refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i
        · exact le_max_left _ _
        · have : |1 - 2 * (t : ℝ)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          simpa using this
        · exact le_max_left _ _
      · rw [Fin.sum_univ_three]
        rcases le_total (t : ℝ) (1 / 2) with h | h
        · simp [max_eq_right (show (0 : ℝ) ≤ 1 - 2 * (t : ℝ) by linarith),
            max_eq_left (show 2 * (t : ℝ) - 1 ≤ 0 by linarith),
            abs_of_nonneg (show (0 : ℝ) ≤ 1 - 2 * (t : ℝ) by linarith)]
        · simp [max_eq_left (show 1 - 2 * (t : ℝ) ≤ 0 by linarith),
            max_eq_right (show (0 : ℝ) ≤ 2 * (t : ℝ) - 1 by linarith),
            abs_of_nonpos (show 1 - 2 * (t : ℝ) ≤ 0 by linarith)]
      · rcases le_total (t : ℝ) (1 / 2) with h | h
        · exact Or.inl (by simp [max_eq_left (show 2 * (t : ℝ) - 1 ≤ 0 by linarith)])
        · exact Or.inr (by simp [max_eq_left (show 1 - 2 * (t : ℝ) ≤ 0 by linarith)]))⟩
  left_inv x := by
    obtain ⟨hx, h⟩ := mem_realization_twoEdges.1 x.2
    have h0 := hx.1 0
    have h1 := hx.1 1
    have h2 := hx.1 2
    have hs := hx.2
    rw [Fin.sum_univ_three] at hs
    apply Subtype.ext
    funext i
    rcases h with h | h
    · have e : 1 - 2 * (x.1 1 / 2 + x.1 2) = x.1 0 := by rw [h]; linarith
      have e' : 2 * (x.1 1 / 2 + x.1 2) - 1 = -x.1 0 := by rw [h]; linarith
      fin_cases i
      · show max 0 (1 - 2 * (x.1 1 / 2 + x.1 2)) = x.1 0
        rw [e, max_eq_right h0]
      · show 1 - |1 - 2 * (x.1 1 / 2 + x.1 2)| = x.1 1
        rw [e, abs_of_nonneg h0]
        linarith
      · show max 0 (2 * (x.1 1 / 2 + x.1 2) - 1) = x.1 2
        rw [e', h, max_eq_left (neg_nonpos.2 h0)]
    · have e : 1 - 2 * (x.1 1 / 2 + x.1 2) = -x.1 2 := by rw [h] at hs; linarith
      have e' : 2 * (x.1 1 / 2 + x.1 2) - 1 = x.1 2 := by rw [h] at hs; linarith
      fin_cases i
      · show max 0 (1 - 2 * (x.1 1 / 2 + x.1 2)) = x.1 0
        rw [e, h, max_eq_left (neg_nonpos.2 h2)]
      · show 1 - |1 - 2 * (x.1 1 / 2 + x.1 2)| = x.1 1
        rw [e, abs_neg, abs_of_nonneg h2]
        rw [h] at hs
        linarith
      · show max 0 (2 * (x.1 1 / 2 + x.1 2) - 1) = x.1 2
        rw [e', max_eq_right h2]
  right_inv t := by
    apply Subtype.ext
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · simp [max_eq_left (show 2 * (t : ℝ) - 1 ≤ 0 by linarith),
        abs_of_nonneg (show (0 : ℝ) ≤ 1 - 2 * (t : ℝ) by linarith)]
    · simp [max_eq_right (show (0 : ℝ) ≤ 2 * (t : ℝ) - 1 by linarith),
        abs_of_nonpos (show 1 - 2 * (t : ℝ) ≤ 0 by linarith)]
      ring
  continuous_toFun := by
    exact Continuous.subtype_mk ((((continuous_apply 1).comp continuous_subtype_val).div_const
      2).add ((continuous_apply 2).comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i <;> simp <;> fun_prop

/-- The homeomorphism from the two edges onto the unit interval reads `x₁ / 2 + x₂`. -/
theorem coe_twoEdgesHomeomorph (x : twoEdges.stdRealization) :
    (twoEdgesHomeomorph x : ℝ) = (x : Fin 3 → ℝ) 1 / 2 + (x : Fin 3 → ℝ) 2 :=
  rfl

/-- The point of the two edges over the point `t` of the unit interval. -/
theorem coe_twoEdgesHomeomorph_symm (t : unitInterval) :
    ((twoEdgesHomeomorph.symm t : twoEdges.stdRealization) : Fin 3 → ℝ) =
      ![max 0 (1 - 2 * (t : ℝ)), 1 - |1 - 2 * (t : ℝ)|, max 0 (2 * (t : ℝ) - 1)] :=
  rfl

/-- The affine map `(x₀, x₁, x₂) ↦ (1 - x₁ / 2 - x₂, x₁ / 2 + x₂)` from the coordinates of
the two edges to those of the edge. -/
noncomputable def twoEdgesToEdge : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![1 - x 1 / 2 - x 2, x 1 / 2 + x 2]
  linear :=
    { toFun := fun v => ![-(v 1 / 2) - v 2, v 1 / 2 + v 2]
      map_add' := fun v w => by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        funext i
        fin_cases i <;> simp <;> ring }
  map_vadd' := fun x v => by
    funext i
    fin_cases i <;> simp <;> ring

/-- The affine map `(y₀, y₁) ↦ (1 - 2 y₁, 2 y₁, 0)` from the coordinates of the edge to
those of the two edges: it carries the first half of the edge onto the first of them. -/
noncomputable def edgeToFirstEdge : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun y := ![1 - 2 * y 1, 2 * y 1, 0]
  linear :=
    { toFun := fun v => ![-(2 * v 1), 2 * v 1, 0]
      map_add' := fun v w => by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        funext i
        fin_cases i <;> simp <;> ring }
  map_vadd' := fun x v => by
    funext i
    fin_cases i <;> simp <;> ring

/-- The affine map `(y₀, y₁) ↦ (0, 2 - 2 y₁, 2 y₁ - 1)` from the coordinates of the edge to
those of the two edges: it carries the second half of the edge onto the second of them. -/
noncomputable def edgeToSecondEdge : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun y := ![0, 2 - 2 * y 1, 2 * y 1 - 1]
  linear :=
    { toFun := fun v => ![0, -(2 * v 1), 2 * v 1]
      map_add' := fun v w => by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        funext i
        fin_cases i <;> simp <;> ring }
  map_vadd' := fun x v => by
    funext i
    fin_cases i <;> simp <;> ring

/-- The triangulation of the unit interval by two edges, with the vertices at `0`, `1 / 2`
and `1`, is piecewise-linearly equivalent to its triangulation by one edge, which it
subdivides: from the two edges to the edge the transition map is affine, and from the edge
to the two edges it is affine on each half of the edge. -/
theorem isPLEquivalent_twoEdges_edge :
    (TriangulationB.ofHomeomorph twoEdges twoEdgesHomeomorph).IsPLEquivalent
      (TriangulationB.ofHomeomorph ⊤ edgeHomeomorph) := by
  refine ⟨⟨Unit, inferInstance, fun _ => Set.univ, fun _ => twoEdgesToEdge,
    fun _ => convex_univ, fun _ => ⟨(), Set.mem_univ _⟩, fun _ x _ => ?_⟩,
    ⟨Bool, inferInstance,
      fun b => if b then {y | y 1 ≤ 1 / 2} else {y | 1 / 2 ≤ y 1},
      fun b => if b then edgeToFirstEdge else edgeToSecondEdge, fun b => ?_, fun y => ?_,
      fun b y hy => ?_⟩⟩
  · change ((edgeHomeomorph.symm (twoEdgesHomeomorph x) :
      (⊤ : AbstractSimplicialComplex (Fin 2)).stdRealization) : Fin 2 → ℝ) = twoEdgesToEdge x
    rw [edgeHomeomorph_symm_apply, coe_twoEdgesHomeomorph]
    funext i
    fin_cases i
    · simp [twoEdgesToEdge, AffineMap.lineMap_apply]
      ring
    · simp [twoEdgesToEdge, AffineMap.lineMap_apply]
  · cases b
    · exact convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear
        (1 / 2)
    · exact convex_halfSpace_le (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).isLinear
        (1 / 2)
  · rcases le_total ((y : Fin 2 → ℝ) 1) (1 / 2) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  · change ((twoEdgesHomeomorph.symm (edgeHomeomorph y) : twoEdges.stdRealization) :
      Fin 3 → ℝ) = (if b then edgeToFirstEdge else edgeToSecondEdge) y
    rw [coe_twoEdgesHomeomorph_symm, coe_edgeHomeomorph]
    cases b
    · have h : 1 / 2 ≤ (y : Fin 2 → ℝ) 1 := hy
      funext i
      fin_cases i
      · show max 0 (1 - 2 * (y : Fin 2 → ℝ) 1) = 0
        exact max_eq_left (by linarith)
      · show 1 - |1 - 2 * (y : Fin 2 → ℝ) 1| = 2 - 2 * (y : Fin 2 → ℝ) 1
        rw [abs_of_nonpos (by linarith)]
        ring
      · show max 0 (2 * (y : Fin 2 → ℝ) 1 - 1) = 2 * (y : Fin 2 → ℝ) 1 - 1
        exact max_eq_right (by linarith)
    · have h : (y : Fin 2 → ℝ) 1 ≤ 1 / 2 := hy
      funext i
      fin_cases i
      · show max 0 (1 - 2 * (y : Fin 2 → ℝ) 1) = 1 - 2 * (y : Fin 2 → ℝ) 1
        exact max_eq_right (by linarith)
      · show 1 - |1 - 2 * (y : Fin 2 → ℝ) 1| = 2 * (y : Fin 2 → ℝ) 1
        rw [abs_of_nonneg (by linarith)]
        ring
      · show max 0 (2 * (y : Fin 2 → ℝ) 1 - 1) = 0
        exact max_eq_left (by linarith)

end TriangulationB
