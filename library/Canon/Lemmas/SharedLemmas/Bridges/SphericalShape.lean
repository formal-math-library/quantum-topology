import Canon.Lemmas.QuantumGroup.SixJ.TaylorWoodward.Geometry

/-!
# Shapes and spherical tetrahedra

The asymptotics of the quantum `6j`-symbols measure the edges of a spherical tetrahedron in units
in which a great circle has length one, and describe the tetrahedron by its Gram matrix. In terms
of the official definitions: the Gram matrix of a shape is the edge Gram matrix
`Tetrahedron.edgeGram` after the change of units, and six numbers are a shape exactly when they are
the edge lengths, in these units, of a spherical tetrahedron in the sense of
`Tetrahedron.IsSphericalWith`.
-/

open Matrix Real Tetrahedron InnerProductGeometry

namespace SharedLemmas

open QuantumGroup.SixJAsymptotic

/-- The Gram matrix of a shape is the edge Gram matrix of the lengths measured by angles. -/
theorem shapeGram_eq_edgeGram (a : Fin 6 → ℝ) : shapeGram a = edgeGram fun e => 2 * π * a e :=
  rfl

/-- Every edge Gram matrix is the Gram matrix of a shape, with the lengths divided by `2π`. -/
theorem edgeGram_eq_shapeGram (l : Fin 6 → ℝ) : edgeGram l = shapeGram fun e => l e / (2 * π) := by
  rw [shapeGram_eq_edgeGram]
  refine congrArg edgeGram (funext fun e => ?_)
  rw [mul_div_cancel₀ _ two_pi_pos.ne']

/-- The edges of a non-degenerate spherical tetrahedron have lengths strictly between `0` and
`π`. -/
theorem edgeLength_mem_Ioo {p : Fin 4 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {l : Fin 6 → ℝ} (h : IsSphericalWith p l) (e : Fin 6) : l e ∈ Set.Ioo 0 π := by
  have hne : (edgeEnds e).2 ≠ (edgeEnds e).1 := by fin_cases e <;> decide
  have hind : ∀ r : ℝ, (p (edgeEnds e).2 : EuclideanSpace ℝ (Fin 4)) ≠ r • p (edgeEnds e).1 :=
    fun r hr => h.1.notMem_span_image (s := {(edgeEnds e).1}) hne <| by
      rw [Set.image_singleton, hr]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  rw [← h.2 e]
  refine ⟨(angle_nonneg _ _).lt_of_ne' fun h0 => ?_, (angle_le_pi _ _).lt_of_ne fun hπ => ?_⟩
  · obtain ⟨-, r, -, hr⟩ := angle_eq_zero_iff.1 h0
    exact hind r hr
  · obtain ⟨-, r, -, hr⟩ := angle_eq_pi_iff.1 hπ
    exact hind r hr

/-- Six numbers are a shape exactly when some spherical tetrahedron has them as its edge lengths,
in units in which a great circle has length one. -/
theorem isShape_iff_exists_isSphericalWith {a : Fin 6 → ℝ} :
    IsShape a ↔ ∃ p, IsSphericalWith p fun e => 2 * π * a e := by
  refine ⟨fun h => exists_isSphericalWith (fun e => ⟨?_, ?_⟩) h.posDef, fun ⟨p, hp⟩ => ?_⟩
  · exact mul_pos two_pi_pos (h.pos e)
  · nlinarith [h.lt_half e, pi_pos]
  · have hl := edgeLength_mem_Ioo hp
    refine ⟨fun e => (mul_pos_iff_of_pos_left two_pi_pos).1 (hl e).1, fun e => ?_,
      posDef_edgeGram hp⟩
    nlinarith [(hl e).2, pi_pos]

end SharedLemmas
