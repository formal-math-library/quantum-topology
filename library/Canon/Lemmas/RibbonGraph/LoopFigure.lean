/-
The figure of a closed ribbon: which tangent and framing vectors it has.
-/
import Canon.Lemmas.RibbonGraph.ForkLoop

/-!
# The figure of a closed ribbon

The figure of a diagram records the direction of each ribbon and the front side of its band.  For
the closed ribbon `RibbonGraphB.Diagram.loop` of direction `false` it has, at the first point of
the circle, the vector opposite to the velocity with the framing vector, or with the framing
vector plus a multiple of the velocity, and neither the velocity nor the opposite of the framing
vector.

* `RibbonGraphB.Diagram.exists_loop_figure`: this diagram, with these four properties.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- Between two boundaries without points there is a closed ribbon of direction `false` whose
figure has at its first point the reversed velocity with the framing, also moved along the
velocity, but neither the velocity nor the reversed framing. -/
theorem exists_loop_figure (X : C) :
    ∃ (A B : Boundary C) (D : Diagram A B) (r : Fin D.graph.ribbons),
      D.graph.dir r = false ∧ D.colouring.ribbon r = X ∧
      (D.strand r 0, -deriv (D.strand r) 0, D.framing r 0, X) ∈ D.figure.1 ∧
      (D.strand r 0, -deriv (D.strand r) 0, D.framing r 0 + deriv (D.strand r) 0, X) ∈
        D.figure.1 ∧
      (D.strand r 0, deriv (D.strand r) 0, D.framing r 0, X) ∉ D.figure.1 ∧
      (D.strand r 0, -deriv (D.strand r) 0, -D.framing r 0, X) ∉ D.figure.1 := by
  let O : Boundary C := ⟨∅, finite_empty, fun a ha => absurd ha (notMem_empty a),
    fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a)⟩
  let D : Diagram O O := loop rfl rfl X false
  have hv : deriv loopStrand 0 = ((0 : ℝ), (0 : ℝ), Real.pi / 2) := by
    rw [(hasDerivAt_loopStrand 0).deriv]
    simp
  have h1 : deriv loopStrand 1 = deriv loopStrand 0 := by
    rw [hv, (hasDerivAt_loopStrand 1).deriv]
    simp
  -- at the first point the parameter is an end of the interval, where the velocity is the same
  have hout : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z ∈ D.figure.1 →
      z.1 = loopStrand 0 → ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z.2.1 = (0, 0, -a * (Real.pi / 2)) ∧ z.2.2.1 = (b, 0, c * (Real.pi / 2)) := by
    rintro z ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ hp
    have hd : deriv loopStrand s = deriv loopStrand 0 := by
      rcases loopStrand_eq_iff hs ⟨le_rfl, zero_le_one⟩ hp with h | h
      · rw [h]
      · rw [sub_zero, abs_of_nonneg hs.1] at h
        rw [h, h1]
    refine ⟨a, ha, b, hb, c, ?_, ?_⟩
    · show (a * outward false) • deriv loopStrand s = _
      rw [hd, hv]
      simp [outward]
    · show b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv loopStrand s = _
      rw [hd, hv]
      simp
  refine ⟨O, O, D, (0 : Fin 1), rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, by
      show _ = (loopStrand 0, (1 * outward false) • deriv loopStrand 0,
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (0 : ℝ) • deriv loopStrand 0, X)
      simp [D, loop, outward]⟩
  · exact ⟨(0 : Fin 1), 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 1, by
      show _ = (loopStrand 0, (1 * outward false) • deriv loopStrand 0,
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (1 : ℝ) • deriv loopStrand 0, X)
      simp [D, loop, outward]⟩
  · intro h
    obtain ⟨a, ha, b, -, c, e, -⟩ := hout _ h rfl
    have e' : deriv loopStrand 0 = ((0 : ℝ), (0 : ℝ), -a * (Real.pi / 2)) := e
    have e3 : Real.pi / 2 = -a * (Real.pi / 2) :=
      congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hv.symm.trans e')
    nlinarith [Real.pi_pos]
  · intro h
    obtain ⟨a, -, b, hb, c, -, e⟩ := hout _ h rfl
    have e' : -(1 : ℝ) = b := congrArg (fun v : ℝ × ℝ × ℝ => v.1) e
    linarith

end Diagram

end RibbonGraphB

end
