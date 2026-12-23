/-
Framed closures of small braid words: the unknot, the unknot with a kink, the left trefoil.
-/
import Canon.QuantumInvariant.ClosureSurgery
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Knot.Sphere

/-!
# Framed closures of small braid words

The round unknot of `ℝ³`, seen in the 3-sphere with the framing `0`, is the framed closure of the
empty word on one strand (`Braid.isFramedClosure_nil_unknot`).

The same unknot with the framing `1` or `-1` is the framed closure of the word `σ₀` or `σ₀⁻¹` on
two strands (`Braid.isFramedClosure_singleton_unknot`), and the left trefoil with the framing
`-3` is the framed closure of `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` (`Braid.isFramedClosure_leftTrefoil`).
-/

open scoped Manifold

namespace Braid

/-- The round unknot of `ℝ³`, seen in the 3-sphere with the framing `0`, is the framed closure
of the empty word on one strand. -/
theorem isFramedClosure_nil_unknot :
    IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk [] 0) := by
  refine ⟨fun _ => 0, Knot.unknot, ?_, Knot.Link.IsotopicB.refl _, fun c => rfl, fun c => ?_⟩
  · obtain ⟨f, hf⟩ := ClosedBraid.isClosedBraid_nil_unknot
    have h : f = fun _ => 0 := funext fun c => Subsingleton.elim _ _
    exact h ▸ hf
  · simp [ReshetikhinTuraev.linkingMatrix, ReshetikhinTuraev.crossing,
      ReshetikhinTuraev.crossingAux]

/-- The left trefoil, seen in the 3-sphere with the framing `-3`, is the framed closure of the
word `σ₀⁻¹ σ₀⁻¹ σ₀⁻¹` on two strands: the closed braid of the word is isotopic to the left
trefoil, and its three crossings are negative crossings of the knot with itself. -/
theorem isFramedClosure_leftTrefoil :
    IsFramedClosure ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk _ 0) := by
  obtain ⟨L, ⟨f, hf⟩, hiso⟩ := ClosedBraid.exists_isClosedBraid_isotopic_leftTrefoil
  refine ⟨f, L, hf, (Knot.Link.IsotopicB.toSphere hiso).symm, fun c => ?_, fun c => ?_⟩
  · have h : ∀ k : Fin 2, ReshetikhinTuraev.Component.mk
        ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) k =
        ReshetikhinTuraev.Component.mk _ 0 := by decide
    exact (h (f c)).symm
  · have hl : ReshetikhinTuraev.linkingMatrix
        ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)) =
        Matrix.of fun _ _ => -3 := by decide
    rw [hl]
    rfl

/-- The round unknot, seen in the 3-sphere with the framing `1` for `b = true` and `-1` for
`b = false`, is the framed closure of the word of one letter on two strands, `σ₀` or `σ₀⁻¹`: a
diagram of the unknot with one kink. -/
theorem isFramedClosure_singleton_unknot (b : Bool) :
    IsFramedClosure ([(0, b)] : List (Fin (2 - 1) × Bool))
      (⟨Knot.unknot.toSphere, fun _ => if b then 1 else -1⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => ReshetikhinTuraev.Component.mk _ 0) := by
  obtain ⟨L, ⟨f, hf⟩, hiso⟩ :=
    ClosedBraid.isClosedBraid_nil_unknot.exists_isotopic_stabilised (0 : Fin (1 + 1 - 1)) rfl b
  refine ⟨f, L, hf, Knot.Link.IsotopicB.toSphere hiso, fun c => ?_, fun c => ?_⟩
  · have h : ∀ (b : Bool) (k : Fin 2), ReshetikhinTuraev.Component.mk
        ([(0, b)] : List (Fin (2 - 1) × Bool)) k = ReshetikhinTuraev.Component.mk _ 0 := by
      decide
    exact (h b (f c)).symm
  · have hl : ∀ b : Bool, ReshetikhinTuraev.linkingMatrix
        ([(0, b)] : List (Fin (2 - 1) × Bool)) = Matrix.of fun _ _ => if b then 1 else -1 := by
      decide
    rw [hl]
    rfl

end Braid
