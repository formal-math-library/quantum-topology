/-
The value at q = 1 of an upward arc between two sides of a triangle.
-/
import Canon.Lemmas.FurtherNotions.SLnTriangleMap
import Canon.Lemmas.QuantumTrace.SLn.Classical.RouteValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedArcs
import Canon.Lemmas.QuantumTrace.SLn.SnakeCorner
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# The value of a corner arc

A simple upward arc of a triangle which runs from the side `a` to the side by which a step leaves
is a corner arc in one of the two directions.  So its value at `q = 1` is an entry of the matrix
of the piece.

## Main statement

* `Skein.RiseArcs.eval_mk_riseWeb_corner`: the value.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealTriangulation

noncomputable section

namespace Skein.RiseArcs

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {n : ℕ}

/-- The web of one upward arc is a simple stated arc. -/
theorem isSimpleArc_riseWeb {γ : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ}
    {above : Fin 1 → Fin 1 → Prop} (hγ : IsArcs (𝓡∂ 2) γ)
    (h : IsSeparated (𝓡∂ 2) γ η above) (s : Fin 1 → Bool → Fin n) {A B : Set D}
    (hA : γ 0 0 ∈ A) (hB : γ 0 1 ∈ B) :
    (riseWeb hγ h s).IsSimpleArc A B (s 0 false) (s 0 true) := by
  have he : (fun j => verticalCurve (𝓡∂ 2) (γ j) (η j)) =
      fun _ : Fin 1 => verticalCurve (𝓡∂ 2) (γ 0) (η 0) := funext fun j => by
    rw [Subsingleton.elim j 0]
  refine ⟨verticalCurve (𝓡∂ 2) (γ 0) (η 0), he ▸ isWebParam hγ h.isApart, ?_, ?_, ?_, hA, hB,
    hγ.injOn 0, fun r _ => ⟨1, one_pos, rfl⟩⟩
  · exact congrArg (webFrames Fin.elim0) he
  · exact congrArg webVertices he
  · refine congrArg₂ webStates he (funext fun j => funext fun b => ?_)
    rw [Subsingleton.elim j 0]
    cases b <;> rfl

variable {oD : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F] {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E}
  {φ : StatedSLnSkein n oD R ((1 : Rˣ) ^ n) →ₐ[R] FockGoncharovTorus R (1 : Rˣ) τ n}

/-- **The value of a corner arc.** -/
theorem eval_mk_riseWeb_corner {f : F} (hφ : IsSLnTriangleMap (1 : Rˣ) τ f φ)
    (y : τ.smallVertices n → Rˣ) {γ : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ}
    {above : Fin 1 → Fin 1 → Prop} (hγ : IsArcs (𝓡∂ 2) γ)
    (h : IsSeparated (𝓡∂ 2) γ η above) (s : Fin 1 → Bool → Fin n) (a : Fin 3) (left : Bool)
    {u v : ℝ} (h0 : τ.IsSidePoint f a u (γ 0 0))
    (h1 : τ.IsSidePoint f (exitSide a left) v (γ 0 1)) :
    FockGoncharovTorus.eval y (φ (StatedSLnSkein.mk oD R ((1 : Rˣ) ^ n) (riseWeb hγ h s))) =
      SnakePaths.pieceMatrix (fun f b => y (τ.smallVertex f b))
        (((f, a), u), ((f, exitSide a left), v)) (s 0 false) (s 0 true) := by
  obtain ⟨x0, hx0, -, e0⟩ := h0
  obtain ⟨x1, hx1, -, e1⟩ := h1
  have hA : γ 0 0 ∈ τ.edgeSet (τ.side f a) := e0 ▸ τ.faceMap_mem_edgeSet hx0
  have hB : γ 0 1 ∈ τ.edgeSet (τ.side f (exitSide a left)) := e1 ▸ τ.faceMap_mem_edgeSet hx1
  replace hφ := (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ).2.2
  rw [SnakePaths.pieceMatrix_exitSide]
  cases left
  · have ha : a + 1 + 2 = a := (by decide : ∀ b : Fin 3, b + 1 + 2 = b) a
    rw [(hφ (a + 1) (s 0 true) (s 0 false) _).2 (isSimpleArc_riseWeb hγ h s
      (by rwa [ha]) hB), FockGoncharovTorus.eval_slnReverseCornerValue, ha]
  · rw [(hφ a (s 0 false) (s 0 true) _).1 (isSimpleArc_riseWeb hγ h s hA hB),
      FockGoncharovTorus.eval_slnCornerValue]

end Skein.RiseArcs
