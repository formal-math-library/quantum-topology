/-
The triangulation obtained by stacking two foams between webs.
-/
import Canon.LinkPoly.FoamEvaluation.Slab

/-!
# Stacking: the data

A foam from `Γ₀` to `Γ₁` is squeezed into the lower half of the slab and a foam from `Γ₁` to `Γ₂`
into the upper half.  Both are divided over `Γ₁` into the same segments, so the two triangulations
together are one, in which the edges over `Γ₁` are regular.

## Main definitions

* `GlFoam.FoamBetween.stackVertex`, `GlFoam.FoamBetween.stackNext`,
  `GlFoam.FoamBetween.stackLabel`: vertices, cyclic orders and thicknesses of the stacked
  triangulation.
-/

namespace GlFoam

/-- The squeeze of the slab into its lower half. -/
noncomputable def lowerHalf (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, v.2 / 2)

/-- The squeeze of the slab into its upper half. -/
noncomputable def upperHalf (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (v.1, (v.2 + 1) / 2)

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The triangles of two stacked foams: those of the lower foam first. -/
noncomputable def stackVertex :
    Fin (F.numTriangles + G.numTriangles) → Fin 3 → (ℝ × ℝ) × ℝ :=
  Fin.append (fun t k => lowerHalf (F.vertex t k)) fun t k => upperHalf (G.vertex t k)

/-- The cyclic orders of two stacked foams: each keeps its own. -/
noncomputable def stackNext (s : Fin (F.numTriangles + G.numTriangles) × Fin 3) :
    Fin (F.numTriangles + G.numTriangles) × Fin 3 :=
  Fin.addCases
    (fun t => (Fin.castAdd G.numTriangles (F.prev (t, s.2)).1, (F.prev (t, s.2)).2))
    (fun t => (Fin.natAdd F.numTriangles (G.prev (t, s.2)).1, (G.prev (t, s.2)).2)) s.1

/-- The thickness of a triangle of two stacked foams. -/
noncomputable def stackLabel : Fin (F.numTriangles + G.numTriangles) → ℕ :=
  Fin.append (fun t => F.thickness (F.toFoam.facet t)) fun t => G.thickness (G.toFoam.facet t)

end FoamBetween

end GlFoam
