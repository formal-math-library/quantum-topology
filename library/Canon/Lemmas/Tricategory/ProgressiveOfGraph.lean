import Canon.Lemmas.Tricategory.ProgressiveGraph
import Canon.Lemmas.Tricategory.ProgressiveSquare

/-!
# Progressive 3d diagrams from stratifications by local graphs

For a stratification of the cube by local graphs the conditions on the side faces follow.
-/

open Set
open scoped unitInterval

noncomputable section

namespace CategoryTheory.Progressive3dDiagram

/-- The progressive 3d diagram whose strata are the components of the level sets of `d`. -/
def ofDimFun (d : (Fin 3 → I) → ℕ) (H : IsGraphStratification d) : Progressive3dDiagram where
  toCubeStratification := CubeStratification.ofDimFun d H
  boundary := (CubeStratification.isProgressive_ofDimFun H).1
  sideFace y hy := by
    refine ⟨_, CubeStratification.isProgressive_ofDimFun (H.side y hy), fun j => Set.ext fun q =>
      ?_⟩
    have h : 3 ≤ d ![q 0, y, q 1] + 1 :=
      H.one_le_dim_of_boundary (i := 1) (by rcases hy with rfl | rfl <;> simp)
    rw [CubeStratification.mem_ofDim, CubeStratification.dimAt_ofDimFun, mem_ofPred_eq,
      CubeStratification.mem_ofDim, CubeStratification.dimAt_ofDimFun]
    omega
  regular₂ i _ := (CubeStratification.isProgressive_ofDimFun H).2 i
  regular₁ i _ := (CubeStratification.isProgressive_ofDimFun H).2 i

/-- The dimension of `ofDimFun d` at a point is the value of `d`. -/
theorem dimAt_ofDimFun (d : (Fin 3 → I) → ℕ) (H : IsGraphStratification d) (p : Fin 3 → I) :
    (ofDimFun d H).dimAt p = d p :=
  CubeStratification.dimAt_ofDimFun H p

/-- A progressive 3d diagram is a stratification of the cube by local graphs. -/
theorem isGraphStratification (Γ : Progressive3dDiagram) : IsGraphStratification Γ.dimAt :=
  CubeStratification.isGraphStratification Γ.boundary fun i => by
    rcases (by have := Γ.dim_le i; omega :
        Γ.dim i = 1 ∨ Γ.dim i = 2 ∨ Γ.dim i = 0 ∨ Γ.dim i = 3) with h | h | h
    exacts [Γ.regular₁ i h, Γ.regular₂ i h, CubeStratification.isRegularAt_of_dim i h]

end CategoryTheory.Progressive3dDiagram
