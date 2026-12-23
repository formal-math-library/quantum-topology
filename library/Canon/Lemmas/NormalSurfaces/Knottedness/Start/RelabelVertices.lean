/-
The first stage of relabelled tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start

/-!
# Relabelling the vertices of ordered tetrahedra

The first stage of ordered tetrahedra depends only on which of their vertices are equal: a
relabelling of the vertices that identifies and separates none keeps stage data and the start.

## Main results

* `NormalSurfaces.Knottedness.IsStageData.relabel`.
* `NormalSurfaces.Knottedness.IsStageData.start_relabel`.

This file contains auxiliary lemmas only.
-/

namespace NormalSurfaces.Knottedness

open Equiv Stage PatternedComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {n : ℕ} {v : Fin n → Fin 4 → V}
  {w : Fin n → Fin 4 → W} (he : ∀ i a j b, w i a = w j b ↔ v i a = v j b)

include he

/-- A relabelled vertex is on the relabelled face. -/
theorem mem_faceSet_relabel_iff (i : Fin n) (a : Fin 4) (p : Fin n × Fin 4) :
    w i a ∈ faceSet w p ↔ v i a ∈ faceSet v p := by
  simp only [faceSet, Finset.mem_image, he]

/-- Relabelling keeps which faces are equal. -/
theorem faceSet_relabel_eq_iff (p q : Fin n × Fin 4) :
    faceSet w q = faceSet w p ↔ faceSet v q = faceSet v p := by
  have hsub : ∀ p q : Fin n × Fin 4, faceSet w q ⊆ faceSet w p ↔ faceSet v q ⊆ faceSet v p :=
    fun p q => by simp only [faceSet, Finset.image_subset_iff, Finset.mem_image, he]
  rw [Finset.Subset.antisymm_iff, hsub, hsub, ← Finset.Subset.antisymm_iff]

/-- Relabelling keeps matched faces. -/
theorem matched_relabel_iff (p q : Fin n × Fin 4) : Matched w p q ↔ Matched v p q :=
  and_congr_right' (faceSet_relabel_eq_iff he p q)

/-- Relabelling keeps partners. -/
theorem partner_relabel : partner w = partner v :=
  funext fun p => by simp only [partner, matched_relabel_iff he]

/-- Relabelling keeps the relabellings between tetrahedra with a common face. -/
theorem matchFun_relabel : matchFun w = matchFun v :=
  funext fun p => funext fun q => funext fun x => by simp only [matchFun, he]

/-- Relabelling keeps the gluing. -/
theorem glueFun_relabel : glueFun w = glueFun v :=
  funext fun d => by simp only [glueFun, partner_relabel he, matchFun_relabel he]

/-- Relabelling keeps the vertices in the boundary. -/
theorem onBoundary_relabel_iff (i : Fin n) (a : Fin 4) :
    OnBoundary w (w i a) ↔ OnBoundary v (v i a) := by
  simp only [OnBoundary, partner_relabel he, mem_faceSet_relabel_iff he]

/-- Relabelling keeps the kinds. -/
theorem kindOf_relabel : kindOf w = kindOf v :=
  funext fun d => by simp only [kindOf, partner_relabel he, onBoundary_relabel_iff he]

/-- Relabelling keeps the edges in the boundary. -/
theorem onBoundaryEdge_relabel_iff (d : Fin n × TruncatedTetrahedron.Dart) :
    OnBoundaryEdge w d ↔ OnBoundaryEdge v d := by
  simp only [OnBoundaryEdge, partner_relabel he, mem_faceSet_relabel_iff he]

/-- Relabelling keeps the boundary bridges. -/
theorem boundaryBridge_relabel : boundaryBridge w = boundaryBridge v :=
  funext fun d => by
    simp only [boundaryBridge, kindOf_relabel he, onBoundaryEdge_relabel_iff he]

/-- Relabelling keeps stage data. -/
theorem IsStageData.relabel (h : IsStageData v) : IsStageData w where
  injective i _ _ e := h.injective i ((he _ _ _ _).1 e)
  matched_unique p q q' e e' :=
    h.matched_unique p q q' ((matched_relabel_iff he p q).1 e) ((matched_relabel_iff he p q').1 e')
  coherent p q e π h₁ h₂ :=
    h.coherent p q ((matched_relabel_iff he p q).1 e) π h₁ fun x hx => (he _ _ _ _).1 (h₂ x hx)

omit he in
/-- Truncations of equal complexes at equal darts are equal. -/
theorem truncate_congr {C C' : PatternedComplex} {E : Fin C.size → Bool}
    {E' : Fin C'.size → Bool} (hE : C.IsTruncatable E) (hE' : C'.IsTruncatable E') (e : C = C')
    (e' : E ≍ E') : truncate hE = truncate hE' := by
  subst e
  cases e'
  rfl

/-- **Relabelling keeps the first stage.** -/
theorem IsStageData.start_relabel (h : IsStageData v) (h' : IsStageData w) :
    h'.start = h.start := by
  refine truncate_congr _ _ ?_ (heq_of_eq (boundaryBridge_relabel he))
  have hg : gluePerm h' = gluePerm h := Equiv.ext fun d => (dartEquiv n).injective <| by
    simp only [dartEquiv_gluePerm, glueFun_relabel he]
  simp only [stage, kindOf_relabel he, hg]

end NormalSurfaces.Knottedness
