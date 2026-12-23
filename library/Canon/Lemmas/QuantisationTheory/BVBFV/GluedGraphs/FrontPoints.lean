/-
The points and forms of graphs with fields on a seam in front.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.GraphTransport
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPerms
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Split

/-!
# Points and forms with fields on a seam in front

For a graph on fields in front of other variables, at a configuration whose first boundary points
are images of seam points, the forms at the slots behind are those of the other variables and an
insertion in front lies at its seam point.

## Main results

* `QuantisationTheory.BVBFV.point_behindInsertion`,
  `QuantisationTheory.BVBFV.pointDeriv_behindInsertion`: an insertion behind.
* `QuantisationTheory.BVBFV.slotHom_behind_boundary`: a field behind.
* `QuantisationTheory.BVBFV.pointDeriv_seamInsertion`: the vectors at a field in front.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form at a bulk vertex. -/
theorem slotHom_bulk {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N) (v : Fin K) :
    slotHom P x y (Sum.inl (Sum.inl v)) =
      HomForm.comp (⟨V.coeffDegree (τ v), V.coeff (τ v) (x v)⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (bulkProjection n v) :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form of an edge. -/
theorem slotHom_edge {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}
    {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length} {h h' : HalfEdge V G τ l}
    (e : P h = Sum.inl h') (x : Fin K → M) (y : Fin (boundaryCount G l) → N) :
    slotHom P x y (Sum.inr h) = h.edgeForm x y h' := by
  show (⟨insertionDegree (P h), insertionFormAt x y h (P h)⟩ : HomForm _) = _
  rw [e]
  rfl

/-- A form pulled back twice. -/
theorem homForm_comp_comp {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : HomForm U) (A : V →L[ℝ] U) (B : W →L[ℝ] V) :
    (f.comp A).comp B = f.comp (A.comp B) :=
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k K : ℕ} (inA : Bool) (i : Fin k → ι)
  (a : List (G.variables ι).Point) {τ : Fin K → V.Monomial}

/-- The boundary points with the images of seam points first. -/
abbrev frontPoints {S : Type*} (σ : S → N) (s : Fin k → S) (y : Fin (boundaryCount G a) → N) :
    Fin (boundaryCount G (frontRef inA i a)) → N :=
  Fin.append (σ ∘ s) y ∘ Fin.cast (boundaryCount_frontList inA i a (fun _ => 0) 0)

/-- The vectors at seam points and at the other points, for the variables with fields in front. -/
abbrev frontVector (pw : E →L[ℝ] PowerVector n k)
    (uv : E →L[ℝ] ConfigurationVector n K (boundaryCount G a)) :
    E →L[ℝ] ConfigurationVector n K (boundaryCount G (frontRef inA i a)) :=
  (configurationCast n K (boundaryCount_frontList inA i a (fun _ => 0) 0).symm).comp
    (seamJoin.comp (pw.prod uv))

variable (pw : E →L[ℝ] PowerVector n k) (uv : E →L[ℝ] ConfigurationVector n K (boundaryCount G a))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A point behind. -/
theorem frontPoints_behind {S : Type*} (σ : S → N) (s : Fin k → S)
    (y : Fin (boundaryCount G a) → N) (b : Fin (boundaryCount G a)) :
    frontPoints inA i a σ s y (frontBehindVertex inA i a (fun _ => 0) 0 b) = y b := by
  show Fin.append (σ ∘ s) y (Fin.cast _ (frontBehindVertex inA i a (fun _ => 0) 0 b)) = y b
  rw [show Fin.cast (boundaryCount_frontList inA i a (fun _ => 0) 0)
    (frontBehindVertex inA i a (fun _ => 0) 0 b) = Fin.natAdd k b from Fin.ext rfl,
    Fin.append_right]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A point in front. -/
theorem frontPoints_seam {S : Type*} (σ : S → N) (s : Fin k → S)
    (y : Fin (boundaryCount G a) → N) (r : Fin k) :
    frontPoints inA i a σ s y (frontSeamVertex inA i a (fun _ => 0) 0 r) = σ (s r) := by
  show Fin.append (σ ∘ s) y (Fin.cast _ (frontSeamVertex inA i a (fun _ => 0) 0 r)) = _
  rw [show Fin.cast (boundaryCount_frontList inA i a (fun _ => 0) 0)
    (frontSeamVertex inA i a (fun _ => 0) 0 r) = Fin.castAdd _ r from Fin.ext rfl, Fin.append_left]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vectors at a bulk point. -/
theorem bulkProjection_frontVector (v : Fin K) :
    (bulkProjection n v).comp (frontVector inA i a pw uv) = (bulkProjection n v).comp uv :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vectors at a point behind. -/
theorem boundaryProjection_frontVector_behind (b : Fin (boundaryCount G a)) :
    (boundaryProjection n (frontBehindVertex inA i a (fun _ => 0) 0 b)).comp
      (frontVector inA i a pw uv) = (boundaryProjection n b).comp uv := by
  refine ContinuousLinearMap.ext fun u => ?_
  show (seamJoin (pw u, uv u)).2 (Fin.cast _ (frontBehindVertex inA i a (fun _ => 0) 0 b)) = _
  rw [show Fin.cast _ (frontBehindVertex inA i a (fun _ => 0) 0 b) = Fin.natAdd k b from
      Fin.ext rfl,
    seamJoin_snd, Fin.append_right]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vectors at a point in front. -/
theorem boundaryProjection_frontVector_seam (r : Fin k) :
    (boundaryProjection n (frontSeamVertex inA i a (fun _ => 0) 0 r)).comp
      (frontVector inA i a pw uv) = (ContinuousLinearMap.proj r).comp pw := by
  refine ContinuousLinearMap.ext fun u => ?_
  show (seamJoin (pw u, uv u)).2 (Fin.cast _ (frontSeamVertex inA i a (fun _ => 0) 0 r)) = _
  rw [show Fin.cast _ (frontSeamVertex inA i a (fun _ => 0) 0 r) = Fin.castAdd _ r from Fin.ext rfl,
    seamJoin_snd, Fin.append_left]
  rfl

variable {S : Type*} (σ : S → N) (s : Fin k → S) (x : Fin K → M)
  (y : Fin (boundaryCount G a) → N)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion behind lies where it lay. -/
theorem point_behindInsertion (h : HalfEdge V G τ a) :
    (behindInsertion inA i a τ h).point x (frontPoints inA i a σ s y) = h.point x y := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · exact congrArg G.incl (frontPoints_behind inA i a σ s y b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its vectors are what they were. -/
theorem pointDeriv_behindInsertion (h : HalfEdge V G τ a) :
    ((behindInsertion inA i a τ h).pointDeriv (frontPoints inA i a σ s y)).comp
      (frontVector inA i a pw uv) = (h.pointDeriv y).comp uv := by
  rcases h with h | ⟨b, p⟩
  · rfl
  · exact congrArg₂ (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) A =>
      L.comp A) (congrArg (fun z => (show EuclideanSpace ℝ (Fin n) →L[ℝ] _ from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl z)) (frontPoints_behind inA i a σ s y b))
      (boundaryProjection_frontVector_behind inA i a pw uv b)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An insertion in front lies at its seam point. -/
theorem point_seamInsertion (r : Fin k) :
    (seamInsertion inA i a τ r).point x (frontPoints inA i a σ s y) = G.incl (σ (s r)) :=
  congrArg G.incl (frontPoints_seam inA i a σ s y r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its vectors are those at its seam point. -/
theorem pointDeriv_seamInsertion (r : Fin k) :
    ((seamInsertion inA i a τ r).pointDeriv (frontPoints inA i a σ s y)).comp
      (frontVector inA i a pw uv) =
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (σ (s r))).comp
            ((ContinuousLinearMap.proj r).comp pw) :=
  congrArg₂ (fun (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) A =>
    L.comp A) (congrArg (fun z => (show EuclideanSpace ℝ (Fin n) →L[ℝ] _ from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl z)) (frontPoints_seam inA i a σ s y r))
    (boundaryProjection_frontVector_seam inA i a pw uv r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **A field behind keeps its form.** -/
theorem slotHom_behind_boundary
    (P : HalfEdge V G τ (frontRef inA i a) → HalfEdge V G τ (frontRef inA i a) ⊕
      Fin (frontRef inA i a).length) (b : Fin (boundaryCount G a)) :
    (slotHom P x (frontPoints inA i a σ s y) (behindSlot inA i a τ (Sum.inl (Sum.inr b)))).comp
        (frontVector inA i a pw uv) =
      (boundaryForm ((boundaryPositions G a).get b) (y b)).comp
        ((boundaryProjection n b).comp uv) := by
  refine (congrArg (HomForm.comp · _) (slotHom_boundary P x (frontPoints inA i a σ s y)
    (frontBehindVertex inA i a (fun _ => 0) 0 b))).trans ?_
  rw [frontPoints_behind inA i a σ s y b, boundaryForm_congr (G := G) (l := a)
    (a := (boundaryPositions G a).get b) (by
      rw [get_boundaryPositions_frontRef_behind, get_behindPosition]) (y b)]
  exact congrArg (fun A => (boundaryForm ((boundaryPositions G a).get b) (y b)).comp A)
    (boundaryProjection_frontVector_behind inA i a pw uv b)

end QuantisationTheory.BVBFV
