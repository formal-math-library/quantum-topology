/-
What the forms of graphs read of a kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum

/-!
# What the forms of graphs read of a kernel

At configurations of distinct points the form of a graph reads its kernel at pairs of distinct
points, and for an edge from a vertex to itself at one point on vectors tangent to the diagonal.

## Main results

* `StatementNotions.AxelrodSinger.graphForm_congr`: two kernels with these values in common give the
  same form.
* `StatementNotions.AxelrodSinger.isGraphIntegral_congr`: they give the same integral.
-/

open Module Jacobi Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {m : ℕ} {D : Diagram (Fin m) Empty}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The form of a graph** reads a kernel only at pairs over distinct points, and at one point on
vectors tangent to the diagonal. -/
theorem graphForm_congr (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    (hdiag : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L' p p ![(v, v), (w, w)] ξ ζ = L p p ![(v, v), (w, w)] ξ ζ)
    {q : M → P.E} (hq : ∀ y, P.proj (q y) = y) {x : Fin m → M} (hx : Function.Injective x) :
    graphForm I D B b L' q x = graphForm I D B b L q x := by
  funext w
  refine Finset.sum_congr rfl fun κ _ => congrArg (_ * ·) ?_
  unfold Diagram.edgeWedge
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (Finset.prod_congr rfl fun t _ => ?_))
  by_cases ht : t.1 = (D.slotPair t).1
  · have h : ∀ (a a' : Fin m → EuclideanSpace ℝ (Fin 3)) (c d : Fin (finrank ℝ E)) (v : Fin m),
        v = t.1 → kernelComponent L' q (b c) (b d) (x t.1, x v) ![(a t.1, a v), (a' t.1, a' v)] =
          kernelComponent L q (b c) (b d) (x t.1, x v) ![(a t.1, a v), (a' t.1, a' v)] :=
      fun a a' c d v hv => by
        subst hv
        exact hdiag (q (x t.1)) _ _ _ _
    exact h _ _ _ _ _ ht.symm
  · simp only [kernelComponent, heq _ _ (show P.proj (q (x t.1)) ≠ P.proj (q (x (D.slotPair t).1))
      by rw [hq, hq]; exact hx.ne ht)]

/-- **The integral of a graph** for two kernels that agree at pairs over distinct points, and at one
point on vectors tangent to the diagonal. -/
theorem isGraphIntegral_congr [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    (hdiag : ∀ (p : P.E) (v w : EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L' p p ![(v, v), (w, w)] ξ ζ = L p p ![(v, v), (w, w)] ξ ζ)
    {r : ℝ} (h : IsGraphIntegral I o D B L r) : IsGraphIntegral I o D B L' r :=
  ⟨h.1, fun b hb q hq => isIntegralOverConfigurations_congr
    (fun x hx => by simp only [graphForm_congr b heq hdiag hq hx]) (h.2 b hb q hq)⟩

end StatementNotions.AxelrodSinger

end
