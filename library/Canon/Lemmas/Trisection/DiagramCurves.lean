/-
Trisection diagrams from their systems of curves.
-/
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Trisection.HeegaardPair
import Canon.Trisection.Diagram

/-!
# Trisection diagrams from their systems of curves

Three systems of `g` embedded curves on an oriented surface are an oriented trisection diagram as
soon as each two consecutive ones form a Heegaard diagram of a connected sum of copies of `S¹ × S²`:
then the surface is closed of genus `g`, the curves of one system are disjoint, and none of them
separates.

## Main definitions

* `Trisection.IsDiagramOfSums`: two systems form a Heegaard diagram of a sum of copies of `S¹ × S²`.
* `Trisection.AreDiagramCurves`: three systems are those of a trisection diagram.
* `Trisection.OrientedDiagram.ofCurves`, `Trisection.Diagram.ofCurves`: the diagrams.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Trisection

section Pair

variable {S : Type*} [TopologicalSpace S] {g k : ℕ} {a b : Fin g → Circle → S}

/-- The systems `a` and `b` on `S` form a Heegaard diagram of the connected sum of `k` copies of
`S¹ × S²`: some embedding of `S` as a Heegaard surface in the boundary of the model carries them
to such a diagram. -/
def IsDiagramOfSums (g k : ℕ) (a b : Fin g → Circle → S) : Prop :=
  ∃ (j : S → frontier (model k)) (H₁ H₂ : Set (frontier (model k))),
    IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
      Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ a i) (fun i => j ∘ b i)

/-- A Heegaard diagram of a space that is the boundary of the model is one of the sum. -/
theorem isDiagramOfSums_of_eq {M : Set (EuclideanSpace ℝ (Fin 4))} (hM : frontier (model k) = M)
    (h : ∃ (j : S → M) (H₁ H₂ : Set M), IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
      Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ a i) (fun i => j ∘ b i)) :
    IsDiagramOfSums g k a b := by
  subst hM
  exact h

/-- A diagram of a sum stays one when the two systems are exchanged. -/
theorem IsDiagramOfSums.symm (h : IsDiagramOfSums g k a b) : IsDiagramOfSums g k b a := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := h
  exact ⟨j, H₂, H₁, hj, hr.trans (inter_comm _ _), hd.symm⟩

end Pair

/-- The three systems `γ` of `g` closed curves on the surface `S` are those of a trisection diagram
in general position with the parameters `k`. -/
structure AreDiagramCurves {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] (g : ℕ) (k : Fin 3 → ℕ)
    (γ : Fin 3 → Fin g → Circle → S) : Prop where
  /-- Every curve is a smoothly embedded circle. -/
  isSmoothEmbedding : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i)
  /-- Consecutive systems form Heegaard diagrams of sums. -/
  heegaard : ∀ c, IsDiagramOfSums g (k c) (γ c) (γ (c + 1))
  /-- Curves of two systems are transverse at each common point. -/
  transverse : ∀ c c', c ≠ c' → ∀ i j s t, γ c i (Circle.exp s) = γ c' j (Circle.exp t) →
    LinearIndependent ℝ ![velocity (γ c i) s, velocity (γ c' j) t]
  /-- No point lies on curves of all three systems. -/
  noTriple : ∀ i j l, Disjoint (range (γ 0 i) ∩ range (γ 1 j)) (range (γ 2 l))

variable (S : Manifold.OrientedManifold.{0} (𝓡 2)) {g : ℕ} {k : Fin 3 → ℕ}
  {γ : Fin 3 → Fin g → Circle → S.carrier}

/-- Three systems of embedded curves are an oriented trisection diagram if consecutive ones form
Heegaard diagrams of sums. -/
@[simps -fullyApplied]
def OrientedDiagram.ofCurves (hγ : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ c i))
    (h : ∀ c, IsDiagramOfSums g (k c) (γ c) (γ (c + 1))) : OrientedDiagram where
  surface := S
  genus := g
  isOfType := isOfType_of_pair (h 0)
  k := k
  curve := γ
  isSmoothEmbedding := hγ
  nonseparating c := isConnected_compl_range_of_pair (h c)
  disjoint c := pairwise_disjoint_of_pair (h c)
  isTrisectionDiagram := h

/-- The trisection diagram of three systems of curves. -/
@[simps! -fullyApplied]
def Diagram.ofCurves (h : AreDiagramCurves g k γ) : Diagram where
  toOrientedDiagram := .ofCurves S h.isSmoothEmbedding h.heegaard
  transverse := h.transverse
  noTriple := h.noTriple

/-- The curves of a trisection diagram are those of one. -/
theorem Diagram.areDiagramCurves (T : Diagram) : AreDiagramCurves T.genus T.k T.curve :=
  ⟨T.isSmoothEmbedding, T.isTrisectionDiagram, T.transverse, T.noTriple⟩

end Trisection

end
