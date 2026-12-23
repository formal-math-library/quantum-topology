/-
Null claspers and surgery on them by their defining properties.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Manifold3.LinkingClassSymm

/-!
# Null claspers and surgery on them by their defining properties

Y-shaped null claspers of the 3-sphere and the results of surgery on them are read off through
the lemmas of this file.

## Main results

* `SkeinStructure.isConnected_of_isNullClasper`, `SkeinStructure.counts_of_isNullClasper`,
  `SkeinStructure.sphereLinkingNumber_eq_zero_of_isNullClasper`: the null clasper.
* `SkeinStructure.exists_of_isNullSurgeryResult`: the surgery.
-/

open scoped Manifold ContDiff
open Metric Clasper

noncomputable section

namespace SkeinStructure

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : GraphClasper (Manifold.sphereOrientation 3) K.carrier}

/-- A Y-shaped null clasper is connected. -/
theorem isConnected_of_isNullClasper (h : G.IsYGraph ∧ G.IsNullClasper K) :
    IsConnected G.carrier :=
  h.1.2.2.2

/-- A Y-shaped null clasper has one node, three leaves and no disk-leaves. -/
theorem counts_of_isNullClasper (h : G.IsYGraph ∧ G.IsNullClasper K) :
    G.numNodes = 1 ∧ G.numLeaves = 3 ∧ G.numDiskLeaves = 0 :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

/-- The cores of the leaves of a null clasper have linking number zero with the knot. -/
theorem sphereLinkingNumber_eq_zero_of_isNullClasper (h : G.IsYGraph ∧ G.IsNullClasper K)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes →
      ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hχ : IsAtlas (Manifold.sphereOrientation 3) K.carrier G.leaf G.diskLeaf G.node G.edge ends
      twist χ)
    (l : Fin G.numLeaves) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h₀ : ∀ t, L 0 t = K 0 t)
    (h₁ : ∀ t : ℝ, L 1 t = χ (Sum.inl l) (0, (3 / 4 : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    L.sphereLinkingNumber 0 1 = 0 :=
  (Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber _).1
    (h.2.2.2 ends twist χ hχ l L h₀ h₁)

/-- A result of null surgery comes from tubes round the claspers and a framed surgery along
them. -/
theorem exists_of_isNullSurgeryResult {m : ℕ}
    {G : Fin m → GraphClasper (Manifold.sphereOrientation 3) K.carrier} {I : Finset (Fin m)}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsNullSurgeryResult K G I (Manifold.sphereOrientation 3) K') :
    ∃ (U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (κ : (i : Fin m) → Fin (G i).numEdges × Bool → ℝ × ℂ →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν : (Σ i : I, Fin (G i).numEdges × Bool) → ℝ × ℂ →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      (∀ i ∈ I, (G i).IsSurgeryTube (U i) (κ i) ∧ ∀ t, K 0 t ∉ U i) ∧
        (I : Set (Fin m)).PairwiseDisjoint U ∧
        IsFramedSurgery (Manifold.sphereOrientation 3)
          (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ x.1 x.2)
          (Manifold.sphereOrientation 3) f ν ∧
        (∀ t, K₁ 0 t = f (K 0 t)) ∧ K₁.IsotopicB K' :=
  h

end SkeinStructure

end
