/-
Twisted injectivity of the cap product on closed manifolds of dimensions three and four.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.Injectivity
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Controlled
import Mathlib.Topology.Metrizable.Basic

/-!
# Twisted Poincaré duality as injectivity

On a closed topological manifold whose dimension has cup sign `-1`, as three and four have, a
twisted cocycle whose products on a locally generating cycle with the cochains of complementary
degree are the values of a twisted boundary is a coboundary.  The left inverse of the cup product
matrix is the transpose of the controlled duality matrix.

## Main results

* `FarTopology.Rank.exists_leftInverse`: local left inverses on fine nerves.
* `FarTopology.Rank.exists_coboundary_eq_of_cup_mem`: the injectivity.
* `FarTopology.Rank.exists_coboundary_eq_of_cup_mem_four`: degree three in dimension four.
-/

open AlgebraicTopology TopManifold.IsEquivariantL2Signature
open TopologicalFour.LTwo TopologicalFour.InfiniteRank FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.Rank

/-- Local left inverses of the cup product matrices, up to homotopy. -/
theorem exists_leftInverse {X : Type} [MetricSpace X] [CompactSpace X] {d : ℕ}
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ Φ.source)
    {z : singularChain X (d + 1)} (hz : IsLocallyGenerating z) (hd : cupSign (d + 1) = -1)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ ε₀ →
      ∃ χ H E : Matrix (Idx N (d + 1)) (Idx N (d + 1)) ℚ,
        IsLocal (idxPos N _) (idxPos N _) r χ ∧ IsLocal (idxPos N _) (idxPos N _) r H ∧
        coboundary N _ * χ = χ * (coboundary N _).transpose ∧
        χ * cupMatrix N z - roundTrip N _ = coboundary N _ * H + H * coboundary N _ + E ∧
        ∀ i j, (j.1 : ℕ) ≠ d + 1 + 1 → E i j = 0 := by
  obtain ⟨δ, hδ, hχ⟩ := exists_dualityMatrix hX hz hr
  refine ⟨δ, hδ, fun ε N hε hεδ => ?_⟩
  obtain ⟨χ, hχl, -, hχd, -, -, h₂⟩ := hχ ε N hε hεδ
  obtain ⟨H, E, hH, hE, e⟩ := h₂ hd
  refine ⟨χ.transpose, H.transpose, E.transpose, isLocal_transpose hχl, isLocal_transpose hH, ?_,
    ?_, fun i j hj => not_not.1 fun h => hj (hE.transpose i j h).2⟩
  · have h := congrArg Matrix.transpose hχd
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h
    exact h.symm
  · have h := congrArg Matrix.transpose e
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose] at h
    rw [h]
    abel

/-- **Twisted Poincaré duality, as injectivity.** -/
theorem exists_coboundary_eq_of_cup_mem {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X] {p q : ℕ}
    (hX : ∀ x : X,
      ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (p + q + 1))), x ∈ Φ.source)
    {z : singularChain X (p + q + 1)} (hz : IsLocallyGenerating z)
    (hd : cupSign (p + q + 1) = -1) {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}
    (ha : IsGroupCocycle a) {θ : singularCochain X (MonoidAlgebra ℂ Γ) (q + 1)}
    (hθ : equivariantCoboundary a θ = 0)
    (h : (fun ψ => cupValue a p (q + 1) (p + q + 1) z ψ θ) ∈ boundaryFunctionals a p) :
    ∃ F, equivariantCoboundary a F = θ := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact exists_coboundary_eq_of_cup_mem_of_inverse hX hz.1
    (fun r hr => exists_leftInverse hX hz hd hr) ha hθ h

/-- **A cocycle of degree three with boundary cap product is a coboundary**, on a closed
four-manifold. -/
theorem exists_coboundary_eq_of_cup_mem_four {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {z : singularChain X 4} (hz : IsLocallyGenerating z) {Γ : Type} [Group Γ]
    {a : singularCochain X Γ 1} (ha : IsGroupCocycle a)
    {θ : singularCochain X (MonoidAlgebra ℂ Γ) 3} (hθ : equivariantCoboundary a θ = 0)
    (h : (fun ψ => cupValue a 1 3 4 z ψ θ) ∈ boundaryFunctionals a 1) :
    ∃ F, equivariantCoboundary a F = θ :=
  exists_coboundary_eq_of_cup_mem (p := 1) (q := 2) hX hz cupSign_two_four.2 ha hθ h

end FarTopology.Rank

end
