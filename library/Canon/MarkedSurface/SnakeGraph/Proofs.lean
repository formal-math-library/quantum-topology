/-
Proof of the snake graph expansion of cluster variables.
-/
import Canon.Lemmas.MarkedSurface.SnakeGraph.ArcElement
import Canon.MarkedSurface.SnakeGraph.Statements
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# The snake graph expansion

The proof of `MarkedSurface.clusterVariable_eq_snakeGraph_sum`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The snake graph expansion of cluster variables.**

Route: Musiker, Schiffler and Williams lift the arc to a polygon, where they take the formula from
Musiker and Schiffler, and bring it down by a homomorphism of cluster algebras, which rests on the
presentation of an acyclic one by Berenstein, Fomin and Zelevinsky and is followed along
quadrilaterals whose sides have fewer crossings; none of this is used. The exchange relations of
Fomin and Thurston are `Cluster.Farey.CuspModel.exchange_relation`, with the product at a loop
around a puncture (`Cluster.Farey.CuspModel.ExchangeRules.arcVar_mul_arcVar`). Here the triangles of
a crossing sequence lift to a strip in the universal cover, so the variable of the arc, a normalised
length in the development over the given triangles (`Cluster.Farey.exists_start_at`), is the sum of
a strip of triangles (`Cluster.Farey.Chart.Evaluation.clusterVar_strip`). This holds for all
coefficients, so the reduction to principal ones by Fomin and Zelevinsky is not used. The transfer
matrices of the strip are those of the perfect matchings of the snake graph
(`MarkedSurface.CrossingPath.sum_perfectMatchings_eq_stripSum`). The minimal matching and the tiles
that a matching encloses (Musiker and Schiffler, Theorem 5.1) are unique
(`MarkedSurface.CrossingPath.existsUnique_isMinimalMatching`,
`MarkedSurface.CrossingPath.existsUnique_isHeightSet`). The correspondence exists and is forced by
the uniqueness of tagged flips (`FurtherTheory.MarkedSurface.exists_correspondence`). For principal
coefficients each exponent of the auxiliary sum is computed along the strip
(`MarkedSurface.CrossingPath.IsCrossingSequence.sum_eq_one`). -/
theorem clusterVariable_eq_snakeGraph_sum_proved {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {n : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    Nonempty (Realisation o T) ∧
    ∀ (R : Realisation o T) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix →
      (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Injective φ) ∧
      ∀ φ, IsClusterArcCorrespondence T S₀ φ →
        ∀ γ : TaggedArc (𝓡∂ 2) M, γ.notched = ∅ → γ.arc ∉ Set.range T →
          ∃ z, φ z = γ ∧
            (∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ.arc) ∧
            ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.IsCrossingSequence γ.arc →
              1 ≤ d ∧ (∃! Pmin, c.IsMinimalMatching Pmin) ∧
              ∀ Pmin, c.IsMinimalMatching Pmin →
                (∀ Q, c.IsPerfectMatching Q → ∃! J, c.IsHeightSet Pmin Q J) ∧
                ∀ J : Finset c.SnakeEdge → Finset (Fin d),
                  (∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) →
                  let y : Finset c.SnakeEdge → P := fun Q =>
                    ∏ j ∈ J Q, arcCoefficient T S₀.y (c.label j)
                  ∃ s : P, (s : WithZero P) = ∑ Q ∈ c.perfectMatchings, (y Q : WithZero P) ∧
                    (IsTropicalSemifield S₀.y → s = 1) ∧
                    algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P s) *
                        (∏ j, arcWeight T S₀.x (c.label j)) * z.1 =
                      ∑ Q ∈ c.perfectMatchings,
                        algebraMap (MonoidAlgebra ℤ P) F (MonoidAlgebra.of ℤ P (y Q)) *
                          c.matchingWeight (arcWeight T S₀.x) Q := by
  refine ⟨?_, fun R P _ F _ _ S₀ hB₀ => ?_⟩
  · obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
    exact hL.exists_realisation hT hTri
  obtain ⟨V, hV, -, hsum⟩ := exists_arcElement hS R hB₀
  refine ⟨(FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩).imp
    fun φ hφ => ⟨hφ, hφ.injective⟩, fun φ hφ γ hγ hnot => ?_⟩
  obtain ⟨z, -, rfl⟩ := hφ.bijOn.surjOn (show γ ∈ {γ | _} from fun _ _ => hγ)
  refine ⟨z, rfl, exists_isCrossingSequence hnot, fun d c hc => ?_⟩
  have hd : 0 < d := hc.one_le hnot
  refine ⟨hd, c.existsUnique_isMinimalMatching hd, fun Pmin hmin =>
    ⟨fun Q hQ => c.existsUnique_isHeightSet hmin hQ, fun J hJ => ?_⟩⟩
  exact (hV φ hφ).1 z hγ ▸ hsum _ hnot d c hc Pmin hmin J hJ

end MarkedSurface
