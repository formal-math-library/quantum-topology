/-
Flips of ideal triangulations act by mutation, and the mutation class is an invariant.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.Transport
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.MarkedSurface.TaggedArc.Proofs.IdealFlip
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift
import Canon.MarkedSurface.TaggedArc.Statements

/-!
# Flips of ideal triangulations and mutation classes

The proofs of the two statements on flips and mutation classes of bordered surfaces.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

open ClusterAlgebra Cluster

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- An ideal triangulation is finite, with as many arcs as any labelled one. -/
theorem finite_and_ncard_eq_card {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hS : IsBordered o M) {ι : Type*} (T : ι → Arc (𝓡∂ 2) M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (Set.range T)) :
    Finite ι ∧ ∀ T' : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation T' →
      T'.Finite ∧ T'.ncard = Nat.card ι := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  obtain ⟨hfin, -⟩ := hL.finite_and_ncard_eq hT hT
  have := hfin.to_subtype
  refine ⟨Finite.of_injective_finite_range hinj, fun T' hT' => ?_⟩
  obtain ⟨h1, h2⟩ := hL.finite_and_ncard_eq hT' hT
  refine ⟨h1, h2.trans ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj]

/-- **Flips act by matrix mutation.**

Route: arcs are read as orbits of pairs of cusps in the universal cover (`arcOrbit_injective`, from
straightening to a closed edge, and `arcOrbit_surjective`, from combing), so that compatible arcs
cut the surface into triangles together (`IsPositiveLift.exists_realisation`).  The unique flip is
`FareySet.IdealTriangulation.existsUnique_flip_arcs` and the mutation is
`FareySet.IdealTriangulation.LiesOver.signedCount_isFlip`.  Departures: for the equal number of
arcs (`IsPositiveLift.finite_and_ncard_eq`) the Euler characteristic is not used, diagonal
exchanges on the Farey set connect the triangulations
(`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`); and instead of the puzzle pieces in the
proof of Proposition 4.8 of Fomin, Shapiro and Thurston, the cases are those of the two triangles
at the arc, folded or not (`Surface.signedCount_flipSide`). -/
theorem flip_signedAdjacency_eq_matrixMutation_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) {ι : Type*} [DecidableEq ι]
    (T : ι → Arc (𝓡∂ 2) M) (hinj : Function.Injective T)
    (hT : IsIdealTriangulation (Set.range T)) (k : ι) :
    (Finite ι ∧ ∀ T' : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation T' →
      T'.Finite ∧ T'.ncard = Nat.card ι) ∧
    (∃! B, IsSignedAdjacencyMatrix o T B) ∧
    ∀ R : Realisation o T, ¬ R.IsFolded k →
      (∃! a, a ≠ T k ∧ IsIdealTriangulation (Set.range (Function.update T k a))) ∧
      ∀ a, a ≠ T k → IsIdealTriangulation (Set.range (Function.update T k a)) →
        ∀ B', IsSignedAdjacencyMatrix o (Function.update T k a) B' ↔
          B' = matrixMutation id R.matrix k := by
  classical
  refine ⟨finite_and_ncard_eq_card hS T hinj hT, ?_⟩
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have hι := hS.hasEnoughEdges L
  refine ⟨hL.existsUnique_isSignedAdjacencyMatrix hinj hT, fun R hk =>
    ⟨hL.existsUnique_flip hι hinj hT R hk, fun a ha hT' B' => ⟨fun hB' =>
      hL.matrix_flip hι hinj hT R hk ha hT' ⟨R, rfl⟩ hB', ?_⟩⟩⟩
  rintro rfl
  obtain ⟨R'⟩ := hL.exists_realisation (injective_update_of_isIdealTriangulation hinj hT ha hT') hT'
  exact ⟨R', hL.matrix_flip hι hinj hT R hk ha hT' ⟨R, rfl⟩ ⟨R', rfl⟩⟩

/-- **The mutation class of a bordered surface does not depend on the triangulation.**

Route: as in the source, from its Propositions 3.8 and 4.8, read on pairs of cusps in the universal
cover. The first, the connectedness of flips, which the source takes from the literature, is
`FareySet.IdealTriangulation.exists_reflTransGen_isFlip`, by combing; the second is
`FareySet.IdealTriangulation.LiesOver.signedCount_isFlip`, and together they give
`FareySet.IdealTriangulation.LiesOver.sameExchangeType`. Seeds with matrices of one exchange type
have isomorphic algebras by
`Cluster.SemifieldSeed.exists_algEquiv_clusterVariables_of_sameExchangeType`. Departures: as in the
theorem above, there are no puzzle pieces (`Surface.signedCount_flipSide`), and the equal number of
arcs comes from the flips (`MarkedSurface.IsPositiveLift.finite_and_ncard_eq`), not from the Euler
characteristic. -/
theorem signedAdjacency_sameExchangeType_proved {o : Manifold.Orientation (𝓡∂ 2) S}
    {M : Finset S} (hS : IsBordered o M) :
    (∃ N : ℕ, ∀ T : Set (Arc (𝓡∂ 2) M), IsIdealTriangulation T → T.Finite ∧ T.ncard = N) ∧
    ∀ {n m : ℕ} (T : Fin n → Arc (𝓡∂ 2) M) (T' : Fin m → Arc (𝓡∂ 2) M),
      Function.Injective T → IsIdealTriangulation (Set.range T) →
      Function.Injective T' → IsIdealTriangulation (Set.range T') →
      (∃! B, IsSignedAdjacencyMatrix o T B) ∧ (∃! B', IsSignedAdjacencyMatrix o T' B') ∧
      ∀ B B', IsSignedAdjacencyMatrix o T B → IsSignedAdjacencyMatrix o T' B' →
        B.transpose = -B ∧ SameExchangeType B B' ∧
        ∀ {P : Type u} [CoefficientSemifield P] [Subsingleton P] {F F' : Type v} [Field F]
          [Algebra (MonoidAlgebra ℤ P) F] [Field F'] [Algebra (MonoidAlgebra ℤ P) F']
          (S₀ : SemifieldSeed P F (Fin n)) (S₀' : SemifieldSeed P F' (Fin m)),
          S₀.B = B → S₀'.B = B' →
          ∃ Φ : F ≃ₐ[MonoidAlgebra ℤ P] F',
            Φ '' S₀.clusterVariables = S₀'.clusterVariables ∧
              S₀.clusterAlgebra.map Φ.toAlgHom = S₀'.clusterAlgebra := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  refine ⟨?_, fun {n m} T T' hinj hT hinj' hT' =>
    ⟨hL.existsUnique_isSignedAdjacencyMatrix hinj hT,
      hL.existsUnique_isSignedAdjacencyMatrix hinj' hT', fun B B' hB hB' => ?_⟩⟩
  · by_cases h : ∃ T, IsIdealTriangulation (I := 𝓡∂ 2) (M := M) T
    · obtain ⟨T₁, hT₁⟩ := h
      exact ⟨T₁.ncard, fun T hT => hL.finite_and_ncard_eq hT hT₁⟩
    · exact ⟨0, fun T hT => absurd ⟨T, hT⟩ h⟩
  · have hsame := hL.sameExchangeType hinj hT hinj' hT' hB hB'
    refine ⟨hB.transpose_eq_neg, hsame, fun S₀ S₀' h h' => ?_⟩
    exact SemifieldSeed.exists_algEquiv_clusterVariables_of_sameExchangeType S₀ S₀'
      (h ▸ h' ▸ hsame)

end MarkedSurface
