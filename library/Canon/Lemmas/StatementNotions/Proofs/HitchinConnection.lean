/-
The projective flatness of Hitchin's connection, with the formula that gives a connection.
-/
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.Theorem
import Canon.Lemmas.StatementNotions.HomogeneousCharts.GenusTwo
import Canon.Lemmas.StatementNotions.SmoothModuli

/-!
# Hitchin's connection is projectively flat

The published formula for Hitchin's connection in the Verlinde bundles gives no connection in them:
`FurtherProofs.not_preservesVerlindeBundle_of_hasPublishedFormula`.  With the factor
`-1/4(k + gcd(n, d))`, the sum `Δ_G s + 2 ∇_{G∂F} s` and the derivative of `F` along the part of
type `(1, 0)` of the tangent vector it does, and the theorem is true.

* `StatementNotions.exists_hitchinConnection_projectivelyFlat`: the theorem of Axelrod, Della Pietra
  and Witten and of Hitchin.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff

namespace StatementNotions

/-- **Hitchin's connection in the Verlinde bundle is projectively flat** (Axelrod, Della Pietra
and Witten; Hitchin).  Let `g ≥ 2` and `n ≥ 2`, let `n` and `d` be coprime or
`(g, n, d) = (2, 2, 0)`, and let `k ≥ 1`.  The moduli space `M` is compact and Hausdorff, and for
coprime `n` and `d` all its points are irreducible.  The irreducible locus has a smooth structure
with the symplectic form of Atiyah and Bott, a prequantum line bundle, which is ample, and the
complex structures of Teichmüller space.  For every such structure there is a smooth structure on
`M` with the irreducible locus as an open part, so that `M` is a compact smooth manifold.  The
spaces `H⁰(M_σ, L_σ^k)` form a sub-bundle of finite rank of the trivial bundle, and the operators
`u(v)` of Hitchin's formula exist.  For all of them:

(a) `∇̂_v = v[·] - u(v)` takes smooth sections of `V_k` to `V_k`-valued one-forms, so that it is
a connection on `V_k`;

(b) its curvature is a scalar two-form times the identity; hence through every non-zero vector
passes a covariantly constant section of `P(V_k)`, whose connection is flat. -/
theorem exists_hitchinConnection_projectivelyFlat {g n : ℕ} (hg : 2 ≤ g) (hn : 2 ≤ n) (d : ZMod n)
    (hd : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)) :
    CompactSpace (SpecialUnitaryModuli g n d) ∧ T2Space (SpecialUnitaryModuli g n d) ∧
    (Nat.Coprime d.val n → irreducibleModuli g n d = Set.univ) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    ∀ (Q : QuantumModuli g n d) (k : ℕ+),
      (letI := Q.charted
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * ((n ^ 2 - 1) * (g - 1)))))
            (SpecialUnitaryModuli g n d),
          IsManifold (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞ (SpecialUnitaryModuli g n d) ∧
          IsLocalDiffeomorph (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞
            (Subtype.val : irreducibleModuli g n d → SpecialUnitaryModuli g n d)) ∧
      (∃ N : ℕ, ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh) ∧
        Module.finrank ℂ (Q.verlindeFibre k h hh) = N) ∧
      (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh,
        ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s) ∧
      (∃ u, Q.IsHitchinFormula k u) ∧
      ∀ u, Q.IsHitchinFormula k u →
        Q.PreservesVerlindeBundle k u ∧
        Q.HasScalarCurvature k u ∧
        ∃ hop : Q.IsHitchinOperator k u, ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ T, Q.IsCovariantConstant k u hop T ∧ T h = s := by
  obtain ⟨hM, hirr, hQ, h⟩ := FurtherNotions.exists_hitchinConnection_projectivelyFlat hg hn d hd
  refine ⟨hM, FurtherTheory.Faithful.t2Space_moduli, hirr, hQ, fun Q k => ⟨?_, h Q ?_ k⟩⟩
  · rcases hd with hd | ⟨rfl, rfl, rfl⟩
    · exact exists_isLocalDiffeomorph_val Q (hirr hd)
    · exact exists_isLocalDiffeomorph_val_genusTwo Q
  · rcases hd with hd | ⟨rfl, rfl, rfl⟩
    · exact FurtherTheory.Faithful.isAmple_of_coprime hd
    · exact FurtherTheory.Faithful.isAmple_genusTwo Q

end StatementNotions
