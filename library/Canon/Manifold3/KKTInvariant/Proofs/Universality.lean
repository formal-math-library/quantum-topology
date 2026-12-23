/-
The universality of the Kontsevich–Kuperberg–Thurston invariant.
-/
import Canon.Lemmas.Manifold.Propagator.Existence
import Canon.Lemmas.Manifold3.KKT.Proofs.Invariance
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Stokes.DirectionVariation
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.AnomalyConnected
import Canon.Lemmas.Manifold3.KKT.Universality.Assembly.Proofs.NormalFamily
import Canon.Manifold3.KKTInvariant.Proofs.Uniqueness
import Canon.Manifold3.KKTInvariant.Statements

/-!
# The universality of the Kontsevich–Kuperberg–Thurston invariant: proof

The manifolds of an alternating sum of Y-graphs carry propagators which agree on the parts of the
manifolds which agree, so that the alternating sum of the integrals only sees configurations with
a point at every member.  For a realisation of a graph the forms at pairs of two members are the
contraction of the graph with forms of the members, whose triple products integrate to one.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- **Universality of `log Z_KKT` on integral homology spheres.** With the framing anomaly every
rational homology sphere has one corrected value, the terms of its logarithm are connected, the
term of degree `n` vanishes on the step `2n + 1` of the filtration by Y-graphs, and on the
realisations of trivalent graphs of degree `n` it takes a universal sign times the connected
class of the graph.

Route: that of Kuperberg and Thurston for Torelli surgeries, among them those along Y-graphs. Their
lemma on the cohomology of the pairs of distinct points is here that propagators exist,
`Manifold.IsStandardAtInfinity.exists_isPropagator`, and that any two differ by an exact form,
`Manifold3.KKT.exists_isPrimitive`. The manifolds of an alternating sum have propagators that agree
on their common pieces,
`Manifold3.KKT.exists_family_splitPropagators`, made from `Manifold3.KKT.exists_memberPropagators`
and `Manifold3.KKT.GluedFamily.exists_asymptoticNumber_sum_eq_zero` for the framing numbers. So
the sum only sees configurations with a point at every member,
`Manifold3.SplitFamily.alternatingSum_eq_zero`. Its value on a graph, for which the source refers
to Garoufalidis and Levine, is `Manifold3.SplitFamily.alternatingSum_eq_product` for the
propagators in normal form of `Manifold3.KKT.exists_normal_splitPropagators`.
`Manifold3.universality_of` puts them together, with the invariance from
`Manifold3.KKT.hasPropagatorIndependence_of_primitives` and
`Manifold3.KKT.hasFramingVariation_framingAnomaly`. Departures: the propagators are differential
forms on each manifold, not one cocycle on the glued manifolds; the integrals are taken on
configurations of distinct points in place of compactified configuration spaces. -/
theorem kktInvariant_universal_proved :
    ∃ δ : Jacobi.Space.Completed ℝ,
      GradedCompletion.component (Jacobi.Space.degreePart ℝ) 0 δ = 0 ∧
      (∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
        (∃! z, IsKKTValue δ M z) ∧
          ∀ z, IsKKTValue δ M z → ∀ n,
            GradedCompletion.component (Jacobi.Space.degreePart ℝ) n (GradedCompletion.log z) ∈
              Jacobi.connSubmodule ℝ Empty) ∧
      ∀ n : ℕ, ∃ L : (HomologySphereClass →₀ ℝ) →ₗ[ℝ] Jacobi.Space ℝ Empty,
        (∀ (M : BordismB.ClosedOrientedManifold 3)
          (hM : IsIntegralHomologySphere (𝓡 3) M.carrier) (z : Jacobi.Space.Completed ℝ),
          IsKKTValue δ M z → L (Finsupp.single (Quot.mk _ ⟨M, hM⟩) 1) =
            GradedCompletion.component (Jacobi.Space.degreePart ℝ) n (GradedCompletion.log z)) ∧
        yFiltration ℝ (2 * n + 1) ≤ LinearMap.ker L ∧
        (1 ≤ n → ∃ ε : ℤˣ, ∀ (M : BordismB.ClosedOrientedManifold 3),
          M.orientation.Diffeomorphic (Manifold.sphereOrientation 3) →
          ∀ (D : Jacobi.Diagram (Fin (2 * n)) Empty)
            (S : Fin (2 * n) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)),
            Clasper.IsGraphRealisation D S →
              (∃ κ x, IsYBracket ℝ S κ x) ∧
              ∀ κ x, IsYBracket ℝ S κ x → L x = ((ε : ℤ) : ℝ) •
                Jacobi.connectedClass ℝ D) := by
  have hsame : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      KKT.HasPropagatorIndependence M := fun M hM =>
    KKT.hasPropagatorIndependence_of_primitives M
      fun _ _ _ _ _ h h' => KKT.exists_isPrimitive hM h h'
  obtain ⟨-, hinv⟩ := KKT.invariance_of
    KKT.exists_standardFraming (fun M hM e r τ h => h.exists_isPropagator hM)
    (fun M _ e r τ h => KKT.existsUnique_number M h) hsame
    fun M _ => KKT.hasFramingVariation_framingAnomaly M
  obtain ⟨h₁, h₂⟩ := universality_of (δ := KKT.framingAnomaly)
    (fun M e r τ h => KKT.existsUnique_number M h)
    (fun M hM => KKT.hasVariation_framingAnomaly hM) (fun n => by
      rw [KKT.framingAnomaly, map_smul]
      exact Submodule.smul_mem _ _ (KKT.component_anomalySeries_mem_connSubmodule n))
    (fun M hM => KKT.existsUnique_isKKTValue hM)
    hinv 1 (-1)
    (fun M k S κ U W hM hS hU hW hsurg => KKT.exists_family_splitPropagators
      hM.isRationalHomologySphere hS hU (fun t => (hW t).isRationalHomologySphere) hsurg)
    (fun M hM k D S hS => by simpa using KKT.exists_normal_splitPropagators hM hS)
  exact ⟨_, KKT.component_zero_framingAnomaly, h₁, h₂⟩

end Manifold3

end
