import Canon.Other.Proofs.Lemmas.CharacterVariety.ClosedSurface
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.BoundarySlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.OfIdealPoint
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TorusBoundaryCircle

/-!
# The boundary slope of an ideal point

An ideal point gives a surface of the action at each of its lifts. On a torus boundary the surface
can be chosen closed exactly when all peripheral traces are regular at the point; otherwise the
boundary curves of every such surface have the one slope of regular trace.

## Main results

* `IsLift.exists_surface`: the surface of a lift of an ideal point.
* `IsLift.exists_closed_surface_iff`: when it can be chosen closed.
* `IsLift.hasClassUpToSign_boundary`: its boundary curves have the slope of regular trace.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff MatrixGroups

namespace Canon.CharacterVariety

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- At a lift of an ideal point of an irreducible manifold some non-empty surface whose pieces fix
vertices and edges has no compressing disc, no sphere component and no component parallel to the
boundary. -/
theorem IsLift.exists_surface (hM : Canon.IsIrreducible M) {x₀ : M}
    {P : Ideal (coordinateRing (FundamentalGroup M x₀))} [P.IsPrime]
    {x : ValuationSubring P.ResidueField} {Q : Ideal (representationRing (FundamentalGroup M x₀))}
    [Q.IsPrime] {y : ValuationSubring Q.ResidueField} (h : IsLift P x Q y) :
    ∃ S : Set M, PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S ∧
      IsSmoothTwoSidedSurface S ∧ S.Nonempty ∧ ¬ IsCompressibleSurface S ∧
      ∀ z ∈ S, IsEmpty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ IsBoundaryParallel (connectedComponentIn S z) := by
  obtain ⟨S, hfix, hS, hne, -, hred⟩ := h.exists_reduced_surface hM
    (W₀ := ∅) { toFun := fun z hz => hz.elim, map_loop := fun z hz => hz.elim,
                map_path := fun z _ hz => hz.elim }
    (Or.inl rfl)
  exact ⟨S, hfix, hS, hne, hred⟩

variable {x₀ : manifoldBoundary 3 M}
  {P : Ideal (coordinateRing (FundamentalGroup M (x₀ : M)))} [P.IsPrime]
  {x : ValuationSubring P.ResidueField}
  {Q : Ideal (representationRing (FundamentalGroup M (x₀ : M)))} [Q.IsPrime]
  {y : ValuationSubring Q.ResidueField}

/-- On a torus boundary, a surface of a lift of an ideal point can be chosen closed exactly when
all peripheral traces are regular at the point. -/
theorem IsLift.exists_closed_surface_iff (hM : Canon.IsIrreducible M)
    (hT : Nonempty (manifoldBoundary 3 M ≃ₜ Torus)) (h : IsLift P x Q y) :
    (∃ S : Set M, (IsSmoothTwoSidedSurface S ∧ S.Nonempty ∧ ¬ IsCompressibleSurface S ∧
        ∀ z ∈ S, IsEmpty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
          ¬ IsBoundaryParallel (connectedComponentIn S z)) ∧
        PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S ∧
        S ∩ manifoldBoundary 3 M = ∅) ↔
      ∀ a, IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)) x₀ a)) := by
  refine ⟨fun ⟨S, _, hfix, hd⟩ a => ?_, fun hreg => ?_⟩
  · obtain ⟨φ⟩ := hT
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (manifoldBoundary 3 M) :=
      φ.symm.surjective.connectedSpace φ.symm.continuous
    exact h.isRegularAt_of_disjoint hfix hd a
  · obtain ⟨L₀⟩ := h.nonempty_boundaryLabelling hT hreg
    obtain ⟨S, hfix, hS, hne, hd, hred⟩ := h.exists_reduced_surface hM L₀ (Or.inr rfl)
    exact ⟨S, ⟨hS, hne, hred⟩, hfix, hd⟩

/-- On a torus boundary, each component of the trace of a surface of a lift of an ideal point has
the slope `a`, when the peripheral elements of regular trace are the powers of `a`. -/
theorem IsLift.hasClassUpToSign_boundary (hM : Canon.IsIrreducible M)
    (hT : Nonempty (manifoldBoundary 3 M ≃ₜ Torus)) (h : IsLift P x Q y) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hcomp : ¬ IsCompressibleSurface S)
    (hpar : ∀ z ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S z))
    (hfix : PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) S)
    {a : FundamentalGroup (manifoldBoundary 3 M) x₀}
    (hgen : ∀ b, IsRegularAt P x (regularTraceFunction _ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)) x₀ b)) →
        ∃ n : ℤ, a ^ n = b)
    {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S) :
    HasClassUpToSign (connectedComponentIn (Subtype.val ⁻¹' S) z) a := by
  have := hM.1.t2Space
  exact h.hasClassUpToSign_component hT hfix hS.isProperlyEmbeddedSurface hgen
    (fun c hc hcS => hS.curveClass_ne_one hcomp hpar hM hT c hc.injective hcS) hz

end Canon.CharacterVariety
