import Canon.Other.Proofs.CharacterVariety.AssociatedSurface
import Canon.Other.Proofs.CharacterVariety.BoundaryCircleSlope
import Canon.Other.Proofs.CharacterVariety.CurveLift
import Canon.Other.Proofs.CharacterVariety.KnotAPolynomial
import Canon.Other.Proofs.CharacterVariety.NewtonPolygon
import Canon.Other.Proofs.Manifold.ThreeManifold.LevelSurface
import Canon.Other.Proofs.Lemmas.CharacterVariety.ClassTransport
import Canon.Other.Proofs.Lemmas.CharacterVariety.AssociatedSurface.IdealPointSlope
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.NewtonSide.Exterior
import Canon.Other.Proofs.Lemmas.Knot.Exterior.Irreducible

/-!
# The sides of the Newton polygon of the A-polynomial give boundary slopes: proof
-/

noncomputable section

open Polynomial Topology
open scoped Manifold ContDiff

namespace Canon.CharacterVariety

/-- The Newton polygon detects boundary slopes.

Route: as in Culler–Shalen (1983), §2 and CCGLS (1994), Theorem 3.4. Existence of the polynomial is `exists_isKnotAPolynomial`; a side gives an ideal point with a peripheral pole and `p μ + q λ` regular by `exists_idealPoint_of_isNewtonSide`, seen as a lift of an ideal point of characters by `exists_isLift_of_trace_notMem` (both in `exists_isLift_of_isNewtonSide`); the exterior is irreducible by `IsTube.isIrreducible_knotExterior`, so the tree action gives the surface by `IsLift.exists_surface`; it meets the torus by `IsLift.isRegularAt_of_disjoint`, in circles of that class by `IsLift.hasClassUpToSign_boundary`; departures: the curve of representations is found before the curve of characters, and the base point is moved along the boundary by `HasClassUpToSign.preimage_homeomorph`. -/
theorem exists_idealPoint_boundarySlope_of_isNewtonSide_proved (τ : SolidTorus → SphereThree)
    (hτ : IsTube τ) (hor : IsOrientationPreservingTube τ) (hS : IsSeifertFramed τ) :
    (∃ A : ℂ[X][X], IsKnotAPolynomial (tubeCore τ) A) ∧
      ∀ [ChartedSpace (EuclideanHalfSpace 3) (knotExterior τ)]
        [IsManifold (𝓡∂ 3) ∞ (knotExterior τ)] (A : ℂ[X][X]),
      IsKnotAPolynomial (tubeCore τ) A →
      ∀ (x₀ : manifoldBoundary 3 (knotExterior τ)) (a b : ℤ × ℤ),
      IsNewtonSide (exponentSupport A) a b →
        ∃ p q : ℤ, HasSlope a b p q ∧
          ∃ (Q : Ideal (representationRing
              (FundamentalGroup (knotExterior τ) (x₀ : knotExterior τ))))
            (_ : Q.IsPrime) (y : ValuationSubring Q.ResidueField),
            IsCurve Q ∧ IsIdealPoint Q y ∧
              ¬ BassSerreTree.FixesVertex y (tautologicalRepresentation Q)
                (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
                  C(manifoldBoundary 3 (knotExterior τ), knotExterior τ)) x₀).range ∧
              ∃ F : Set (knotExterior τ), IsCullerShalenSurface F ∧
                PiecesFixVerticesAndEdges y (tautologicalRepresentation Q) F ∧
                HasBoundaryCircleSlope hτ hor hS F p q := by
  refine ⟨exists_isKnotAPolynomial hτ hor hS, fun A hA x₀ a b hab => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_boundaryHomeomorph hτ
  obtain ⟨p, q, hsl, Q, hQ, y, P, hP, x, δ, hlift, -, hpole, hgen⟩ :=
    exists_isLift_of_isNewtonSide hτ hor hS hA hab φ hφ x₀
  have : CompactSpace (knotExterior τ) :=
    isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact
  have hirr : Canon.IsIrreducible (knotExterior τ) :=
    hτ.isIrreducible_knotExterior isTopologicalManifoldWithBoundary_of_chartedSpace
  have hT : Nonempty (manifoldBoundary 3 (knotExterior τ) ≃ₜ Torus) := ⟨φ.symm⟩
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (manifoldBoundary 3 (knotExterior τ)) :=
    φ.surjective.connectedSpace φ.continuous
  obtain ⟨F, hfix, hFs, hne, hcomp, hred⟩ := hlift.exists_surface hirr
  have hF : IsCullerShalenSurface F :=
    ⟨hFs, hFs.1.isCompact, hne, hcomp, fun z hz e => e.elim fun e => ((hred z hz).1.false e).elim,
      fun z hz => (hred z hz).2⟩
  refine ⟨p, q, hsl, Q, hQ, y, hlift.isIdealPoint_lift.isCurve, hlift.isIdealPoint_lift,
    fun ⟨v, hv⟩ => hpole.elim fun g hg => hg (hlift.isRegularAt_of_fixed (hv _ ⟨g, rfl⟩)), F,
    hF, hfix, hFs.isProperlyEmbeddedSurface, hsl.2.1, ?_, fun t ht => ?_⟩
  · -- a surface missing the torus would make every peripheral trace regular
    obtain ⟨g, hg⟩ := hpole
    refine Set.nonempty_iff_ne_empty.2 fun h0 => hg (hlift.isRegularAt_of_disjoint hfix ?_ g)
    refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨hzF, hzb⟩ => ?_
    obtain ⟨t, ht⟩ := φ.surjective ⟨z, hzb⟩
    refine Set.eq_empty_iff_forall_notMem.1 h0 t ?_
    rw [Set.mem_preimage, ← hφ, ht]
    exact hzF
  · have hpre : hτ.isTubeFamily.boundaryTorus () ⁻¹' F = φ ⁻¹' (Subtype.val ⁻¹' F) :=
      Set.ext fun u => by simp [Set.mem_preimage, hφ]
    rw [hpre] at ht ⊢
    have hcc : connectedComponentIn (φ ⁻¹' (Subtype.val ⁻¹' F)) t =
        φ ⁻¹' connectedComponentIn (Subtype.val ⁻¹' F) (φ t) := by
      rw [← φ.image_symm]
      have := φ.symm.image_connectedComponentIn (s := Subtype.val ⁻¹' F) (x := φ t) ht
      rw [φ.symm_apply_apply] at this
      exact this.symm
    rw [hcc]
    exact HasClassUpToSign.preimage_homeomorph φ δ
      (hlift.hasClassUpToSign_boundary hirr hT hFs hcomp (fun z hz => (hred z hz).2) hfix hgen ht)

end Canon.CharacterVariety
