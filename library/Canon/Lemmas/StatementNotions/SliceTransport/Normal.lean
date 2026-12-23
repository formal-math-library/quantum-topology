/-
Brackets with functions on the group, after the transport to the bundle over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Opposite
import Canon.Lemmas.StatementNotions.SliceTransport.Directions
import Canon.Lemmas.StatementNotions.SliceTransport.HamiltonianVector

/-!
# The normal vector of a function on the group

Let `S` be a slice that consists of the conjugates `κ v` of the points `e + v` of a Kostant slice by
a polynomial family `g v` of points of the group `G`, and let `π` be the pull-back of functions on
the cotangent bundle along `(y, e + v) ↦ (y (g v)⁻¹, κ v)`.  The brackets with the pull-back of a
function on the group `φ` are those of the cotangent bundle with the sum of `φ` and a function on
the dual of the Lie algebra whose differential `n` vanishes on the directions of `S`.  This holds
when the map preserves the symplectic forms, which is a condition on the logarithmic derivative `A`
of `g`.

## Main results

* `StatementNotions.exists_normal`: the normal vector `n`.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f) {g : SliceSpace f → PointGroup G}
  (hg : IsPolynomialFamily g) {κ : SliceSpace f → G.LieAlg}
  (hκ : ∀ v : SliceSpace f, lieAdjointRepresentation ℂ G.functions (g v) (e + v) = κ v)
  {A : SliceSpace f → SliceSpace f →ₗ[ℂ] G.LieAlg}
  (hA : ∀ (φ : G.functions) v w, differential (fun u ↦ (g u).ofConv φ) v w =
    unitDerivative (A v w) fun k ↦ (k * g v).ofConv φ)
  {S : AffineSubspace ℂ (Dual ℂ G.LieAlg)}
  (hS : (S : Set (Dual ℂ G.LieAlg)) = Set.range fun v ↦ killingForm ℂ G.LieAlg (κ v))

omit [IsSemisimple ℂ G.LieAlg] in
/-- The derivative of a function on the group along the conjugates of a tangent vector. -/
theorem unitDerivative_mul_mul_inv [Algebra.Smooth ℂ G.functions] (y g : PointGroup G)
    (φ : G.functions) (ζ : G.LieAlg) :
    (unitDerivative ζ fun k ↦ (y * k * g⁻¹).ofConv φ) =
      unitDerivative (lieAdjointRepresentation ℂ G.functions g ζ) fun k ↦
        (y * g⁻¹ * k).ofConv φ := by
  rw [unitDerivative_eq fun k ↦ (apply_leftShift (y * g⁻¹).ofConv k.ofConv φ).symm,
    lieAdjointRepresentation_apply, PointDerivation.adjoint_apply]
  refine unitDerivative_eq (fun k ↦ ?_) ζ
  rw [pointConjugation, AlgHom.comp_apply, apply_leftShift, apply_rightShift, apply_leftShift]
  refine congrArg (fun z : PointGroup G ↦ z.ofConv φ) ?_
  change y * k * g⁻¹ = y * g⁻¹ * (g * k * g⁻¹)
  group

variable (hβ : ∀ v w w' : SliceSpace f, killingForm ℂ G.LieAlg (A v w)
        (lieAdjointRepresentation ℂ G.functions (g v) w') -
      killingForm ℂ G.LieAlg (lieAdjointRepresentation ℂ G.functions (g v) w) (A v w') +
      killingForm ℂ G.LieAlg (κ v) ⁅A v w, A v w'⁆ = 0)

include hg hA hκ hS hβ in
/-- The Hamiltonian field of a function on the group at a point of `G × S`. -/
theorem exists_normal [ConnectedSpace (PrimeSpectrum G.functions)] [Algebra.Smooth ℂ G.functions]
    {π} (hπ : IsTransport hehf g κ π) (φ : G.functions) (y : PointGroup G) (v : SliceSpace f) :
    ∃ n : G.LieAlg, (∀ d ∈ S.direction, d n = 0) ∧
      (∀ φ', ((bundlePoisson hehf).bracket (π (baseFunction φ)) (π (baseFunction φ'))).1
        (y, slicePoint hehf v) = -unitDerivative n fun k ↦ (y * (g v)⁻¹ * k).ofConv φ') ∧
      ∀ η, ((bundlePoisson hehf).bracket (π (baseFunction φ)) (π (fibreFunction η))).1
        (y, slicePoint hehf v) = (unitDerivative η fun k ↦ (y * (g v)⁻¹ * k).ofConv φ) -
          killingForm ℂ G.LieAlg (κ v) ⁅n, η⁆ := by
  obtain ⟨x, w, h₁, h₂, h₃⟩ := exists_hamiltonianVector hehf (π (baseFunction φ)) y v
  have hb (φ' : G.functions) (y : PointGroup G) (u : SliceSpace f) :
      (π (baseFunction φ')).1 (y, slicePoint hehf u) = (y * (g u)⁻¹).ofConv φ' :=
    (hπ _ y u).trans (cotangentEval_baseFunction _ _ _)
  have hη (η : G.LieAlg) (y : PointGroup G) (u : SliceSpace f) :
      (π (fibreFunction η)).1 (y, slicePoint hehf u) = killingForm ℂ G.LieAlg (κ u) η :=
    (hπ _ y u).trans (cotangentEval_fibreFunction _ _ _)
  -- the derivatives of `φ` at the transported point
  let ψ : Dual ℂ G.LieAlg :=
    (PointDerivation.toForm ℂ G.functions).flip (leftShift (y * (g v)⁻¹).ofConv φ)
  have hψ (ζ : G.LieAlg) : (unitDerivative ζ fun k ↦ (y * (g v)⁻¹ * k).ofConv φ) = ψ ζ :=
    unitDerivative_mul _ _ _
  simp only [hb, differential_inv hA, unitDerivative_mul_mul_inv, hψ] at h₂ h₃
  have hκκ (a b : G.LieAlg) : killingForm ℂ G.LieAlg ⁅a, κ v⁆ b =
      -killingForm ℂ G.LieAlg (κ v) ⁅a, b⁆ := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
  -- the derivative of the conjugates in the direction `w`
  have h₄ (η : G.LieAlg) : killingForm ℂ G.LieAlg
      (lieAdjointRepresentation ℂ G.functions (g v) w + ⁅A v w, κ v⁆) η =
        ψ η - killingForm ℂ G.LieAlg (κ v)
          ⁅lieAdjointRepresentation ℂ G.functions (g v) x + A v w, η⁆ := by
    have h := h₃ (lieAdjointRepresentation ℂ G.functions (g v)⁻¹ η)
    rw [Representation.self_inv_apply, ← killingForm_adjoint_apply,
      ← killingForm_adjoint_apply] at h
    have h' : lieAdjointRepresentation ℂ G.functions (g v) ⁅e + (v : G.LieAlg), x⁆ =
        ⁅κ v, lieAdjointRepresentation ℂ G.functions (g v) x⁆ := by
      rw [← hκ]
      exact PointDerivation.adjoint_bracket _ _ _
    rw [map_add, LinearMap.add_apply, h, h', hκκ, LieModule.traceForm_apply_lie_apply, add_lie,
      map_add]
    ring
  refine ⟨lieAdjointRepresentation ℂ G.functions (g v) x + A v w, fun d hd ↦ ?_, fun φ' ↦ ?_,
    fun η ↦ ?_⟩
  · obtain ⟨w', rfl⟩ := exists_direction hehf hg hκ hA hS v hd
    have h := h₄ (A v w')
    rw [map_add, LinearMap.add_apply, hκκ] at h
    rw [map_add (killingForm ℂ G.LieAlg), LinearMap.add_apply, hκκ, ← lie_skew, map_neg, neg_neg,
      map_add, killingForm_adjoint_apply, Representation.inv_self_apply,
      LieModule.traceForm_comm ℂ G.LieAlg G.LieAlg w' x, h₂,
      LieModule.traceForm_comm ℂ G.LieAlg G.LieAlg _ (A v w)]
    linear_combination hβ v w w' + h
  · rw [h₁]
    simp only [hb, differential_inv hA, unitDerivative_mul_mul_inv, unitDerivative_mul, map_add]
    ring
  · rw [h₁, hψ, ← h₄]
    simp only [hη, differential_killingForm hg hκ hA, unitDerivative_const, sub_zero]

end StatementNotions
