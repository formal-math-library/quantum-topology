/-
The exchange of the two copies of a group in its cotangent bundle is a cotangent lift.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.StatementNotions.CotangentExchange

/-!
# The cotangent lift of a map of a group

An invertible map `φ` of a group `G` acts on the cotangent bundle by its *cotangent lift*
`(g, α) ↦ (φ(g), α ∘ (dφ_g)⁻¹)`.  In the left-invariant trivialisation `T*G ≅ G × 𝔤*` a covector
`α` at `g` is the element `ν` of `𝔤*` with `ν η = α (g η)`, where `g η` is the velocity of
`t ↦ g exp(t η)` at `0`.  In the Hamiltonian algebra of `T*G` with one copy of `G` acting through an
involution `θ` the copies are exchanged by the lift of `g ↦ θ(g)⁻¹`.

## Main definitions

* `StatementNotions.velocity g η`: the tangent vector `g η`.
* `StatementNotions.IsCotangentLift φ g ν ν'`: the lift of `φ` sends `(g, ν)` to `(φ(g), ν')`.

## Main results

* `StatementNotions.isCotangentLift_inversionAfter_iff`: the lift of `g ↦ θ(g)⁻¹`.
* `StatementNotions.isCotangentThrough_iff_isCotangentLift`: the exchange of the copies.
-/

noncomputable section

open HopfAlgebra WithConv ComplexAlgebraicGroup FurtherTheory.GinzburgKazhdan

namespace StatementNotions

variable {G : ComplexAlgebraicGroup}

/-- The tangent vector `g η` of `G` at the point `g`, as a derivation of functions: the velocity of
`t ↦ g exp(t η)` at `0`, for `η` in the Lie algebra.

See more: standard textbooks -/
def velocity (g : G.Point) (η : G.LieAlg) : G.functions →ₗ[ℂ] ℂ :=
  PointDerivation.toForm ℂ G.functions η ∘ₗ (leftShift g).toLinearMap

/-- The **cotangent lift** of the map `φ` of the group, which is given by the pullback of functions,
sends the covector `ν` at the point `g` to the covector `ν'` at `φ(g)`, in the left-invariant
trivialisation: the value of `ν'` at the image of a tangent vector under the differential of `φ` is
that of `ν` at this tangent vector.

See more: standard textbooks -/
def IsCotangentLift (φ : G.functions →ₐ[ℂ] G.functions) (g : G.Point)
    (ν ν' : Module.Dual ℂ G.LieAlg) : Prop :=
  ∀ η ζ, velocity g η ∘ₗ φ.toLinearMap = velocity (g.comp φ) ζ → ν' ζ = ν η

/-- The pullback of functions under the map `g ↦ θ(g)⁻¹`, for an endomorphism `θ` of the group. -/
def inversionAfter (θ : G.functions →ₐc[ℂ] G.functions) : G.functions →ₐ[ℂ] G.functions :=
  (θ : G.functions →ₐ[ℂ] G.functions).comp (antipodeAlgHom ℂ G.functions)

variable {θ : G.functions →ₐc[ℂ] G.functions}

/-- The differential of `g ↦ θ(g)⁻¹` sends `g η` to `θ(g)⁻¹ ζ`, where `ζ = -θ(Ad_g η)`. -/
theorem velocity_comp_inversionAfter (g : G.Point) (η : G.LieAlg) :
    velocity g η ∘ₗ (inversionAfter θ).toLinearMap =
      velocity (g.comp (inversionAfter θ))
        (-PointDerivation.map θ (PointDerivation.adjoint g η)) := by
  have := smooth_of_charZero (k := ℂ) (H := G.functions)
  let t : PointGroup G →* PointGroup G := MonoidHom.mk'
    (fun x ↦ toConv (x.ofConv.comp (θ : G.functions →ₐ[ℂ] G.functions)))
    fun x y ↦ congrArg toConv (AlgHom.convMul_comp_bialgHom_distrib x y θ)
  refine LinearMap.ext fun f ↦ ?_
  have key : antipode ℂ (leftShift g (θ (antipode ℂ f))) =
      pointConjugation g (θ (leftShift (g.comp (inversionAfter θ)) f)) := by
    refine ext_of_forall_point fun x ↦ ?_
    have h1 : x.ofConv (antipode ℂ (leftShift g (θ (antipode ℂ f)))) =
        (t (toConv g * x⁻¹))⁻¹.ofConv f := apply_leftShift g x⁻¹.ofConv (θ (antipode ℂ f))
    have h2 : x.ofConv (pointConjugation g (θ (leftShift (g.comp (inversionAfter θ)) f))) =
        ((t (toConv g))⁻¹ * t (toConv g * x * (toConv g)⁻¹)).ofConv f :=
      (apply_leftShift g x.ofConv _).trans ((apply_rightShift (pointInv g)
        (toConv g * x).ofConv _).trans (apply_leftShift (g.comp (inversionAfter θ))
          (t (toConv g * x * (toConv g)⁻¹)).ofConv f))
    rw [h1, h2]
    refine congrArg (fun y : PointGroup G ↦ y.ofConv f) ?_
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    group
  have h := PointDerivation.toForm_antipode η (leftShift g (θ (antipode ℂ f)))
  rw [key] at h
  exact (neg_eq_iff_eq_neg.2 h).symm.trans (by rfl)

/-- The Lie algebra is the space of tangent vectors at every point. -/
theorem velocity_injective (g : G.Point) : Function.Injective (velocity g) := fun η ζ h ↦
  PointDerivation.ext fun f ↦ by
    have h1 := LinearMap.congr_fun h (leftShift (pointInv g) f)
    have h2 : leftShift g (leftShift (pointInv g) f) = f := by
      rw [← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, inv_mul_cancel,
        leftShift_one, AlgHom.id_apply]
    rwa [velocity, velocity, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      h2] at h1

/-- **The cotangent lift of `g ↦ θ(g)⁻¹`**, for an involution `θ`, sends `(g, ν)` to
`(θ(g)⁻¹, -(Ad*_g ν) ∘ θ)`. -/
theorem isCotangentLift_inversionAfter_iff (hθ : Function.Involutive θ) {g : G.Point}
    {ν ν' : Module.Dual ℂ G.LieAlg} : IsCotangentLift (inversionAfter θ) g ν ν' ↔
      ν' = -(ν ∘ₗ PointDerivation.adjoint (pointInv g) ∘ₗ (PointDerivation.map θ).toLinearMap) := by
  have hmap : ∀ ξ, PointDerivation.map θ (PointDerivation.map θ ξ) = ξ := fun ξ ↦
    PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ G.functions ξ) (hθ f)
  constructor
  · refine fun h ↦ LinearMap.ext fun ζ ↦ ?_
    refine (h (-PointDerivation.adjoint (pointInv g) (PointDerivation.map θ ζ)) ζ ?_).trans
      (map_neg ν _)
    rw [velocity_comp_inversionAfter, map_neg, map_neg, neg_neg, PointDerivation.adjoint_adjoint,
      toConv_pointInv, mul_inv_cancel, PointDerivation.adjoint_one, hmap]
  · rintro rfl η ζ h
    rw [velocity_comp_inversionAfter] at h
    rw [← velocity_injective _ h]
    show -ν (PointDerivation.adjoint (pointInv g) (PointDerivation.map θ (-PointDerivation.map θ
      (PointDerivation.adjoint g η)))) = ν η
    rw [map_neg, hmap, map_neg, map_neg, neg_neg, PointDerivation.adjoint_adjoint, toConv_pointInv,
      inv_mul_cancel, PointDerivation.adjoint_one]

/-- **The copies of the group in `T*G` are exchanged by a cotangent lift.**  The Hamiltonian algebra
`X` of `G × G` with the symmetry `σ` is `T*G` with one copy of `G` acting through the involution `θ`
in the sense of `StatementNotions.IsCotangentThrough` exactly if it is `T*G`, with one copy acting
through `θ`, in such a way that the permutation of the copies is the cotangent lift of the map
`g ↦ θ(g)⁻¹` of the group. -/
theorem isCotangentThrough_iff_isCotangentLift {X : HamiltonianAlgebra fun _ : Fin 2 ↦ G}
    {σ : Equiv.Perm (Fin 2) →* (X.carrier ≃ₐ[ℂ] X.carrier)} :
    IsCotangentThrough θ X σ ↔ Function.Involutive θ ∧
      ∃ (i : Fin 2) (u : Unit ⊕ Unit ≃ Fin 2) (e : G.CotangentFunctions ≃ₐ[ℂ] X.carrier),
        ((actThrough θ X i).reindex u).split.IsCotangentTrivialization e ∧
        ∀ g ν ν', IsCotangentLift (inversionAfter θ) g ν ν' → ∀ x,
          cotangentEval g ν (e.symm (σ (Equiv.swap 0 1) (e x))) =
            cotangentEval (g.comp (inversionAfter θ)) ν' x := by
  refine and_congr_right fun hθ ↦ exists_congr fun i ↦ exists_congr fun u ↦ exists_congr fun e ↦
    and_congr_right fun _ ↦ forall₂_congr fun g ν ↦ ?_
  simp only [isCotangentLift_inversionAfter_iff hθ, forall_eq]
  rfl

end StatementNotions
