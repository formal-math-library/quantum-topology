/-
Derivatives of functions along a polynomial family of points of a group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Differential
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.AdjointProducts
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PointFamily
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace

/-!
# Derivatives along a family of points

Let `g v` be a polynomial family of points of a group `G`, with parameters in the vector space of a
Kostant slice, whose derivative at `v` in the direction `w` is the left translation by `A v w`.
Then the derivative of `(g v)⁻¹` is the right translation by `-A v w`, and that of the conjugate
`κ v` of `e + v` by `g v` is the sum of the conjugate of `w` and of `⁅A v w, κ v⁆`.

## Main results

* `StatementNotions.differential_inv`: the inverse family.
* `StatementNotions.differential_killingForm`: the conjugates.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module Polynomial WithConv

namespace StatementNotions

open FurtherTheory.GinzburgKazhdan FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions] {e f : G.LieAlg}
  {g : SliceSpace f → PointGroup G} (hg : IsPolynomialFamily g) {κ : SliceSpace f → G.LieAlg}
  (hκ : ∀ v : SliceSpace f, lieAdjointRepresentation ℂ G.functions (g v) (e + v) = κ v)
  {A : SliceSpace f → SliceSpace f →ₗ[ℂ] G.LieAlg}
  (hA : ∀ (φ : G.functions) v w, differential (fun u ↦ (g u).ofConv φ) v w =
    unitDerivative (A v w) fun k ↦ (k * g v).ofConv φ)

include hA in
/-- The derivative of a function on the group along the inverse family. -/
theorem differential_inv (y : PointGroup G) (φ : G.functions) (v w : SliceSpace f) :
    differential (fun u ↦ (y * (g u)⁻¹).ofConv φ) v w =
      -unitDerivative (A v w) fun k ↦ (y * (g v)⁻¹ * k).ofConv φ := by
  have he (z k : PointGroup G) :
      k.ofConv (antipode ℂ (leftShift z.ofConv φ)) = (z * k⁻¹).ofConv φ :=
    apply_leftShift z.ofConv k⁻¹.ofConv φ
  have h := hA (antipode ℂ (leftShift y.ofConv φ)) v w
  simp only [he] at h
  rw [h, unitDerivative_eq (f := antipode ℂ (leftShift (y * (g v)⁻¹).ofConv φ)) fun k ↦ by
      rw [he, mul_inv_rev, mul_assoc], PointDerivation.toForm_antipode,
    unitDerivative_eq fun k ↦ (apply_leftShift (y * (g v)⁻¹).ofConv k.ofConv φ).symm]

include hg hκ hA in
/-- The derivative of the conjugates of the points of the slice. -/
theorem differential_killingForm (η : G.LieAlg) (v w : SliceSpace f) :
    differential (fun u ↦ killingForm ℂ G.LieAlg (κ u) η) v w =
      killingForm ℂ G.LieAlg
        (lieAdjointRepresentation ℂ G.functions (g v) w + ⁅A v w, κ v⁆) η := by
  let l : Dual ℂ G.LieAlg := (killingForm ℂ G.LieAlg).flip η
  obtain ⟨c, hc, hc'⟩ := exists_adjointCoefficient l
  let D : SliceSpace f → Dual ℂ (SliceSpace f) := fun v ↦
    l ∘ₗ (lieAdjointRepresentation ℂ G.functions (g v) ∘ₗ Submodule.subtype _ +
      (LieModule.toEnd ℂ G.LieAlg G.LieAlg).toLinearMap.flip (κ v) ∘ₗ A v)
  have hD : IsDifferential (fun u ↦ killingForm ℂ G.LieAlg (κ u) η) D := fun v w ↦ by
    obtain ⟨p, hp, hp'⟩ := isDifferential_differential (hg (c (e + v))) v w
    obtain ⟨q, hq, -⟩ := isDifferential_differential (hg (c w)) v w
    simp only [hc] at hp hq
    refine ⟨p + X * q, fun t ↦ ?_, ?_⟩
    · rw [eval_add, eval_mul, eval_X, hp, hq, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add,
        ← map_add, add_assoc]
      exact congrArg l (hκ (v + t • w))
    · have h (k : PointGroup G) : (k * g v).ofConv (c (e + v)) = k.ofConv (c (κ v)) := by
        rw [hc, hc, map_mul, Module.End.mul_apply, hκ]
      rw [coeff_add, coeff_X_mul, hp', hA, unitDerivative_eq h, hc', coeff_zero_eq_eval_zero, hq,
        zero_smul, add_zero, ← map_add, add_comm]
      rfl
  rw [differential_eq hD]
  rfl

end StatementNotions
