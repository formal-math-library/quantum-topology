/-
The centred values of two-holed cable spaces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Pants
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value

/-!
# Bands of two holes

The changes of coordinates of the tori under which a two-holed cable space is a pair of pants
times a circle are signed permutations of the two angles, so they are linear.  Where values are
natural along linear matchings the centred value of the piece of the pair of pants thus gives
those of all these spaces.

## Main results

* `SeibergWitten.TorsionSide.EndMatching.exists_isLinear_of_pantsTorusMap`: linearity.
* `SeibergWitten.TorsionSide.Pants.exists_band_of_pantsTorusMap`: the bands.
-/

open scoped Manifold ContDiff
open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

/-- The angle is carried by a possible inversion of the circle to the signed angle. -/
private theorem cond_inv_exp (ε : Bool) (x : ℝ) :
    (bif ε then (Circle.exp (2 * Real.pi * x))⁻¹ else Circle.exp (2 * Real.pi * x)) =
      Circle.exp (2 * Real.pi * ((bif ε then -1 else 1) * x)) := by
  cases ε <;> simp [Circle.exp_neg]

/-- **The matchings of two-holed cable spaces with the pair of pants are linear.** -/
theorem EndMatching.exists_isLinear_of_pantsTorusMap {P : TorusManifold}
    (F : EndMatching P Pants.piece) {ε : Bool} (hF : F.torusMap = TorusTubes.pantsTorusMap ε) :
    ∃ L, F.IsLinear L := by
  set s : ℝ := bif ε then -1 else 1 with hs
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, s = σ := ⟨bif ε then -1 else 1, by cases ε <;> simp [hs]⟩
  have hss : s * s = 1 := by cases ε <;> simp [hs]
  let flip : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ![s * y 0, y 1, y 2]
      map_add' := fun y z => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c y => by ext j; fin_cases j <;> simp; ring
      invFun := fun y => ![s * y 0, y 1, y 2]
      left_inv := fun y => by ext j; fin_cases j <;> simp [← mul_assoc, hss]
      right_inv := fun y => by ext j; fin_cases j <;> simp [← mul_assoc, hss] }
  let swap : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => ![s * y 1, y 0, y 2]
      map_add' := fun y z => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c y => by ext j; fin_cases j <;> simp; ring
      invFun := fun y => ![y 1, s * y 0, y 2]
      left_inv := fun y => by ext j; fin_cases j <;> simp [← mul_assoc, hss]
      right_inv := fun y => by ext j; fin_cases j <;> simp [← mul_assoc, hss] }
  refine ⟨fun i => Sum.elim (fun _ => flip) ![flip, swap] (Pants.endIndex.symm i),
    fun i y => ?_, fun i k => ?_, fun i y => ?_⟩ <;>
    obtain ⟨x, rfl⟩ := Pants.endIndex.surjective i <;>
    simp only [Equiv.symm_apply_apply]
  · rcases x with x | x <;> fin_cases x <;> rfl
  · rcases x with x | x <;> fin_cases x
    · exact ⟨(σ * k.1, k.2), by ext j; fin_cases j <;> simp [flip, hσ]⟩
    · exact ⟨(σ * k.1, k.2), by ext j; fin_cases j <;> simp [flip, hσ]⟩
    · exact ⟨(σ * k.2, k.1), by ext j; fin_cases j <;> simp [swap, hσ]⟩
  · rw [hF, TorusTubes.pantsTorusMap, Equiv.symm_apply_apply]
    rcases x with x | x <;> fin_cases x <;>
      exact Prod.ext (cond_inv_exp ε _) rfl

namespace Pants

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}

/-- **Bands of two holes**: with naturality along linear matchings, the centred value along the
fibre gives all the bands which chains of cables consume. -/
theorem exists_band_of_pantsTorusMap
    (hinv : ∀ E : TorusManifold, IsEndMatchingInvariant J Z E piece) (b₁ : K.Base piece)
    {e : ℤ} {ε : ℤˣ}
    (hbase : J.valueAlong (K.piece piece b₁) fibreClass =
      ⇑(single e (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (K.piece piece b₁) fibreClass + 2 * e = -1)
    {m : piece.H} (hm : ∀ φ, Z.centre (K.piece piece b₁) φ = φ m)
    (P : TorusManifold) (F : EndMatching P piece)
    (hF : ∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) (b : K.Base P) (φ : P.H →+ ℤ)
    (hφ : φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1))) ≠ 0) :
    ∃ (e' : ℤ) (ε' : ℤˣ), J.valueAlong (K.piece P b) φ =
      ⇑(single e' (ε' : ℤ) *
        (single (φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
        AddMonoidAlgebra ℤ ℤ).coeff ∧
      Z.centre (K.piece P b) φ +
        (2 * e' + φ (F.homologyEquiv.symm (homologyEquiv.symm (0, 0, 1)))) = 0 :=
  exists_band_of_endMatching F (hF.elim fun _ h => F.exists_isLinear_of_pantsTorusMap h)
    (hinv P) (hinv piece) b₁ hbase hcentre hm b φ hφ

end Pants

end SeibergWitten.TorsionSide

end
