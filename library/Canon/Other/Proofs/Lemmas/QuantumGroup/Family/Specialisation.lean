import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.BraidingBaseChange
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Existence

/-!
# Specialisations of the braidings over the regular parameters

At a point of the regular parameters where the variable is no root of unity the weight
representations are braided, and their braiding is that of the regular parameters. At the point
`v = exp (ℏ / (2 M))` and at the formal one the parameter and the Cartan part are the exponentials
of `ℏ / 2` and of `ℏ / 2` times the form.

## Main results

* `Canon.WeightRepresentation.exists_braidedCategory_specialisation`
* `Canon.QuantumGroup.baseParameter_regularVar_zpow_exp`
* `Canon.QuantumGroup.baseParameter_regularVar_zpow_formalExp`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace Canon

namespace QuantumGroup

open WeightRepresentation (baseParameter)

/-- A power of the variable at the point `exp (ℏ / (2 M))`. -/
theorem baseParameter_regularVar_zpow_exp [Algebra RegularRing ℂ] {ℏ : ℂ} {M : ℕ} (hM : 0 < M)
    (h : algebraMap RegularRing ℂ regularVar = Complex.exp (ℏ / (2 * M))) {z : ℤ} {w : ℚ}
    (hz : (z : ℚ) = M * w) :
    baseParameter ℂ (regularVar ^ z) =
      Units.mk0 (Complex.exp (ℏ / 2 * w)) (Complex.exp_ne_zero _) := by
  have hw : (z : ℂ) = M * w := by exact_mod_cast hz
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine Units.ext ?_
  rw [baseParameter, map_zpow, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.coe_map,
    MonoidHom.coe_coe, h, ← Complex.exp_int_mul, hw]
  congr 1
  field_simp

/-- A power of the variable at the formal point `exp (ℏ / (2 M))`. -/
theorem baseParameter_regularVar_zpow_formalExp [Algebra RegularRing (PowerSeries ℂ)] {M : ℕ}
    (hM : 0 < M)
    (h : baseParameter (PowerSeries ℂ) regularVar = formalExp (1 / (2 * M) : ℂ)) {z : ℤ} {w : ℚ}
    (hz : (z : ℚ) = M * w) :
    baseParameter (PowerSeries ℂ) (regularVar ^ z) = formalExp ((w : ℂ) / 2) := by
  have hw : (z : ℂ) = M * w := by exact_mod_cast hz
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [baseParameter, map_zpow, show Units.map _ regularVar = _ from h, ← formalExp_intCast_mul, hw]
  congr 1
  field_simp

end QuantumGroup

namespace WeightRepresentation

open QuantumGroup

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- Where the variable is no root of unity the weight representations are braided, with the value
of the Cartan part, and their braiding is the extension of that over the regular parameters. -/
theorem exists_braidedCategory_specialisation (hD : D.IsFiniteType)
    (hd : Finset.univ.gcd D.d = 1) {M : ℕ} (hM : 0 < M) (e : (I → ℤ) → (I → ℤ) → ℤ)
    (he : ∀ μ ν, (e μ ν : ℚ) = M * D.weightForm μ ν) (T : Type) [CommRing T] [IsDomain T]
    [Algebra ℚ T] [Algebra RegularRing T]
    (hv : ∀ n : ℕ, 0 < n → baseParameter T regularVar ^ n ≠ 1) :
    ∃ b : BraidedCategory
        (WeightRepresentation D.weightLattice (baseParameter T (regularVar ^ M))),
      (∀ U U', IsRMatrixBraiding (fun μ ν => baseParameter T (regularVar ^ e μ ν))
        (b.braiding U U').hom) ∧
      ∀ (V W : WeightRepresentation D.weightLattice (regularVar ^ M))
        (c : tensor V W ⟶ tensor W V), IsRMatrixBraiding (fun μ ν => regularVar ^ e μ ν) c →
        (baseChangeTensor T V W).inv ≫ mapBaseChange T c ≫ (baseChangeTensor T W V).hom =
          (b.braiding (V.baseChange T) (W.baseChange T)).hom := by
  have hq : ∀ n : ℕ, 0 < n → baseParameter T (regularVar ^ M) ^ n ≠ 1 := fun n hn h =>
    hv (M * n) (Nat.mul_pos hM hn) (by rwa [pow_mul, baseParameter, ← map_pow])
  have hgeom : ∀ n : ℕ,
      IsUnit (∑ j ∈ Finset.range (n + 1), ((baseParameter T (regularVar ^ M) : Tˣ) : T) ^ j) :=
    fun n => by
      have h := (isUnit_geom_pow isUnit_geom_regularVar hM n).map (algebraMap RegularRing T)
      simpa [map_sum, baseParameter] using h
  obtain ⟨bA, hA⟩ := exists_braidedCategory_regularVar hD hd hM e he
  obtain ⟨hκ, hsymm, hroot, -⟩ := hA (unit _ _) (unit _ _)
  obtain ⟨b, hb⟩ := exists_braidedCategory_of_isUnit_geom
    (κ := fun μ ν => baseParameter T (regularVar ^ e μ ν))
    (fun μ μ' ν => (congrArg _ (hκ μ μ' ν)).trans (map_mul _ _ _))
    (fun μ ν => congrArg _ (hsymm μ ν))
    (fun i μ => (congrArg _ (hroot i μ)).trans (by simp [KValue, baseParameter])) hD hq hgeom
  exact ⟨b, hb, fun V W c hc => hc.baseChange T hD (fun _ => hq) (hb _ _)⟩

end WeightRepresentation

end Canon

end
