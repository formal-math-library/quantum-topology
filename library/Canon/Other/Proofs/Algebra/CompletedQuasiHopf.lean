import Canon.Other.Proofs.Algebra.CompletedRMatrix

/-!
# Quasitriangular quasi-Hopf algebras over formal power series

For a `k`-algebra `A` we consider bialgebra and quasi-bialgebra structures on the algebra `A[[ℏ]]`
over `k[[ℏ]]`, its completed tensor powers being `A^{⊗n}[[ℏ]]`. The comultiplication is given on
`A`, the counit is `k`-valued on `A`, and both are extended continuously.

## Main definitions

* `Canon.HAdic.IsQuasitriangularQuasiHopf`, `Canon.HAdic.IsQuasitriangularHopf`
* `Canon.HAdic.IsTwist`, `Canon.HAdic.twistComul`, `Canon.HAdic.twistRMatrix`
-/

open scoped TensorProduct

noncomputable section

namespace Canon.HAdic

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {n : ℕ}

/-- The map `A^{⊗n} → A^{⊗(n+1)}[[ℏ]]` applying `Δ` to the factor `j`. -/
def comulLeg (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (j : Fin n) :
    (⨂[k] _ : Fin n, A) →ₐ[k] PowerSeries (⨂[k] _ : Fin (n + 1), A) :=
  tensorPowerLift
    (fun i ↦ if i = j then
        (PowerSeries.mapAlgHom (placeLegs (A := A) (k := k)
          ⟨![j.castSucc, j.succ], by
            intro a b h
            fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢⟩)).comp Δ
      else (legSeries (j.castSucc.succAbove i)).comp (constSeries k A))
    fun i l hil x y ↦ by
      have key : ∀ (i : Fin n), i ≠ j → ∀ (x y : A), Commute
          ((PowerSeries.mapAlgHom (placeLegs (A := A) (k := k)
            ⟨![j.castSucc, j.succ], by
              intro a b h
              fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] at h ⊢⟩)).comp Δ x)
          ((legSeries (j.castSucc.succAbove i)).comp (constSeries k A) y) := fun i hi x y ↦
        commute_of_coeff fun a b ↦ by
          simp only [legSeries, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply,
            PowerSeries.coeff_map]
          refine commute_placeLegs_single (fun m ↦ ?_) _ _
          fin_cases m
          · exact (Fin.succAbove_ne _ _).symm
          · simpa [← Fin.succAbove_castSucc_self] using fun h ↦ hi h.symm
      rcases eq_or_ne i j with rfl | hi
      · simpa [hil.symm] using key l hil.symm x y
      · rcases eq_or_ne l j with rfl | hl
        · simpa [hi] using (key i hi y x).symm
        · simp only [hi, hl, if_false, AlgHom.comp_apply]
          exact commute_of_coeff fun a b ↦ by
            simpa [legSeries, PowerSeries.mapAlgHom_apply] using
              commute_singleAlgHom (k := k) (Fin.succAbove_right_injective.ne hil) _ _

/-- The map `A^{⊗(n+1)} → A^{⊗n}` applying the counit to the factor `j`. -/
def counitLeg (ε : A →ₐ[k] k) (j : Fin (n + 1)) :
    (⨂[k] _ : Fin (n + 1), A) →ₐ[k] ⨂[k] _ : Fin n, A :=
  tensorPowerLift (j.insertNth ((Algebra.ofId k (⨂[k] _ : Fin n, A)).comp ε)
      fun i ↦ PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin n ↦ A) i)
    fun i l hil x y ↦ by
      rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
      · simpa using Algebra.commute_algebraMap_left (ε x) _
      · rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l, rfl⟩
        · simpa using Algebra.commute_algebraMap_right (ε y) _
        · simpa using commute_singleAlgHom (k := k) (fun h ↦ hil (congrArg j.succAbove h)) x y

/-- The `ℏ`-adically continuous extension of a linear map `A → B[[ℏ]]`, applied to a series. -/
def extendLinear {M : Type*} [Ring M] [Algebra k M] (L : M →ₗ[k] PowerSeries B)
    (u : PowerSeries M) : PowerSeries B :=
  PowerSeries.mk fun N ↦
    ∑ p ∈ Finset.antidiagonal N, PowerSeries.coeff p.2 (L (PowerSeries.coeff p.1 u))

/-- The map `x₁ ⊗ ⋯ ⊗ xₙ ↦ f₁ x₁ ⋯ fₙ xₙ` for linear maps `fᵢ : A → A[[ℏ]]`, extended to series. -/
def contract (f : Fin n → A →ₗ[k] PowerSeries A) (u : PowerSeries (⨂[k] _ : Fin n, A)) :
    PowerSeries A :=
  extendLinear
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebraFin k n (PowerSeries A)).compLinearMap f)) u

/-- The constant series as a linear map. -/
abbrev const : A →ₗ[k] PowerSeries A := (constSeries k A).toLinearMap

/-- A `k[[ℏ]]`-linear antiautomorphism of the algebra `A[[ℏ]]`. -/
def IsAntiAutomorphism (S : PowerSeries A ≃ₗ[k] PowerSeries A) : Prop :=
  S 1 = 1 ∧ (∀ x y, S (x * y) = S y * S x) ∧ S PowerSeries.X = PowerSeries.X

variable (Δ : A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A)) (ε : A →ₐ[k] k)

/-- A quasitriangular quasi-Hopf algebra structure on the algebra `A[[ℏ]]`, as on `U(g)[[ℏ]]`, with
comultiplication `Δ`, counit `ε`, associator `Φ` and R-matrix `R`:
`(id ⊗ Δ)Δ = Φ (Δ ⊗ id)Δ Φ⁻¹`,
`(id ⊗ id ⊗ Δ)Φ · (Δ ⊗ id ⊗ id)Φ = (1 ⊗ Φ) · (id ⊗ Δ ⊗ id)Φ · (Φ ⊗ 1)`, `ε` is neutral for `Δ`
and gives `1` in the middle factor of `Φ`, there is an antipode `(S, α, β)` with `S` bijective,
`R` is invertible, `Δᵒᵖ R = R Δ`, `(Δ ⊗ id)R = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` and
`(id ⊗ Δ)R = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`, where `Φᵢⱼₗ` has the factors of `Φ` in the places `i, j, l`.


-/
structure IsQuasitriangularQuasiHopf (Φ : (PowerSeries (⨂[k] _ : Fin 3, A))ˣ)
    (R : PowerSeries (⨂[k] _ : Fin 2, A)) : Prop where
  quasi_coassoc : ∀ x, extend (comulSecond Δ) (Δ x) * Φ.val = Φ.val * extend (comulFirst Δ) (Δ x)
  pentagon : extend (comulLeg Δ (2 : Fin 3)) Φ.val *
      extend (comulLeg Δ (0 : Fin 3)) Φ.val =
    PowerSeries.mapAlgHom (placeLegs ⟨![(1 : Fin 4), 2, 3], by decide⟩) Φ.val *
      extend (comulLeg Δ (1 : Fin 3)) Φ.val *
      PowerSeries.mapAlgHom (placeLegs ⟨![(0 : Fin 4), 1, 2], by decide⟩) Φ.val
  counit_left : ∀ x, PowerSeries.mapAlgHom (counitLeg ε 0) (Δ x) = legSeries 0 (PowerSeries.C x)
  counit_right : ∀ x, PowerSeries.mapAlgHom (counitLeg ε 1) (Δ x) = legSeries 0 (PowerSeries.C x)
  counit_associator : PowerSeries.mapAlgHom (counitLeg ε 1) Φ.val = 1
  antipode : ∃ (S : PowerSeries A ≃ₗ[k] PowerSeries A) (α β : PowerSeries A),
    IsAntiAutomorphism S ∧
      (∀ x, contract ![(LinearMap.mulRight k α).comp (S.toLinearMap.comp const), const] (Δ x) =
        ε x • α) ∧
      (∀ x, contract ![(LinearMap.mulRight k β).comp const, S.toLinearMap.comp const] (Δ x) =
        ε x • β) ∧
      contract ![(LinearMap.mulRight k β).comp const,
        (LinearMap.mulRight k α).comp (S.toLinearMap.comp const), const] Φ.val = 1 ∧
      contract ![(LinearMap.mulRight k α).comp (S.toLinearMap.comp const),
        (LinearMap.mulRight k β).comp const, S.toLinearMap.comp const] Φ⁻¹.val = 1
  isUnit : IsUnit R
  flip_comul_mul : ∀ x, flip (Δ x) * R = R * Δ x
  hexagon_first : extend (comulFirst Δ) R =
    PowerSeries.mapAlgHom (placeLegs ⟨![2, 0, 1], by decide⟩) Φ.val * leg13 R *
      PowerSeries.mapAlgHom (placeLegs ⟨![0, 2, 1], by decide⟩) Φ⁻¹.val * leg23 R * Φ.val
  hexagon_second : extend (comulSecond Δ) R =
    PowerSeries.mapAlgHom (placeLegs ⟨![1, 2, 0], by decide⟩) Φ⁻¹.val * leg13 R *
      PowerSeries.mapAlgHom (placeLegs ⟨![1, 0, 2], by decide⟩) Φ.val * leg12 R * Φ⁻¹.val

/-- A quasitriangular Hopf algebra structure over `k[[ℏ]]` on the algebra `A[[ℏ]]`: `Δ` is
coassociative with counit `ε`, there is a bijective antipode `S`,
`∑ S x₁ · x₂ = ε x = ∑ x₁ · S x₂`, and `R` is invertible with `Δᵒᵖ(x) R = R Δ(x)`,
`(Δ ⊗ id) R = R₁₃ R₂₃` and `(id ⊗ Δ) R = R₁₃ R₁₂`.


-/
structure IsQuasitriangularHopf (R : PowerSeries (⨂[k] _ : Fin 2, A)) : Prop where
  coassoc : ∀ x, extend (comulFirst Δ) (Δ x) = extend (comulSecond Δ) (Δ x)
  counit_left : ∀ x, PowerSeries.mapAlgHom (counitLeg ε 0) (Δ x) = legSeries 0 (PowerSeries.C x)
  counit_right : ∀ x, PowerSeries.mapAlgHom (counitLeg ε 1) (Δ x) = legSeries 0 (PowerSeries.C x)
  antipode : ∃ S : PowerSeries A ≃ₗ[k] PowerSeries A, IsAntiAutomorphism S ∧
    (∀ x, contract ![S.toLinearMap.comp const, const] (Δ x) = algebraMap k _ (ε x)) ∧
    ∀ x, contract ![const, S.toLinearMap.comp const] (Δ x) = algebraMap k _ (ε x)
  isUnit : IsUnit R
  flip_comul_mul : ∀ x, flip (Δ x) * R = R * Δ x
  comul_first : extend (comulFirst Δ) R = leg13 R * leg23 R
  comul_second : extend (comulSecond Δ) R = leg13 R * leg12 R

/-- A twist: an invertible series in two factors which becomes `1` when the counit is applied to
either factor.

-/
structure IsTwist (F : (PowerSeries (⨂[k] _ : Fin 2, A))ˣ) : Prop where
  counit_left : PowerSeries.mapAlgHom (counitLeg ε 0) F.val = 1
  counit_right : PowerSeries.mapAlgHom (counitLeg ε 1) F.val = 1

/-- The twisted comultiplication `x ↦ F Δ(x) F⁻¹`.


-/
def twistComul (F : (PowerSeries (⨂[k] _ : Fin 2, A))ˣ) :
    A →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, A) where
  toFun x := F * Δ x * F⁻¹.val
  map_one' := by simp
  map_mul' x y := by simp [map_mul, mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [map_add, mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes r (F : PowerSeries (⨂[k] _ : Fin 2, A)), mul_assoc,
      Units.mul_inv, mul_one]

variable {Δ}

/-- The twisted R-matrix `F₂₁ R F⁻¹`.


-/
def twistRMatrix (F : (PowerSeries (⨂[k] _ : Fin 2, A))ˣ)
    (R : PowerSeries (⨂[k] _ : Fin 2, A)) : PowerSeries (⨂[k] _ : Fin 2, A) :=
  flip F.val * R * F⁻¹.val

end Canon.HAdic

end
