import Canon.Lemmas.MainEquivalence.Covectors.ModuleRules
import Canon.Lemmas.MainEquivalence.Frame.TwistedOperators

/-!
# Modules over the operators, twisted by functions

An endomorphism of the ring of differential operators that keeps functions changes derivations by
functions. So modules that differ by such an endomorphism have the same covectors.

## Main result

* `DerivedGeometry.CoordinateSystem.isCharacteristic_iff_of_semilinear`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.CoordinateSystem

variable {k R A : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  {N N' : ModuleCat.{u} (differentialOperators k R)} {β : A →ₐ[k] End N} {β' : A →ₐ[k] End N'}
  {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {η : Fin n → K}

/-- **Modules that differ by an endomorphism of the operators that keeps functions** have the same
covectors. -/
theorem isCharacteristic_iff_of_semilinear
    {σ : differentialOperators k R →+* differentialOperators k R}
    (hσ : ∀ r, σ (mulOperator (k := k) r) = mulOperator r) (e : N ≃+ N')
    (he : ∀ (P : differentialOperators k R) (x : N), e (P • x) = σ P • e x)
    (hβ : ∀ a x, e ((β a).hom x) = (β' a).hom (e x)) :
    c.IsCharacteristic β q η ↔ c.IsCharacteristic β' q η := by
  choose a ha using DifferentialFrame.exists_map_op_eq (Φ := c.differentialFrame) (σ := σ) hσ
    fun P hP => ⟨(P : Module.End k R) 1, Subtype.ext (LinearMap.ext fun r => by
      have h := DFunLike.congr_fun (congrArg Subtype.val (hP r).eq) 1
      change (P : Module.End k R) (r * 1) = r * (P : Module.End k R) 1 at h
      change (P : Module.End k R) r = (P : Module.End k R) 1 * r
      rw [mul_comm, ← h, mul_one])⟩
  have hk := (mulOperator (k := k) (A := R)).commutes
  let σ' : differentialOperators k R →ₐ[k] differentialOperators k R :=
    { σ with
      commutes' := fun a => (congrArg σ (hk a).symm).trans ((hσ _).trans (hk a)) }
  let Φ := c.differentialFrame.withCoefficients hk A
  let := coefficientModule β
  let := coefficientModule β'
  refine iff_of_eq (congrArg (_ ∈ ·) (DifferentialFrame.characteristicPrimes_eq_of_semilinear
    (Φ := Φ) (σ := (Algebra.TensorProduct.map (AlgHom.id k A) σ').toRingHom)
      (a := fun i => 1 ⊗ₜ a i) (fun t => ?_) (fun i => ?_) e fun t x => ?_))
  · induction t with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul b r => exact congrArg (b ⊗ₜ[k] ·) (hσ r)
  · exact (congrArg ((1 : A) ⊗ₜ[k] ·) (ha i)).trans (tmul_add _ _ _)
  · induction t with
    | zero => simp
    | add s t hs ht => rw [map_add, add_smul, add_smul, map_add, hs, ht]
    | tmul b P =>
      refine (congrArg e (tmul_smul_coefficientModule β b P x)).trans ((hβ b _).trans ?_)
      rw [he]
      exact (tmul_smul_coefficientModule β' b (σ P) (e x)).symm

end DerivedGeometry.CoordinateSystem

end
