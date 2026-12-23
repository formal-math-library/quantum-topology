import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.SatakeTheory.DModuleFoundations.StructureSheaf

/-!
# Flat sections supported in the zeros of a coordinate

Let `D` be a derivation of an algebra over a field of characteristic zero and `τ` an element with
`D τ = 1`.  A D-module on the spectrum without sections where `τ` is invertible has no flat section
but zero: if `τ ^ (n + 1)` kills such a section, so does `D τ ^ (n + 1)`, hence `τ ^ n`.

## Main results

* `SatakeTheory.eq_zero_of_subsingleton_basicOpen`: every map from the functions to it is zero.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry
open DerivedGeometry.DifferentialOperatorSheafTests (specOver derivationOperator
  derivationOperator_apply)

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- **There are no flat sections supported in the zeros of a coordinate.** -/
theorem eq_zero_of_subsingleton_basicOpen (D : Derivation k A A) {τ : A} (hD : D τ = 1)
    {N : DModule (specOver k A)}
    (hN : Subsingleton (N.obj.val.obj (op (PrimeSpectrum.basicOpen τ))))
    (f : DModule.structureSheaf (specOver k A) ⟶ N) : f = 0 := by
  let X := specOver k A
  let φ : Γ(X.left, ⊤) →+ N.obj.val.obj (op ⊤) := (f.hom.val.app (op ⊤)).hom.toAddMonoidHom
  let i : A →+* Γ(X.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have h₁ : ∀ n : ℕ, φ (i (τ ^ n)) = 0 → φ 1 = 0 := by
    intro n
    induction n with
    | zero => exact fun h => by rwa [pow_zero, map_one] at h
    | succ n ih =>
      intro h
      refine ih ?_
      have e : (((n : k) + 1)⁻¹ • D) (τ ^ (n + 1)) = τ ^ n := by
        rw [Derivation.smul_apply, D.leibniz_pow, hD, smul_eq_mul, mul_one, Nat.add_sub_cancel,
          ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_succ,
          inv_mul_cancel₀ (Nat.cast_add_one_ne_zero n), one_smul]
      let P : (differentialOperatorSheaf X).obj.obj (op ⊤) :=
        derivationOperator (((n : k) + 1)⁻¹ • D)
      have hP : φ (i (τ ^ n)) = P • φ (i (τ ^ (n + 1))) :=
        (congrArg φ ((congrArg i e.symm).trans (derivationOperator_apply _ _).symm)).trans
          ((f.hom.val.app (op ⊤)).hom.map_smul P (i (τ ^ (n + 1))))
      rw [hP, h, smul_zero]
  obtain ⟨n, hn⟩ := ClassicalLanglands.exists_pow_smul_eq_zero N.property
    (isAffineOpen_top (Spec (CommRingCat.of A))) (i τ) (φ 1) (by
      have := (basicOpen_eq_of_affine (R := CommRingCat.of A) τ).symm ▸ hN
      exact this.elim _ _)
  have h₂ := h₁ n ((congrArg φ (map_pow i τ n)).trans
    ((app_structureModule f.hom ⊤ (i τ ^ n)).trans hn))
  refine ObjectProperty.hom_ext _ (SheafOfModules.hom_ext (PresheafOfModules.hom_ext ?_))
  rintro ⟨U⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  have h₃ : f.hom.val.app (op U) (1 : Γ(X.left, U)) = 0 := by
    have h := PresheafOfModules.naturality_apply f.hom.val (homOfLE (le_top : U ≤ ⊤)).op
      (1 : Γ(X.left, ⊤))
    exact (congrArg (f.hom.val.app (op U)) (map_one (restrictSections X le_top)).symm).trans
      (h.trans ((congrArg _ h₂).trans (map_zero _)))
  exact (app_structureModule f.hom U a).trans
    ((congrArg (functionOperator U a • ·) h₃).trans (smul_zero _))

end SatakeTheory

end
