/-
Azumaya algebras over reduced Jacobson rings through their fibres at maximal ideals.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Azumaya algebras and their fibres at maximal ideals

An algebra of finite presentation is Azumaya if its localisations at all maximal ideals are.  Over a
reduced Jacobson ring whose residue fields at maximal ideals are algebraically closed, such as the
functions on an affine variety, it is Azumaya exactly when its fibres at all maximal ideals are
matrix algebras of positive size.

## Main results

* `IsAzumaya.of_isLocalized_maximal`
* `IsAzumaya.iff_forall_fibre`
-/

open TensorProduct

namespace IsAzumaya

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- **The Azumaya property is local at maximal ideals.** -/
theorem of_isLocalized_maximal [Module.FinitePresentation R A]
    (R' : ∀ (m : Ideal R) [m.IsMaximal], Type*) [∀ (m : Ideal R) [m.IsMaximal], CommRing (R' m)]
    [∀ (m : Ideal R) [m.IsMaximal], Algebra R (R' m)]
    [∀ (m : Ideal R) [m.IsMaximal], IsLocalization.AtPrime (R' m) m]
    (A' : ∀ (m : Ideal R) [m.IsMaximal], Type*) [∀ (m : Ideal R) [m.IsMaximal], Ring (A' m)]
    [∀ (m : Ideal R) [m.IsMaximal], Algebra R (A' m)]
    [∀ (m : Ideal R) [m.IsMaximal], Algebra (R' m) (A' m)]
    [∀ (m : Ideal R) [m.IsMaximal], IsScalarTower R (R' m) (A' m)]
    (f : ∀ (m : Ideal R) [m.IsMaximal], A →ₐ[R] A' m)
    [∀ (m : Ideal R) [m.IsMaximal], IsLocalizedModule.AtPrime m (f m).toLinearMap]
    (H : ∀ (m : Ideal R) [m.IsMaximal], IsAzumaya (R' m) (A' m)) : IsAzumaya R A := by
  have : Module.Flat R A :=
    Module.flat_of_isLocalized_maximal R A A' (fun m _ => (f m).toLinearMap) fun m _ => by
      have := H m
      have := IsLocalization.flat (R' m) m.primeCompl
      exact Module.Flat.trans R (R' m) (A' m)
  have := Module.Flat.projective_of_finitePresentation (R := R) (M := A)
  have : FaithfulSMul R A := by
    refine ⟨fun {x y} h => Module.eq_of_localization_maximal R' (fun m _ => Algebra.linearMap R _)
      x y fun m _ => ?_⟩
    have := H m
    refine FaithfulSMul.eq_of_smul_eq_smul (α := A' m) fun z => ?_
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalizedModule.surj m.primeCompl (f m).toLinearMap z
    refine IsLocalizedModule.smul_injective (f m).toLinearMap t ?_
    simp only [Algebra.linearMap_apply, algebraMap_smul, smul_comm t, ht, ← map_smul, h]
  refine { bij := ?_ }
  refine bijective_of_isLocalized_maximal _
    (fun m _ => ShortProofs.QuiverSheaf.envMap (R' := R' m) m.primeCompl (f m)) _
    (fun m _ => IsLocalizedModule.mapExtendScalars m.primeCompl (f m).toLinearMap
      (f m).toLinearMap (R' m)) (AlgHom.mulLeftRight R A).toLinearMap fun m _ => ?_
  rw [ShortProofs.QuiverSheaf.map_mulLeftRight]
  exact (H m).bij

/-- **Azumaya algebras have matrix algebras as fibres.**  Over a reduced Jacobson ring with
algebraically closed residue fields at its maximal ideals, an algebra of finite presentation is
Azumaya if and only if its fibre at each maximal ideal is a matrix algebra of positive size. -/
theorem iff_forall_fibre [IsReduced R] [IsJacobsonRing R] [Module.FinitePresentation R A]
    (hR : ∀ (m : Ideal R) [m.IsMaximal], IsAlgClosed m.ResidueField) :
    IsAzumaya R A ↔ ∀ (m : Ideal R) [m.IsMaximal], ∃ (n : ℕ) (_ : NeZero n),
      Nonempty ((R ⧸ m) ⊗[R] A ≃ₐ[R ⧸ m] Matrix (Fin n) (Fin n) (R ⧸ m)) := by
  have hl (m : Ideal R) [m.IsPrime] : IsLocalizedModule m.primeCompl
      (Algebra.TensorProduct.includeRight : A →ₐ[R] Localization.AtPrime m ⊗[R] A).toLinearMap :=
    inferInstanceAs (IsLocalizedModule _ (TensorProduct.mk _ (Localization.AtPrime m) _ 1))
  constructor
  · intro h m _
    have := hR m
    simp_rw [Ideal.nonempty_algEquiv_matrix_quotient_iff_residueField]
    exact exists_algEquiv_matrix_residueField_tensorProduct m A
      (ShortProofs.QuiverSheaf.isAzumaya_of_isLocalizedModule m.primeCompl _
        Algebra.TensorProduct.includeRight)
  · intro h
    have hinj : Function.Injective (algebraMap R A) := by
      refine (injective_iff_map_eq_zero _).2 fun r hr => ?_
      have h0 : r ∈ (⊥ : Ideal R).jacobson := Ideal.mem_sInf.2 fun {m} ⟨_, hm⟩ => by
        by_contra hrm
        obtain ⟨n, _, ⟨e⟩⟩ := h m
        have : Subsingleton ((R ⧸ m) ⊗[R] A) :=
          Algebra.TensorProduct.subsingleton_of_isUnit _ A r hr (by
            let := Ideal.Quotient.field m
            exact IsUnit.mk0 _ fun h => hrm (Ideal.Quotient.eq_zero_iff_mem.1 h))
        exact not_subsingleton (Matrix (Fin n) (Fin n) (R ⧸ m)) e.symm.toEquiv.subsingleton
      rw [IsJacobsonRing.out inferInstance (Ideal.isRadical_bot_iff.2 inferInstance)] at h0
      exact h0
    refine of_isLocalized_maximal (fun m _ => Localization.AtPrime m)
      (fun m _ => Localization.AtPrime m ⊗[R] A)
      (fun m _ => Algebra.TensorProduct.includeRight) fun m _ => ?_
    obtain ⟨n, _, h⟩ := h m
    obtain ⟨e⟩ := (m.nonempty_algEquiv_matrix_quotient_iff_residueField A n).1 h
    exact StatementNotions.isAzumaya_of_algEquiv_matrix
      (Algebra.TensorProduct.includeLeft_injective (S := R) hinj)
      ((residueFieldTensorAtPrimeEquiv m A).trans e)

end IsAzumaya
