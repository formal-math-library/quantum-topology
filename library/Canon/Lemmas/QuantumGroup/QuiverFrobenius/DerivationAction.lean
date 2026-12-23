/-
Lie algebras acting by derivations give module algebras; derivations extend to localisations.
-/
import Canon.Lemmas.QuantumGroup.QuantumFrobenius
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Algebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Localization.Defs

/-!
# Actions by derivations

* `QuantumGroup.ReductiveDatum.derivationModuleAlgebra`: a Lie algebra of a root datum that
  acts by derivations makes a module algebra over its enveloping algebra.
* `QuantumGroup.QuiverFrobenius.localizedDerivation`: the extension of a derivation to a
  localisation, which is unique and respects brackets.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

section ModuleAlgebra

open ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Induction on the enveloping algebra. -/
theorem envelopingAlgebra_induction {C : G.envelopingAlgebra ℂ → Prop}
    (hr : ∀ r : ℂ, C (algebraMap ℂ (G.envelopingAlgebra ℂ) r))
    (hι : ∀ x, C (envelopingAlgebra.ι G ℂ x)) (hmul : ∀ a b, C a → C b → C (a * b))
    (hadd : ∀ a b, C a → C b → C (a + b)) (a : G.envelopingAlgebra ℂ) : C a :=
  UniversalEnvelopingAlgebra.hopfAlgebra.induction ℂ _ hr hι hmul hadd a

/-- The derivations as linear endomorphisms, a map of Lie algebras. -/
def derivationToEnd : Derivation ℂ A A →ₗ⁅ℂ⁆ Module.End ℂ A where
  toFun D := D.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {D D'} := LinearMap.ext fun a => by
    simp [Derivation.commutator_apply, Ring.lie_def, Module.End.mul_apply]

variable (φ : G.lieAlgebra ℂ →ₗ⁅ℂ⁆ Derivation ℂ A A)

/-- The enveloping algebra acts through the derivations. -/
def derivationAct : G.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ A :=
  envelopingAlgebra.lift G ℂ (derivationToEnd.comp φ)

theorem derivationAct_ι (x : G.lieAlgebra ℂ) (a : A) :
    derivationAct G φ (envelopingAlgebra.ι G ℂ x) a = φ x a :=
  LinearMap.congr_fun (envelopingAlgebra.lift_ι G ℂ _ x) a

/-- Multiplication intertwines the action with that of the coproduct. -/
theorem derivationAct_mul' (h : G.envelopingAlgebra ℂ) :
    LinearMap.mul' ℂ A ∘ₗ (Module.endTensorEndAlgHom.comp
        (Algebra.TensorProduct.map (derivationAct G φ) (derivationAct G φ)))
          (Coalgebra.comul (R := ℂ) h) =
      derivationAct G φ h ∘ₗ LinearMap.mul' ℂ A := by
  change LinearMap.mul' ℂ A ∘ₗ (Module.endTensorEndAlgHom.comp
      (Algebra.TensorProduct.map (derivationAct G φ) (derivationAct G φ)))
        (Bialgebra.comulAlgHom ℂ _ h) = _
  induction h using envelopingAlgebra_induction G with
  | hr r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    ext a b
    simp [Module.algebraMap_end_apply]
  | hι x =>
    change LinearMap.mul' ℂ A ∘ₗ (Module.endTensorEndAlgHom.comp
        (Algebra.TensorProduct.map (derivationAct G φ) (derivationAct G φ)))
          (Coalgebra.comul (R := ℂ) (envelopingAlgebra.ι G ℂ x)) =
      derivationAct G φ (envelopingAlgebra.ι G ℂ x) ∘ₗ _
    rw [envelopingAlgebra.comul_ι]
    ext a b
    simp [derivationAct_ι, Module.endTensorEndAlgHom_apply, add_comm, mul_comm]
  | hmul a b ha hb =>
    rw [map_mul, map_mul]
    change LinearMap.mul' ℂ A ∘ₗ (_ ∘ₗ _) = _
    rw [← LinearMap.comp_assoc, ha, LinearMap.comp_assoc, hb, map_mul]
    rfl
  | hadd a b ha hb =>
    rw [map_add, map_add, LinearMap.comp_add, ha, hb, map_add, LinearMap.add_comp]

/-- **A Lie algebra acting by derivations makes a module algebra.** -/
def derivationModuleAlgebra : Bialgebra.ModuleAlgebra ℂ (G.envelopingAlgebra ℂ) A where
  act := derivationAct G φ
  act_mul h a b := by
    have key : ∀ t : G.envelopingAlgebra ℂ ⊗[ℂ] G.envelopingAlgebra ℂ,
        _root_.TensorProduct.map (_root_.TensorProduct.lift (derivationAct G φ).toLinearMap)
            (_root_.TensorProduct.lift (derivationAct G φ).toLinearMap)
            (_root_.TensorProduct.tensorTensorTensorComm ℂ _ _ A A (t ⊗ₜ (a ⊗ₜ b))) =
          (Module.endTensorEndAlgHom.comp
            (Algebra.TensorProduct.map (derivationAct G φ) (derivationAct G φ))) t (a ⊗ₜ b) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [Module.endTensorEndAlgHom_apply]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, LinearMap.add_apply]
    rw [key]
    exact (LinearMap.congr_fun (derivationAct_mul' G φ h) (a ⊗ₜ b)).symm
  act_one h := by
    change derivationAct G φ h 1 = Bialgebra.counitAlgHom ℂ _ h • (1 : A)
    induction h using envelopingAlgebra_induction G with
    | hr r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [Module.algebraMap_end_apply]
    | hι x =>
      change derivationAct G φ (envelopingAlgebra.ι G ℂ x) 1 =
        Coalgebra.counit (R := ℂ) (envelopingAlgebra.ι G ℂ x) • (1 : A)
      rw [envelopingAlgebra.counit_ι, derivationAct_ι, Derivation.map_one_eq_zero, zero_smul]
    | hmul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, mul_comm]
    | hadd a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_smul]

end ModuleAlgebra

namespace QuiverFrobenius

variable {k : Type*} [CommRing k] {P L : Type*} [CommRing P] [Algebra k P] [CommRing L]
  [Algebra k L] [Algebra P L] [IsScalarTower k P L] (S : Submonoid P) [IsLocalization S L]

omit [IsScalarTower k P L] in
include S in
/-- A derivation of a localisation is determined by its values on the ring. -/
theorem derivation_localization_ext {D D' : Derivation k L L}
    (h : ∀ p : P, D (algebraMap P L p) = D' (algebraMap P L p)) : D = D' := by
  ext z
  obtain ⟨⟨p, s⟩, hz⟩ := IsLocalization.surj S z
  have hs : IsUnit (algebraMap P L (s : P)) := IsLocalization.map_units L s
  refine hs.mul_right_cancel ?_
  have e := congrArg D hz
  have e' := congrArg D' hz
  rw [Derivation.leibniz, h p, smul_eq_mul, smul_eq_mul, h (s : P)] at e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e'
  linear_combination e - e'

/-- The first order deformation of the localisation map along a derivation. -/
def deformation (D : Derivation k P P) : P →ₐ[k] TrivSqZeroExt L L :=
  AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k L L).toLinearMap ∘ₗ (IsScalarTower.toAlgHom k P L).toLinearMap +
      (TrivSqZeroExt.inrHom L L).restrictScalars k ∘ₗ (IsScalarTower.toAlgHom k P L).toLinearMap ∘ₗ
        D.toLinearMap)
    (TrivSqZeroExt.ext (by simp) (by simp))
    fun x y => TrivSqZeroExt.ext (by simp) (by
      simp [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl, mul_comm])

/-- The lift of the deformation to the localisation. -/
def localizedDeformation (D : Derivation k P P) : L →ₐ[k] TrivSqZeroExt L L :=
  IsLocalization.liftAlgHom (M := S) (f := deformation (L := L) D) fun s =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2
      (by simpa [deformation] using IsLocalization.map_units L s)

theorem localizedDeformation_algebraMap (D : Derivation k P P) (p : P) :
    localizedDeformation (L := L) S D (algebraMap P L p) = deformation (L := L) D p :=
  IsLocalization.lift_eq _ p

theorem fst_localizedDeformation (D : Derivation k P P) (z : L) :
    (localizedDeformation S D z).fst = z := by
  have h : ((TrivSqZeroExt.fstHom k L L).comp (localizedDeformation S D)).toRingHom =
      RingHom.id L := by
    refine IsLocalization.ringHom_ext S (RingHom.ext fun p => ?_)
    change (localizedDeformation S D (algebraMap P L p)).fst = algebraMap P L p
    simp [localizedDeformation_algebraMap, deformation]
  exact RingHom.congr_fun h z

/-- **A derivation extends to a localisation.** -/
def localizedDerivation (D : Derivation k P P) : Derivation k L L :=
  Derivation.mk'
    ((TrivSqZeroExt.sndHom L L).restrictScalars k ∘ₗ (localizedDeformation S D).toLinearMap)
    fun a b => by
      simp [fst_localizedDeformation, mul_comm]

theorem localizedDerivation_algebraMap (D : Derivation k P P) (p : P) :
    localizedDerivation (L := L) S D (algebraMap P L p) = algebraMap P L (D p) := by
  simp [localizedDerivation, localizedDeformation_algebraMap, deformation, Algebra.smul_def,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- The extension, as a map of Lie algebras. -/
def localizedDerivationHom : Derivation k P P →ₗ⁅k⁆ Derivation k L L where
  toFun := localizedDerivation S
  map_add' D D' := derivation_localization_ext (k := k) S fun p => by
    simp [localizedDerivation_algebraMap]
  map_smul' c D := derivation_localization_ext (k := k) S fun p => by
    simp only [Derivation.smul_apply, localizedDerivation_algebraMap, RingHom.id_apply]
    exact map_smul (IsScalarTower.toAlgHom k P L) c (D p)
  map_lie' {D D'} := derivation_localization_ext (k := k) S fun p => by
    simp [localizedDerivation_algebraMap, Derivation.commutator_apply]

end QuiverFrobenius

end QuantumGroup

end
