import Canon.AlgebraicGeometry.EtaleCohomology.Divisor
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.PolynomialAlgebra

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Polynomial
open scoped TensorProduct

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Divisor

variable (F : Type u) [Field F]

def coordRing : CommRingCat.{u} := .of F[X]

instance : IsDomain (coordRing F) := inferInstanceAs (IsDomain F[X])

def toCoordRing : CommRingCat.of F ⟶ coordRing F := CommRingCat.ofHom (algebraMap F F[X])

def affineLineHom : Spec (coordRing F) ⟶ Spec (.of F) :=
  Spec.map (toCoordRing F)

instance : GeometricallyReduced (affineLineHom F) := by
  unfold affineLineHom toCoordRing coordRing
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : F[X] ⊗[F] K ≃ₐ[F] K[X] :=
    (Algebra.TensorProduct.comm F _ _).trans ((polyEquivTensor F K).symm.restrictScalars F)
  have : _root_.IsReduced (F[X] ⊗[F] K) := isReduced_of_injective e e.injective
  exact ObjectProperty.prop_of_iso _ (pullbackSpecIso F _ K).symm inferInstance

instance : LocallyOfFiniteType (affineLineHom F) := by
  unfold affineLineHom toCoordRing coordRing
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

instance : QuasiCompact (affineLineHom F) := by unfold affineLineHom; infer_instance

instance : IsSeparated (affineLineHom F) := by unfold affineLineHom; infer_instance

lemma toFunctionField_eq :
    letI : Nonempty (⊤ : (Spec (coordRing F)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    ((Scheme.ΓSpecIso (.of F)).inv ≫ (affineLineHom F).appTop ≫
      (Spec (coordRing F)).germToFunctionField ⊤).hom =
      (algebraMap (coordRing F) (Spec (coordRing F)).functionField).comp (algebraMap F F[X]) := by
  rw [affineLineHom, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

lemma dimension_affineLine : Scheme.dimension (affineLineHom F) = 1 := by
  let K := (Spec (coordRing F)).functionField
  let _ : Algebra F[X] K := inferInstanceAs (Algebra (coordRing F) K)
  let _ : Algebra F K := ((algebraMap F[X] K).comp (algebraMap F F[X])).toAlgebra
  have : IsScalarTower F F[X] K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing F[X] K := inferInstanceAs (IsFractionRing (coordRing F) K)
  have : Algebra.IsAlgebraic F[X] K := IsLocalization.isAlgebraic _ (nonZeroDivisors F[X])
  have h : Algebra.trdeg F K = 1 := by
    rw [← trdeg_add_eq (R := F) (S := F[X]) (A := K), Polynomial.trdeg_of_isDomain,
      trdeg_eq_zero, add_zero]
  unfold Scheme.dimension
  convert h using 2
  exact Algebra.algebra_ext _ _ fun a ↦ congrArg (· a) (toFunctionField_eq F)

lemma isDiscreteValuationRing_stalk (x : Spec (coordRing F)) (hx : IsClosed ({x} : Set _)) :
    ∃ _ : IsDomain ((Spec (coordRing F)).presheaf.stalk x),
      IsDiscreteValuationRing ((Spec (coordRing F)).presheaf.stalk x) := by
  let p : Ideal F[X] := x.asIdeal
  have hmax : p.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  have hne : p ≠ ⊥ := fun h ↦ Polynomial.not_isField F
    (Ring.isField_iff_maximal_bot.mpr (h ▸ hmax))
  have : p.IsPrime := hmax.isPrime
  let e : (Spec (coordRing F)).presheaf.stalk x ≃+* Localization.AtPrime p :=
    (Spec.stalkIso (coordRing F) x).commRingCatIsoToRingEquiv
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain F[X] hne _
  have hdom : IsDomain ((Spec (coordRing F)).presheaf.stalk x) :=
    Function.Injective.isDomain e.toRingHom e.injective
  exact ⟨hdom, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm⟩

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.Divisor
