import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicCone
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.RationalCovectors

/-!
# Multiples of covectors

The characteristic variety of a crystal is a cone, so it contains the multiples of its covectors.

## Main results

* `SatakeTheory.MainEquivalence.IsCovectorOf.smul`
* `SatakeTheory.MainEquivalence.IsCovectorOf.neg`
* `SatakeTheory.MainEquivalence.IsConstantCovectorOf.neg`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace DerivedGeometry.ClassicalPrestack.Covector

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {x : Y.obj}

/-- The multiples of a covector. -/
instance instSMul : SMul (Y.p.obj x) (Covector x) where
  smul a ξ :=
    { toFun := fun _ g => a • ξ.toFun g
      map_comp := fun _ _ m g D => congrArg (a * ·) (ξ.map_comp m g D) }

/-- The negative of a covector. -/
instance instNeg : Neg (Covector x) where
  neg ξ :=
    { toFun := fun _ g => -ξ.toFun g
      map_comp := fun _ _ m g D => congrArg (- ·) (ξ.map_comp m g D) }

end DerivedGeometry.ClassicalPrestack.Covector

section Modules

open scoped ModuleCat

attribute [local instance] TensorProduct.Algebra.module

/-- The characteristic variety of a module over the operators on which an algebra acts is a cone. -/
theorem DerivedGeometry.CoordinateSystem.IsCharacteristic.smul {k R A : Type u} [Field k]
    [CharZero k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] {n : ℕ}
    {c : CoordinateSystem k R (Fin n)} {M : ModuleCat.{u} (differentialOperators k R)}
    {α : A →ₐ[k] End M} {K : Type*} [CommRing K] [IsDomain K] {q : A ⊗[k] R →+* K} {η : Fin n → K}
    (h : c.IsCharacteristic α q η) (a : K) : c.IsCharacteristic α q (a • η) :=
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  DifferentialFrame.IsCharacteristic.smul h a

end Modules

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y : ClassicalPrestack k} {F : StableHomotopy (isStableCategory_qcoh Y.deRham)} {K : Type u}

/-- **The characteristic variety is a cone.** -/
theorem IsCovectorOf.smul [CommRing K] [Algebra k K] {α : K →ₐ[k] End F} {x : Y.obj}
    {ξ : Covector x} (h : IsCovectorOf α ξ) (a : Y.p.obj x) : IsCovectorOf α (a • ξ) := by
  obtain ⟨hx, hc, χ, w, hw, n, c, g, hs, i, h⟩ := h
  let _ := hx.toField
  exact ⟨hx, hc, χ, w, hw, n, c, g, hs, i, h.smul a⟩

/-- Negatives of covectors. -/
theorem IsCovectorOf.neg [CommRing K] [Algebra k K] {α : K →ₐ[k] End F} {x : Y.obj} {ξ : Covector x}
    (h : IsCovectorOf α ξ) : IsCovectorOf α (-ξ) := by
  have e : -ξ = (-1 : Y.p.obj x) • ξ := (Covector.mk.injEq _ _ _ _).mpr
    (funext fun _ => funext fun g => (neg_one_smul (Y.p.obj x) (ξ.toFun g)).symm)
  exact e ▸ h.smul (-1)

/-- Negatives of covectors over the constants. -/
theorem IsConstantCovectorOf.neg [IsAlgClosed k] [CommRing K] [IsNoetherianRing K] [Algebra k K]
    {α : K →ₐ[k] End F} {x : Y.obj} {ξ : Covector x} (h : IsConstantCovectorOf α ξ) :
    IsConstantCovectorOf α (-ξ) := by
  obtain ⟨hx, y, m, ζ, hζ, h⟩ := h
  refine ⟨hx, y, m, -ζ, fun w g D E hE => ?_, h.neg⟩
  exact (congrArg (- ·) (hζ g D E hE)).trans (map_neg (Y.p.map m).hom _).symm

end SatakeTheory.MainEquivalence

end
