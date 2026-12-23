import Canon.NumberTheory.LocalField.Ramification
import Canon.RepresentationTheory.Homological.GroupCohomology.Continuous
import Canon.RingTheory.Valuation.ValuedField
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Topology.Algebra.Field


open IsLocalRing

universe u

structure PAdicFieldData (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] where
  isAdicComplete : IsAdicComplete (maximalIdeal O) O
  charZero : CharZero O
  charP_residueField : CharP (ResidueField O) p
  perfectField : PerfectField (ResidueField O)
  witt : WittVector p (ResidueField O) →+* O
  residue_witt (x : WittVector p (ResidueField O)) : residue O (witt x) = x.coeff 0

namespace PAdicFieldData

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def baseField (D : PAdicFieldData p O) (K : Type*) [Field K] [Algebra O K] : Subfield K :=
  Subfield.closure (Set.range ((algebraMap O K).comp D.witt))

end PAdicFieldData

namespace AddValuation

variable {C : Type u} [Field C] (v : AddValuation C (WithTop ℝ))

noncomputable def valuationSubringOf (L : Subfield C) : ValuationSubring L :=
  (v.comap L.subtype).expNeg.valuationSubring

end AddValuation

namespace IsLocalRing

/-- An extension `B` of a local ring `A`, as the rings of integers of an extension of discretely
valued fields, is unramified if the maximal ideal of `A` generates that of `B` and the residue field
of `B` is separable (and algebraic) over that of `A`. In the source `p` generates the maximal ideal
of `A`, so the first condition there says that `p` generates that of `B`; here `A` may be ramified
over `ℤ_p`. The extension need not be finite.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §2.3.2.
Catalogue: nt-def-unramified-extension-2. -/
structure IsUnramifiedExtension (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] : Prop where
  map_maximalIdeal : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B
  isSeparable : Algebra.IsSeparable (ResidueField A) (ResidueField B)

end IsLocalRing

namespace Subfield

variable (A K Ks C : Type*) [CommRing A] [Field K] [Field Ks] [Algebra A K] [Algebra K Ks]
  [Algebra A Ks] [IsScalarTower A K Ks] [Field C] [Algebra Ks C] [TopologicalSpace C]
  [IsTopologicalDivisionRing C]

def completedMaxUnramified : Subfield C :=
  ((IntermediateField.maxUnramified A K Ks).toSubfield.map (algebraMap Ks C)).topologicalClosure

end Subfield

namespace Field

variable (K Ks X : Type*) [Field K] [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
  [AddCommGroup X] [Module Ks X] [TopologicalSpace X]

structure SemilinearGaloisRep [TopologicalSpace Ks] [IsTopologicalDivisionRing Ks]
    [IsModuleTopology Ks X] where
  act : absoluteGaloisGroupOf K Ks →* AddMonoid.End X
  finiteDimensional : FiniteDimensional Ks X
  map_smul (g : absoluteGaloisGroupOf K Ks) (a : Ks) (x : X) : act g (a • x) = g a • act g x
  continuous_act : Continuous fun q : absoluteGaloisGroupOf K Ks × X => act q.1 q.2

end Field

abbrev ModPRep (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ] [TopologicalSpace Γ] :=
  CategoryTheory.ObjectProperty.FullSubcategory fun V : Rep.{u} (ZMod p) Γ =>
    FiniteDimensional (ZMod p) V ∧
      letI : TopologicalSpace V := ⊥
      Continuous fun x : Γ × V => V.ρ x.1 x.2

namespace Field

variable {K Ks Kvs : Type*} (Kv : Type*) [Field K] [Field Ks] [Field Kv] [Field Kvs]
  [Algebra K Ks] [Algebra K Kv] [Algebra Kv Kvs] [Algebra K Kvs] [IsScalarTower K Kv Kvs]
  [IsSepClosure K Ks] [IsSepClosure Kv Kvs]

noncomputable def localToGlobalGalois (σ : Ks →ₐ[K] Kvs) :
    absoluteGaloisGroupOf Kv Kvs →* absoluteGaloisGroupOf K Ks :=
  letI : Algebra Ks Kvs := σ.toRingHom.toAlgebra
  haveI : IsScalarTower K Ks Kvs := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  (AlgEquiv.restrictNormalHom Ks).comp (AlgEquiv.restrictScalarsHom K)

end Field
