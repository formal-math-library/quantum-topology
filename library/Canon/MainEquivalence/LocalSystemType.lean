import Canon.ClassicalLanglands.Pinning
import Canon.MainEquivalence.BundleDegree
import Canon.MainEquivalence.IrreducibleLocalSystem

/-!
# Types of local systems

The bundle of a local system for the dual group has degrees, characters of the torus of the group.

## Main definitions

* `SatakeTheory.MainEquivalence.IsCellDatumOf`: the root subgroups of a Borel subgroup and its torus.
* `SatakeTheory.MainEquivalence.HasType`: the degrees of a local system.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  MonoidalCategory Opposite

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ]

/-- The cell datum `C` with its base `b` is that of a Borel subgroup and its torus. -/
structure IsCellDatumOf [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k Hd Λ) {J : Type u}
    (C : CellDatum k Hd J Λ (Λ →+ ℤ)) (b : C.P.Base) : Prop where
  torus_eq : C.torus = P.torus
  isReduced : C.P.IsReduced
  toLinearMap_apply : ∀ x l, C.P.toLinearMap x l = l x
  mem_lpos_iff : ∀ i, i ∈ C.lpos ↔ b.IsPos i
  hasBasedRootDatum : P.HasBasedRootDatum C.P b
  positiveRoots_eq : P.positiveRoots = C.P.root '' {i | b.IsPos i}

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {J : Type u}
  {C : CellDatum k Hd J (Module.Dual ℤ Λ) (Module.Dual ℤ Λ →+ ℤ)}

/-- The bundle of a local system has the degrees `x`, a character of the torus of the dual group. -/
def HasType (b : C.P.Base) (A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k))))
    (x : Λ) : Prop :=
  ∃ (T : SchemeTorsor (hopfGroup k Hd) (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
    (_ : A.toBunPoint ⟶ ⟨.of k k, T⟩), IsDegree b T (Module.Dual.eval ℤ Λ x).toAddMonoidHom

end SatakeTheory.MainEquivalence

end
