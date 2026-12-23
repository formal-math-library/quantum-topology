import Canon.MatrixFactorization.Equivariant.RegularMapsRep
import Canon.MatrixFactorization.Equivariant.Sections
import Canon.OblomkovRozansky.BorelProduct
import Canon.OblomkovRozansky.FreeHilbertHomotopy

/-!
# The complex of a strictly equivariant factorization

Let a space lie over the triples `(X, Y, v)`.  The regular maps from it to a factorization of zero
are a complex of modules over the functions of the triples.  If the differential commutes with the
Borel subgroup `B`, these modules are equivariant.

## Main definitions

* `FurtherTheory.pushedComplex π P`: the complex of a factorization on a space over the triples.
* `FurtherTheory.sectionsComplex P`: the complex of a factorization on the triples.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)

namespace OblomkovRozansky

/-- The equivariant regular maps from a space to the triples `(X, Y, v)`. -/
abbrev TripleMap {n : ℕ} (S : BorelSpace Unit unitFunctions n 1) : Type :=
  {π : S.Point →[EquivGroup Unit n 1] FreeTriple n //
    ∀ a ∈ FreeTriple.functions n, (fun z => a (π z)) ∈ S.ring}

end OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

variable (n) in
/-- The triples over themselves. -/
abbrev identityMap : TripleMap (freeTripleSpace n) :=
  ⟨MulActionHom.id _, fun _ ha => ha⟩

/-! ### Spaces over the triples -/

section Push

variable {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S)

/-- The functions of the triples, as functions on the space. -/
def tripleFunctions : functions n →+* S.ring where
  toFun f := ⟨fun z => f.1 (π.1 z), π.2 f.1 f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The functions of the triples act on maps through `π`. -/
abbrev tripleModule (W : Type) [AddCommGroup W] [Module ℂ W] :
    Module (functions n) (S.regularModule W) :=
  Module.compHom _ (tripleFunctions π)

/-- The push-forward to the triples of a strictly equivariant factorization of zero: its regular
sections. -/
def pushedComplex (P : MixedFactorization S fun _ => 0)
    (hs : IsStrict P.rep P.rep 1 P.diff) : PeriodicComplex n :=
  letI := tripleModule π P.carrier
  letI := (tripleModule π P.carrier).toSMul
  { carrier := S.regularModule P.carrier
    complexModule := Submodule.module' _
    scalarTower := ⟨fun c f m => Subtype.ext (funext fun z => smul_assoc c (f.1 (π.1 z)) (m.1 z))⟩
    rep := regularMapsRep S P.rep
    rational := isRationalRep_regularMapsRep S P.rational
    rep_smul := fun h f m => Subtype.ext (funext fun z => by
      show P.rep h (f.1 (π.1 (h⁻¹ • z)) • m.1 (h⁻¹ • z)) =
        f.1 (h⁻¹ • π.1 z) • P.rep h (m.1 (h⁻¹ • z))
      rw [map_smul, map_smul])
    sign :=
      { toFun := fun m => ⟨fun z => P.sign (m.1 z),
          apply_mem_regularMaps (fun _ => const_mem_regularMaps _) m.2⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add P.sign _ _)
        map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul P.sign _ _) }
    sign_sign := fun _ => Subtype.ext (funext fun _ => P.sign_sign _)
    sign_rep := fun h _ => Subtype.ext (funext fun _ => P.sign_rep h _)
    differential :=
      { toFun := fun m => ⟨fun z => P.diff ∅ z (m.1 z),
          apply_mem_regularMaps (P.homogeneous.regular ∅) m.2⟩
        map_add' := fun _ _ => Subtype.ext (funext fun z => map_add (P.diff ∅ z) _ _)
        map_smul' := fun _ _ => Subtype.ext (funext fun z => map_smul (P.diff ∅ z) _ _) }
    differential_differential := fun m => Subtype.ext (funext fun z =>
      (diff_diff_empty P m.2 z).trans (zero_smul ℂ _))
    sign_differential := fun m => Subtype.ext (funext fun z => sign_diff_empty P z (m.1 z))
    differential_rep := fun h m => Subtype.ext (funext fun z =>
      (hs.apply_rep h z (m.1 (h⁻¹ • z))).trans (congrArg (· • _) (zpow_one _))) }

end Push

/-! ### The triples -/

instance instModuleRegularMaps (W : Type) [AddCommGroup W] [Module ℂ W] :
    Module (functions n) ((freeTripleSpace n).regularModule W) :=
  inferInstanceAs (Module (freeTripleSpace n).ring _)

instance instIsScalarTowerRegularMaps (W : Type) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℂ (functions n) ((freeTripleSpace n).regularModule W) :=
  inferInstanceAs (IsScalarTower ℂ (freeTripleSpace n).ring _)

/-- The complex of the regular maps to a strictly equivariant factorization of zero. -/
def sectionsComplex (P : MixedFactorization (freeTripleSpace n) fun _ => 0)
    (hP : IsStrict P.rep P.rep 1 P.diff) : PeriodicComplex n where
  carrier := (freeTripleSpace n).regularModule P.carrier
  complexModule := Submodule.module' _
  rep := regularMapsRep (freeTripleSpace n) P.rep
  rational := isRationalRep_regularMapsRep (freeTripleSpace n) P.rational
  rep_smul h _ _ := Subtype.ext (funext fun _ => map_smul (P.rep h) _ _)
  sign := pointwise (S := freeTripleSpace n) (fun _ => P.sign) fun _ => const_mem_regularMaps _
  sign_sign _ := Subtype.ext (funext fun _ => P.sign_sign _)
  sign_rep h _ := Subtype.ext (funext fun _ => P.sign_rep h _)
  differential := pointwise (P.diff ∅) (P.homogeneous.regular ∅)
  differential_differential m := Subtype.ext (funext fun z =>
    (diff_diff_empty P m.2 z).trans (zero_smul ℂ _))
  sign_differential m := Subtype.ext (funext fun z => sign_diff_empty P z (m.1 z))
  differential_rep h m := Subtype.ext (funext fun z =>
    (hP.apply_rep h z (m.1 (h⁻¹ • z))).trans (congrArg (· • _) (zpow_one _)))

end FurtherTheory
