import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.Induction
import Canon.Lemmas.SatakeTheory.RankOne.ScalarLocalisation

/-!
# Induction of quasi-coherent modules on affine opens

On a smooth scheme in characteristic zero the operators on a basic open `D(g)` of an affine open
are those on the affine open with `g` inverted on the left. For a quasi-coherent module `M` the
presheaf `D_X ⊗ M` therefore localizes on affine opens: its associated sheaf, the induced
D-module, has the same sections there and is quasi-coherent.

## Main results

* `ClassicalLanglands.bijective_inductionSection`: sections of the induced module on affine opens.
* `ClassicalLanglands.isQuasicoherentDModule_induceAction`: induction keeps quasi-coherence.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable (M : X.left.Modules) {U V : X.left.Opens}

/-- Sections of the presheaf `D_X ⊗ M`. -/
abbrev InductionSections (U : X.left.Opens) : Type u :=
  SatakeTheory.RankOne.ScalarPairs (structureToDifferentialOperatorSheaf X) M U

/-- An open as a neighbourhood of itself. -/
abbrev idNhds (U : X.left.Opens) : RelativeBimodule.Nhds (𝟙 X.left.toTopCat) U :=
  ⟨U, le_rfl⟩

/-- Sections of `D_X ⊗ M` as a module over the functions, from the left. -/
@[implicit_reducible]
def inductionSectionsModule (U : X.left.Opens) : Module Γ(X.left, U) (InductionSections M U) :=
  SatakeTheory.RankOne.scalarPairsModule (structureToDifferentialOperatorSheaf X) M U

attribute [local instance] inductionSectionsModule

/-- An operator tensor a section over the same open. -/
def inductionTmul (P : differentialOperatorsOn X U) : Γ(M, U) →+ InductionSections M U :=
  SatakeTheory.RankOne.scalarTmul (structureToDifferentialOperatorSheaf X) M P

/-- The pairing is additive in the operator. -/
theorem inductionTmul_add (P Q : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionTmul M (P + Q) m = inductionTmul M P m + inductionTmul M Q m :=
  SatakeTheory.RankOne.scalarTmul_add (structureToDifferentialOperatorSheaf X) M P Q m

/-- Functions act on the left factor. -/
theorem smul_inductionTmul (r : Γ(X.left, U)) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    r • inductionTmul M P m = inductionTmul M (mulOn X U r * P) m :=
  SatakeTheory.RankOne.smul_scalarTmul (structureToDifferentialOperatorSheaf X) M r P m

/-- The pairing is balanced. -/
theorem inductionTmul_mul (r : Γ(X.left, U)) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    inductionTmul M (P * mulOn X U r) m = inductionTmul M P (r • m) :=
  SatakeTheory.RankOne.scalarTmul_mul (structureToDifferentialOperatorSheaf X) M r P m

/-- Restriction of sections of `D_X ⊗ M`. -/
def resInduction (h : V ≤ U) : InductionSections M U →+ InductionSections M V :=
  SatakeTheory.RankOne.resPairs (structureToDifferentialOperatorSheaf X) M h

/-- Restriction of a pair. -/
theorem resInduction_tmul (h : V ≤ U) (P : differentialOperatorsOn X U) (m : Γ(M, U)) :
    resInduction M h (inductionTmul M P m) =
      inductionTmul M (restrictOperators X h P) (M.res h m) :=
  SatakeTheory.RankOne.resPairs_tmul (structureToDifferentialOperatorSheaf X) M h P m

/-- Additive maps out of `D_X ⊗ M` over an open agree if they agree on pairs. -/
theorem induction_ext {G : Type*} [AddCommGroup G] {φ ψ : InductionSections M U →+ G}
    (h : ∀ P m, φ (inductionTmul M P m) = ψ (inductionTmul M P m)) : φ = ψ :=
  SatakeTheory.RankOne.scalarPairs_ext (structureToDifferentialOperatorSheaf X) M h

/-- The map from `D(U) ⊗ M(U)` to the sections of the induced module. -/
def inductionSection (U : X.left.Opens) :
    InductionSections M U →+ ((induceAction X).obj M).val.obj (op U) :=
  SatakeTheory.RankOne.pairsSection (structureToDifferentialOperatorSheaf X) M U

/-- The map to sections of the induced module is linear over the functions. -/
theorem inductionSection_smul (r : Γ(X.left, U)) (x : InductionSections M U) :
    inductionSection M U (r • x) =
      HSMul.hSMul (β := Γ((forgetAction X).obj ((induceAction X).obj M), U)) r
        (inductionSection M U x) :=
  SatakeTheory.RankOne.pairsSection_smul (structureToDifferentialOperatorSheaf X) M r x

/-- The map to sections of the induced module commutes with restriction. -/
theorem res_inductionSection (h : V ≤ U) (x : InductionSections M U) :
    ((forgetAction X).obj ((induceAction X).obj M)).res h (inductionSection M U x) =
      inductionSection M V (resInduction M h x) :=
  SatakeTheory.RankOne.res_pairsSection (structureToDifferentialOperatorSheaf X) M h x

variable [CharZero k] [Smooth X.hom] [M.IsQuasicoherent]

/-- On an affine open the sections of the induced module of a quasi-coherent module are
`D(U) ⊗ M(U)`. -/
theorem bijective_inductionSection (hU : IsAffineOpen U) :
    Function.Bijective (inductionSection M U) :=
  SatakeTheory.RankOne.bijective_pairsSection (structureToDifferentialOperatorSheaf X) M
    isQuasicoherentDModule_unit hU

/-- Induction of a quasi-coherent module is a quasi-coherent D-module. -/
theorem isQuasicoherentDModule_induceAction :
    isQuasicoherentDModule X ((induceAction X).obj M) :=
  SatakeTheory.RankOne.isQuasicoherent_scalarExtension (structureToDifferentialOperatorSheaf X) M
    isQuasicoherentDModule_unit

end SatakeTheory.RankOne.ClassicalLanglands

end
