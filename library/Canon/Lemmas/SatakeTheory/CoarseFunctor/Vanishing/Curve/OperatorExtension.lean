import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.AffineSupport
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.SectionResolution

/-!
# Differential operators extended from an affine open

Let `W` be an affine open of a smooth separated scheme. Maps from the operators on `W`, extended to
the scheme, to a D-module extended from a smaller affine open `W'` are given by the sections of this
D-module over `W'`: an operator acts on the section. So operators on `W'` act from the right.

* `SatakeTheory.CoarseFunctor.extendOperators`: the operators on `W` as a D-module on the scheme.
* `SatakeTheory.CoarseFunctor.timesSectionHom`, `SatakeTheory.CoarseFunctor.timesOperator`: the maps.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Sheaves

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {W W' W'' : Opens X} {M : SheafOfModules.{u} R}

/-- Restrictions of sections of the sheaf of rings compose. -/
theorem ringRes_ringRes {U V T : Opens X} (h : V ≤ U) (h' : T ≤ V) (r : R.obj.obj (op U)) :
    ringRes R h' (ringRes R h r) = ringRes R (h'.trans h) r :=
  congr($(R.obj.map_comp (homOfLE h).op (homOfLE h').op).hom r).symm

/-- Sections of the sheaf of rings over an open times a section of a module over a smaller one. -/
def timesSection (h : W' ≤ W) (m : M.val.obj (op W')) (V : Opens X) :
    R.obj.obj (op (W ⊓ V)) →+ M.val.obj (op (W' ⊓ V)) :=
  ((smulAddHom _ _).flip (resHom M (inf_le_left : W' ⊓ V ≤ W') m)).comp
    (ringRes R (inf_le_inf_right V h)).toAddMonoidHom

variable (h : W' ≤ W) (m : M.val.obj (op W')) {V : Opens X}

theorem timesSection_apply (r : R.obj.obj (op (W ⊓ V))) :
    timesSection h m V r = ringRes R (inf_le_inf_right V h) r •
      resHom M (inf_le_left : W' ⊓ V ≤ W') m :=
  rfl

theorem timesSection_ringRes {V' : Opens X} (h' : V' ≤ V) (r : R.obj.obj (op (W ⊓ V))) :
    timesSection h m V' (ringRes R (inf_le_inf_left W h') r) =
      resHom M (inf_le_inf_left W' h') (timesSection h m V r) := by
  rw [timesSection_apply, timesSection_apply, resHom_smul, resHom_resHom, ringRes_ringRes]
  exact congrArg (· • _) (ringRes_ringRes _ _ r).symm

theorem timesSection_mul (r : R.obj.obj (op V)) (s : R.obj.obj (op (W ⊓ V))) :
    timesSection h m V (ringRes R (inf_le_right : W ⊓ V ≤ V) r * s) =
      ringRes R (inf_le_right : W' ⊓ V ≤ V) r • timesSection h m V s := by
  rw [timesSection_apply, timesSection_apply, map_mul, mul_smul, ringRes_ringRes]

/-- The map of extensions that multiplies sections of the sheaf of rings by a section of a module
over a smaller open. -/
def extendSection :
    (extendFromOpen W R).obj (SheafOfModules.unit R) ⟶ (extendFromOpen W' R).obj M :=
  homOfApp (M := (extendFromOpen W R).obj (SheafOfModules.unit R))
    (N := (extendFromOpen W' R).obj M) (timesSection h m)
    (fun h' r ↦ timesSection_ringRes h m h' r) fun _ r s ↦ timesSection_mul h m r s

/-- Maps out of the extension of the sheaf of rings agree if they agree on all sections. -/
theorem extendUnit_hom_ext {N : SheafOfModules.{u} R}
    {φ ψ : (extendFromOpen W R).obj (SheafOfModules.unit R) ⟶ N}
    (e : ∀ (V : Opens X) (r : R.obj.obj (op (W ⊓ V))), φ.val.app (op V) r = ψ.val.app (op V) r) :
    φ = ψ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext
    (LinearMap.ext fun r ↦ e V.unop r))

theorem extendSection_comp (h' : W'' ≤ W') (P : R.obj.obj (op W')) (m : M.val.obj (op W'')) :
    extendSection (M := SheafOfModules.unit R) h P ≫ extendSection h' m =
      extendSection (h'.trans h) (ringRes R h' P • m) :=
  extendUnit_hom_ext fun V r ↦ by
    change timesSection h' m V (timesSection (M := SheafOfModules.unit R) h P V r) =
      timesSection (h'.trans h) (ringRes R h' P • m) V r
    have e : timesSection (M := SheafOfModules.unit R) h P V r =
      ringRes R (inf_le_inf_right V h) r * ringRes R (inf_le_left : W' ⊓ V ≤ W') P := rfl
    rw [e, timesSection_apply, timesSection_apply, resHom_smul, map_mul, mul_smul, ringRes_ringRes]
    refine congrArg (_ • ·) (congrArg (· • _) ?_)
    exact (ringRes_ringRes _ _ P).trans (ringRes_ringRes _ _ P).symm

theorem extendSection_add (m' : M.val.obj (op W')) :
    extendSection h (m + m') = extendSection h m + extendSection h m' :=
  extendUnit_hom_ext fun V r ↦ by
    change timesSection h (m + m') V r = timesSection h m V r + timesSection h m' V r
    rw [timesSection_apply, timesSection_apply, timesSection_apply, map_add, smul_add]

variable (R W) in
theorem extendSection_one :
    extendSection (M := SheafOfModules.unit R) (le_refl W) (1 : R.obj.obj (op W)) = 𝟙 _ :=
  extendUnit_hom_ext fun V r ↦ by
    change ringRes R (le_refl (W ⊓ V)) r * ringRes R (inf_le_left : W ⊓ V ≤ W) 1 = r
    rw [map_one, mul_one, ringRes_self]

end Sheaves

section DModules

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W W' W'' : X.left.Opens}

variable (W) in
/-- The differential operators on an open. -/
abbrev OperatorsOn : Type u :=
  (differentialOperatorSheaf X).obj.obj (op W)

/-- Restriction of differential operators. -/
abbrev resOperators (h : W' ≤ W) : OperatorsOn W →+* OperatorsOn W' :=
  ringRes (differentialOperatorSheaf X) h

variable (X) in
/-- The sheaf of differential operators as a D-module. -/
def operatorModule : DModule X :=
  ⟨SheafOfModules.unit _, isQuasicoherentDModule_unit⟩

omit [CharZero k] [Smooth X.hom] in
/-- The extension of D-modules from an affine open. -/
def extendAffine (hW : IsAffineOpen W) : DModule X ⥤ DModule X :=
  (isQuasicoherentDModule X).lift ((isQuasicoherentDModule X).ι ⋙ extendFromOpen W _)
    fun M ↦ isQuasicoherentDModule_extendFromOpen hW M.property

/-- The operators on an affine open, as a D-module on the scheme. -/
def extendOperators (hW : IsAffineOpen W) : DModule X :=
  (extendAffine hW).obj (operatorModule X)

variable (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (hW'' : IsAffineOpen W'') (h : W' ≤ W)
  (h' : W'' ≤ W') {M N : DModule X}

/-- The map out of the operators on an affine open given by a section of a D-module over a smaller
one. -/
def timesSectionHom (m : M.obj.val.obj (op W')) :
    extendOperators hW ⟶ (extendAffine hW').obj M :=
  ObjectProperty.homMk (extendSection h m)

/-- Multiplication of operators by an operator on a smaller open from the right. -/
def timesOperator (P : OperatorsOn W') : extendOperators hW ⟶ extendOperators hW' :=
  timesSectionHom hW hW' h (M := operatorModule X) P

theorem timesOperator_comp_timesSectionHom (P : OperatorsOn W') (m : M.obj.val.obj (op W'')) :
    timesOperator hW hW' h P ≫ timesSectionHom hW' hW'' h' m =
      timesSectionHom hW hW'' (h'.trans h) (resOperators h' P • m) :=
  ObjectProperty.hom_ext _ (extendSection_comp h h' P m)

theorem timesOperator_comp (P : OperatorsOn W') (Q : OperatorsOn W'') :
    timesOperator hW hW' h P ≫ timesOperator hW' hW'' h' Q =
      timesOperator hW hW'' (h'.trans h) (resOperators h' P * Q) :=
  timesOperator_comp_timesSectionHom hW hW' hW'' h h' (M := operatorModule X) P Q

theorem timesOperator_one : timesOperator hW hW le_rfl (1 : OperatorsOn W) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (extendSection_one _ W)

theorem timesOperator_add (P Q : OperatorsOn W') :
    timesOperator hW hW' h (P + Q) = timesOperator hW hW' h P + timesOperator hW hW' h Q :=
  ObjectProperty.hom_ext _
    (extendSection_add (M := SheafOfModules.unit (differentialOperatorSheaf X)) h P Q)

end DModules

end SatakeTheory.CoarseFunctor
