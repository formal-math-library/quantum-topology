import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.PointRepresentation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Structure
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.StableMembers
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.Weights

/-!
# The sections of an equivariant sheaf over the members of a stable cover

The non-zero numbers act algebraically on the sections over the members, compatibly with the action
on functions and with restriction.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.MemberSections`: the sections over a member.
* `FurtherTheory.EquivariantSheaf.memberRep`: the action.
* `FurtherTheory.EquivariantSheaf.memberRep_mem_regularMaps`, `memberRep_smul`,
  `restrict_memberRep`: its properties.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules GradedRingDiagram
open ComplementaryLemmas MatrixFactorization
open FurtherNotions.EquivariantSheaf (memberFunction sectionsHom_memberFunction map_memberFunction)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]
  (E F : (coverScheme X).Modules) (U : P)

/-- The constant functions on an affine scheme. -/
theorem constants_spec (A : Type) [CommRing A] [Algebra ℂ A] (c : ℂ) :
    (Scheme.ΓSpecIso (.of A)).hom
      (constants (X := (Spec (.of A)).asOver (Spec (.of ℂ))) ⊤ c) = algebraMap ℂ A c := by
  let f : Spec (.of A) ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  have h : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom =
      CommRingCat.ofHom (algebraMap ℂ A) := by
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h c)
  exact congrArg (fun g => (Scheme.ΓSpecIso (.of A)).hom.hom
    (g.hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c))) (Scheme.Hom.app_eq_appLE f (U := ⊤)).symm

/-- The constant functions on a member. -/
theorem memberFunction_constants (c : ℂ) : memberFunction X U (algebraMap ℂ (X.ring U) c) =
    constants (X := overScheme X) (member X U) c := by
  refine (memberFunction X U).symm.injective ?_
  rw [RingEquiv.symm_apply_apply, ← constants_spec]
  exact congrArg (Scheme.ΓSpecIso (.of (X.ring U))).hom.hom
    (appLE_constants (memberOver X U) (top_le_preimage_member X U) c).symm

/-- The sections over a member. -/
def MemberSections : Type :=
  Γ(E, member X U)

namespace MemberSections

variable {E F U}

instance : AddCommGroup (MemberSections E U) :=
  inferInstanceAs (AddCommGroup Γ(E, member X U))

instance : Module (X.ring U) (MemberSections E U) :=
  Module.compHom Γ(E, member X U) (memberFunction X U).toRingHom

instance : Module ℂ (MemberSections E U) :=
  Module.compHom _ (algebraMap ℂ (X.ring U))

instance : IsScalarTower ℂ (X.ring U) (MemberSections E U) where
  smul_assoc c a m := by
    rw [Algebra.smul_def, mul_smul]
    rfl

/-- The action of the numbers in terms of the constant functions. -/
theorem complex_smul_eq (c : ℂ) (m : MemberSections E U) : c • m = (show MemberSections E U from
    constants (X := overScheme X) (member X U) c • (show Γ(E, member X U) from m)) := by
  rw [← memberFunction_constants]
  rfl

variable (E) in
/-- The restriction of sections to a smaller member. -/
def restrict {U V : P} (h : U ≤ V) :
    MemberSections E U →ₛₗ[(X.res h).toRingHom] MemberSections E V where
  toFun m := E.res (member_anti X h) m
  map_add' := res_add _
  map_smul' a m := (QuasicoherentCharts.res_smul' (member_anti X h) (memberFunction X U a)
    (show Γ(E, member X U) from m)).trans
      (congrArg (· • (show Γ(E, member X V) from _)) (map_memberFunction h a))

end MemberSections

/-! ### The representation -/

/-- The points of the multiplicative group separate its functions. -/
theorem eq_zero_of_point (f : Γ(multiplicativeGroup.left, ⊤))
    (hf : ∀ t : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ multiplicativeGroup, t.left.appTop f = 0) :
    f = 0 := by
  refine groupFunctionEquiv.injective (Subtype.ext (funext fun t => ?_))
  rw [groupFunctionEquiv_apply, map_zero]
  exact (congrArg (Scheme.ΓSpecIso (.of ℂ)).hom.hom (hf _)).trans (map_zero _)

/-- The members cover the scheme. -/
theorem exists_mem_member (x : coverScheme X) : ∃ U, x ∈ member X U :=
  TopologicalSpace.Opens.mem_iSup.1 ((iSup_member X).ge trivial)

variable {E} [hE : E.IsQuasicoherent]
  (φ : SheafEquivariance multiplicativeGroup (overScheme X) E)

/-- The points of the group act on the sections over a member. -/
theorem exists_memberRep : ∃ ρ : Representation ℂ ℂˣ (MemberSections E U), ∀ t m,
    ρ t m = actionAtPoint φ.iso.hom (isStableOpen_member X U) (numberPoint _ t⁻¹) m :=
  letI : Module ℂ Γ(E, member X U) := inferInstanceAs (Module ℂ (MemberSections E U))
  ⟨pointRep (pt := fun t => numberPoint _ t⁻¹) φ.iso.hom (isStableOpen_member X U)
    (MemberSections.complex_smul_eq (E := E)) (by rw [inv_one, map_one])
    (fun s t => by rw [mul_inv_rev, map_mul])
    (DFunLike.congr_fun (actionAtPoint_one_eq_id φ.iso_unit (isStableOpen_member X U)))
    ((iso_cocycle_iff isField_sections eq_zero_of_point (isStableOpen_member X)
      (isAffineOpen_member X) exists_mem_member φ.iso).1 φ.iso_cocycle U), fun _ _ => rfl⟩

/-- The action of the numbers on the sections over a member: `t m` is `x ↦ t m(t⁻¹ x)`. -/
def memberRep : Representation ℂ ℂˣ (MemberSections E U) :=
  (exists_memberRep U φ).choose

/-- The action of a number is that of the inverse point of the group. -/
theorem memberRep_apply (t : ℂˣ) (m : MemberSections E U) : memberRep U φ t m =
    actionAtPoint φ.iso.hom (isStableOpen_member X U) (numberPoint _ t⁻¹) m :=
  (exists_memberRep U φ).choose_spec t m

/-- The action is algebraic. -/
theorem memberRep_mem_regularMaps (m : MemberSections E U) : (fun t => memberRep U φ t m) ∈
    regularMaps (RegularFunctions.units ℂ).toSubalgebra (MemberSections E U) := by
  let : Module ℂ Γ(E, member X U) := inferInstanceAs (Module ℂ (MemberSections E U))
  have h := actionAtPoint_mem_regularMaps φ.iso.hom (isStableOpen_member X U)
    (MemberSections.complex_smul_eq (E := E)) groupFunctionEquiv groupFunctionEquiv_apply
    (isAffineOpen_member X U) m
  have h' := comp_mem_regularMaps Inv.inv (RegularFunctions.units ℂ).inv_mem h
  simp only [memberRep_apply]
  exact h'

/-- The action on the product of a function and a section. -/
theorem memberRep_smul (t : ℂˣ) (f : X.ring U) (m : MemberSections E U) :
    memberRep U φ t (f • m) = translateFunction X U t⁻¹ f • memberRep U φ t m := by
  rw [memberRep_apply, memberRep_apply]
  exact (actionAtPoint_smul φ.iso.hom (isStableOpen_member X U) (numberPoint _ t⁻¹)
    (memberFunction X U f) m).trans (congrArg (· • (show Γ(E, member X U) from _))
      (appLE_memberFunction t⁻¹ f))

/-- The action commutes with restriction. -/
theorem restrict_memberRep {U V : P} (h : U ≤ V) (t : ℂˣ) (m : MemberSections E U) :
    MemberSections.restrict E h (memberRep U φ t m) =
      memberRep V φ t (MemberSections.restrict E h m) := by
  rw [memberRep_apply, memberRep_apply]
  exact res_actionAtPoint φ.iso.hom (isStableOpen_member X U) (isStableOpen_member X V) _
    (member_anti X h) m

end FurtherTheory.EquivariantSheaf
