import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Category
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Weight
import Canon.Lemmas.FurtherNotions.CautisKamnitzer.GradedSystems
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.MemberSections

/-!
# The graded modules of an equivariant sheaf

The sections of an equivariant quasi-coherent sheaf on the scheme of a stable affine cover are
graded modules over the functions on the members.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.toGradedSections`: these modules, as a functor, with the instances
  of `Functor.Full` and `Functor.Faithful`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules GradedRingDiagram
open ComplementaryLemmas MatrixFactorization

noncomputable section

namespace FurtherTheory.EquivariantSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

instance (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    SheafOfModules.IsQuasicoherent (R := (coverScheme X).ringCatSheaf) E.sheaf :=
  E.quasicoherent

/-- The sections of an equivariant sheaf over the members, graded by the weights. -/
def gradedSections (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    GradedSystem X where
  sec := MemberSections E.sheaf
  part U d := weightVectors (memberRep U E.equivariance) (powerCharacter d)
  isInternal U := isInternal_weightVectors (memberRep_mem_regularMaps U E.equivariance)
  smul_mem {U i j f m} hf hm t := by
    rw [memberRep_smul, translateFunction_of_mem_piece _ hf, hm t, smul_assoc, smul_comm f,
      smul_smul]
    refine congrArg (· • f • m) ?_
    rw [powerCharacter_apply, powerCharacter_apply, inv_zpow', neg_neg, ← Units.val_mul, ← zpow_add]
  res h := MemberSections.restrict E.sheaf h
  res_mem {U V} h d m hm t := by
    rw [← restrict_memberRep, hm t, ← algebraMap_smul (X.ring U), map_smulₛₗ,
      ← algebraMap_smul (X.ring V) (powerCharacter d t)]
    exact congrArg (· • MemberSections.restrict E.sheaf h m) ((X.res h).commutes _)
  res_self m := res_self m
  res_trans h h' m := res_res _ _ _

variable {E F G : EquivariantQcSheaf multiplicativeGroup (overScheme X)}

/-- A map of sheaves on the sections over a member. -/
def memberMap (f : E.sheaf ⟶ F.sheaf) (U : P) :
    MemberSections E.sheaf U →ₗ[X.ring U] MemberSections F.sheaf U where
  toFun m := f.app (member X U) (show Γ(E.sheaf, member X U) from m)
  map_add' := map_add (f.app (member X U)).hom
  map_smul' a := f.app_smul (FurtherNotions.EquivariantSheaf.memberFunction X U a)

/-- **The equivariant maps** are those that commute with the action on the sections over the
members. -/
theorem comm_iff_memberRep {f : E.sheaf ⟶ F.sheaf} :
    E.equivariance.iso.hom ≫
        (Scheme.Modules.pullback (snd multiplicativeGroup (overScheme X)).left).map f =
      (Scheme.Modules.pullback (γ[multiplicativeGroup, overScheme X] :
        multiplicativeGroup ⊗ overScheme X ⟶ _).left).map f ≫ F.equivariance.iso.hom ↔
    ∀ U t m, memberMap f U (memberRep U E.equivariance t m) =
      memberRep U F.equivariance t (memberMap f U m) := by
  let (U : P) : Module ℂ Γ(F.sheaf, member X U) :=
    inferInstanceAs (Module ℂ (MemberSections F.sheaf U))
  have h := comp_map_eq_iff_actionAtPoint groupFunctionEquiv groupFunctionEquiv_apply
    (isAffineOpen_member X) exists_mem_member (isStableOpen_member X)
    (fun U c m => MemberSections.complex_smul_eq (E := F.sheaf) (U := U) c m)
    (φ := E.equivariance.iso.hom) (ψ := F.equivariance.iso.hom) (f := f) (χ := 1)
  rw [map_one] at h
  refine (iff_of_eq (congrArg (_ = _ ≫ ·) (Category.comp_id _).symm)).trans (h.trans ?_)
  refine forall_congr' fun U => (Equiv.inv ℂˣ).forall_congr fun t => forall_congr' fun m =>
    iff_of_eq (congrArg₂ (· = ·) ?_ ?_)
  · rw [memberRep_apply, Equiv.inv_apply, inv_inv]
    rfl
  · rw [memberRep_apply, Equiv.inv_apply, inv_inv]
    exact (congrArg (· • _) (map_one _)).trans (one_smul _ _)

/-- The graded modules of sections of equivariant sheaves, as a functor. -/
def toGradedSections :
    EquivariantQcSheaf multiplicativeGroup (overScheme X) ⥤ GradedSystem X where
  obj := gradedSections
  map f := ⟨memberMap f.hom, fun {U d m} hm => map_mem_weightVectors
    ((memberMap f.hom U).restrictScalars ℂ) (comm_iff_memberRep.1 f.comm U) hm,
    fun h m => QuasicoherentCharts.app_res f.hom (member_anti X h) m⟩

instance : (toGradedSections (X := X)).Faithful where
  map_injective {_ _ _ _} h := EquivariantQcSheaf.Hom.ext <|
    QuasicoherentCharts.hom_ext_of_app (isAffineOpen_member X) exists_mem_member fun U m =>
      congr(($h).app U m)

/-- Members meet in members. -/
theorem exists_member_inf_le (U V : P) :
    ∃ W, U ≤ W ∧ V ≤ W ∧ member X U ⊓ member X V ≤ member X W := by
  obtain ⟨W, hW⟩ := IsSmoothVariety.exists_isLUB (X := X) U V
  exact ⟨W, hW.1 (Set.mem_insert _ _), hW.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
    (member_inf_member X hW).le⟩

instance : (toGradedSections (X := X)).Full where
  map_surjective {E F} g := by
    obtain ⟨f, hf, -⟩ := QuasicoherentCharts.existsUnique_hom (M := E.sheaf) (N := F.sheaf)
      (V := member X) (φ := fun U => (g.app U).toAddMonoidHom) (isAffineOpen_member X)
      (fun U a m => by
        obtain ⟨b, rfl⟩ := (FurtherNotions.EquivariantSheaf.memberFunction X U).surjective a
        exact (g.app U).map_smul b m) (fun _ _ => member_anti X) exists_member_inf_le
      (fun U V h m => (g.app_res h m).symm) exists_mem_member
    have hf' (U : P) : memberMap f U = g.app U := LinearMap.ext fun m => hf U m
    refine ⟨⟨f, comm_iff_memberRep.2 fun U t m => ?_⟩, GradedSystem.Hom.ext (funext hf')⟩
    rw [hf']
    exact map_apply_of_mem_weightVectors (memberRep_mem_regularMaps U E.equivariance)
      (L := (g.app U).restrictScalars ℂ) (fun _ _ hv => g.app_mem hv) t m

end FurtherTheory.EquivariantSheaf
