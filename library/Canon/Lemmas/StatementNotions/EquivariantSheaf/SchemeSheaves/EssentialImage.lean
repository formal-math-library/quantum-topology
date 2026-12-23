import Canon.Lemmas.FurtherNotions.QuasicoherentCharts.Glue
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.Functor
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.Localization

/-!
# Equivariant sheaves from graded modules

A family of graded modules over the functions on the members of a stable affine cover whose sections
localise comes from an equivariant quasi-coherent sheaf on the glued scheme, unique up to
isomorphism: the sheaf is glued from the modules, and a number `t` acts in degree `d` by `t ^ d`.

## Main results

* `FurtherTheory.EquivariantSheaf.sectionsLocalize_gradedSections`
* `FurtherTheory.EquivariantSheaf.exists_iso_gradedSections`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules GradedRingDiagram
open ComplementaryLemmas MatrixFactorization
open FurtherNotions.EquivariantSheaf (memberFunction map_memberFunction basicOpen_memberFunction)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]

/-- The sections of an equivariant sheaf localise. -/
theorem sectionsLocalize_gradedSections
    (E : EquivariantQcSheaf multiplicativeGroup (overScheme X)) :
    SectionsLocalize (gradedSections E) := by
  refine fun U V h g hg => ⟨fun m => ?_, fun m hm => ?_⟩
  · obtain ⟨n, l, hl⟩ := QuasicoherentCharts.exists_res_eq_fres_pow_smul_of_eq
      (isAffineOpen_member X U) (basicOpen_memberFunction h g hg) (member_anti X h)
      (show Γ(E.sheaf, member X V) from m)
    refine ⟨n, l, hl.trans (congrArg (· • (show Γ(E.sheaf, member X V) from m)) ?_)⟩
    exact (congrArg (· ^ n) (map_memberFunction h g)).trans
      (map_pow (memberFunction X V) (X.res h g) n).symm
  · obtain ⟨n, hn⟩ := QuasicoherentCharts.exists_pow_smul_eq_zero_of_eq
      (isAffineOpen_member X U) (basicOpen_memberFunction h g hg) (member_anti X h)
      (show Γ(E.sheaf, member X U) from m) hm
    exact ⟨n, (congrArg (· • (show Γ(E.sheaf, member X U) from m))
      (map_pow (memberFunction X U) g n)).trans hn⟩

variable {F : GradedSystem X}

/-- A family of graded modules with localising sections comes from a quasi-coherent sheaf. -/
theorem exists_sheaf (hF : SectionsLocalize F) :
    ∃ (E : (coverScheme X).Modules) (_ : E.IsQuasicoherent)
      (e : ∀ U, F.sec U ≃ₗ[X.ring U] MemberSections E U), ∀ {U V : P} (h : U ≤ V) (m : F.sec U),
        MemberSections.restrict E h (e U m) = e V (F.res h m) := by
  let _ (U : P) : Module Γ(coverScheme X, member X U) (F.sec U) :=
    Module.compHom _ (memberFunction X U).symm.toRingHom
  have smul_def (U : P) (a : X.ring U) (m : F.sec U) : memberFunction X U a • m = a • m :=
    congrArg (· • m) ((memberFunction X U).symm_apply_apply a)
  have fres_eq {U V : P} (h : U ≤ V) (a : X.ring U) : (coverScheme X).fres (member_anti X h)
      (memberFunction X U a) = memberFunction X V (X.res h a) := map_memberFunction h a
  choose g hg using fun {U V : P} (h : U ≤ V) => exists_isLocalizationAway X h
  obtain ⟨E, hE, e, he⟩ := QuasicoherentCharts.exists_isQuasicoherent (isAffineOpen_member X)
    (D := F.sec) (fun h => member_anti X h)
    (fun {U V} h => { F.res h with
      map_smul' a m := by
        obtain ⟨b, rfl⟩ := (memberFunction X U).surjective a
        rw [smul_def, fres_eq, smul_def]
        exact (F.res h).map_smulₛₗ b m })
    (fun h h' => F.res_trans h h') (fun {U V} h => memberFunction X U (g h))
    (fun {U V} h => basicOpen_memberFunction h (g h) (hg h)) (fun {U V} h m => by
      obtain ⟨n, l, hl⟩ := (hF h (g h) (hg h)).1 m
      refine ⟨n, l, ?_⟩
      rw [fres_eq h, ← map_pow, smul_def]
      exact hl) (fun {U V} h m hm => by
      obtain ⟨n, hn⟩ := (hF h (g h) (hg h)).2 m hm
      refine ⟨n, ?_⟩
      rw [← map_pow, smul_def, hn]) exists_member_inf_le exists_mem_member
  have hsmul (U : P) (a : X.ring U) (m : F.sec U) : e U (a • m) = memberFunction X U a • e U m := by
    rw [← smul_def]
    exact (e U).map_smul _ _
  exact ⟨E, hE, fun U => { (e U).toAddEquiv with map_smul' := hsmul U }, fun h m => he h m⟩

/-! ### The equivariant structure -/

omit [IsSmoothVariety X] in
/-- The action of a number on the product of a function and a section. -/
theorem gradedRep_smul (U : P) (t : ℂˣ) (f : X.ring U) (m : F.sec U) :
    gradedRep (F.isInternal U) t (f • m) =
      translateFunction X U t⁻¹ f • gradedRep (F.isInternal U) t m := by
  induction f using piece_induction with
  | hadd f g hf hg => simp only [add_smul, map_add, hf, hg]
  | hpiece i f hf =>
    refine LinearMap.congr_fun ((F.isInternal U).linearMap_ext
      (f := gradedRep (F.isInternal U) t ∘ₗ DistribSMul.toLinearMap ℂ (F.sec U) f)
      (g := DistribSMul.toLinearMap ℂ (F.sec U) (translateFunction X U t⁻¹ f) ∘ₗ
        gradedRep (F.isInternal U) t) fun j m hm => ?_) m
    show gradedRep (F.isInternal U) t (f • m) =
      translateFunction X U t⁻¹ f • gradedRep (F.isInternal U) t m
    rw [gradedRep_of_mem _ _ (F.smul_mem hf hm), gradedRep_of_mem _ _ hm,
      translateFunction_of_mem_piece _ hf, smul_assoc, smul_comm f, smul_smul]
    refine congrArg (· • f • m) ?_
    rw [powerCharacter_apply, powerCharacter_apply, inv_zpow', neg_neg, ← Units.val_mul, ← zpow_add]

omit [IsSmoothVariety X] in
/-- The action of a number commutes with restriction. -/
theorem res_gradedRep {U V : P} (h : U ≤ V) (t : ℂˣ) (m : F.sec U) :
    F.res h (gradedRep (F.isInternal U) t m) = gradedRep (F.isInternal V) t (F.res h m) := by
  let r : F.sec U →ₗ[ℂ] F.sec V :=
    { toFun := F.res h
      map_add' := map_add _
      map_smul' := F.res_smul h }
  refine LinearMap.congr_fun ((F.isInternal U).linearMap_ext
    (f := r ∘ₗ gradedRep (F.isInternal U) t) (g := gradedRep (F.isInternal V) t ∘ₗ r)
    fun d m hm => ?_) m
  show F.res h (gradedRep (F.isInternal U) t m) = gradedRep (F.isInternal V) t (F.res h m)
  rw [gradedRep_of_mem _ _ hm, gradedRep_of_mem _ _ (F.res_mem h hm), F.res_smul]

variable {E : (coverScheme X).Modules} [hE : E.IsQuasicoherent]
  (e : ∀ U, F.sec U ≃ₗ[X.ring U] MemberSections E U)

/-- The action of the numbers carried over to the sections of the sheaf. -/
def carriedRep (U : P) : Representation ℂ ℂˣ (MemberSections E U) :=
  (((e U).restrictScalars ℂ).conjAlgEquiv ℂ).toMonoidHom.comp (gradedRep (F.isInternal U))

omit hE in
/-- It is the action on the graded module. -/
theorem carriedRep_apply (U : P) (t : ℂˣ) (m : F.sec U) :
    carriedRep e U t (e U m) = e U (gradedRep (F.isInternal U) t m) :=
  congrArg (fun m => e U (gradedRep (F.isInternal U) t m)) ((e U).symm_apply_apply m)

omit hE in
/-- The carried action on the product of a function and a section. -/
theorem carriedRep_smul (U : P) (t : ℂˣ) (f : X.ring U) (m : MemberSections E U) :
    carriedRep e U t (f • m) = translateFunction X U t⁻¹ f • carriedRep e U t m := by
  obtain ⟨m, rfl⟩ := (e U).surjective m
  rw [← (e U).map_smul, carriedRep_apply, carriedRep_apply, gradedRep_smul, (e U).map_smul]

/-- **The equivariant structure of a family of graded modules** on the sheaf that it gives. -/
theorem exists_equivariance (he : ∀ {U V : P} (h : U ≤ V) (m : F.sec U),
    MemberSections.restrict E h (e U m) = e V (F.res h m)) :
    ∃ φ : SheafEquivariance multiplicativeGroup (overScheme X) E, ∀ U t (m : F.sec U),
      memberRep U φ t (e U m) = e U (gradedRep (F.isInternal U) t m) := by
  have hρ (U : P) (m : MemberSections E U) : (fun t => carriedRep e U t m) ∈
      regularMaps (RegularFunctions.units ℂ).toSubalgebra (MemberSections E U) :=
    linearMap_comp_mem_regularMaps ((e U).restrictScalars ℂ).toLinearMap
      (gradedRep_mem_regularMaps (F.isInternal U) ((e U).symm m))
  obtain ⟨φ, hφ⟩ := exists_sheafEquivariance (X := overScheme X) E numberPoint_surjective
    groupFunctionEquiv groupFunctionEquiv_apply (V := member X) (isAffineOpen_member X)
    exists_mem_member (fun h => member_anti X h) exists_member_inf_le (isStableOpen_member X)
    (hE := hE) (hM := fun U => (inferInstance : Module ℂ (MemberSections E U)))
    (fun U c m => MemberSections.complex_smul_eq (E := E) (U := U) c m) (ρ := carriedRep e) hρ
    (fun U m => comp_mem_regularMaps Inv.inv (RegularFunctions.units ℂ).inv_mem (hρ U m))
    (fun U t a m => by
      obtain ⟨b, rfl⟩ := (memberFunction X U).surjective a
      refine (carriedRep_smul e U t⁻¹ b m).trans ?_
      rw [inv_inv]
      exact congrArg (· • (show Γ(E, member X U) from carriedRep e U t⁻¹ m))
        (appLE_memberFunction t b).symm)
    (fun {U V} h t m => by
      obtain ⟨m, rfl⟩ := (e U).surjective m
      refine Eq.trans ?_ (congrArg (MemberSections.restrict E h) (carriedRep_apply e U t m).symm)
      refine (congrArg (carriedRep e V t) (he h m)).trans ?_
      rw [carriedRep_apply, he, res_gradedRep])
  refine ⟨φ, fun U t m => ?_⟩
  rw [memberRep_apply]
  refine (hφ U t⁻¹ _).trans ?_
  rw [inv_inv]
  exact carriedRep_apply e U t m

/-- **Every family of graded modules with localising sections comes from an equivariant sheaf.** -/
theorem exists_iso_gradedSections (hF : SectionsLocalize F) :
    ∃ E : EquivariantQcSheaf multiplicativeGroup (overScheme X),
      Nonempty (gradedSections E ≅ F) := by
  obtain ⟨E, hE, e, he⟩ := exists_sheaf hF
  obtain ⟨φ, hφ⟩ := exists_equivariance e he
  have hmem (U : P) (d : ℤ) (m : F.sec U) :
      e U m ∈ weightVectors (memberRep U φ) (powerCharacter d) ↔ m ∈ F.part U d := by
    rw [← weightVectors_gradedRep (F.isInternal U) d]
    refine forall_congr' fun t => ?_
    have hs : e U (powerCharacter d t • m) = powerCharacter d t • e U m :=
      ((e U).restrictScalars ℂ).map_smul _ m
    rw [hφ, ← hs]
    exact (e U).injective.eq_iff
  exact ⟨⟨E, hE, φ⟩, ⟨
    { hom := ⟨fun U => (e U).symm.toLinearMap, fun {U d m} hm => by
          obtain ⟨m, rfl⟩ := (e U).surjective m
          exact ((e U).symm_apply_apply m).symm ▸ (hmem U d m).1 hm,
        fun {U V} h m => by
          obtain ⟨m, rfl⟩ := (e U).surjective m
          refine (congrArg (e V).symm (he h m)).trans (((e V).symm_apply_apply _).trans ?_)
          exact congrArg (F.res h) ((e U).symm_apply_apply m).symm⟩
      inv := ⟨fun U => (e U).toLinearMap, fun {U d m} hm => (hmem U d m).2 hm,
        fun h m => (he h m).symm⟩
      hom_inv_id := GradedSystem.Hom.ext (funext fun U => LinearMap.ext (e U).apply_symm_apply)
      inv_hom_id := GradedSystem.Hom.ext (funext fun U => LinearMap.ext (e U).symm_apply_apply) }⟩⟩

end FurtherTheory.EquivariantSheaf
