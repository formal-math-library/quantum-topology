import Canon.Lemmas.DerivedGeometry.SmoothCrystals.AffineSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.KProjective
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.FreeOnOpen
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.CechAcyclic
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Resolution.SectionsCriterion

/-!
# Free D-modules extended from affine opens

On a smooth separated scheme over a field of characteristic zero the extension from an affine
open `W` of a quasi-coherent D-module is quasi-coherent and supported in `W`, the sections over
`W` of a free D-module are the free module over the operators on `W`, and these operators are
projective over the functions on `W`.

## Main results

* `DerivedGeometry.SmoothCrystals.isSupported_extendFromOpen`;
* `DerivedGeometry.SmoothCrystals.bijective_toFreeExtend`;
* `DerivedGeometry.SmoothCrystals.projective_operatorsOn`.
-/

universe u

open AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry CategoryTheory Limits Opposite
  TopologicalSpace ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : X.left.Opens}

/-- Functions as operators of order zero. -/
abbrev operatorsHom (W : X.left.Opens) :
    Γ(X.left, W) →+* (differentialOperatorSheaf X).obj.obj (op W) :=
  ((structureToDifferentialOperatorSheaf X).hom.app (op W)).hom

omit [CharZero k] in
/-- An extension from an open is supported in it. -/
theorem isSupported_extendFromOpen (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsAffineOpen.IsSupported W
      ((forgetAction X).obj ((extendFromOpen W (differentialOperatorSheaf X)).obj M)) :=
  fun V _ ↦ Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ resHom M (le_inf inf_le_left le_rfl : W ⊓ V ≤ W ⊓ (W ⊓ V)) x,
      fun x ↦ (resHom_resHom M (le_inf inf_le_left le_rfl : W ⊓ V ≤ W ⊓ (W ⊓ V))
        (inf_le_inf_left W inf_le_right) x).trans
          (resHom_self M (le_rfl : W ⊓ V ≤ W ⊓ V) x),
      fun y ↦ (resHom_resHom M (inf_le_inf_left W inf_le_right)
        (le_inf inf_le_left le_rfl : W ⊓ V ≤ W ⊓ (W ⊓ V)) y).trans
          (resHom_self M (le_rfl : W ⊓ (W ⊓ V) ≤ W ⊓ (W ⊓ V)) y)⟩

omit [CharZero k] in
/-- An affine open of a separated scheme has quasi-compact inclusion. -/
theorem quasiCompact_ι_of_isAffineOpen [X.left.IsSeparated] (hW : IsAffineOpen W) :
    QuasiCompact W.ι := by
  have : IsAffine W := hW
  have : IsAffineHom W.ι := MorphismProperty.of_postcomp (W := @IsAffineHom)
    (W' := @IsSeparated) W.ι (terminal.from X.left) inferInstance inferInstance
  infer_instance

omit [CharZero k] in
/-- The extension of a quasi-coherent D-module from an affine open is quasi-coherent. -/
theorem isQuasicoherentDModule_extendFromOpen [X.left.IsSeparated] (hW : IsAffineOpen W)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule X ((extendFromOpen W (differentialOperatorSheaf X)).obj M) := by
  have := quasiCompact_ι_of_isAffineOpen hW
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  exact (SheafOfModules.isQuasicoherent.{u} X.left.ringCatSheaf).prop_of_iso
    (toModulesExtendIso (structureToDifferentialOperatorSheaf X) W M).symm
    (Scheme.Modules.isQuasicoherent_extendOpen W ((forgetAction X).obj M))

omit [CharZero k] in
variable (W) in
/-- The sections over an open of a module are those of its extension from the open. -/
theorem bijective_unit_sections (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Function.Bijective (((extendFromOpenUnit W (differentialOperatorSheaf X)).app M).val.app
      (op W)) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ resHom M (le_inf le_rfl le_rfl : W ≤ W ⊓ W) x,
      fun x ↦ (resHom_resHom M (le_inf le_rfl le_rfl : W ≤ W ⊓ W) inf_le_right x).trans
        (resHom_self M _ x),
      fun y ↦ (resHom_resHom M (inf_le_right : W ⊓ W ≤ W)
        (le_inf le_rfl le_rfl : W ≤ W ⊓ W) y).trans
          (resHom_self M (le_rfl : W ⊓ W ≤ W ⊓ W) y)⟩

variable [Smooth X.hom]

/-- Free D-modules are quasi-coherent. -/
theorem isQuasicoherentDModule_free (S : Type u) :
    isQuasicoherentDModule X (SheafOfModules.free (R := differentialOperatorSheaf X) S) :=
  (isQuasicoherentDModule X).prop_colimit (Discrete.functor _) fun _ ↦
    isQuasicoherentDModule_unit

variable (W) in
/-- The free module of sections maps to the sections of the free D-module. -/
def toFreeSections (S : Type u) :
    (S →₀ (differentialOperatorSheaf X).obj.obj (op W))
      →ₗ[(differentialOperatorSheaf X).obj.obj (op W)]
        (SheafOfModules.free (R := differentialOperatorSheaf X) S).val.obj (op W) :=
  Finsupp.linearCombination _ (freeGen W)

/-- Over an affine open the sections of a free D-module are free. -/
theorem bijective_toFreeSections (hW : IsAffineOpen W) (S : Type u) :
    Function.Bijective (toFreeSections (X := X) W S) := by
  classical
  let D := (differentialOperatorSheaf X).obj.obj (op W)
  refine ⟨fun x y h ↦ Finsupp.ext fun j ↦ ?_, ?_⟩
  · let π : SheafOfModules.free (R := differentialOperatorSheaf X) S ⟶
        SheafOfModules.unit (differentialOperatorSheaf X) :=
      Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan S) fun i ↦
        if i = j then 𝟙 _ else 0
    have hg : ∀ i, π.val.app (op W) (freeGen W i) =
        ((if i = j then 1 else 0 : D) : D) := fun i ↦ by
      have e : SheafOfModules.ιFree i ≫ π = if i = j then 𝟙 _ else 0 :=
        Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan S) _ i
      refine (congr(($e).val.app (op W) (1 : D))).trans ?_
      by_cases hij : i = j <;> simp only [hij, if_true, if_false] <;> rfl
    have hπ : ∀ z, π.val.app (op W) (toFreeSections W S z) = z j := fun z ↦ by
      induction z using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero]; rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]; rfl
      | single i r =>
        rw [toFreeSections, Finsupp.linearCombination_single, map_smul, hg,
          Finsupp.single_apply]
        by_cases hij : i = j <;> simp only [hij, if_true, if_false]
        · exact mul_one r
        · exact mul_zero r
    exact (hπ x).symm.trans ((congrArg _ h).trans (hπ y))
  · let F := forgetAction X ⋙ Scheme.Modules.openModuleSections W ⋙
      forget₂ (ModuleCat.{u} Γ(X.left, W)) Ab
    let N : S → X.left.Modules := fun _ : S ↦
      (forgetAction X).obj (SheafOfModules.unit (differentialOperatorSheaf X))
    have hN : ∀ i : S, SheafOfModules.IsQuasicoherent (R := X.left.ringCatSheaf) (N i) :=
      fun _ ↦ isQuasicoherentDModule_unit
    have := @Scheme.Modules.preservesColimit_moduleSections _ S _ _ N hN _ hW
    have : PreservesColimit (Discrete.functor fun _ : S ↦
        SheafOfModules.unit (differentialOperatorSheaf X)) F := by
      have : PreservesColimit ((Discrete.functor fun _ : S ↦
          SheafOfModules.unit (differentialOperatorSheaf X)) ⋙ forgetAction X)
          (Scheme.Modules.openModuleSections W ⋙ forget₂ (ModuleCat.{u} Γ(X.left, W)) Ab) :=
        preservesColimit_of_iso_diagram _
          (Discrete.natIso (fun _ ↦ Iso.refl _) : Discrete.functor N ≅ _)
      infer_instance
    let h := isColimitOfPreserves F (SheafOfModules.isColimitFreeCofan
      (R := differentialOperatorSheaf X) S)
    let G : AddSubgroup ((SheafOfModules.free (R := differentialOperatorSheaf X) S).val.obj
        (op W)) := (toFreeSections W S).toAddMonoidHom.range
    let q : F.obj (SheafOfModules.free S) ⟶ AddCommGrpCat.of
        ((SheafOfModules.free (R := differentialOperatorSheaf X) S).val.obj (op W) ⧸ G) :=
      AddCommGrpCat.ofHom (QuotientAddGroup.mk' G)
    have hq : q = 0 := h.hom_ext fun ⟨i⟩ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun r ↦ by
      refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Finsupp.single i (r : D), ?_⟩
      refine ((Finsupp.linearCombination_single _ _ _).trans ?_)
      let r' : D := r
      refine (((SheafOfModules.ιFree i).val.app (op W)).hom.map_smul r' (1 : D)).symm.trans ?_
      exact congrArg ((SheafOfModules.ιFree i).val.app (op W)) (mul_one r'))
    intro y
    exact (QuotientAddGroup.eq_zero_iff _).1 congr($hq y)

/-- Over an affine open the sections of the extension of a free D-module are free. -/
theorem bijective_toFreeExtend (hW : IsAffineOpen W) (S : Type u) :
    Function.Bijective (toFreeExtend (differentialOperatorSheaf X) W S) := by
  have e : toFreeExtend (differentialOperatorSheaf X) W S =
      ((((extendFromOpenUnit W (differentialOperatorSheaf X)).app
        (SheafOfModules.free S)).val.app (op W)).hom).comp (toFreeSections W S) := by
    refine Finsupp.lhom_ext fun i r ↦ ?_
    refine (Finsupp.linearCombination_single _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (Finsupp.linearCombination_single _ _ _)).symm
    exact (LinearMap.map_smul _ r (freeGen W i)).symm
  rw [e]
  exact (bijective_unit_sections W _).comp (bijective_toFreeSections hW S)

attribute [local instance] sectionsAlgebra

omit [CharZero k] in
/-- The functions on an affine open of a smooth scheme form a smooth algebra. -/
theorem smooth_sections (hW : IsAffineOpen W) : Algebra.Smooth k Γ(X.left, W) :=
  RingHom.smooth_algebraMap.1 <| (RingHom.Smooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
      (X.hom.smooth_appLE (isAffineOpen_top _) hW _)

omit [CharZero k] in
/-- The operators on an affine open are projective over the functions. -/
theorem projective_operatorsOn (hW : IsAffineOpen W) :
    Module.Projective Γ(X.left, W) ((ModuleCat.restrictScalars (operatorsHom W)).obj
      (ModuleCat.of ((differentialOperatorSheaf X).obj.obj (op W))
        ((differentialOperatorSheaf X).obj.obj (op W)))) := by
  have := smooth_sections hW
  let f : ((ModuleCat.restrictScalars (operatorsHom W)).obj
      (ModuleCat.of ((differentialOperatorSheaf X).obj.obj (op W))
        ((differentialOperatorSheaf X).obj.obj (op W)))) →ₗ[Γ(X.left, W)]
      operators k Γ(X.left, W) Γ(X.left, W) :=
    { toFun := fun (P : differentialOperatorsOn X W) ↦ ⟨P.1 ⟨W, le_rfl⟩,
        (mem_operators k _ _).2
          (exists_isDifferentialOperatorLE_of_isCompact X P ⟨W, le_rfl⟩ hW.isCompact)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun a (P : differentialOperatorsOn X W) ↦ Subtype.ext (LinearMap.ext fun s ↦ by
        change restrictSections X (le_refl W) a * P.1 ⟨W, le_rfl⟩ s = a * P.1 ⟨W, le_rfl⟩ s
        rw [restrictSections_self]) }
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ eval_injective_of_isAffineOpen X hW congr($(h).1), fun P ↦ by
      obtain ⟨n, hn⟩ := (mem_operators k _ _).1 P.2
      obtain ⟨Q, hQ⟩ := exists_eval_eq_of_isAffineOpen X hW P.1 hn
      exact ⟨Q, Subtype.ext hQ⟩⟩
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hf).symm

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
