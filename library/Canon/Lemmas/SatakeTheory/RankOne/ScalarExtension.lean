import Canon.Lemmas.ClassicalLanglands.DerivedTensor.TensorHomSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Extension of scalars along a map of sheaves of rings

A map `φ : R ⟶ S` of sheaves of rings on a space makes `S` a bimodule, with `R` acting from the
right. Tensoring with it is left adjoint to restriction of scalars: a map out of the tensor product
is determined by its values on the classes of `1 ⊗ m`.

## Main definitions

* `SatakeTheory.RankOne.scalarBimodule`: `S` as a bimodule.
* `SatakeTheory.RankOne.scalarAdjunction`: tensoring with it is left adjoint to restriction.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace ClassicalLanglands

namespace SatakeTheory.RankOne

variable {X : TopCat.{u}} {R S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (φ : R ⟶ S)

/-- The image in `S` of the restriction of a section of `R`. -/
def scalarAt {U V : Opens X} (h : U ≤ V) : R.obj.obj (op V) →+* S.obj.obj (op U) :=
  (φ.hom.app (op U)).hom.comp (R.obj.map (homOfLE h).op).hom

/-- The images are compatible with restriction in `S`. -/
theorem map_scalarAt {U U' V : Opens X} (i : U' ⟶ U) (h : U ≤ V) (r : R.obj.obj (op V)) :
    (S.obj.map i.op).hom (scalarAt φ h r) = scalarAt φ (i.le.trans h) r := by
  refine (ConcreteCategory.congr_hom (φ.hom.naturality i.op)
    ((R.obj.map (homOfLE h).op).hom r)).symm.trans ?_
  refine congrArg (φ.hom.app (op U')).hom ?_
  exact (ConcreteCategory.congr_hom (R.obj.map_comp (homOfLE h).op i.op) r).symm

/-- The images are compatible with restriction in `R`. -/
theorem scalarAt_map {U V V' : Opens X} (j : V' ⟶ V) (h : U ≤ V') (r : R.obj.obj (op V)) :
    scalarAt φ h ((R.obj.map j.op).hom r) = scalarAt φ (h.trans j.le) r :=
  congrArg (φ.hom.app (op U)).hom
    (ConcreteCategory.congr_hom (R.obj.map_comp j.op (homOfLE h).op) r).symm

/-- The target of a map of sheaves of rings as a bimodule, the source acting from the right. -/
def scalarBimodule : RelativeBimodule (𝟙 X) S.obj R.obj where
  carrier := PresheafOfModules.unit S.obj
  act {U V} h := (RingEquiv.moduleEndSelf (S.obj.obj (op U))).toRingHom.comp
    (RingHom.op (scalarAt φ (show U ≤ V from h)))
  act_map_left {U} _ _ i h r (P : S.obj.obj (op U)) :=
    ((S.obj.map i.op).hom.map_mul P (scalarAt φ h r)).trans
      (congrArg ((S.obj.map i.op).hom P * ·) (map_scalarAt φ i h r))
  act_map_right {U} _ _ j h r (P : S.obj.obj (op U)) := congrArg (P * ·) (scalarAt_map φ j h r)

/-- The section one of the bimodule. -/
def scalarOne (U : Opens X) : (scalarBimodule φ).carrier.obj (op U) :=
  (1 : S.obj.obj (op U))

theorem res_scalarOne {U V : Opens X} (i : V ⟶ U) :
    (scalarBimodule φ).res i (scalarOne φ U) = scalarOne φ V :=
  map_one (S.obj.map i.op).hom

theorem smul_scalarOne {U : Opens X} (t : S.obj.obj (op U)) :
    (t • scalarOne φ U : (scalarBimodule φ).carrier.obj (op U)) = t :=
  mul_one t

variable (N : SheafOfModules.{u} S)

/-- The family of maps `s ↦ s • n` given by a section. -/
def scalarFamily (V : Opens X) (n : N.val.obj (op V)) : (scalarBimodule φ).homSections N.val V :=
  ⟨fun U => LinearMap.toSpanSingleton (S.obj.obj (op U.1)) (N.val.obj (op U.1))
      (N.val.map (homOfLE (show U.1 ≤ V from U.2)).op n),
    fun U U' i (t : S.obj.obj (op U.1)) => by
      change (S.obj.map i.op).hom t • N.val.map (homOfLE (show U'.1 ≤ V from U'.2)).op n =
        N.val.map i.op (t • N.val.map (homOfLE (show U.1 ≤ V from U.2)).op n)
      refine Eq.trans (congrArg _ ?_) (N.val.map_smul i.op t _).symm
      exact PresheafOfModules.map_comp_apply N.val _ _ n⟩

/-- The value of a family of maps at one. -/
def valueAtOne (V : Opens X) :
    (scalarBimodule φ).homSections N.val V →+ N.val.obj (op V) :=
  AddMonoidHom.mk' (fun ψ => ψ.1 ⟨V, le_rfl⟩ (scalarOne φ V)) fun _ _ => rfl

/-- A family of maps is determined by its value at one. -/
theorem scalarFamily_valueAtOne (V : Opens X) (ψ : (scalarBimodule φ).homSections N.val V) :
    scalarFamily φ N V (valueAtOne φ N V ψ) = ψ := by
  refine (scalarBimodule φ).homSections_ext fun U (t : S.obj.obj (op U.1)) => ?_
  have e := ψ.2 ⟨V, le_rfl⟩ U (homOfLE (show U.1 ≤ V from U.2)) (scalarOne φ V)
  rw [res_scalarOne] at e
  refine (congrArg (fun s : N.val.obj (op U.1) => t • s) e.symm).trans ?_
  exact ((ψ.1 U).map_smul t _).symm.trans (congrArg (ψ.1 U) (smul_scalarOne φ t))

/-- The value at one of the family of a section. -/
theorem valueAtOne_scalarFamily (V : Opens X) (n : N.val.obj (op V)) :
    valueAtOne φ N V (scalarFamily φ N V n) = n :=
  (one_smul _ _).trans (DFunLike.congr_fun (congrArg (fun g => g.hom) (N.val.map_id (op V))) n)

/-- Evaluation at one, one open at a time. -/
def valueAtOneEquiv (V : Opens X) :
    (scalarBimodule φ).homSections N.val V ≃+ N.val.obj (op V) :=
  { valueAtOne φ N V with
    invFun := scalarFamily φ N V
    left_inv := scalarFamily_valueAtOne φ N V
    right_inv := valueAtOne_scalarFamily φ N V }

/-- Evaluation at one is linear over `R`. -/
theorem valueAtOne_smul (V : Opens X) (r : R.obj.obj (op V))
    (ψ : (scalarBimodule φ).homSections N.val V) :
    valueAtOne φ N V (r • ψ) =
      ((φ.hom.app (op V)).hom r : S.obj.obj (op V)) • valueAtOne φ N V ψ := by
  refine Eq.trans ?_ ((ψ.1 ⟨V, le_rfl⟩).map_smul ((φ.hom.app (op V)).hom r) (scalarOne φ V))
  refine congrArg (ψ.1 ⟨V, le_rfl⟩) ?_
  refine (one_mul _).trans ((congrArg (φ.hom.app (op V)).hom ?_).trans (mul_one _).symm)
  exact ConcreteCategory.congr_hom (R.obj.map_id (op V)) r

/-- Maps out of the bimodule are sections, compatibly with `R`. -/
def scalarHomIso :
    (scalarBimodule φ).sheafHom.obj N ≅ (SheafOfModules.restrictScalars φ).obj N :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun V => AddCommGrpCat.ofHom (valueAtOneEquiv φ N V.unop).toAddMonoidHom
          naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun ψ =>
            (congrArg ((ψ : (scalarBimodule φ).homSections N.val U.unop).1
              ⟨V.unop, i.unop.le⟩) (res_scalarOne φ i.unop)).symm.trans
              ((ψ : (scalarBimodule φ).homSections N.val U.unop).2 ⟨U.unop, le_rfl⟩
                ⟨V.unop, i.unop.le⟩ i.unop (scalarOne φ U.unop))) }
        fun V r ψ => valueAtOne_smul φ N V.unop r ψ
      inv := PresheafOfModules.homMk
        { app := fun V => AddCommGrpCat.ofHom (valueAtOneEquiv φ N V.unop).symm.toAddMonoidHom
          naturality := fun _ V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n =>
            (scalarBimodule φ).homSections_ext fun W (t : S.obj.obj (op W.1)) =>
              congrArg (fun s : N.val.obj (op W.1) => t • s)
                (PresheafOfModules.map_comp_apply N.val i
                  (homOfLE (show W.1 ≤ V.unop from W.2)).op n).symm) }
        fun V r n => (valueAtOneEquiv φ N V.unop).injective <|
          ((valueAtOneEquiv φ N V.unop).apply_symm_apply _).trans <| Eq.symm <|
            (valueAtOne_smul φ N V.unop r _).trans
              (congrArg _ (valueAtOne_scalarFamily φ N V.unop n))
      hom_inv_id := PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
        (LinearMap.ext (scalarFamily_valueAtOne φ N V.unop))
      inv_hom_id := PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
        (LinearMap.ext (valueAtOne_scalarFamily φ N V.unop)) }

/-- Maps out of the bimodule are sections, naturally. -/
def scalarSheafHomIso : (scalarBimodule φ).sheafHom ≅ SheafOfModules.restrictScalars φ :=
  NatIso.ofComponents (scalarHomIso φ) fun {N N'} f => by
    apply (SheafOfModules.forget _).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    simp only [scalarHomIso, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage]
    rfl

/-- Extension of scalars is left adjoint to restriction. -/
def scalarAdjunction :
    SheafOfModules.forget R ⋙ (scalarBimodule φ).tensor ⋙
        PresheafOfModules.sheafification (𝟙 S.obj) ⊣ SheafOfModules.restrictScalars φ :=
  (scalarBimodule φ).sheafTensorAdjunction.ofNatIsoRight (scalarSheafHomIso φ)

end SatakeTheory.RankOne
