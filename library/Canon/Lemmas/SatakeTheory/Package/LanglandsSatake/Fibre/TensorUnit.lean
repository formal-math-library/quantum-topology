import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.InverseImage.StalkHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorFunctions
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The functions are a unit of the tensor product over the functions

`m ↦ m ⊗ 1` is an isomorphism `M ≅ M ⊗_O O` of D-modules, natural in `M`: functions and vector
fields commute with it, the second because they kill `1`, and on stalks it is the unit of the
tensor product.

## Main definitions

* `LanglandsSatake.tensorFunctorUnit`: the natural isomorphism.

## Main results

* `LanglandsSatake.stalkAb_map_tensorFunctorUnit`: its stalks.
-/

attribute [local instance low] Pi.nonAssocSemiring Pi.nonAssocRing

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

open scoped TensorProduct

open ClassicalLanglands.DerivedTensor (moduleGerm)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule sectionOperatorsRing

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The section `m ⊗ 1` of `M ⊗_O O`. -/
abbrev tensorOne (U : X.left.Opens) (m : DSections M U) :
    DSections (tensorOverFunctions M (structureModule X)) U :=
  sectionTensor M (structureModule X) U m
      (show DSections (structureModule X) U from (1 : Γ(X.left, U)))

theorem restrict_tensorOne {U V : X.left.Opens} (h : V ≤ U) (m : DSections M U) :
    restrictDSection (tensorOverFunctions M (structureModule X)) h (tensorOne M U m) =
      tensorOne M V (restrictDSection M h m) :=
  ((sectionTensor_restrict h m _).symm).trans
    (congrArg (sectionTensor M (structureModule X) V _) (map_one (restrictSections X h)))

theorem moduleGerm_tensorOne {U : X.left.Opens} {x : X.left} (hx : x ∈ U) (m : DSections M U) :
    moduleGerm (tensorOverFunctions M (structureModule X)).val U x hx (tensorOne M U m) =
      tensorStalkMap M (structureModule X) x
        ((show StalkModule X M x from moduleGerm M.val U x hx m) ⊗ₜ stalkOne X x) := by
  refine (tensorStalkMap_germ M (structureModule X) hx m _).symm.trans
    (congrArg (fun t : StalkModule X (structureModule X) x =>
      tensorStalkMap M (structureModule X) x
        ((show StalkModule X M x from moduleGerm M.val U x hx m) ⊗ₜ t)) ?_)
  refine Eq.trans ?_ (moduleGerm_restrict X (structureModule X) x (V := ⊤) trivial
    (le_top : U ≤ ⊤) hx (1 : Γ(X.left, ⊤)))
  exact congrArg _ (map_one (restrictSections X (le_top : U ≤ ⊤))).symm

variable [CharZero k] [Smooth X.hom]

/-- On a chart every operator commutes with `m ↦ m ⊗ 1`. -/
theorem operatorSMul_tensorOne_of_chart {T : X.left.Opens} (hT : IsAffineOpen T) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, T) (Fin n)) (P : differentialOperatorsOn X T)
    (m : DSections M T) :
    operatorSMul (tensorOverFunctions M (structureModule X)) P (tensorOne M T m) =
      tensorOne M T (operatorSMul M P m) := by
  let Φ := differentialFrameOn X hT c
  let R := (differentialOperatorSheaf X).obj.obj (op T)
  let S : Set (differentialOperatorsOn X T) := {Q | ∀ m : DSections M T,
    operatorSMul (tensorOverFunctions M (structureModule X)) Q (tensorOne M T m) =
      tensorOne M T (operatorSMul M Q m)}
  have hmul : ∀ P Q, P ∈ S → Q ∈ S → P * Q ∈ S := fun P Q hP hQ m => by
    refine (mul_smul (show R from P) (show R from Q) _).trans ?_
    refine (congrArg (fun z => operatorSMul _ P z) (hQ m)).trans ((hP _).trans ?_)
    exact congrArg (tensorOne M T) (mul_smul (show R from P) (show R from Q) m).symm
  have hcoeff : ∀ f, Φ.coeff f ∈ S := fun f m => by
    rw [coe_differentialFrameOn_coeff]
    exact (sectionTensor_functionSMul_left f m _).symm
  have hop : ∀ l, Φ.op l ∈ S := fun l m => by
    have hv := isVectorField_op hT c l
    have h0 : operatorSMul (structureModule X) (Φ.op l)
        (show DSections (structureModule X) T from (1 : Γ(X.left, T))) = 0 :=
      (by simpa using hv ⟨T, le_rfl⟩ 1 1 : (Φ.op l).1 ⟨T, le_rfl⟩ 1 = 0)
    refine (operatorSMul_sectionTensor_of_isVectorField hv m _).trans ?_
    rw [h0, map_zero, add_zero]
  have hone : (1 : differentialOperatorsOn X T) ∈ S := fun m =>
    (one_smul R _).trans (congrArg (tensorOne M T) (one_smul R m).symm)
  have hmono : ∀ α, Φ.opMonomial α ∈ S := fun α => by
    induction α using Finsupp.induction with
    | zero => rw [Φ.opMonomial_zero]; exact hone
    | single_add l j α _ h0 ih =>
      rw [Φ.opMonomial_add]
      refine hmul _ _ ?_ ih
      clear ih h0
      induction j with
      | zero => rw [Finsupp.single_zero, Φ.opMonomial_zero]; exact hone
      | succ j hj =>
        rw [Finsupp.single_add, Φ.opMonomial_add, Φ.opMonomial_single]
        exact hmul _ _ hj (hop l)
  refine (show P ∈ S from ?_) m
  induction P using Φ.operator_induction with
  | add P Q hP hQ =>
    intro m
    refine (add_smul (show R from P) (show R from Q) _).trans
        ((congrArg₂ (· + ·) (hP m) (hQ m)).trans
      ?_)
    refine Eq.trans ?_ (congrArg (tensorOne M T) (add_smul (show R from P) (show R from Q) m).symm)
    exact (congrArg (fun φ : DSections (structureModule X) T →+
      DSections (tensorOverFunctions M (structureModule X)) T => φ _)
        (map_add (sectionTensor M (structureModule X) T) _ _)).symm
  | mono f α => exact hmul _ _ (hcoeff f) (hmono α)

/-- `m ↦ m ⊗ 1`. -/
def tensorFunctorUnitHom : M ⟶ ((tensorFunctor X).obj M).obj (structureModule X) :=
  homOfApp (N := tensorOverFunctions M (structureModule X))
    (fun W => (sectionTensor M (structureModule X) W).flip
      (show DSections (structureModule X) W from (1 : Γ(X.left, W))))
    (fun {_ _} h m => (restrict_tensorOne M h m).symm)
    fun W P m => SheafOfModules.eq_of_moduleGerm_eq fun x hx => by
      obtain ⟨T, hxT, hTW, hT, n, ⟨c⟩⟩ := exists_coordinateSystem_le (Y := X) hx
      change moduleGerm _ W x hx (tensorOne M W (operatorSMul M P m)) =
        moduleGerm _ W x hx (operatorSMul (tensorOverFunctions M (structureModule X)) P
            (tensorOne M W m))
      rw [← DerivedTensor.moduleGerm_res hTW hxT, ← DerivedTensor.moduleGerm_res hTW hxT
        (operatorSMul (tensorOverFunctions M (structureModule X)) P (tensorOne M W m))]
      refine congrArg _ ((restrict_tensorOne M hTW _).trans ?_)
      refine Eq.trans ?_ (restrictDSection_operatorSMul hTW P _).symm
      rw [restrictDSection_operatorSMul, restrict_tensorOne,
        operatorSMul_tensorOne_of_chart M hT c]

theorem stalkAb_map_tensorFunctorUnit (x : X.left) (t : StalkModule X M x) :
    (stalkAb (differentialOperatorSheaf X) x).map (tensorFunctorUnitHom M) t =
      tensorStalkEquiv M (structureModule X) x (t ⊗ₜ stalkOne X x) := by
  obtain ⟨U, hx, m, rfl⟩ := exists_stalkGerm_eq t
  exact (stalkAb_map_stalkGerm _ U x hx m).trans (moduleGerm_tensorOne M hx m)

instance isIso_tensorFunctorUnitHom : IsIso (tensorFunctorUnitHom M) := by
  refine isIso_of_stalkAb _ fun x => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let e : StalkModule X M x ≃+
      ↑((stalkAb (differentialOperatorSheaf X) x).obj
        (((tensorFunctor X).obj M).obj (structureModule X))) :=
    ((TensorProduct.rid _ _).symm.trans
      (TensorProduct.congr (LinearEquiv.refl _ _) (stalkStructureEquiv X x))).toAddEquiv.trans
      (tensorStalkEquiv M (structureModule X) x)
  refine Eq.mpr (congrArg Function.Bijective (funext fun t => ?_)) e.bijective
  refine (stalkAb_map_tensorFunctorUnit M x t).trans ?_
  change tensorStalkEquiv M (structureModule X) x (t ⊗ₜ stalkOne X x) =
    tensorStalkEquiv M (structureModule X) x (t ⊗ₜ ((1 : X.left.presheaf.stalk x) • stalkOne X x))
  rw [one_smul]

/-- **The functions are a unit**: `M ≅ M ⊗_O O`, naturally. -/
def tensorFunctorUnit :
    𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ≅
      (tensorFunctor X).flip.obj (structureModule X) :=
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ (tensorFunctorUnitHom M) (isIso_tensorFunctorUnitHom M))
    fun {M M'} φ => hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
      rw [Functor.map_comp, Functor.map_comp]
      refine (stalkAb_map_tensorFunctorUnit M' x _).trans ?_
      refine Eq.trans ?_ (congrArg _ (stalkAb_map_tensorFunctorUnit M x t)).symm
      exact (tensorStalkEquiv_map_left φ (structureModule X) x (t ⊗ₜ stalkOne X x)).symm

end SatakePackage.LanglandsSatake

end
