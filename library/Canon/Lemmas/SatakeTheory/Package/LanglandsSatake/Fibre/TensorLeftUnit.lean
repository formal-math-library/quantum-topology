import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsSatake.InverseImage.StalkHom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorFunctions
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The functions are a left unit of the tensor product over the functions

Maps of sections that commute with restriction, functions and vector fields are maps of D-modules.
So `m ↦ 1 ⊗ m` is a natural map `M ⟶ O ⊗_O M`, and it is an isomorphism on stalks.

## Main definitions

* `LanglandsSatake.tensorFunctorLeftUnit`: the natural isomorphism.

## Main results

* `LanglandsSatake.operatorSMul_comm_of_vectorFields`: maps commuting with vector fields.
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

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- A family of additive maps commuting with restriction, functions and vector fields commutes
with every operator. -/
theorem operatorSMul_comm_of_vectorFields (φ : ∀ U, DSections M U →+ DSections N U)
    (hres : ∀ {U V : X.left.Opens} (h : V ≤ U) (m : DSections M U),
      restrictDSection N h (φ U m) = φ V (restrictDSection M h m))
    (hf : ∀ {U : X.left.Opens} (f : Γ(X.left, U)) (m : DSections M U),
      functionSMul N f (φ U m) = φ U (functionSMul M f m))
    (hv : ∀ {U : X.left.Opens} {v : differentialOperatorsOn X U}, IsVectorField v →
      ∀ m : DSections M U, operatorSMul N v (φ U m) = φ U (operatorSMul M v m))
    (U : X.left.Opens) (P : differentialOperatorsOn X U) (m : DSections M U) :
    operatorSMul N P (φ U m) = φ U (operatorSMul M P m) := by
  refine SheafOfModules.eq_of_moduleGerm_eq fun x hx => ?_
  obtain ⟨T, hxT, hTU, hT, n, ⟨c⟩⟩ := exists_coordinateSystem_le (Y := X) hx
  rw [← DerivedTensor.moduleGerm_res hTU hxT,
    ← DerivedTensor.moduleGerm_res hTU hxT (φ U (operatorSMul M P m))]
  refine congrArg _ ((restrictDSection_operatorSMul hTU P _).trans ?_)
  refine Eq.trans ?_ (hres hTU _).symm
  rw [hres, restrictDSection_operatorSMul]
  let Φ := differentialFrameOn X hT c
  let R := (differentialOperatorSheaf X).obj.obj (op T)
  let S : Set (differentialOperatorsOn X T) :=
    {Q | ∀ m : DSections M T, operatorSMul N Q (φ T m) = φ T (operatorSMul M Q m)}
  have hmul : ∀ P Q, P ∈ S → Q ∈ S → P * Q ∈ S := fun P Q hP hQ m => by
    refine (mul_smul (show R from P) (show R from Q) _).trans ?_
    refine (congrArg (fun z => operatorSMul N P z) (hQ m)).trans ((hP _).trans ?_)
    exact congrArg (φ T) (mul_smul (show R from P) (show R from Q) m).symm
  have hone : (1 : differentialOperatorsOn X T) ∈ S := fun m =>
    (one_smul R _).trans (congrArg (φ T) (one_smul R m).symm)
  have hcoeff : ∀ f, Φ.coeff f ∈ S := fun f m => by
    rw [coe_differentialFrameOn_coeff]
    exact hf f m
  have hop : ∀ l, Φ.op l ∈ S := fun l => hv (isVectorField_op hT c l)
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
  generalize restrictDSection M hTU m = m'
  refine (show restrictOperators X hTU P ∈ S from ?_) m'
  induction restrictOperators X hTU P using Φ.operator_induction with
  | add P Q hP hQ =>
    intro m
    refine (add_smul (show R from P) (show R from Q) _).trans
      ((congrArg₂ (· + ·) (hP m) (hQ m)).trans ?_)
    exact (map_add (φ T) _ _).symm.trans
      (congrArg (φ T) (add_smul (show R from P) (show R from Q) m).symm)
  | mono f α => exact hmul _ _ (hcoeff f) (hmono α)

/-- The section `1 ⊗ m` of `O ⊗_O M`. -/
abbrev oneTensor (U : X.left.Opens) :
    DSections M U →+ DSections (tensorOverFunctions (structureModule X) M) U :=
  sectionTensor (structureModule X) M U
    (show DSections (structureModule X) U from (1 : Γ(X.left, U)))

omit [CharZero k] [Smooth X.hom] in
theorem restrict_oneTensor {U V : X.left.Opens} (h : V ≤ U) (m : DSections M U) :
    restrictDSection (tensorOverFunctions (structureModule X) M) h (oneTensor M U m) =
      oneTensor M V (restrictDSection M h m) :=
  (sectionTensor_restrict h _ m).symm.trans
    (congrArg (fun a => sectionTensor (structureModule X) M V a _)
      (map_one (restrictSections X h)))

/-- `m ↦ 1 ⊗ m`. -/
def tensorFunctorLeftUnitHom : M ⟶ ((tensorFunctor X).obj (structureModule X)).obj M :=
  homOfApp (N := tensorOverFunctions (structureModule X) M) (oneTensor M)
    (fun {_ _} h m => (restrict_oneTensor M h m).symm) fun U P m =>
      (operatorSMul_comm_of_vectorFields M (tensorOverFunctions (structureModule X) M) (oneTensor M)
        (fun h m => restrict_oneTensor M h m)
        (fun f m => (sectionTensor_functionSMul_right f _ m).symm)
        (fun {U v} hv m => by
          have h0 : operatorSMul (structureModule X) v
              (show DSections (structureModule X) U from (1 : Γ(X.left, U))) = 0 :=
            (by simpa using hv ⟨U, le_rfl⟩ 1 1 : v.1 ⟨U, le_rfl⟩ 1 = 0)
          refine (operatorSMul_sectionTensor_of_isVectorField hv _ m).trans ?_
          rw [h0, map_zero, AddMonoidHom.zero_apply, zero_add]) U P m).symm

theorem stalkAb_map_tensorFunctorLeftUnit (x : X.left) (t : StalkModule X M x) :
    (stalkAb (differentialOperatorSheaf X) x).map (tensorFunctorLeftUnitHom M) t =
      tensorStalkEquiv (structureModule X) M x (stalkOne X x ⊗ₜ t) := by
  obtain ⟨U, hx, m, rfl⟩ := exists_stalkGerm_eq t
  refine (stalkAb_map_stalkGerm _ U x hx m).trans ?_
  refine (tensorStalkMap_germ (structureModule X) M hx _ m).symm.trans
    (congrArg (fun z : StalkModule X (structureModule X) x =>
      tensorStalkMap (structureModule X) M x
        (z ⊗ₜ (show StalkModule X M x from moduleGerm M.val U x hx m))) ?_)
  refine Eq.trans ?_ (moduleGerm_restrict X (structureModule X) x (V := ⊤) trivial
    (le_top : U ≤ ⊤) hx (1 : Γ(X.left, ⊤)))
  exact congrArg _ (map_one (restrictSections X (le_top : U ≤ ⊤))).symm

instance isIso_tensorFunctorLeftUnitHom : IsIso (tensorFunctorLeftUnitHom M) := by
  refine isIso_of_stalkAb _ fun x => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let e : StalkModule X M x ≃+
      ↑((stalkAb (differentialOperatorSheaf X) x).obj
        (((tensorFunctor X).obj (structureModule X)).obj M)) :=
    ((TensorProduct.lid _ _).symm.trans
      (TensorProduct.congr (stalkStructureEquiv X x) (LinearEquiv.refl _ _))).toAddEquiv.trans
      (tensorStalkEquiv (structureModule X) M x)
  refine Eq.mpr (congrArg Function.Bijective (funext fun t => ?_)) e.bijective
  refine (stalkAb_map_tensorFunctorLeftUnit M x t).trans ?_
  change tensorStalkEquiv (structureModule X) M x (stalkOne X x ⊗ₜ t) =
    tensorStalkEquiv (structureModule X) M x (((1 : X.left.presheaf.stalk x) • stalkOne X x) ⊗ₜ t)
  rw [one_smul]

/-- **The functions are a left unit**: `M ≅ O ⊗_O M`, naturally. -/
def tensorFunctorLeftUnit :
    𝟭 (SheafOfModules.{u} (differentialOperatorSheaf X)) ≅
      (tensorFunctor X).obj (structureModule X) :=
  NatIso.ofComponents
    (fun M => @asIso _ _ _ _ (tensorFunctorLeftUnitHom M) (isIso_tensorFunctorLeftUnitHom M))
    fun {M M'} φ => hom_ext_stalkAb fun x => ConcreteCategory.hom_ext _ _ fun t => by
      rw [Functor.map_comp, Functor.map_comp]
      refine (stalkAb_map_tensorFunctorLeftUnit M' x _).trans ?_
      refine Eq.trans ?_ (congrArg _ (stalkAb_map_tensorFunctorLeftUnit M x t)).symm
      exact (tensorStalkEquiv_map_right (structureModule X) φ x (stalkOne X x ⊗ₜ t)).symm

end SatakePackage.LanglandsSatake

end
