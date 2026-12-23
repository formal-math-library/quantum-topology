import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationExternalStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorPreservationPairing
import Canon.Lemmas.DerivedGeometry.VectorFields
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartComparison
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.SectionModel
import Canon.Lemmas.SatakeCategory.InverseImageStalk

/-!
# The stalks of the tensor product of D-modules over the functions

For complexes of D-modules in degree zero with terms `M` and `N`, the stalk at `x` of the tensor
product of the module of pairs with the bidifferential operators is `M_x ⊗_{O_x} N_x`: the germs of
`m ⊗ n` generate, and they satisfy no relation but those of the tensor product.

## Main results

* `LanglandsSatake.bijective_stalkTensorMap`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands SatakePackage.ClassicalLanglands TensorProduct

open ClassicalLanglands.DerivedTensor (stalkObj moduleGerm ringGerm)

namespace SatakePackage.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule

attribute [local instance low] RingCat.instRingObjForgetRingHomCarrier SubmonoidClass.instPow
  OneMemClass.one ZeroMemClass.zero AddSubgroupClass.sub

set_option backward.isDefEq.respectTransparency false

section Module

variable {ι R E M A : Type*} [Ring R] [AddCommGroup E] [AddCommGroup M] [Module R M]
  [AddCommGroup A]

/-- A map that does not distinguish the products with two scalars is zero on the sums of multiples
of their differences. -/
theorem map_eq_zero_of_mem_iSup (θ : M →+ A) (g : E →+ R) {a b : ι → E}
    (h : ∀ i m, θ (g (a i) • m) = θ (g (b i) • m)) {q : M}
    (hq : q ∈ ⨆ i, (DistribSMul.toAddMonoidHom M (g (a i - b i))).range) : θ q = 0 :=
  (iSup_le fun i => by
    rintro _ ⟨m, rfl⟩
    exact (congrArg θ (congrArg (· • m) (map_sub g _ _))).trans ((congrArg θ (sub_smul _ _ _)).trans
      ((map_sub θ _ _).trans (sub_eq_zero.2 (h i m)))) :
    ⨆ i, (DistribSMul.toAddMonoidHom M (g (a i - b i))).range ≤ θ.ker) hq

end Module

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The tensor product over the functions of two stalks. -/
abbrev StalkProduct (M N : SheafOfModules.{u} (differentialOperatorSheaf X)) (x : X.left) :
    Type u :=
  ↑(TopCat.Presheaf.stalk M.val.presheaf x) ⊗[X.left.presheaf.stalk x]
    ↑(TopCat.Presheaf.stalk N.val.presheaf x)

variable (K L : OperatorComplex X) {U V : X.left.Opens} {x : X.left}

/-- Germs of functions act through the operators of order zero. -/
theorem germ_smul_moduleGerm (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (hx : x ∈ U)
    (a : Γ(X.left, U)) (m : M.val.obj (op U)) :
    X.left.presheaf.germ U x hx a •
        (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from moduleGerm M.val U x hx m) =
      moduleGerm M.val U x hx (functionOperator a • m) :=
  (congrArg (fun P : OperatorStalk X x => P • (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
      moduleGerm M.val U x hx m)) (stalkCoeff_germ X x hx a)).trans
    (DerivedTensor.moduleGerm_smul hx _ m).symm

/-- `a ⊗ b ↦ a_x ⊗ b_x` on the sections over an open. -/
def sectionProduct (hx : x ∈ U) : sectionsPair K L U →+ StalkProduct (K.X 0) (L.X 0) x :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => (show ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) from
            moduleGerm (K.X 0).val U x hx a) ⊗ₜ[X.left.presheaf.stalk x]
          (show ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) from
            moduleGerm (L.X 0).val U x hx b))
        fun b b' => by rw [← TensorProduct.tmul_add]; exact congrArg _ (map_add _ _ _))
      fun a a' => AddMonoidHom.ext fun b => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
        rw [← TensorProduct.add_tmul]
        exact congrArg (· ⊗ₜ[X.left.presheaf.stalk x] _) (map_add _ _ _))
    fun c a b => by
      simp only [AddMonoidHom.mk'_apply]
      have e : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X))
          (m : (linearSections X U).obj M),
          (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from
              moduleGerm M.val U x hx (c • m : (linearSections X U).obj M)) =
            X.left.presheaf.germ U x hx (algebraMap k Γ(X.left, U) c) •
              (show ↑(TopCat.Presheaf.stalk M.val.presheaf x) from moduleGerm M.val U x hx m) :=
        fun M m => Eq.trans (congrArg (fun P : (differentialOperatorSheaf X).obj.obj (op U) =>
            moduleGerm M.val U x hx (P • (show M.val.obj (op U) from m)))
          (ClassicalLanglands.mulOn_algebraMap U c).symm) (germ_smul_moduleGerm M hx _ _).symm
      refine (congrArg (fun p : ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) =>
        (p ⊗ₜ[X.left.presheaf.stalk x] _ : StalkProduct (K.X 0) (L.X 0) x)) (e (K.X 0) a)).trans ?_
      refine (TensorProduct.smul_tmul _ _ _).trans ?_
      exact congrArg (fun q : ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) =>
        (_ ⊗ₜ[X.left.presheaf.stalk x] q : StalkProduct (K.X 0) (L.X 0) x)) (e (L.X 0) b).symm

theorem sectionProduct_restrict (h : V ≤ U) (hx : x ∈ V) (z : sectionsPair K L U) :
    sectionProduct K L hx (restrictSectionsPair K L h z) = sectionProduct K L (h hx) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    exact congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q : StalkProduct (K.X 0) (L.X 0) x))
      (DerivedTensor.moduleGerm_res h hx _) (DerivedTensor.moduleGerm_res h hx _)

variable (hK : ∀ p : ℤ, p ≠ 0 → IsZero (K.X p))

/-- The module of pairs in degree zero. -/
abbrev pairs : SheafOfModules.{u} (biOperatorSheaf X) :=
  ((externalTensor X).obj (K, L)).X 0

/-- The tensors of sections as sections of the presheaf of modules. -/
def pairModel : SectionModel (externalObj K L 0) (sectionsPair K L) where
  hom U := (pairSummand K L (op U).unop).toAddMonoidHom
  res h z := restrictSectionsPair K L h z
  hom_res i z := pairSummand_restrictSectionsPair K L i.unop.le z

include hK in
theorem isPresheaf_pairModel : (pairModel K L).IsPresheaf :=
  fun U => bijective_pairSummand K L hK (op U).unop

omit hK in
/-- The module of pairs is the sheaf associated with the presheaf of pairs. -/
theorem externalPairSection_heq (U : X.left.Opens) :
    HEq (externalPairSection K L U) ((pairModel K L).toSheaf U) :=
  HEq.trans (b := (id (externalPairSection K L U) : sectionsPair K L U →+
    ((PresheafOfModules.sheafification (toBiOperatorSheaf X)).obj
      (externalObj K L 0)).val.obj (op U))) HEq.rfl HEq.rfl

include hK in
/-- There is a map back from the stalk of the module of pairs to the tensor product of stalks. -/
theorem exists_pairProductHom (x : X.left) :
    ∃ θ : stalkObj (pairs K L).val x →+ StalkProduct (K.X 0) (L.X 0) x,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
        θ (externalPairGerm K L hx z) = sectionProduct K L hx z :=
  SectionModel.exists_stalkHom (α := toBiOperatorSheaf X) (σ := pairModel K L) rfl
    (externalPairSection_heq K L) (isPresheaf_pairModel K L hK)
    (g := fun hx => sectionProduct K L hx) (sectionProduct_restrict K L)

include hK in
/-- Every germ of the module of pairs is that of a tensor of sections. -/
theorem exists_externalPairGerm_eq (hx : x ∈ U) (y : stalkObj (pairs K L).val x) :
    ∃ (V : X.left.Opens) (_ : V ≤ U) (hxV : x ∈ V) (z : sectionsPair K L V),
      externalPairGerm K L hxV z = y := by
  obtain ⟨W, hxW, hW⟩ := SectionModel.exists_germ_eq (α := toBiOperatorSheaf X)
    (σ := pairModel K L) rfl (externalPairSection_heq K L) (isPresheaf_pairModel K L hK) y
  exact ⟨W ⊓ U, inf_le_right, ⟨hxW, hx⟩, hW _ inf_le_left _⟩

omit hK in
/-- Multiplication on a smaller open gives the same map on stalks. -/
theorem mulTensorStalk_eq (P : PresheafOfModules.{u} (biOperatorSheaf X).obj) (h : V ≤ U)
    (hx : x ∈ V) (q : stalkObj P x) :
    mulTensorStalk P hx q = mulTensorStalk P (h hx) q := by
  refine congrArg (fun t => ((bidifferentialBimodule X).sheafTensorStalkEquiv x P).symm
    ((bidifferentialBimodule X).stalkTmul (N := stalkObj P
      ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)) t q)) ?_
  exact (congrArg _ (congrArg bimoduleSection (Bidifferential.ext fun _ _ _ => rfl))).trans
    (rightGerm_bimoduleSection_res h hx (bidifferentialMul X U))

/-- The stalk at `x` of the tensor product over the functions. -/
abbrev TensorStalk (x : X.left) : Type u :=
  stalkObj ((bidifferentialBimodule X).sheafTensor.obj (pairs K L).val).val x

/-- The germ of `mul ⊗ (a ⊗ b)`. -/
abbrev tensorPairGerm (hx : x ∈ U) : sectionsPair K L U →+ TensorStalk K L x :=
  (mulTensorStalk (pairs K L).val hx).comp (externalPairGerm K L hx)

theorem tensorPairGerm_restrict (h : V ≤ U) (hx : x ∈ V) (z : sectionsPair K L U) :
    tensorPairGerm K L hx (restrictSectionsPair K L h z) = tensorPairGerm K L (h hx) z := by
  refine (mulTensorStalk_eq (pairs K L).val h hx _).trans (congrArg _ ?_)
  exact (congrArg (DerivedTensor.moduleGerm _ V x hx)
    (externalPairSection_restrict K L h z)).trans (DerivedTensor.moduleGerm_res h hx _)

/-- `(a, b) ↦` the germ of `mul ⊗ (a ⊗ b)`. -/
def tensorTmul (hx : x ∈ U) :
    DSections (K.X 0) U →+ DSections (L.X 0) U →+ TensorStalk K L x :=
  AddMonoidHom.mk' (fun a => (tensorPairGerm K L hx).comp
      ((TensorProduct.mk k ((linearSections X U).obj (K.X 0)) ((linearSections X U).obj (L.X 0))
        a).toAddMonoidHom))
    fun a a' => AddMonoidHom.ext fun b =>
      (congrArg (tensorPairGerm K L hx) (TensorProduct.add_tmul
        (show (linearSections X U).obj (K.X 0) from a) a'
        (show (linearSections X U).obj (L.X 0) from b))).trans (map_add _ _ _)

theorem tensorTmul_apply (hx : x ∈ U) (a : DSections (K.X 0) U) (b : DSections (L.X 0) U) :
    tensorTmul K L hx a b =
      tensorPairGerm K L hx ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
        (show (linearSections X U).obj (L.X 0) from b)) :=
  rfl

theorem tensorTmul_restrict (h : V ≤ U) (hx : x ∈ V) (a : DSections (K.X 0) U)
    (b : DSections (L.X 0) U) :
    tensorTmul K L hx (restrictDSection (K.X 0) h a) (restrictDSection (L.X 0) h b) =
      tensorTmul K L (h hx) a b :=
  tensorPairGerm_restrict K L h hx ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
    (show (linearSections X U).obj (L.X 0) from b))

variable (U) in
/-- The pair `f ⊗ 1` of operators. -/
def functionTmulOne (f : Γ(X.left, U)) : BiOperators X U := mulOn X U f ⊗ₜ[k] 1

variable (U) in
/-- The pair `1 ⊗ f` of operators. -/
def oneTmulFunction (f : Γ(X.left, U)) : BiOperators X U := 1 ⊗ₜ[k] mulOn X U f

theorem mulPrecomp_functionTmulOne (f : Γ(X.left, U)) : mulPrecomp U (functionTmulOne U f) =
    bidifferentialPostcomp (mulOn X U f) (bidifferentialMul X U) :=
  Bidifferential.ext fun V a b => (mulPrecomp_tmul_apply _ _ V a b).trans
    (mul_assoc (restrictSections X V.2 f) a b)

theorem mulPrecomp_oneTmulFunction (f : Γ(X.left, U)) : mulPrecomp U (oneTmulFunction U f) =
    bidifferentialPostcomp (mulOn X U f) (bidifferentialMul X U) :=
  Bidifferential.ext fun V a b => (mulPrecomp_tmul_apply _ _ V a b).trans
    (mul_left_comm a (restrictSections X V.2 f) b)

theorem externalAction_functionTmulOne (f : Γ(X.left, U)) (a : (K.X 0).val.obj (op U))
    (b : (L.X 0).val.obj (op U)) :
    externalAction K L U 0 (functionTmulOne U f) (pairSummand K L U
        ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from b))) =
      pairSummand K L U ((show (linearSections X U).obj (K.X 0) from functionOperator f • a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from b)) :=
  (pairSummand_pairOperator K L _ _ _).symm.trans (congrArg (fun q => pairSummand K L U
    ((show (linearSections X U).obj (K.X 0) from functionOperator f • a) ⊗ₜ[k] q))
      (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) b))

theorem externalAction_oneTmulFunction (f : Γ(X.left, U)) (a : (K.X 0).val.obj (op U))
    (b : (L.X 0).val.obj (op U)) :
    externalAction K L U 0 (oneTmulFunction U f) (pairSummand K L U
        ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from b))) =
      pairSummand K L U ((show (linearSections X U).obj (K.X 0) from a) ⊗ₜ[k]
          (show (linearSections X U).obj (L.X 0) from functionOperator f • b)) :=
  (pairSummand_pairOperator K L _ _ _).symm.trans (congrArg (fun q => pairSummand K L U
    (q ⊗ₜ[k] (show (linearSections X U).obj (L.X 0) from functionOperator f • b)))
      (one_smul ((differentialOperatorSheaf X).obj.obj (op U)) a))

theorem biGerm_res_tmul (h : V ≤ U) (hx : x ∈ V) (P Q : differentialOperatorsOn X U) :
    biGerm x U (h hx) (P ⊗ₜ[k] Q) =
      biGerm x V hx (restrictOperators X h P ⊗ₜ[k] restrictOperators X h Q) :=
  (biGerm_res h hx _).symm.trans (congrArg (biGerm x V hx) (restrictBiOperators_tmul X h P Q))

theorem biGerm_functionTmulOne (h : V ≤ U) (hx : x ∈ V) (f : Γ(X.left, U)) :
    biGerm x U (h hx) (functionTmulOne U f) =
      biGerm x V hx (functionTmulOne V (restrictSections X h f)) :=
  (biGerm_res_tmul h hx _ _).trans (congrArg (fun P => biGerm x V hx (P ⊗ₜ[k] 1))
    (restrictOperators_mulOn h f))

theorem biGerm_oneTmulFunction (h : V ≤ U) (hx : x ∈ V) (f : Γ(X.left, U)) :
    biGerm x U (h hx) (oneTmulFunction U f) =
      biGerm x V hx (oneTmulFunction V (restrictSections X h f)) :=
  (biGerm_res_tmul h hx _ _).trans (congrArg (fun P => biGerm x V hx (1 ⊗ₜ[k] P))
    (restrictOperators_mulOn h f))

/-- Operators whose product with multiplication is an operator on one variable act on germs. -/
theorem tensorPairGerm_smul (hx : x ∈ U) {E : BiOperators X U} {Q : differentialOperatorsOn X U}
    (hE : mulPrecomp U E = bidifferentialPostcomp Q (bidifferentialMul X U))
    {z w : sectionsPair K L U}
    (h : externalAction K L U 0 E (pairSummand K L U z) = pairSummand K L U w) :
    tensorPairGerm K L hx w = DerivedTensor.ringGerm (differentialOperatorSheaf X).obj x U hx
      (show (differentialOperatorSheaf X).obj.obj (op U) from Q) • tensorPairGerm K L hx z :=
  ((congrArg (fun s => mulTensorStalk (pairs K L).val hx
    (DerivedTensor.moduleGerm _ U x hx s)) (externalPairSection_action K L E z w h)).trans
      (congrArg (mulTensorStalk (pairs K L).val hx) (DerivedTensor.moduleGerm_smul hx _ _))).trans
        (mulTensorStalk_smul hx hE _)

/-- Functions pass from one factor to the other. -/
theorem tensorTmul_balanced (hx : x ∈ U) (f : Γ(X.left, U))
    (a : (K.X 0).val.obj (op U)) (b : (L.X 0).val.obj (op U)) :
    tensorTmul K L hx (functionOperator f • a) b =
      tensorTmul K L hx a (functionOperator f • b) :=
  (tensorPairGerm_smul K L hx (mulPrecomp_functionTmulOne f)
    (externalAction_functionTmulOne K L f a b)).trans
      (tensorPairGerm_smul K L hx (mulPrecomp_oneTmulFunction f)
        (externalAction_oneTmulFunction K L f a b)).symm

/-- The germ of `mul ⊗ (a ⊗ b)` for fixed `b`, as a map out of the stalk of the first factor. -/
def leftStalkHom (V : X.left.Opens) (hx : x ∈ V) (b : DSections (L.X 0) V) :
    ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  DerivedTensor.stalkDesc (P := (K.X 0).val.presheaf)
    (fun U hU => ((tensorTmul K L (U := U ⊓ V) ⟨hU, hx⟩).flip
      (restrictDSection (L.X 0) inf_le_right b)).comp
        (restrictDSection (K.X 0) (inf_le_left : U ⊓ V ≤ U)))
    fun U U' hU hU' h a => by
      change tensorTmul K L _ (restrictDSection (K.X 0) inf_le_left (restrictDSection (K.X 0) h a))
          (restrictDSection (L.X 0) inf_le_right b) =
        tensorTmul K L _ (restrictDSection (K.X 0) inf_le_left a)
          (restrictDSection (L.X 0) inf_le_right b)
      rw [← tensorTmul_restrict K L (inf_le_inf_right V h) ⟨hU', hx⟩,
        restrictDSection_restrictDSection, restrictDSection_restrictDSection,
        restrictDSection_restrictDSection]

theorem leftStalkHom_germ {W : X.left.Opens} (hx : x ∈ V) (hW : x ∈ W) (b : DSections (L.X 0) V)
    (a : DSections (K.X 0) W) :
    leftStalkHom K L V hx b (moduleGerm (K.X 0).val W x hW a) =
      tensorTmul K L (U := W ⊓ V) ⟨hW, hx⟩ (restrictDSection (K.X 0) inf_le_left a)
        (restrictDSection (L.X 0) inf_le_right b) :=
  DerivedTensor.stalkDesc_germ (P := (K.X 0).val.presheaf) _ _ W hW a

theorem leftStalkHom_restrict (h : V ≤ U) (hx : x ∈ V) (b : DSections (L.X 0) U) :
    leftStalkHom K L V hx (restrictDSection (L.X 0) h b) = leftStalkHom K L U (h hx) b := by
  refine DerivedTensor.stalk_addHom_ext fun W hW a =>
    (leftStalkHom_germ K L hx hW _ a).trans (Eq.trans ?_ (leftStalkHom_germ K L (h hx) hW b a).symm)
  rw [← tensorTmul_restrict K L (inf_le_inf_left W h) ⟨hW, hx⟩,
    restrictDSection_restrictDSection, restrictDSection_restrictDSection,
    restrictDSection_restrictDSection]

/-- `b ↦ (a ↦` the germ of `mul ⊗ (a ⊗ b))`. -/
def leftStalkAddHom (V : X.left.Opens) (hx : x ∈ V) :
    DSections (L.X 0) V →+
      ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  AddMonoidHom.mk' (leftStalkHom K L V hx) fun b b' =>
    DerivedTensor.stalk_addHom_ext fun W hW a => by
      refine (leftStalkHom_germ K L hx hW _ a).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun p q : TensorStalk K L x => p + q)
        (leftStalkHom_germ K L hx hW b a).symm (leftStalkHom_germ K L hx hW b' a).symm)
      rw [map_add, map_add]

variable (x) in
/-- The germs of `mul ⊗ (a ⊗ b)`, biadditively on the stalks. -/
def tensorGermPairing : ↑(TopCat.Presheaf.stalk (L.X 0).val.presheaf x) →+
    ↑(TopCat.Presheaf.stalk (K.X 0).val.presheaf x) →+ TensorStalk K L x :=
  DerivedTensor.stalkDesc (P := (L.X 0).val.presheaf) (leftStalkAddHom K L)
    fun _ _ _ hV' h b => leftStalkHom_restrict K L h hV' b

theorem tensorGermPairing_germ (hx : x ∈ U) (a : DSections (K.X 0) U) (b : DSections (L.X 0) U) :
    tensorGermPairing K L x (moduleGerm (L.X 0).val U x hx b) (moduleGerm (K.X 0).val U x hx a) =
      tensorTmul K L hx a b :=
  ((DFunLike.congr_fun (DerivedTensor.stalkDesc_germ (P := (L.X 0).val.presheaf)
    (leftStalkAddHom K L) _ U hx b) _).trans (leftStalkHom_germ K L hx hx b a)).trans
      (tensorTmul_restrict K L (inf_le_left : U ⊓ U ≤ U) ⟨hx, hx⟩ a b)

/-- Two germs have representatives on one open. -/
theorem exists_two_germs (M N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (a : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) (b : ↑(TopCat.Presheaf.stalk N.val.presheaf x))
    (r : X.left.presheaf.stalk x) :
    ∃ (U : X.left.Opens) (hx : x ∈ U) (m : M.val.obj (op U)) (n : N.val.obj (op U))
      (f : Γ(X.left, U)), moduleGerm M.val U x hx m = a ∧ moduleGerm N.val U x hx n = b ∧
        X.left.presheaf.germ U x hx f = r := by
  obtain ⟨U₁, h₁, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := M.val) a
  obtain ⟨U₂, h₂, n, rfl⟩ := DerivedTensor.exists_moduleGerm_eq (M := N.val) b
  obtain ⟨U₃, h₃, f, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf r
  let U := U₁ ⊓ U₂ ⊓ U₃
  have e₁ : U ≤ U₁ := inf_le_left.trans inf_le_left
  have e₂ : U ≤ U₂ := inf_le_left.trans inf_le_right
  have e₃ : U ≤ U₃ := inf_le_right
  exact ⟨U, ⟨⟨h₁, h₂⟩, h₃⟩, _, _, X.left.presheaf.map (homOfLE e₃).op f,
    DerivedTensor.moduleGerm_res e₁ _ m, DerivedTensor.moduleGerm_res e₂ _ n,
    TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE e₃) x _ f⟩

variable (x) in
/-- `a_x ⊗ b_x ↦` the germ of `mul ⊗ (a ⊗ b)`. -/
def stalkTensorMap : StalkProduct (K.X 0) (L.X 0) x →+ TensorStalk K L x :=
  TensorProduct.liftAddHom (tensorGermPairing K L x).flip fun r a b => by
    obtain ⟨U, hx, m, n, f, rfl, rfl, rfl⟩ := exists_two_germs (K.X 0) (L.X 0) a b r
    change tensorGermPairing K L x _ _ = tensorGermPairing K L x _ _
    refine (congrArg (tensorGermPairing K L x (moduleGerm (L.X 0).val U x hx n))
      (germ_smul_moduleGerm (K.X 0) hx f m)).trans ?_
    refine Eq.trans ?_ (congrArg (fun q => tensorGermPairing K L x q
      (moduleGerm (K.X 0).val U x hx m)) (germ_smul_moduleGerm (L.X 0) hx f n)).symm
    rw [tensorGermPairing_germ, tensorGermPairing_germ]
    exact tensorTmul_balanced K L hx f m n

theorem stalkTensorMap_sectionProduct (hx : x ∈ U) (z : sectionsPair K L U) :
    stalkTensorMap K L x (sectionProduct K L hx z) = tensorPairGerm K L hx z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => exact tensorGermPairing_germ K L hx a b

/-- An operator acting as the identity passes from one factor to the other. -/
theorem sectionProduct_pairOperator (hx : x ∈ U) (g : Γ(X.left, U))
    {e : differentialOperatorsOn X U}
    (he : ∀ (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (m : M.val.obj (op U)),
      (show (differentialOperatorSheaf X).obj.obj (op U) from e) • m = m)
    (z : sectionsPair K L U) :
    sectionProduct K L hx (pairOperator K L (functionOperator g) e z) =
      sectionProduct K L hx (pairOperator K L e (functionOperator g) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    refine (congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q :
        StalkProduct (K.X 0) (L.X 0) x))
      (germ_smul_moduleGerm (K.X 0) hx g a).symm
        (congrArg (moduleGerm (L.X 0).val U x hx) (he (L.X 0) b))).trans ?_
    refine (TensorProduct.smul_tmul _ _ _).trans ?_
    exact congrArg₂ (fun p q => (p ⊗ₜ[X.left.presheaf.stalk x] q :
        StalkProduct (K.X 0) (L.X 0) x))
      (congrArg (moduleGerm (K.X 0).val U x hx) (he (K.X 0) a)).symm
        (germ_smul_moduleGerm (L.X 0) hx g b)

variable {θ : stalkObj (pairs K L).val x →+ StalkProduct (K.X 0) (L.X 0) x}
  (hθ : ∀ (U : X.left.Opens) (hx : x ∈ U) (z : sectionsPair K L U),
    θ (externalPairGerm K L hx z) = sectionProduct K L hx z)

include hθ

/-- Operators on the germs of pairs act on the tensors of sections. -/
theorem map_biGerm_smul (hx : x ∈ U) {E : BiOperators X U} {z w : sectionsPair K L U}
    (h : externalAction K L U 0 E (pairSummand K L U z) = pairSummand K L U w) :
    θ ((show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from biGerm x U hx E) •
      externalPairGerm K L hx z) = sectionProduct K L hx w :=
  (congrArg θ ((DerivedTensor.moduleGerm_smul hx _ _).symm.trans
    (congrArg (DerivedTensor.moduleGerm _ U x hx)
      (externalPairSection_action K L E z w h).symm))).trans (hθ U hx w)

/-- A map to the tensor product of stalks that is that of the factors on tensors of sections
does not distinguish `f ⊗ 1` and `1 ⊗ f`. -/
theorem map_biGerm_smul_eq (h : V ≤ U) (hx : x ∈ V) (f : Γ(X.left, U)) (z : sectionsPair K L V) :
    θ ((show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
        biGerm x U (h hx) (functionTmulOne U f)) • externalPairGerm K L hx z) =
      θ ((show DerivedTensor.ringStalk (biOperatorSheaf X).obj x from
        biGerm x U (h hx) (oneTmulFunction U f)) • externalPairGerm K L hx z) := by
  rw [biGerm_functionTmulOne h hx, biGerm_oneTmulFunction h hx]
  exact (map_biGerm_smul K L hθ hx (pairSummand_pairOperator K L _ _ z).symm).trans
    ((sectionProduct_pairOperator K L hx (restrictSections X h f) (fun M m => one_smul _ m) z).trans
      (map_biGerm_smul K L hθ hx (pairSummand_pairOperator K L _ _ z).symm).symm)

omit hθ

variable [CharZero k]

include hK in
/-- **The stalk of the tensor product over the functions is the tensor product of the stalks.** -/
theorem bijective_stalkTensorMap (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hx : x ∈ U) :
    Function.Bijective (stalkTensorMap K L x) := by
  obtain ⟨θ, hθ⟩ := exists_pairProductHom K L hK x
  have key : ∀ q, stalkTensorMap K L x (θ q) = mulTensorStalk (pairs K L).val hx q := fun q => by
    obtain ⟨V, h, hxV, z, rfl⟩ := exists_externalPairGerm_eq K L hK hx q
    rw [hθ, stalkTensorMap_sectionProduct]
    exact mulTensorStalk_eq (pairs K L).val h hxV _
  have hsurj : Function.Surjective θ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add s t hs ht =>
      obtain ⟨p, rfl⟩ := hs
      obtain ⟨q, rfl⟩ := ht
      exact ⟨p + q, map_add _ _ _⟩
    | tmul a b =>
      obtain ⟨W, hxW, m, n, -, rfl, rfl, -⟩ := exists_two_germs (K.X 0) (L.X 0) a b 0
      exact ⟨_, hθ W hxW ((show (linearSections X W).obj (K.X 0) from m) ⊗ₜ[k]
        (show (linearSections X W).obj (L.X 0) from n))⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
  · obtain ⟨q, rfl⟩ := hsurj t
    refine map_eq_zero_of_mem_iSup (R := DerivedTensor.ringStalk (biOperatorSheaf X).obj x) θ
      (biGerm x U hx).toAddMonoidHom (a := functionTmulOne U) (b := oneTmulFunction U)
      (fun f p => ?_)
      (mem_of_mulTensorStalk_eq_zero hU c hx (pairs K L).val q ((key q).symm.trans ht))
    obtain ⟨V, h, hxV, z, rfl⟩ := exists_externalPairGerm_eq K L hK hx p
    exact map_biGerm_smul_eq K L hθ h hxV f z
  · obtain ⟨q, rfl⟩ := surjective_mulTensorStalk hU c hx (pairs K L).val y
    exact ⟨θ q, key q⟩

end SatakePackage.LanglandsSatake

end
