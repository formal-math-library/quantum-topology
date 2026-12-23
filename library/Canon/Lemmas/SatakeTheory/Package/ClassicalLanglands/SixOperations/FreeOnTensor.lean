import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FreeModule
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.ClassicalLanglands.SixOperations.TensorSectionMap
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DifferentialFrame.TransferKoszul

/-!
# Tensor products with the free module on an open

Let `T` be an `(S, R)`-bimodule on a space whose underlying presheaf is a sheaf and `U` an open.
Below `U` the tensor product of `T` with the free module on `U` has the sections of `T`, so on `U`
the natural map from the tensor product of sections to the sections of the tensor product is
invertible on the summands of finite sums of this free module, and their restrictions to `U` are
acyclic for the derived tensor product.

## Main results

* `ClassicalLanglands.RelativeBimodule.bijective_freeOnTensorSection`
* `ClassicalLanglands.RelativeBimodule.sectionsTensorHom`,
  `ClassicalLanglands.RelativeBimodule.isIso_sectionsTensorHom_app`
* `ClassicalLanglands.RelativeBimodule.quasiIso_restrict_tensorComplexAugmentation`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite MulOpposite

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder
  ConditionallyCompletePartialOrderInf.toPartialOrder

universe u

namespace SatakePackage.CategoryTheory

variable {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (τ : F ⟶ G)

/-- A natural map invertible at an object is so at its retracts. -/
theorem NatTrans.isIso_app_retract {X Y : A} (r : Retract X Y) [IsIso (τ.app Y)] :
    IsIso (τ.app X) := by
  refine ⟨G.map r.i ≫ inv (τ.app Y) ≫ F.map r.r, ?_, ?_⟩
  · rw [← τ.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, r.retract, F.map_id]
  · rw [Category.assoc, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc, ← G.map_comp,
      r.retract, G.map_id]

variable [Preadditive A] [Preadditive B] [F.Additive] [G.Additive]

/-- A natural map of additive functors invertible at the summands is invertible at a finite
biproduct. -/
theorem NatTrans.isIso_app_biproduct {ι : Type} [Fintype ι] (M : ι → A) [HasBiproduct M]
    (h : ∀ i, IsIso (τ.app (M i))) : IsIso (τ.app (⨁ M)) := by
  refine ⟨∑ i, G.map (biproduct.π M i) ≫ inv (τ.app (M i)) ≫ F.map (biproduct.ι M i), ?_, ?_⟩
  · simp only [Preadditive.comp_sum, ← τ.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp,
      ← F.map_sum, biproduct.total, F.map_id]
  · simp only [Preadditive.sum_comp, Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc,
      ← G.map_comp, ← G.map_sum, biproduct.total, G.map_id]

end SatakePackage.CategoryTheory

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

open LanglandsStatement SheafOfModules BalancedTensorProduct _root_.BalancedTensorProduct

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj) (U : Opens X)

/-- An open inside `U`, as a neighbourhood of itself. -/
abbrev openNhds (W : Opens X) : Nhds (𝟙 X) W := ⟨W, fun _ hx => hx⟩

/-- The free module on `U`, as a presheaf. -/
abbrev freeOnPresheaf : PresheafOfModules.{u} R.obj :=
  (freeOn R U).val

/-- The inclusion of an open in one of its neighbourhoods. -/
abbrev nhdsHom {W : Opens X} (V : Nhds (𝟙 X) W) : W ⟶ V.1 :=
  homOfLE fun _ hx => V.2 hx

section Presheaf

variable {U} {W : Opens X} (h : W ≤ U)

/-- `t ↦ t ⊗ e`, for the generator `e` of the free module on `U`. -/
def tmulGenerator : T.carrier.obj (op W) →+ T.TensorObj (freeOnPresheaf (R := R) U) W :=
  AddMonoidHom.mk' (fun t => T.tmul (openNhds W) t
      (restrictSection (freeOn R U) h (freeOnSection R U)))
    fun t t' => T.add_tmul (openNhds W) t t' _

/-- The coordinate of a section of the free module on an open inside `U`. -/
def freeCoordinate (V : Nhds (𝟙 X) W) (m : (freeOn R U).val.obj (op V.1)) : R.obj.obj (op W) :=
  Function.surjInv (bijective_smul_restrictSection (R := R) U h).2
    ((freeOn R U).val.map (nhdsHom V).op m)

theorem freeCoordinate_smul (V : Nhds (𝟙 X) W) (m : (freeOn R U).val.obj (op V.1)) :
    freeCoordinate h V m • restrictSection (freeOn R U) h (freeOnSection R U) =
      (freeOn R U).val.map (nhdsHom V).op m :=
  Function.surjInv_eq (bijective_smul_restrictSection (R := R) U h).2 _

theorem freeCoordinate_eq {V : Nhds (𝟙 X) W} {m : (freeOn R U).val.obj (op V.1)}
    {r : R.obj.obj (op W)} (hr : r • restrictSection (freeOn R U) h (freeOnSection R U) =
      (freeOn R U).val.map (nhdsHom V).op m) : freeCoordinate h V m = r :=
  (bijective_smul_restrictSection (R := R) U h).1
    ((freeCoordinate_smul h V m).trans hr.symm)

/-- `t ⊗ m ↦ t r`, where `r` is the coordinate of `m`. -/
def contractGenerator :
    T.TensorObj (freeOnPresheaf (R := R) U) W →ₗ[S.obj.obj (op W)] T.carrier.obj (op W) :=
  T.lift (RingHom.id _)
    (fun V => AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun m => T.act (openNhds W).2 (op (freeCoordinate h V m)) t) fun m m' => by
          rw [freeCoordinate_eq h (V := V) (r := freeCoordinate h V m + freeCoordinate h V m')
            (((add_smul _ _ _).trans (congrArg₂ (· + ·) (freeCoordinate_smul h V m)
              (freeCoordinate_smul h V m'))).trans
                (map_add ((freeOn R U).val.map (nhdsHom V).op).hom m m').symm),
            MulOpposite.op_add, map_add, LinearMap.add_apply])
      fun t t' => AddMonoidHom.ext fun m =>
        (T.act (openNhds W).2 (op (freeCoordinate h V m))).map_add t t')
    (fun V s t m => by
      simp only [AddMonoidHom.mk'_apply, RingHom.id_apply]
      exact (T.act (openNhds W).2 (op (freeCoordinate h V m))).map_smul s t)
    (fun V r t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [freeCoordinate_eq h (V := V) (m := r • m)
        (r := R.obj.map (nhdsHom V).op r * freeCoordinate h V m)
        (by rw [mul_smul, freeCoordinate_smul]
            exact ((freeOn R U).val.map_smul (nhdsHom V).op r m).symm),
        op_mul, map_mul, Module.End.mul_apply]
      exact congrArg _ (T.act_map_right (nhdsHom V) (openNhds W).2 r t).symm)
    fun V V' j t m => by
      simp only [AddMonoidHom.mk'_apply]
      rw [freeCoordinate_eq h (V := V') (m := (freeOn R U).val.map j.op m)
        (r := freeCoordinate h V m)
        (by rw [freeCoordinate_smul]
            exact (((freeOn R U).val.map_comp_apply j.op (nhdsHom V').op m).symm.trans
              ((freeOn R U).val.congr_map_apply (Subsingleton.elim _ _) m)).symm)]

theorem contractGenerator_tmul (V : Nhds (𝟙 X) W) (t : T.carrier.obj (op W))
    (m : (freeOnPresheaf (R := R) U).obj (op V.1)) :
    T.contractGenerator h (T.tmul V t m) =
      T.act (openNhds W).2 (op (freeCoordinate h V m)) t := by
  unfold contractGenerator
  exact T.lift_tmul _ _ _ _ _ V t m

theorem tmulGenerator_apply (t : T.carrier.obj (op W)) :
    T.tmulGenerator (R := R) h t =
      T.tmul (openNhds W) t (restrictSection (freeOn R U) h (freeOnSection R U)) :=
  rfl

/-- **Below `U` tensoring with the free module on `U` changes no section of `T`.** -/
theorem bijective_tmulGenerator : Function.Bijective (T.tmulGenerator (R := R) h) := by
  have h₁ : ∀ t, T.contractGenerator h (T.tmulGenerator (R := R) h t) = t := fun t => by
    rw [T.tmulGenerator_apply h t, T.contractGenerator_tmul h]
    rw [freeCoordinate_eq h (r := (1 : R.obj.obj (op W)))]
    · rw [op_one, map_one]
      rfl
    · rw [one_smul]
      exact (restrictSection_self _ _).symm
  refine ⟨Function.LeftInverse.injective h₁, fun z => ⟨T.contractGenerator h z, ?_⟩⟩
  refine DFunLike.congr_fun (T.tensor_ext
    (φ := (T.tmulGenerator (R := R) h).comp (T.contractGenerator h).toAddMonoidHom)
    (ψ := AddMonoidHom.id _) fun V t m => ?_) z
  refine (congrArg (T.tmulGenerator h) (T.contractGenerator_tmul h V t m)).trans ?_
  rw [T.tmulGenerator_apply h, T.act_tmul (openNhds W), freeCoordinate_smul]
  exact T.tmul_map V (V' := openNhds W) (nhdsHom V) t m

/-- The generator tensors commute with restriction. -/
theorem restrict_tmulGenerator {W' : Opens X} (i : W' ⟶ W) (t : T.carrier.obj (op W)) :
    T.restrict i (T.tmulGenerator (R := R) h t) =
      T.tmulGenerator (i.le.trans h) (T.res i t) := by
  refine (T.restrict_tmul i (openNhds W) t _).trans ?_
  refine (T.tmul_map (nhdsMap i (openNhds W)) (V' := openNhds W') i (T.res i t) _).symm.trans ?_
  exact congrArg (T.tmul (openNhds W') (T.res i t))
    (restrictSection_restrictSection (freeOn R U) i.le h (freeOnSection R U))

/-- The map from the sections of `T` to those of the sheaf `T ⊗ freeOn U`. -/
def freeOnTensorSection :
    T.carrier.obj (op W) →+ (T.sheafTensorOnSheaves.obj (freeOn R U)).val.obj (op W) :=
  ((CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    (T.tensor.obj (freeOnPresheaf (R := R) U)).presheaf).app (op W)).hom.comp
      (T.tmulGenerator h)

theorem map_freeOnTensorSection {W' : Opens X} (i : W' ⟶ W) (t : T.carrier.obj (op W)) :
    (T.sheafTensorOnSheaves.obj (freeOn R U)).val.map i.op (T.freeOnTensorSection h t) =
      T.freeOnTensorSection (i.le.trans h) (T.res i t) := by
  refine (NatTrans.naturality_apply (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
    (T.tensor.obj (freeOnPresheaf (R := R) U)).presheaf) i.op _).symm.trans ?_
  exact congrArg _ (T.restrict_tmulGenerator h i t)

variable (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)

include hT

/-- Sections of `T` with the same image in `T ⊗ freeOn U` are equal. -/
theorem injective_freeOnTensorSection : Function.Injective (T.freeOnTensorSection (R := R) h) := by
  let J := Opens.grothendieckTopology X
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨T.carrier.presheaf, hT⟩
  intro x y e
  have hloc := Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J
    (T.tensor.obj (freeOnPresheaf (R := R) U)).presheaf) (X := op W) _ _ e
  choose V j hj hx using hloc
  refine F.eq_of_locally_eq' (fun p : {p // p ∈ W} => V p.1 p.2) W (fun p => j p.1 p.2)
    (fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx p hp⟩) x y fun p => ?_
  refine (T.bijective_tmulGenerator ((j p.1 p.2).le.trans h)).1 ?_
  exact (T.restrict_tmulGenerator h _ x).symm.trans
    ((hj p.1 p.2).trans (T.restrict_tmulGenerator h _ y))

/-- **Below `U` the sheaf `T ⊗ freeOn U` has the sections of `T`.** -/
theorem bijective_freeOnTensorSection : Function.Bijective (T.freeOnTensorSection (R := R) h) := by
  let J := Opens.grothendieckTopology X
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨T.carrier.presheaf, hT⟩
  let N := T.sheafTensorOnSheaves.obj (freeOn R U)
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨N.val.presheaf, N.isSheaf⟩
  refine ⟨T.injective_freeOnTensorSection h hT, fun s => ?_⟩
  have hloc := Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J
    (T.tensor.obj (freeOnPresheaf (R := R) U)).presheaf) (U := op W) s
  choose V j hj hx using hloc
  choose z hz using fun p : {p // p ∈ W} => hj p.1 p.2
  choose t ht using fun p : {p // p ∈ W} =>
    (T.bijective_tmulGenerator ((j p.1 p.2).le.trans h)).2 (z p)
  have ht' : ∀ p, T.freeOnTensorSection ((j p.1 p.2).le.trans h) (t p) =
      N.val.map (j p.1 p.2).op s := fun p => (congrArg _ (ht p)).trans (hz p)
  let Vs : {p // p ∈ W} → Opens X := fun p => V p.1 p.2
  have hcov : W ≤ iSup Vs := fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hx p hp⟩
  obtain ⟨t₀, ht₀, -⟩ := F.existsUnique_gluing' Vs W (fun p => j p.1 p.2) hcov t fun p q => by
    refine T.injective_freeOnTensorSection
      (inf_le_left.trans ((j p.1 p.2).le.trans h)) hT ?_
    refine (T.map_freeOnTensorSection ((j p.1 p.2).le.trans h) (Opens.infLELeft _ _)
      (t p)).symm.trans ?_
    refine Eq.trans ?_ (T.map_freeOnTensorSection ((j q.1 q.2).le.trans h)
      (Opens.infLERight _ _) (t q))
    rw [ht', ht']
    exact (N.val.map_comp_apply (j p.1 p.2).op (Opens.infLELeft _ _).op s).symm.trans
      ((N.val.congr_map_apply (Subsingleton.elim _ _) s).trans
        (N.val.map_comp_apply (j q.1 q.2).op (Opens.infLERight _ _).op s))
  refine ⟨t₀, G.eq_of_locally_eq' Vs W (fun p => j p.1 p.2) hcov _ s fun p => ?_⟩
  refine (T.map_freeOnTensorSection h (j p.1 p.2) t₀).trans ((congrArg _ ?_).trans (ht' p))
  exact ht₀ p

end Presheaf

section Sections

/-- The operators on `U` act from the right on the sections of `T`. -/
@[implicit_reducible]
def sectionsRightModule : Module (R.obj.obj (op U))ᵐᵒᵖ (T.carrier.obj (op U)) :=
  Module.compHom (T.carrier.obj (op U)) (T.act (openNhds U).2)

/-- The two actions on the sections of `T` commute. -/
theorem smulCommClass_sectionsRightModule :
    letI := T.sectionsRightModule U
    SMulCommClass (S.obj.obj (op U)) (R.obj.obj (op U))ᵐᵒᵖ (T.carrier.obj (op U)) :=
  letI := T.sectionsRightModule U
  ⟨fun s r t => ((T.act (openNhds U).2 r).map_smul s t).symm⟩

attribute [local instance] sectionsRightModule smulCommClass_sectionsRightModule

omit S T in
/-- Taking sections is additive. -/
instance (W : Opens X) : (SheafOfModules.evaluation R (op W)).Additive :=
  inferInstanceAs (SheafOfModules.forget R ⋙ PresheafOfModules.evaluation R.obj (op W)).Additive

/-- The tensor product of the sections on `U`, as a functor of the module. -/
abbrev sectionsTensor : SheafOfModules.{u} R ⥤ ModuleCat.{u} (S.obj.obj (op U)) :=
  SheafOfModules.evaluation R (op U) ⋙
    leftTensor (S.obj.obj (op U)) (R.obj.obj (op U)) (T.carrier.obj (op U))

/-- The tensor of two sections on `U`, in the sheaf. -/
def sectionsTmul (N : SheafOfModules.{u} R) :
    T.carrier.obj (op U) →+ N.val.obj (op U) →+
      (T.sheafTensorOnSheaves.obj N).val.obj (op U) :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => T.tensorSection N U
      (T.tmul (openNhds U) t m)) fun m m' => by rw [T.tmul_add, map_add])
    fun t t' => AddMonoidHom.ext fun m => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, T.add_tmul, map_add]

/-- The map from the tensor product of sections to the sections of the tensor product. -/
def sectionsTensorApp (N : SheafOfModules.{u} R) :
    (T.sectionsTensor U).obj N ⟶
      (T.sheafTensorOnSheaves ⋙ SheafOfModules.evaluation S (op U)).obj N :=
  ModuleCat.ofHom
    (X := (T.sectionsTensor U).obj N)
    (Y := (T.sheafTensorOnSheaves.obj N).val.obj (op U))
    { toFun := BalancedTensorProduct.lift (T.sectionsTmul U N) fun t r m =>
        congrArg (T.tensorSection N U) (T.act_tmul (openNhds U) r t m)
      map_add' := map_add _
      map_smul' := fun s z => DFunLike.congr_fun (BalancedTensorProduct.addHom_ext
        (φ := (BalancedTensorProduct.lift (T.sectionsTmul U N) fun t r m =>
          congrArg (T.tensorSection N U) (T.act_tmul (openNhds U) r t m)).comp
            (DistribSMul.toAddMonoidHom ((T.sectionsTensor U).obj N) s))
        (ψ := (DistribSMul.toAddMonoidHom ((T.sheafTensorOnSheaves.obj N).val.obj (op U)) s).comp
          (BalancedTensorProduct.lift (T.sectionsTmul U N) fun t r m =>
            congrArg (T.tensorSection N U) (T.act_tmul (openNhds U) r t m)))
        fun t m => (congrArg (T.tensorSection N U) (T.smul_tmul (openNhds U) s t m).symm).trans
          ((T.tensorSection N U).map_smul s _)) z }

/-- **The comparison of the tensor product of sections with the sections of the tensor
product.** -/
def sectionsTensorHom :
    T.sectionsTensor U ⟶ T.sheafTensorOnSheaves ⋙ SheafOfModules.evaluation S (op U) where
  app := T.sectionsTensorApp U
  naturality N N' φ := leftTensor_hom_ext fun t m => by
    change T.sectionsTmul U N' t (φ.val.app (op U) m) =
      (T.sheafTensorOnSheaves.map φ).val.app (op U) (T.sectionsTmul U N t m)
    have h := congr(($((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 S.obj)).unit.naturality
      (T.tensor.map φ.val))).app (op U) (T.tmul (openNhds U) t m))
    exact (congrArg (T.tensorSection N' U)
      (T.tensorMapApp_tmul φ.val (openNhds U) t m).symm).trans h

variable (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf)

include hT

/-- The comparison is invertible on the free module on `U`. -/
theorem isIso_sectionsTensorHom_freeOn : IsIso ((T.sectionsTensorHom U).app (freeOn R U)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb := T.bijective_freeOnTensorSection (R := R) (le_refl U) hT
  let ι : T.carrier.obj (op U) →+ (T.sectionsTensor U).obj (freeOn R U) :=
    AddMonoidHom.mk' (fun t => leftTmul (N := (SheafOfModules.evaluation R (op U)).obj (freeOn R U))
        t (restrictSection (freeOn R U) le_rfl (freeOnSection R U)))
      fun t t' => DFunLike.congr_fun
        (map_add (tmulHom (R.obj.obj (op U)) (T.carrier.obj (op U)) _) t t') _
  have hι : Function.Surjective ι := fun z => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (map_zero ι).trans (map_zero _).symm⟩
    | tmul t m =>
      obtain ⟨r, hr⟩ := (bijective_smul_restrictSection (R := R) U (le_refl U)).2 m
      exact ⟨MulOpposite.op r • t, (leftTmul_smul r t _).trans (congrArg (leftTmul t) hr)⟩
    | add a b ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨y, hy⟩ := hb
      exact ⟨x + y, (map_add ι x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ a b).symm)⟩
  refine ⟨fun z w e => ?_, fun s => ?_⟩
  · obtain ⟨x, rfl⟩ := hι z
    obtain ⟨y, rfl⟩ := hι w
    exact congrArg ι (hb.1 e)
  · obtain ⟨t, ht⟩ := hb.2 s
    exact ⟨ι t, ht⟩

/-- **The comparison is invertible on summands of finite sums of the free module on `U`.** -/
theorem isIso_sectionsTensorHom_app {m : ℕ} {N : SheafOfModules.{u} R}
    [HasBiproduct fun _ : Fin m => freeOn R U]
    (r : Retract N (⨁ fun _ : Fin m => freeOn R U)) : IsIso ((T.sectionsTensorHom U).app N) := by
  have : ∀ _ : Fin m, IsIso ((T.sectionsTensorHom U).app (freeOn R U)) :=
    fun _ => T.isIso_sectionsTensorHom_freeOn U hT
  have := CategoryTheory.NatTrans.isIso_app_biproduct (T.sectionsTensorHom U)
    (fun _ : Fin m => freeOn R U) this
  exact CategoryTheory.NatTrans.isIso_app_retract _ r

end Sections

/-- A natural map of complex-valued functors is a quasi-isomorphism at the image of a summand of
a finite sum of copies of one object if it is one at the image of that object. -/
private theorem quasiIso_app_of_retract {A A' B : Type*} [Category* A] [Preadditive A]
    [Category* A'] [Preadditive A'] [Category* B] [Abelian B] (F : A ⥤ A') [F.Additive]
    {Φ Φ' : A' ⥤ CochainComplex B ℤ} [Φ.Additive] [Φ'.Additive] (ν : Φ ⟶ Φ') {m : ℕ} {M : A}
    [HasBiproduct fun _ : Fin m => M] {K : CochainComplex A ℤ} {p : ℤ}
    (r : Retract (K.X p) (⨁ fun _ : Fin m => M)) {M' : A'} (e : M' ≅ F.obj M)
    (h : QuasiIso (ν.app M')) : QuasiIso (ν.app (((F.mapHomologicalComplex _).obj K).X p)) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let τ := Functor.whiskerRight (Functor.whiskerLeft F ν) (HomologicalComplex.homologyFunctor _ _ i)
  change IsIso (τ.app (K.X p))
  have : ∀ _ : Fin m, IsIso (τ.app M) := fun _ =>
    (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight ν
      (HomologicalComplex.homologyFunctor _ _ i)) e).1
        ((quasiIsoAt_iff_isIso_homologyMap _ i).1 (h.quasiIsoAt i))
  have := CategoryTheory.NatTrans.isIso_app_biproduct τ (fun _ : Fin m => M) this
  exact CategoryTheory.NatTrans.isIso_app_retract τ r

section Acyclic

variable {k : Type u} [Field k] (α : constRing X k ⟶ R.obj)

omit S T in
/-- The free module on `U` restricts to the free module. -/
theorem nonempty_restrict_freeOn_iso :
    Nonempty (RelativeBimodule.freeModule (restrictSheafRing U R) ≅
      (restrictModules U R).obj (freeOn R U)) := by
  let R' := restrictSheafRing U R
  let N := (restrictModules U R).obj (freeOn R U)
  have hle : ∀ W : Opens ((Opens.toTopCat X).obj U), (openImage U).obj W ≤ U :=
    fun W _ ⟨y, _, hy⟩ => hy ▸ y.2
  let g (W : (Opens ((Opens.toTopCat X).obj U))ᵒᵖ) : N.val.obj W :=
    restrictSection (freeOn R U) (hle W.unop) (freeOnSection R U)
  let s : N.val.sections := PresheafOfModules.sectionsMk g
    fun W W' i => restrictSection_restrictSection (freeOn R U)
      ((openImage U).map i.unop).le (hle W.unop) (freeOnSection R U)
  let e := (PresheafOfModules.unitHomEquiv N.val).symm s
  have he : ∀ W, IsIso (e.app W) := fun W => by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (?_ : Function.Bijective fun r : R'.obj.obj W => e.app W r)
    rw [show (fun r : R'.obj.obj W => e.app W r) = fun r => r • g W from funext fun r => by
      have hs : e.app W (1 : R'.obj.obj W) = g W :=
        congrArg (fun t : N.val.sections => t.1 W)
          ((PresheafOfModules.unitHomEquiv N.val).apply_symm_apply s)
      rw [← hs]
      exact (congrArg (e.app W) (mul_one r).symm).trans ((e.app W).hom.map_smul r _)]
    exact bijective_smul_restrictSection (R := R) U (hle W.unop)
  let e' : PresheafOfModules.unit R'.obj ≅ N.val :=
    PresheafOfModules.isoMk (fun W => @asIso _ _ _ _ (e.app W) (he W))
      fun _ _ i => e.naturality i
  exact ⟨(PresheafOfModules.sheafification (𝟙 R'.obj)).mapIso e' ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R'.obj)).counit).app N⟩

/-- **Summands of finite sums of the free module on `U` are acyclic over `U`.** -/
theorem quasiIso_restrict_tensorComplexAugmentation
    (P : CochainComplex (SheafOfModules.{u} R) ℤ) (b : ℤ) [P.IsStrictlyLE b]
    (hP : ∀ p, ∃ (m : ℕ) (_ : HasBiproduct fun _ : Fin m => freeOn R U),
      Nonempty (Retract (P.X p) (⨁ fun _ : Fin m => freeOn R U))) :
    QuasiIso (((restrictModules U S).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((tensorComplexAugmentation α T).app P)) := by
  refine (quasiIso_restrict_tensorComplexAugmentation_iff U α T (id_comp_inclusion' U) P).2 ?_
  refine quasiIso_tensorComplexAugmentation_app (restrictSheafScalar U α)
    (T.restrictSheafOpen (id_comp_inclusion' U)) _ (b := b)
    (fun p hp => (restrictModules U R).map_isZero (P.isZero_of_isStrictlyLE b p hp)) fun p => ?_
  obtain ⟨m, _, ⟨r⟩⟩ := hP p
  obtain ⟨e⟩ := nonempty_restrict_freeOn_iso (R := R) U
  exact quasiIso_app_of_retract (restrictModules U R)
    (tensorResolutionAugmentation (restrictSheafScalar U α)
      (T.restrictSheafOpen (id_comp_inclusion' U))) r
    (M' := (PresheafOfModules.sheafification (𝟙 (restrictSheafRing U R).obj)).obj
      (PresheafOfModules.unit (restrictSheafRing U R).obj)) e
    (quasiIso_tensorResolutionAugmentation_app_sheafification (restrictSheafScalar U α)
      (T.restrictSheafOpen (id_comp_inclusion' U)) _
      (isSplitEpi_inducedAction_unit (restrictSheafScalar U α)))

end Acyclic

end SatakePackage.ClassicalLanglands.RelativeBimodule
