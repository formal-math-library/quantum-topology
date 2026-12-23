import Canon.Lemmas.Algebra.Homology.DerivedCategory.KProjectiveDerived
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.ClassicalLanglands.KProjectiveResolution
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DifferentialFrame.TransferKoszul
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.Filtered.ExtTop
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# The derived tensor product with a bimodule

For an `(E, D)`-bimodule `T` tensoring `T ⊗_D -` is left adjoint to `Hom_E(T, -)`. Its derived
functor on complexes of modules, computed by K-projective complexes, is therefore exact, preserves
sums, and takes the free module to `T`, right multiplications going to the action on `T`; on
K-projective resolutions it is the tensor product.

## Main results

* `BalancedTensorProduct.leftTensorAdjunction`
* `BalancedTensorProduct.exists_derived_leftTensor`: the derived functor.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

open CategoryTheory Limits MulOpposite

universe u

namespace SatakeTheory.RankOne.BalancedTensorProduct

open _root_.BalancedTensorProduct

variable (E D : Type u) [Ring E] [Ring D] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T] [SMulCommClass Dᵐᵒᵖ E T]

/-- The action of `D` on the maps out of the bimodule, through the right action. -/
def homAction (N : ModuleCat.{u} E) : D →+* AddMonoid.End (T →ₗ[E] N) where
  toFun b := AddMonoidHom.mk' (fun f => f ∘ₗ DistribSMul.toLinearMap E T (op b))
    fun _ _ => LinearMap.add_comp _ _ _
  map_one' := AddMonoidHom.ext fun f => LinearMap.ext fun t => congrArg f (one_smul Dᵐᵒᵖ t)
  map_mul' a b := AddMonoidHom.ext fun f => LinearMap.ext fun t =>
    congrArg f (mul_smul (op b) (op a) t)
  map_zero' := AddMonoidHom.ext fun f => LinearMap.ext fun t =>
    (congrArg f (zero_smul Dᵐᵒᵖ t)).trans (map_zero f)
  map_add' a b := AddMonoidHom.ext fun f => LinearMap.ext fun t =>
    (congrArg f (add_smul (op a) (op b) t)).trans (map_add f _ _)

/-- The maps out of a bimodule, as a module over the right ring. -/
def homObj (N : ModuleCat.{u} E) : ModuleCat.{u} D :=
  letI := Module.compHom (T →ₗ[E] N) (homAction E D T N)
  ModuleCat.of D (T →ₗ[E] N)

/-- The maps out of a bimodule as a functor. -/
def homFunctor : ModuleCat.{u} E ⥤ ModuleCat.{u} D where
  obj := homObj E D T
  map {N N'} g :=
    letI := Module.compHom (T →ₗ[E] N) (homAction E D T N)
    letI := Module.compHom (T →ₗ[E] N') (homAction E D T N')
    ModuleCat.ofHom (X := T →ₗ[E] N) (Y := T →ₗ[E] N')
      { toFun := fun f => g.hom ∘ₗ f
        map_add' := fun _ _ => LinearMap.comp_add _ _ _
        map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {E D T} in
/-- The adjunct of a map out of the tensor product. -/
def tensorCurry {M : ModuleCat.{u} D} {N : ModuleCat.{u} E}
    (f : (leftTensor E D T).obj M ⟶ N) : M ⟶ (homFunctor E D T).obj N :=
  letI := Module.compHom (T →ₗ[E] N) (homAction E D T N)
  ModuleCat.ofHom (Y := T →ₗ[E] N)
    { toFun := fun m =>
        { toFun := fun t => f.hom (leftTmul t m)
          map_add' := fun t t' => (congrArg f.hom
            (congrArg (fun φ : M →+ _ => φ m) (map_add (tmulHom D T M) t t'))).trans (map_add _ _ _)
          map_smul' := fun s t => (congrArg f.hom (smul_leftTmul s t m).symm).trans
            (f.hom.map_smul _ _) }
      map_add' := fun m m' => LinearMap.ext fun t =>
        (congrArg f.hom (map_add (tmulHom D T M t) m m')).trans (map_add _ _ _)
      map_smul' := fun b m => LinearMap.ext fun t =>
        congrArg f.hom (leftTmul_smul b t m).symm }

variable {E D T} in
/-- The adjunct of a map into the maps out of the bimodule. -/
def tensorUncurry {M : ModuleCat.{u} D} {N : ModuleCat.{u} E}
    (g : M ⟶ (homFunctor E D T).obj N) : (leftTensor E D T).obj M ⟶ N :=
  letI := Module.compHom (BalancedTensorProduct D T M) (leftAction E D T M)
  let φ : M →+ (T →ₗ[E] N) := AddMonoidHom.mk' (fun m => g.hom m) fun m m' => g.hom.map_add m m'
  let F : BalancedTensorProduct D T M →+ N := lift
    (AddMonoidHom.mk' (fun t => AddMonoidHom.mk' (fun m => φ m t)
      fun m m' => by rw [map_add, LinearMap.add_apply])
      fun t t' => AddMonoidHom.ext fun m => map_add (φ m) t t')
    fun t b m => (LinearMap.congr_fun (g.hom.map_smul b m) t).symm
  ModuleCat.ofHom (X := BalancedTensorProduct D T M)
    { F with
      map_smul' := fun s z => DFunLike.congr_fun (addHom_ext
        (φ := F.comp (leftAction E D T M s))
        (ψ := (DistribSMul.toAddMonoidHom N s).comp F)
        fun t m => (φ m).map_smul s t) z }

/-- Tensoring with a bimodule is left adjoint to the maps out of it. -/
def leftTensorAdjunction : leftTensor E D T ⊣ homFunctor E D T :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := tensorCurry
          invFun := tensorUncurry
          left_inv := fun _ => leftTensor_hom_ext fun _ _ => rfl
          right_inv := fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ =>
            LinearMap.ext fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => leftTensor_hom_ext fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The tensor product with the free module is the bimodule. -/
def leftTensorFreeIso : (leftTensor E D T).obj (ModuleCat.of D D) ≅ ModuleCat.of E T where
  hom := tensorUncurry (N := ModuleCat.of E T)
    (letI := Module.compHom (T →ₗ[E] T) (homAction E D T (ModuleCat.of E T))
    ModuleCat.ofHom (Y := T →ₗ[E] T)
      (LinearMap.toSpanSingleton D (T →ₗ[E] T) LinearMap.id))
  inv := ModuleCat.ofHom (Y := (leftTensor E D T).obj (ModuleCat.of D D))
    { toFun := fun t => leftTmul t (1 : D)
      map_add' := fun t t' =>
        congrArg (fun φ : D →+ _ => φ 1) (map_add (tmulHom D T D) t t')
      map_smul' := fun s t => (smul_leftTmul (N := ModuleCat.of D D) s t (1 : D)).symm }
  hom_inv_id := leftTensor_hom_ext fun t P =>
    (leftTmul_smul (N := ModuleCat.of D D) P t (1 : D)).trans
      (congrArg (leftTmul t) (mul_one P))
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun t => one_smul Dᵐᵒᵖ t

/-- Right multiplications on the free module become the action on the bimodule. -/
theorem map_rightScalar_leftTensorFreeIso (b : D) :
    (leftTensor E D T).map (FilteredAlgebra.rightScalar (op b)) ≫ (leftTensorFreeIso E D T).hom =
      (leftTensorFreeIso E D T).hom ≫
        ModuleCat.ofHom (DistribSMul.toLinearMap E T (op b)) :=
  leftTensor_hom_ext fun t P => mul_smul (op b) (op P) t

end SatakeTheory.RankOne.BalancedTensorProduct

namespace SatakeTheory.RankOne.DerivedCategory

open _root_.DerivedCategory

variable (R : Type u) [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]

instance : (Qh (C := ModuleCat.{u} R)).IsRightAdjoint :=
  isRightAdjoint_Qh CochainComplex.exists_isKProjective_quasiIso

instance : (Qh (C := ModuleCat.{u} R)).IsLeftAdjoint := by
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} (ModuleCat.{u} R)
  exact isLeftAdjoint_Qh fun K => ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩

end SatakeTheory.RankOne.DerivedCategory

namespace SatakeTheory.RankOne.BalancedTensorProduct

open _root_.DerivedCategory

variable (E D : Type u) [Ring E] [Ring D] (T : Type u) [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T] [SMulCommClass E Dᵐᵒᵖ T] [SMulCommClass Dᵐᵒᵖ E T]
  [HasDerivedCategory.{u} (ModuleCat.{u} D)]
  [HasDerivedCategory.{u} (ModuleCat.{u} E)]

/-- **The derived tensor product with a bimodule**: exact, preserving sums, with value the
bimodule on the free module and the tensor product on K-projective resolutions. -/
theorem exists_derived_leftTensor :
    ∃ (G : DerivedCategory (ModuleCat.{u} D) ⥤ DerivedCategory (ModuleCat.{u} E))
      (_ : G.CommShift ℤ) (_ : G.IsTriangulated)
      (_ : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) G)
      (e : G.obj ((singleFunctor _ 0).obj (ModuleCat.of D D)) ≅
        (singleFunctor _ 0).obj (ModuleCat.of E T)),
      (∀ b : D, G.map ((singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op b))) ≫ e.hom =
        e.hom ≫ (singleFunctor _ 0).map
          (ModuleCat.ofHom (DistribSMul.toLinearMap E T (op b)))) ∧
      ∀ (R : CochainComplex (ModuleCat.{u} D) ℤ ⥤ CochainComplex (ModuleCat.{u} D) ℤ)
        (ε : R ⟶ 𝟭 _) [∀ K, QuasiIso (ε.app K)], (∀ K, (R.obj K).IsKProjective) →
          Nonempty (Q ⋙ G ≅
            (R ⋙ (leftTensor E D T).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ Q) := by
  let adj := leftTensorAdjunction E D T
  have : (homFunctor E D T).Additive := adj.right_adjoint_additive
  let := adj.derivedCommShift
  have hP : Projective (ModuleCat.of D D) := (IsProjective.iff_projective _).1 inferInstance
  let F := singleFunctor (ModuleCat.{u} E) 0
  refine ⟨kProjectiveDerived (leftTensor E D T), inferInstance, adj.isTriangulated_derived,
    fun J => adj.kDerived.leftAdjoint_preservesColimits.preservesColimitsOfShape,
    kProjectiveDerivedSingleIso (leftTensor E D T) (ModuleCat.of D D) ≪≫
      F.mapIso (leftTensorFreeIso E D T), fun b => ?_,
    fun R ε _ hR => nonempty_iso_kProjectiveDerived (leftTensor E D T) R ε hR⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← F.map_comp,
    ← map_rightScalar_leftTensorFreeIso, F.map_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map (leftTensorFreeIso E D T).hom)
    ((kProjectiveDerivedSingle (leftTensor E D T)).naturality
      (FilteredAlgebra.rightScalar (op b))))).trans (Category.assoc _ _ _)

end SatakeTheory.RankOne.BalancedTensorProduct

end
