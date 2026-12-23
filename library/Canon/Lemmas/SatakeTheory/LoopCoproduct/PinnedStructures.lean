import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.CategoryTheory.FibreFunctor.Representations
import Canon.Lemmas.SatakeTheory.LoopCoproduct.NilpotentMaps
import Canon.SatakeTheory.GrassmannianClass

/-!
# Coproducts of classes do not depend on the monoidal structures

Two identifications of a category with the representations of a pinned reductive group that turn
the same functor, weights and endomorphism into the forgetful functor, the weights of the torus and
the principal nilpotent agree up to isomorphism, whatever monoidal structures they respect. Each
endomorphism of the functor is therefore the same endomorphism of the forgetful functor through
both. For the Satake category it follows that the coproducts of the classes on the affine
Grassmannian, and with them the primitive classes, are the same for all convolution structures with
a pinned equivalence.

## Main definitions and results

* `SatakeTheory.exists_hom_overEquiv_eq`: the comparison of two identifications.
* `SatakeTheory.overEquiv_app_eq`: endomorphisms of the functor through both.
* `SatakeTheory.IsCoproductOver`: coproducts, read on representations.
* `SatakeTheory.PinnedConvolution`: convolution structures with a pinned equivalence.
* `SatakeTheory.PinnedConvolution.isCoproduct_iff`,
  `SatakeTheory.PinnedConvolution.isPrimitiveClass_iff`: they have the same coproducts and the same
  primitive classes.
-/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open CategoryTheory.FibreFunctor ClassicalLanglands DerivedGeometry LanglandsStatement HopfAlgebra
open scoped TensorProduct

namespace SatakeTheory

section Comparison

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {B : Type u} [CommRing B]
  [HopfAlgebra k B] [ConnectedSpace (PrimeSpectrum B)] (hB : IsReductive k B) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k B X) {C : Type*}
  [Category* C] {F : C ⥤ ModuleCat.{u} k} {W : ∀ Y : C, X → Submodule k (F.obj Y)}
  (hW : ∀ {Y Z : C} (f : Y ⟶ Z) l, ∀ v ∈ W Y l, (F.map f).hom v ∈ W Z l) {c : F ⟶ F}
  {S S' : FDComod k B ⥤ C} [S.EssSurj] (β : S ⋙ F ≅ FDComod.forgetModule)
  (β' : S' ⋙ F ≅ FDComod.forgetModule)
  (hβ : ∀ V l, (W (S.obj V) l).map (β.hom.app V).hom = FDComod.weightSpace P.torus V l)
  (hβ' : ∀ V l, (W (S'.obj V) l).map (β'.hom.app V).hom = FDComod.weightSpace P.torus V l)
  (hc : ∀ V : FDComod k B, c.app (S.obj V) ≫ β.hom.app V =
    β.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V P.principalNilpotent))
  (hc' : ∀ V : FDComod k B, c.app (S'.obj V) ≫ β'.hom.app V =
    β'.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V P.principalNilpotent))

include hB hW hβ hβ' hc hc'

/-- **Two identifications with the representations of a pinned group that respect the weights and
the principal nilpotent agree up to isomorphism.** -/
theorem exists_hom_overEquiv_eq (V : FDComod k B) : ∃ θ : S.obj V ⟶ S'.obj V,
    ∀ x, overEquiv F β' V ((F.map θ).hom x) = overEquiv F β V x := by
  let U := S.objPreimage (S'.obj V)
  let i : S.obj U ≅ S'.obj V := S.objObjPreimageIso (S'.obj V)
  let g : V →ₗ[k] U := (overEquiv F β U).toLinearMap ∘ₗ (F.map i.inv).hom ∘ₗ
    (overEquiv F β' V).symm.toLinearMap
  have hi : ∀ x, (F.map i.hom).hom ((F.map i.inv).hom x) = x := fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.mapIso i).inv_hom_id) x
  have hg : g ∈ FDComod.homSubmodule V U := by
    refine P.mem_homSubmodule hB (fun l x hx => ?_) fun x => ?_
    · rw [← hβ' V l] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      rw [← hβ U l]
      refine ⟨_, hW i.inv l w hw, ?_⟩
      exact congrArg (fun z => overEquiv F β U ((F.map i.inv).hom z))
        ((overEquiv F β' V).symm_apply_apply w).symm
    · obtain ⟨w, rfl⟩ := (overEquiv F β' V).surjective x
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc' V)) w
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hc U)) ((F.map i.inv).hom w)
      have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (c.naturality i.inv)) w
      refine (congrArg g h1.symm).trans ?_
      refine (congrArg (fun z => overEquiv F β U ((F.map i.inv).hom z))
        ((overEquiv F β' V).symm_apply_apply _)).trans ?_
      refine (congrArg (overEquiv F β U) h3.symm).trans (h2.trans ?_)
      exact congrArg (fun z => PointDerivation.differential U P.principalNilpotent
        (overEquiv F β U ((F.map i.inv).hom z))) ((overEquiv F β' V).symm_apply_apply w).symm
  refine ⟨S.map (FDComod.ofHom g hg) ≫ i.hom, fun x => ?_⟩
  have h : (F.map (S.map (FDComod.ofHom g hg))).hom x =
      (F.map i.inv).hom ((overEquiv F β' V).symm (overEquiv F β V x)) :=
    (overEquiv F β U).injective (overEquiv_naturality F β (FDComod.ofHom g hg) x)
  rw [F.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, h, hi, LinearEquiv.apply_symm_apply]

/-- **An endomorphism of the functor is the same endomorphism of each representation through both
identifications.** -/
theorem overEquiv_app_eq (N : F ⟶ F) (V : FDComod k B) (y : V) :
    overEquiv F β V ((N.app (S.obj V)).hom ((overEquiv F β V).symm y)) =
      overEquiv F β' V ((N.app (S'.obj V)).hom ((overEquiv F β' V).symm y)) := by
  obtain ⟨θ, hθ⟩ := exists_hom_overEquiv_eq hB P hW β β' hβ hβ' hc hc' V
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (N.naturality θ))
    ((overEquiv F β V).symm y)
  have hy : (F.map θ).hom ((overEquiv F β V).symm y) = (overEquiv F β' V).symm y :=
    (overEquiv F β' V).injective (by rw [hθ, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])
  rw [← hθ, ← hy]
  exact congrArg (overEquiv F β' V) h.symm

end Comparison

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

open Functor.LaxMonoidal Functor.Monoidal

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {B : Type u} [CommRing B] [HopfAlgebra k B]
  {S : FDComod k B ⥤ ρ.SatakeCategory P}

section Coproduct

variable (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule)
  (act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ))
  (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ)

/-- An element `t` is the coproduct of a class `y` through an identification `(S, β)` of the Satake
category with representations: `y` acts on the tensor product of two representations as `t`. The
monoidal structures of the Satake category and of cohomology do not enter. -/
def IsCoproductOver : Prop :=
  ∃ act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ),
    (∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => grassmannianCohomology ρ γ a) a x))) ∧
    ∀ (V V' : FDComod k B) (x : V) (x' : V'),
      overEquiv _ β (V ⊗ V') (((act y).app (S.obj (V ⊗ V'))).hom
        ((overEquiv _ β (V ⊗ V')).symm (x ⊗ₜ[k] x'))) =
      TensorProduct.map ((overEquiv _ β V).toLinearMap ∘ₗ cupWith act ((overEquiv _ β V).symm x))
        ((overEquiv _ β V').toLinearMap ∘ₗ cupWith act ((overEquiv _ β V').symm x')) t

variable [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]

/-- The action of a class on products, read on representations. -/
theorem forall_app_μ_iff [S.Monoidal] [S.EssSurj] [β.hom.IsMonoidal] :
    (∀ (A A' : ρ.SatakeCategory P) (u : (ρ.cohomology P γ).obj A) (v : (ρ.cohomology P γ).obj A'),
      ((act y).app (A ⊗ A')).hom ((μ (ρ.cohomology P γ) A A').hom (u ⊗ₜ[k] v)) =
        (μ (ρ.cohomology P γ) A A').hom (TensorProduct.map (cupWith act u) (cupWith act v) t)) ↔
    ∀ (V V' : FDComod k B) (x : V) (x' : V'),
      overEquiv _ β (V ⊗ V') (((act y).app (S.obj (V ⊗ V'))).hom
        ((overEquiv _ β (V ⊗ V')).symm (x ⊗ₜ[k] x'))) =
      TensorProduct.map ((overEquiv _ β V).toLinearMap ∘ₗ cupWith act ((overEquiv _ β V).symm x))
        ((overEquiv _ β V').toLinearMap ∘ₗ cupWith act ((overEquiv _ β V').symm x')) t := by
  have hμ : ∀ (V V' : FDComod k B)
      (w : (ρ.cohomology P γ).obj (S.obj V) ⊗[k] (ρ.cohomology P γ).obj (S.obj V')),
      overEquiv _ β (V ⊗ V') (((ρ.cohomology P γ).map (μ S V V')).hom
        ((μ (ρ.cohomology P γ) _ _).hom w)) =
      TensorProduct.map (overEquiv _ β V).toLinearMap (overEquiv _ β V').toLinearMap w := by
    intro V V' w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add w w' h h' => simp only [map_add, h, h']
    | tmul a b => exact overEquiv_tensorImage _ β V V' a b
  have key : ∀ (V V' : FDComod k B) (x : V) (x' : V'),
      overEquiv _ β (V ⊗ V') (((act y).app (S.obj (V ⊗ V'))).hom
        ((overEquiv _ β (V ⊗ V')).symm (x ⊗ₜ[k] x'))) =
      overEquiv _ β (V ⊗ V') (((ρ.cohomology P γ).map (μ S V V')).hom
        (((act y).app (S.obj V ⊗ S.obj V')).hom ((μ (ρ.cohomology P γ) _ _).hom
          ((overEquiv _ β V).symm x ⊗ₜ[k] (overEquiv _ β V').symm x')))) := by
    intro V V' x x'
    refine congrArg (overEquiv _ β (V ⊗ V')) (Eq.trans ?_ (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((act y).naturality (μ S V V'))) _))
    refine congrArg ((act y).app (S.obj (V ⊗ V'))).hom ((overEquiv _ β (V ⊗ V')).injective ?_)
    rw [LinearEquiv.apply_symm_apply]
    refine Eq.symm ((hμ V V' _).trans ?_)
    rw [TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨fun h V V' x x' => by
    rw [key, h, hμ, ← LinearMap.comp_apply, ← TensorProduct.map_comp], fun h => ?_⟩
  have hS : ∀ (V V' : FDComod k B) (u : (ρ.cohomology P γ).obj (S.obj V))
      (v : (ρ.cohomology P γ).obj (S.obj V')),
      ((act y).app (S.obj V ⊗ S.obj V')).hom ((μ (ρ.cohomology P γ) _ _).hom (u ⊗ₜ[k] v)) =
        (μ (ρ.cohomology P γ) _ _).hom (TensorProduct.map (cupWith act u) (cupWith act v) t) := by
    intro V V' u v
    have hinj : Function.Injective ((ρ.cohomology P γ).map (μ S V V')).hom :=
      (((ρ.cohomology P γ).mapIso (μIso S V V')).toLinearEquiv).injective
    refine hinj ((overEquiv _ β (V ⊗ V')).injective ?_)
    have h1 := key V V' (overEquiv _ β V u) (overEquiv _ β V' v)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h1
    rw [← h1, h, hμ, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      TensorProduct.map_comp, LinearMap.comp_apply]
  intro A A' u v
  let i : S.obj (S.objPreimage A) ≅ A := S.objObjPreimageIso A
  let j : S.obj (S.objPreimage A') ≅ A' := S.objObjPreimageIso A'
  obtain ⟨u, rfl⟩ := ((ρ.cohomology P γ).mapIso i).toLinearEquiv.surjective u
  obtain ⟨v, rfl⟩ := ((ρ.cohomology P γ).mapIso j).toLinearEquiv.surjective v
  have hcup : ∀ {A A' : ρ.SatakeCategory P} (f : A ⟶ A') (u : (ρ.cohomology P γ).obj A),
      cupWith act (((ρ.cohomology P γ).map f).hom u) =
        ((ρ.cohomology P γ).map f).hom ∘ₗ cupWith act u := fun f u => LinearMap.ext fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((act z).naturality f)) u
  have hn : ∀ w, (μ (ρ.cohomology P γ) A A').hom (TensorProduct.map
      ((ρ.cohomology P γ).map i.hom).hom ((ρ.cohomology P γ).map j.hom).hom w) =
      ((ρ.cohomology P γ).map (i.hom ⊗ₘ j.hom)).hom ((μ (ρ.cohomology P γ) _ _).hom w) :=
    fun w => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (μ_natural (ρ.cohomology P γ) i.hom j.hom)) w
  change ((act y).app (A ⊗ A')).hom ((μ (ρ.cohomology P γ) A A').hom
      (TensorProduct.map ((ρ.cohomology P γ).map i.hom).hom ((ρ.cohomology P γ).map j.hom).hom
        (u ⊗ₜ[k] v))) = (μ (ρ.cohomology P γ) A A').hom
          (TensorProduct.map (cupWith act (((ρ.cohomology P γ).map i.hom).hom u))
            (cupWith act (((ρ.cohomology P γ).map j.hom).hom v)) t)
  rw [hcup, hcup, TensorProduct.map_comp, LinearMap.comp_apply, hn, hn, ← hS]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((act y).naturality (i.hom ⊗ₘ j.hom))) _

variable {β y t} in
/-- The coproducts for a convolution structure with a monoidal equivalence `(S, β)` are those
through `(S, β)`. -/
theorem isCoproduct_iff_isCoproductOver [S.Monoidal] [S.EssSurj] [β.hom.IsMonoidal]
    (hconv : ρ.IsConvolutionProduct P fun A A' => A ⊗ A') :
    IsCoproduct ρ γ P y t ↔ IsCoproductOver β y t :=
  (and_iff_right hconv).trans (exists_congr fun act =>
    and_congr_right fun _ => forall_app_μ_iff β act y t)

end Coproduct

variable (ρ γ P) in
/-- A *pinned convolution structure*: a monoidal structure on the Satake category, whose product is
convolution, and on cohomology for which a pinned equivalence with the representations of
`Spec B` exists, for the weights `wt` and the endomorphism `c` of cohomology. -/
structure PinnedConvolution (Pd : Pinning k B (Module.Dual ℤ X))
    (wt : (ρ.cohomology P γ).Grading (X →+ ℤ)) (c : ρ.cohomology P γ ⟶ ρ.cohomology P γ) where
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory (ρ.SatakeCategory P)
  /-- The braiding. -/
  braided : BraidedCategory (ρ.SatakeCategory P)
  /-- The monoidal structure on cohomology. -/
  cohomology : (ρ.cohomology P γ).Monoidal
  isConvolutionProduct : ρ.IsConvolutionProduct P fun A A' => A ⊗ A'
  exists_isPinnedEquivalence : ∃ (S : FDComod k B ⥤ ρ.SatakeCategory P) (_ : S.Braided)
    (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule),
    IsPinnedEquivalence (ρ.cohomology P γ)
      (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom) c Pd.torus Pd.principalNilpotent
      S β

namespace PinnedConvolution

variable {Pd : Pinning k B (Module.Dual ℤ X)} {wt : (ρ.cohomology P γ).Grading (X →+ ℤ)}
  {c : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (K K' : PinnedConvolution ρ γ P Pd wt c)

/-- The coproducts are read through an identification with representations. -/
theorem exists_isCoproductOver :
    ∃ (S : FDComod k B ⥤ ρ.SatakeCategory P) (_ : S.EssSurj)
      (β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule),
      (∀ V (l : Module.Dual ℤ X), (wt.part (S.obj V) l.toAddMonoidHom).map (β.hom.app V).hom =
        FDComod.weightSpace Pd.torus V l) ∧
      (∀ V : FDComod k B, c.app (S.obj V) ≫ β.hom.app V =
        β.hom.app V ≫ ModuleCat.ofHom (PointDerivation.differential V Pd.principalNilpotent)) ∧
      ∀ (y : TotalCohomology ρ γ) (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ),
        letI := K.monoidal
        letI := K.cohomology
        IsCoproduct ρ γ P y t ↔ IsCoproductOver β y t := by
  let := K.monoidal
  let := K.braided
  let := K.cohomology
  obtain ⟨S, _, β, hS⟩ := K.exists_isPinnedEquivalence
  have := hS.isEquivalence
  have := hS.isMonoidal
  exact ⟨S, inferInstance, β, hS.map_weight, hS.map_endomorphism, fun y t =>
    isCoproduct_iff_isCoproductOver K.isConvolutionProduct⟩

variable [ConnectedSpace (PrimeSpectrum B)] (hB : IsReductive k B)
include hB

/-- **The coproduct of a class on the affine Grassmannian is the same for all pinned convolution
structures.** -/
theorem isCoproduct_iff {y : TotalCohomology ρ γ}
    {t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ} :
    (letI := K.monoidal; letI := K.cohomology; IsCoproduct ρ γ P y t) ↔
      letI := K'.monoidal; letI := K'.cohomology; IsCoproduct ρ γ P y t := by
  obtain ⟨S, _, β, hw, hc, h⟩ := K.exists_isCoproductOver
  obtain ⟨S', _, β', hw', hc', h'⟩ := K'.exists_isCoproductOver
  have hβ : ∀ (N : ρ.cohomology P γ ⟶ ρ.cohomology P γ) (V : FDComod k B) (z : V),
      overEquiv _ β V ((N.app (S.obj V)).hom ((overEquiv _ β V).symm z)) =
        overEquiv _ β' V ((N.app (S'.obj V)).hom ((overEquiv _ β' V).symm z)) :=
    overEquiv_app_eq hB Pd (W := fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
      (fun f _ _ h => wt.map_mem f h) β β' hw hw' hc hc'
  refine (h y t).trans (Iff.trans (exists_congr fun act => and_congr_right fun _ => ?_)
    (h' y t).symm)
  have hcup : ∀ (V : FDComod k B) (z : V),
      (overEquiv _ β V).toLinearMap ∘ₗ cupWith act ((overEquiv _ β V).symm z) =
        (overEquiv _ β' V).toLinearMap ∘ₗ cupWith act ((overEquiv _ β' V).symm z) :=
    fun V z => LinearMap.ext fun w => hβ (act w) V z
  simp only [hβ, hcup]

/-- **The primitive classes are the same for all pinned convolution structures.** -/
theorem isPrimitiveClass_iff {a : ℕ} {x : LevelClasses ρ a} :
    (letI := K.monoidal; letI := K.cohomology; IsPrimitiveClass ρ γ P x) ↔
      letI := K'.monoidal; letI := K'.cohomology; IsPrimitiveClass ρ γ P x :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    K.isCoproduct_iff K' hB

end PinnedConvolution

end SatakeTheory

end
