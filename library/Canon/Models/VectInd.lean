import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import Mathlib.LinearAlgebra.Coevaluation

open CategoryTheory Limits MonoidalCategory Opposite

namespace Canon.Models.VectInd

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(R, -)` is the forgetful functor of `ModuleCat R`. -/
def coyonedaSelfIsoForget (R : Type) [Ring R] :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{0} R) :=
  NatIso.ofComponents fun M => Equiv.toIso
    { toFun := fun f => f.hom 1
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
      left_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp only [ModuleCat.of_coe, ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply,
          one_smul]
      right_inv := fun x => by
        simp only [ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] }

/-- `R` is a finitely presentable object of `ModuleCat R`. -/
theorem isFinitelyPresentable_self (R : Type) [Ring R] :
    IsFinitelyPresentable.{0} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaSelfIsoForget R).symm⟩

noncomputable section

/-- Coordinate spaces `ℚ^(⊕ n)`, labelled by their dimension: a small model of `fdVect_ℚ`. -/
structure FinVect : Type where
  /-- The dimension. -/
  n : ℕ

namespace FinVect

/-- The underlying vector space `Fin n →₀ ℚ`. -/
abbrev V (X : FinVect) : Type := Fin X.n →₀ ℚ

/-- `FinVect` with `ℚ`-linear maps. -/
instance : Category FinVect where
  Hom X Y := X.V →ₗ[ℚ] Y.V
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

/-- A morphism of `FinVect` as a linear map. -/
abbrev lin {X Y : FinVect} (f : X ⟶ Y) : X.V →ₗ[ℚ] Y.V := f

/-- Composition in `FinVect` is composition of linear maps. -/
theorem comp_def {X Y Z : FinVect} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ g = (lin g) ∘ₗ (lin f) := rfl

/-- Homs of `FinVect` form an additive group (that of linear maps). -/
instance (X Y : FinVect) : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (X.V →ₗ[ℚ] Y.V))

/-- Homs of `FinVect` form a `ℚ`-vector space (that of linear maps). -/
instance (X Y : FinVect) : Module ℚ (X ⟶ Y) := inferInstanceAs (Module ℚ (X.V →ₗ[ℚ] Y.V))

/-- `FinVect` is preadditive. -/
instance : Preadditive FinVect where
  add_comp _ _ _ f f' g := LinearMap.comp_add f f' g
  comp_add _ _ _ f g g' := LinearMap.add_comp f g' g

/-- `FinVect` is `ℚ`-linear. -/
instance : Linear ℚ FinVect where
  smul_comp _ _ _ c f g := LinearMap.comp_smul g c f
  comp_smul _ _ _ f c g := LinearMap.smul_comp c g f

/-- `FinVect` as finite-dimensional spaces. -/
def toFG : FinVect ⥤ FGModuleCat.{0} ℚ where
  obj X := FGModuleCat.of ℚ X.V
  map f := FGModuleCat.ofHom f

/-- `toFG` is full. -/
instance : toFG.Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

/-- `toFG` is faithful. -/
instance : toFG.Faithful where
  map_injective h := congrArg (fun f => f.hom.hom) h

/-- `toFG` is essentially surjective (a basis of a finite-dimensional space). -/
instance : toFG.EssSurj where
  mem_essImage V := ⟨⟨Module.finrank ℚ V⟩, ⟨(LinearEquiv.ofFinrankEq _ _
    (by simp only [Module.finrank_finsupp, Fintype.card_fin, Module.finrank_self, mul_one,
      FGModuleCat.obj_carrier])).toFGModuleCatIso⟩⟩

/-- `toFG` is an equivalence. -/
instance : toFG.IsEquivalence where

/-- `toFG` is additive. -/
instance : toFG.Additive where
  map_add := rfl

/-- `toFG` is `ℚ`-linear. -/
instance : toFG.Linear ℚ where
  map_smul _ _ := rfl

/-- The equivalence `FinVect ≌ fdVect_ℚ`. -/
abbrev equivFG : FinVect ≌ FGModuleCat.{0} ℚ := toFG.asEquivalence

/-- The tensor product of `FinVect`, transported from `fdVect_ℚ`. -/
instance : MonoidalCategory FinVect := Monoidal.transport equivFG.symm

/-- `toFG` is monoidal. -/
instance : toFG.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported equivFG.symm).inverse.Monoidal

/-- `FinVect` has finite products. -/
instance : HasFiniteProducts FinVect :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence toFG⟩

/-- `FinVect` is abelian (transferred from `fdVect_ℚ`). -/
instance : Abelian FinVect := abelianOfEquivalence toFG

/-- The tensor product of `FinVect` is additive in each variable. -/
instance : MonoidalPreadditive FinVect := monoidalPreadditive_of_faithful toFG

/-- The tensor product of `FinVect` is `ℚ`-linear in each variable. -/
instance : MonoidalLinear ℚ FinVect := MonoidalLinear.ofFaithful ℚ toFG

/-- `fdVect_ℚ` is rigid (left duals from right duals through the symmetric braiding).
This is a local instance, so no instance on a Mathlib type is exported. -/
local instance rigidFG : RigidCategory (FGModuleCat.{0} ℚ) where
  leftDual X := BraidedCategory.hasLeftDualOfHasRightDual (X := X)

/-- `FinVect` is rigid (transferred from `fdVect_ℚ`). -/
instance : RigidCategory FinVect :=
  @rigidCategoryOfEquivalence _ _ _ _ _ _ toFG _ _ equivFG.toAdjunction _ _

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The line `ℚ`. -/
abbrev L : FinVect := ⟨1⟩

/-- The map `ℚ → X`, `1 ↦ x`. -/
def pick {X : FinVect} (x : X.V) : L ⟶ X :=
  LinearMap.toSpanSingleton ℚ X.V x ∘ₗ Finsupp.lapply 0

/-- `pick x` sends `v` to `v 0 • x`. -/
theorem pick_apply {X : FinVect} (x : X.V) (v : L.V) :
    (lin (pick x)) v = v 0 • x := rfl

/-- A vector of `L.V` is determined by its coordinate. -/
theorem L_ext {v w : L.V} (h : v 0 = w 0) : v = w :=
  Finsupp.ext fun a => by rw [Fin.fin_one_eq_zero a, h]

/-- A monomorphism of `FinVect` is injective. -/
theorem injective_of_mono {X Y : FinVect} (f : X ⟶ Y) [Mono f] :
    Function.Injective (lin f) := by
  intro x y h
  have : pick x ≫ f = pick y ≫ f := LinearMap.ext fun v => by
    change (lin f) (v 0 • x) = (lin f) (v 0 • y)
    rw [map_smul, map_smul, h]
  have h2 := LinearMap.congr_fun (cancel_mono f |>.1 this) (Finsupp.single 0 1)
  simpa only [Fin.isValue, pick_apply, Finsupp.single_eq_same, one_smul] using h2

/-- An injective map of `FinVect` is a monomorphism. -/
theorem mono_of_injective {X Y : FinVect} (f : X ⟶ Y)
    (hf : Function.Injective (lin f)) : Mono f :=
  ⟨fun _ _ e => LinearMap.ext fun z => hf (LinearMap.congr_fun e z)⟩

/-- A bijective map of `FinVect` is an isomorphism. -/
theorem isIso_of_bijective {X Y : FinVect} (f : X ⟶ Y)
    (hf : Function.Bijective (lin f)) : IsIso f :=
  ⟨⟨(LinearEquiv.ofBijective _ hf).symm.toLinearMap,
    LinearMap.ext fun x => (LinearEquiv.ofBijective _ hf).symm_apply_apply x,
    LinearMap.ext fun y => (LinearEquiv.ofBijective _ hf).apply_symm_apply y⟩⟩

/-- The line `ℚ` is simple. -/
instance simple_L : Simple L where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      subst h0
      have h1 : 𝟙 L = 0 := by rw [← IsIso.inv_hom_id (0 : Y ⟶ L), comp_zero]
      have h2 := LinearMap.congr_fun h1 (Finsupp.single 0 1)
      change Finsupp.single (0 : Fin 1) (1 : ℚ) = 0 at h2
      exact one_ne_zero (Finsupp.single_eq_zero.1 h2)
    · intro h0
      obtain ⟨y, hy⟩ : ∃ y, (lin f) y ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (LinearMap.ext h)
      have hy0 : ((lin f) y) 0 ≠ 0 := fun h => hy (L_ext (by
        simpa only [Fin.isValue, Finsupp.coe_zero, Pi.zero_apply] using h))
      refine isIso_of_bijective f ⟨injective_of_mono f, fun z => ⟨(z 0 / (lin f) y 0) • y,
        L_ext ?_⟩⟩
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hy0]

/-- `X` as the biproduct of `X.n` copies of `ℚ`. -/
def bicone (X : FinVect) : Bicone (fun _ : Fin X.n => L) where
  pt := X
  π i := Finsupp.lsingle 0 ∘ₗ Finsupp.lapply i
  ι i := Finsupp.lsingle i ∘ₗ Finsupp.lapply 0
  ι_π j j' := by
    split_ifs with h
    · subst h
      refine LinearMap.ext fun v => L_ext ?_
      simp only [Fin.isValue, comp_def, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lapply_apply, Finsupp.lsingle_apply, Finsupp.single_eq_same, eqToHom_refl]
      rfl
    · refine LinearMap.ext fun v => L_ext ?_
      simp only [Fin.isValue, comp_def, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lapply_apply, Finsupp.lsingle_apply, ne_eq, h, not_false_eq_true,
        Finsupp.single_eq_of_ne', Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply,
        LinearMap.zero_apply]

/-- The bicone `bicone X` is total. -/
theorem bicone_total (X : FinVect) : ∑ j, (bicone X).π j ≫ (bicone X).ι j = 𝟙 X := by
  refine Finsupp.lhom_ext fun a c => ?_
  change (∑ j, ((Finsupp.lsingle j ∘ₗ Finsupp.lapply 0) ∘ₗ
    (Finsupp.lsingle 0 ∘ₗ Finsupp.lapply j) : X.V →ₗ[ℚ] X.V)) (Finsupp.single a c) = _
  simp only [Fin.isValue, LinearMap.coe_sum, LinearMap.coe_comp, Finset.sum_apply,
    Function.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply, Finsupp.single_eq_same,
    Finsupp.univ_sum_single]
  rfl

/-- `FinVect` is multifusion (in fact fusion), with the single simple object `ℚ`. -/
instance isMultifusion : IsMultifusionCategory ℚ FinVect where
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional ℚ (X.V →ₗ[ℚ] Y.V))
  exists_iso_biproduct_simple X := ⟨X.n, fun _ => L, fun _ => simple_L,
    ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal _ (bicone_total X))⟩⟩
  exists_simple_representatives := by
    refine ⟨1, fun _ => L, fun X hX => ⟨0, ?_⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : X.V, x ≠ 0 := by
      by_contra h
      push Not at h
      exact Simple.not_isZero X ((IsZero.iff_id_eq_zero X).2 (LinearMap.ext h))
    have : Mono (pick x) := mono_of_injective _ fun v w h => L_ext
      (smul_left_injective ℚ hx (by simpa only [Fin.isValue, pick_apply] using h))
    have : IsIso (pick x) := isIso_of_mono_of_nonzero fun h0 => hx (by
      simpa only [Fin.isValue, pick_apply, Finsupp.single_eq_same, one_smul,
        LinearMap.zero_apply] using LinearMap.congr_fun h0 (Finsupp.single 0 1))
    exact ⟨(asIso (pick x)).symm⟩

section Ind

/-- The inclusion `FinVect ⥤ Vect_ℚ`. -/
def incl : FinVect ⥤ ModuleCat.{0} ℚ := toFG ⋙ forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)

/-- `incl` on maps. -/
theorem incl_map {X Y : FinVect} (f : X ⟶ Y) : incl.map f = ModuleCat.ofHom (lin f) := rfl

/-- The inclusion `FinVect ⥤ Vect_ℚ` is monoidal. -/
instance : incl.Monoidal := inferInstanceAs (toFG ⋙ forget₂ _ _).Monoidal

/-- The inclusion `FinVect ⥤ Vect_ℚ` is additive. -/
instance : incl.Additive := inferInstanceAs (toFG ⋙ forget₂ _ _).Additive

/-- The inclusion `FinVect ⥤ Vect_ℚ` is `ℚ`-linear. -/
instance : incl.Linear ℚ := inferInstanceAs ((toFG ⋙ forget₂ _ _).Linear ℚ)

/-- The image of an object of `FinVect` is finite-dimensional. -/
instance (X : FinVect) : FiniteDimensional ℚ (incl.obj X) :=
  inferInstanceAs (FiniteDimensional ℚ X.V)

/-- `incl` is full. -/
instance : incl.Full where
  map_surjective f := ⟨f.hom, rfl⟩

/-- `incl` is faithful. -/
instance : incl.Faithful where
  map_injective h := congrArg ModuleCat.Hom.hom h

/-- The image of an object of `FinVect` is finitely presentable (a finite sum of `ℚ`). -/
instance isFinitelyPresentable_incl (X : FinVect) : IsFinitelyPresentable.{0} (incl.obj X) := by
  have (k : Discrete (Fin X.n)) : IsCardinalPresentable
      ((Discrete.functor fun _ : Fin X.n => ModuleCat.of ℚ ℚ).obj k) Cardinal.aleph0.{0} :=
    isFinitelyPresentable_self ℚ
  exact @isCardinalPresentable_of_isColimit (ModuleCat.{0} ℚ) _ _ _ _ _
    (Discrete.functor fun _ : Fin X.n => ModuleCat.of ℚ ℚ) (ModuleCat.finsuppCocone ℚ ℚ (Fin X.n))
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (Fin X.n)) Cardinal.aleph0.{0} _
    (hasCardinalLT_of_finite _ _ le_rfl) this

/-- The restricted Yoneda functor `V ↦ Hom(incl -, V)`. -/
def restr : ModuleCat.{0} ℚ ⥤ FinVectᵒᵖ ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj incl.op

variable {V : ModuleCat.{0} ℚ}

/-- The map `incl p.left ⟶ V` of an element of `restr V`. -/
def elt (p : CostructuredArrow yoneda (restr.obj V)) : incl.obj p.left ⟶ V := yonedaEquiv p.hom

/-- `elt` of a precomposite. -/
theorem elt_comp {X : FinVect} (p : CostructuredArrow yoneda (restr.obj V)) (u : X ⟶ p.left) :
    yonedaEquiv (yoneda.map u ≫ p.hom) = incl.map u ≫ elt p := by
  rw [← yonedaEquiv_naturality]
  rfl

/-- Coordinates on a finite-dimensional subspace. -/
def eqv (W : Submodule ℚ V) [FiniteDimensional ℚ W] :
    (Fin (Module.finrank ℚ W) →₀ ℚ) ≃ₗ[ℚ] W :=
  LinearEquiv.ofFinrankEq _ _ (by
    simp only [Module.finrank_finsupp, Fintype.card_fin, Module.finrank_self, mul_one])

/-- A finite-dimensional subspace as an element of `restr V`. -/
def mkObj (W : Submodule ℚ V) [FiniteDimensional ℚ W] : CostructuredArrow yoneda (restr.obj V) :=
  CostructuredArrow.mk (Y := (⟨Module.finrank ℚ W⟩ : FinVect))
    (yonedaEquiv.symm (ModuleCat.ofHom (W.subtype ∘ₗ (eqv W).toLinearMap)))

/-- An element with image in `W` factors through `mkObj W`. -/
def homTo (p : CostructuredArrow yoneda (restr.obj V)) (W : Submodule ℚ V) [FiniteDimensional ℚ W]
    (h : LinearMap.range (elt p).hom ≤ W) : p ⟶ mkObj W :=
  CostructuredArrow.homMk ((eqv W).symm.toLinearMap ∘ₗ
    (elt p).hom.codRestrict W (fun x => h ⟨x, rfl⟩)) (by
      apply yonedaEquiv.injective
      rw [elt_comp]
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change (W.subtype ∘ₗ (eqv W).toLinearMap) ((eqv W).symm _) = (elt p).hom x
      simp only [LinearMap.coe_comp, Submodule.coe_subtype, LinearEquiv.coe_coe,
        Function.comp_apply, LinearEquiv.apply_symm_apply]
      rfl)

/-- `homTo` followed by the coordinates of `W` is the element itself. -/
theorem homTo_left_comp (p : CostructuredArrow yoneda (restr.obj V)) (W : Submodule ℚ V)
    [FiniteDimensional ℚ W] (h : LinearMap.range (elt p).hom ≤ W) (x : p.left.V) :
    W.subtype (eqv W (lin (homTo p W h).left x)) = (elt p).hom x := by
  change W.subtype (eqv W ((eqv W).symm _)) = _
  simp only [LinearEquiv.apply_symm_apply, Submodule.subtype_apply]
  rfl

/-- `elt` is compatible with maps of elements. -/
theorem elt_of_hom {p q : CostructuredArrow yoneda (restr.obj V)} (u : p ⟶ q) :
    incl.map u.left ≫ elt q = elt p := by
  rw [← elt_comp, CostructuredArrow.w]
  rfl

/-- The category of elements of `restr V` is filtered (sums of finite-dimensional
subspaces). -/
instance (V : ModuleCat.{0} ℚ) : IsFiltered (CostructuredArrow yoneda (restr.obj V)) where
  nonempty := ⟨mkObj ⊥⟩
  cocone_objs p q := ⟨mkObj (LinearMap.range (elt p).hom ⊔ LinearMap.range (elt q).hom),
    homTo p _ le_sup_left, homTo q _ le_sup_right, trivial⟩
  cocone_maps p q u v := ⟨mkObj (LinearMap.range (elt q).hom), homTo q _ le_rfl, by
    refine CostructuredArrow.hom_ext _ _ (LinearMap.ext fun x => ?_)
    apply (eqv _).injective
    apply Subtype.ext
    change Submodule.subtype _ (eqv _ (lin (homTo q _ le_rfl).left (lin u.left x))) =
      Submodule.subtype _ (eqv _ (lin (homTo q _ le_rfl).left (lin v.left x)))
    rw [homTo_left_comp, homTo_left_comp]
    have hu := congrArg (fun f => f.hom x) (elt_of_hom u)
    have hv := congrArg (fun f => f.hom x) (elt_of_hom v)
    exact hu.trans hv.symm⟩

/-- `restr V` is an ind-object. -/
theorem isIndObject_restr (V : ModuleCat.{0} ℚ) : IsIndObject (restr.obj V) :=
  have := finallySmall_of_essentiallySmall.{0} (J := CostructuredArrow yoneda (restr.obj V))
  isIndObject_of_isFiltered_of_finallySmall _

/-- The map `ℚ → V`, `1 ↦ v`, from the line of `FinVect`. -/
def pickV (V : ModuleCat.{0} ℚ) (v : V) : incl.obj L ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v ∘ₗ Finsupp.lapply 0)

/-- `restr` on maps is postcomposition. -/
theorem restr_map_app {V W : ModuleCat.{0} ℚ} (f : V ⟶ W) (X : FinVect) (ψ : incl.obj X ⟶ V) :
    (restr.map f).app (op X) ψ = ψ ≫ f := rfl

/-- `restr V` on maps is precomposition. -/
theorem restr_obj_map {X Y : FinVect} (u : X ⟶ Y) (ψ : incl.obj Y ⟶ V) :
    (restr.obj V).map u.op ψ = incl.map u ≫ ψ := rfl

/-- `restr` is faithful (evaluate at `ℚ`). -/
instance : restr.Faithful where
  map_injective {V W} f g h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have h1 : pickV V x ≫ f = pickV V x ≫ g := by
      rw [← restr_map_app, ← restr_map_app, h]
    have h2 := congrArg (fun φ => φ.hom (Finsupp.single 0 1)) h1
    change f.hom ((Finsupp.single (0 : Fin 1) (1 : ℚ)) 0 • x) =
      g.hom ((Finsupp.single (0 : Fin 1) (1 : ℚ)) 0 • x) at h2
    simpa only [Fin.isValue, Finsupp.single_eq_same, one_smul] using h2

/-- The underlying function of a natural transformation `restr V ⟶ restr W`. -/
def fθ {V W : ModuleCat.{0} ℚ} (θ : restr.obj V ⟶ restr.obj W) (v : V) : W :=
  (θ.app (op L) (pickV V v)).hom (Finsupp.single 0 1)

/-- A natural transformation `restr V ⟶ restr W` acts through `fθ`. -/
theorem fθ_spec {V W : ModuleCat.{0} ℚ} (θ : restr.obj V ⟶ restr.obj W) (X : FinVect)
    (ψ : incl.obj X ⟶ V) (x : X.V) : (θ.app (op X) ψ).hom x = fθ θ (ψ.hom x) := by
  have e : incl.map (pick x) ≫ ψ = pickV V (ψ.hom x) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : L.V) => ?_)
    exact ψ.hom.map_smul (v 0) x
  have h := NatTrans.naturality_apply θ (pick x).op ψ
  rw [restr_obj_map, e] at h
  unfold fθ
  rw [h]
  have h1 : (Finsupp.single (0 : Fin 1) (1 : ℚ)) 0 • x = x := by
    simp only [Fin.isValue, Finsupp.single_eq_same, one_smul]
  exact (congrArg (fun y => (θ.app (op X) ψ).hom y) h1).symm

/-- `restr` is full (`fθ` is linear: evaluate at `ℚ` and `ℚ²`). -/
instance : restr.Full where
  map_surjective {V W} θ := by
    let f : V →ₗ[ℚ] W :=
      { toFun := fθ θ
        map_add' := fun v w => by
          let ψ : incl.obj ⟨2⟩ ⟶ V := ModuleCat.ofHom (Finsupp.linearCombination ℚ ![v, w])
          have e (y : Fin 2 →₀ ℚ) : ψ.hom y = Finsupp.linearCombination ℚ ![v, w] y := rfl
          have h0 := fθ_spec θ ⟨2⟩ ψ (Finsupp.single 0 1)
          have h1 := fθ_spec θ ⟨2⟩ ψ (Finsupp.single 1 1)
          have h2 := fθ_spec θ ⟨2⟩ ψ (Finsupp.single 0 1 + Finsupp.single 1 1)
          rw [e] at h0 h1 h2
          simp only [Finsupp.linearCombination_single, map_add, one_smul, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h0 h1 h2
          exact h2.symm.trans ((map_add (θ.app (op (⟨2⟩ : FinVect)) ψ).hom _ _).trans
            (congrArg₂ (· + ·) h0 h1))
        map_smul' := fun c v => by
          have e (y : L.V) : (pickV V v).hom y = y 0 • v := rfl
          have h0 := fθ_spec θ L (pickV V v) (Finsupp.single 0 1)
          have h1 := fθ_spec θ L (pickV V v) (Finsupp.single 0 c)
          rw [e] at h0 h1
          simp only [Finsupp.single_eq_same, one_smul] at h0 h1
          have hs : Finsupp.single (0 : Fin 1) c = c • Finsupp.single 0 1 := by
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          exact h1.symm.trans ((congrArg (fun y => (θ.app (op L) (pickV V v)).hom y) hs).trans
            ((map_smul (θ.app (op L) (pickV V v)).hom c _).trans (congrArg (c • ·) h0))) }
    refine ⟨ModuleCat.ofHom f, ?_⟩
    ext X ψ
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (fθ_spec θ X.unop ψ x).symm

/-- `Vect_ℚ ⥤ Ind FinVect`, the restricted Yoneda functor. -/
def toInd : ModuleCat.{0} ℚ ⥤ Ind FinVect :=
  ObjectProperty.lift _ restr isIndObject_restr ⋙ (Ind.equivalence FinVect).inverse

/-- `toInd` is full. -/
instance : toInd.Full := inferInstanceAs
  (ObjectProperty.lift _ restr isIndObject_restr ⋙ (Ind.equivalence FinVect).inverse).Full

/-- `toInd` is faithful. -/
instance : toInd.Faithful := inferInstanceAs
  (ObjectProperty.lift _ restr isIndObject_restr ⋙ (Ind.equivalence FinVect).inverse).Faithful

/-- The map `yoneda Y ⟶ restr V` of `g : incl Y ⟶ V`. -/
def leg {Y : FinVect} (g : incl.obj Y ⟶ V) : yoneda.obj Y ⟶ restr.obj V := yonedaEquiv.symm g

/-- `leg` is natural in `Y`. -/
theorem yoneda_map_leg {X Y : FinVect} (u : X ⟶ Y) (g : incl.obj Y ⟶ V) :
    yoneda.map u ≫ leg g = leg (incl.map u ≫ g) := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality]
  rfl

/-- `leg g` at `X` is precomposition. -/
theorem leg_app {X Y : FinVect} (g : incl.obj Y ⟶ V) (u : X ⟶ Y) :
    (leg g).app (op X) u = incl.map u ≫ g := rfl

/-- An ind-object of `FinVect` is `restr V` for `V` the colimit of its presentation. -/
theorem exists_restr_iso (A : Ind FinVect) :
    ∃ V : ModuleCat.{0} ℚ, Nonempty (restr.obj V ≅ (Ind.inclusion FinVect).obj A) := by
  let P := Ind.presentation A
  let V : ModuleCat.{0} ℚ := colimit (P.F ⋙ incl)
  let s : Cocone (P.F ⋙ yoneda) :=
    { pt := restr.obj V
      ι := { app := fun i => leg (V := V) (colimit.ι (P.F ⋙ incl) i)
             naturality := fun i j a => by
               change yoneda.map (P.F.map a) ≫ _ = _ ≫ 𝟙 _
               rw [Category.comp_id, yoneda_map_leg]
               congr 1
               exact colimit.w (P.F ⋙ incl) a } }
  let φ : (Ind.inclusion FinVect).obj A ⟶ restr.obj V := P.coconeIsColimit.desc s
  have hφ (i : P.I) (X : FinVectᵒᵖ) (u : X.unop ⟶ P.F.obj i) :
      φ.app X ((P.ι.app i).app X u) = incl.map u ≫ colimit.ι (P.F ⋙ incl) i :=
    congrArg (fun g => g.app X u) (P.coconeIsColimit.fac s i)
  have hiso (X : FinVectᵒᵖ) : IsIso (φ.app X) := by
    rw [isIso_iff_bijective]
    have : IsFinitelyPresentable.{0} (unop (incl.op.obj X)) := isFinitelyPresentable_incl X.unop
    have hc := isColimitOfPreserves ((evaluation _ _).obj X) P.coconeIsColimit
    constructor
    · intro b1 b2 hb
      obtain ⟨i, u1, rfl⟩ := Types.jointly_surjective_of_isColimit hc b1
      obtain ⟨j, u2, rfl⟩ := Types.jointly_surjective_of_isColimit hc b2
      have hb' : incl.map u1 ≫ colimit.ι (P.F ⋙ incl) i = incl.map u2 ≫ colimit.ι (P.F ⋙ incl) j :=
        (hφ i X u1).symm.trans (hb.trans (hφ j X u2))
      obtain ⟨k, a, b, hab⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
        (colimit.isColimit (P.F ⋙ incl)) (incl.map u1) (incl.map u2) hb'
      have hab' : u1 ≫ P.F.map a = u2 ≫ P.F.map b :=
        incl.map_injective (by rw [incl.map_comp, incl.map_comp]; exact hab)
      exact (Types.FilteredColimit.isColimit_eq_iff _ hc).2 ⟨k, a, b, hab'⟩
    · intro g
      obtain ⟨i, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
        (colimit.isColimit (P.F ⋙ incl)) g
      refine ⟨(P.ι.app i).app X (incl.preimage p), ?_⟩
      refine (hφ i X _).trans ?_
      rw [incl.map_preimage]
      exact hp
  have := NatIso.isIso_of_isIso_app φ
  exact ⟨V, ⟨(asIso φ).symm⟩⟩

/-- `toInd` is essentially surjective. -/
instance : toInd.EssSurj where
  mem_essImage A := by
    obtain ⟨V, ⟨e⟩⟩ := exists_restr_iso A
    exact ⟨V, ⟨(Ind.equivalence FinVect).inverse.mapIso
      ((ObjectProperty.fullyFaithfulι _).preimageIso e) ≪≫
        (Ind.equivalence FinVect).unitIso.symm.app A⟩⟩

/-- `toInd : Vect_ℚ ⥤ Ind FinVect` is an equivalence. -/
instance : toInd.IsEquivalence where

/-- `Hom(incl -, incl Y) ≅ Hom(-, Y)`. -/
def restrInclIso : incl ⋙ restr ≅ yoneda :=
  NatIso.ofComponents (fun Y => NatIso.ofComponents
    (fun X => (Functor.FullyFaithful.ofFullyFaithful incl).homEquiv.symm.toIso) (by
      intro X X' f
      ext g
      apply incl.map_injective
      change incl.map
          ((Functor.FullyFaithful.ofFullyFaithful incl).preimage (incl.map f.unop ≫ g)) =
        incl.map f.unop ≫ incl.map ((Functor.FullyFaithful.ofFullyFaithful incl).preimage g)
      simp only [Functor.FullyFaithful.map_preimage]
      exact congrArg (incl.map f.unop ≫ ·)
        ((Functor.FullyFaithful.ofFullyFaithful incl).map_preimage g).symm)) (by
    intro Y Y' u
    ext X g
    apply incl.map_injective
    change incl.map ((Functor.FullyFaithful.ofFullyFaithful incl).preimage (g ≫ incl.map u)) =
      incl.map ((Functor.FullyFaithful.ofFullyFaithful incl).preimage g) ≫ incl.map u
    simp only [Functor.FullyFaithful.map_preimage]
    exact congrArg (· ≫ incl.map u)
      ((Functor.FullyFaithful.ofFullyFaithful incl).map_preimage g).symm)

/-- `toInd ∘ incl ≅ Ind.yoneda`. -/
def toIndInclIso : incl ⋙ toInd ≅ Ind.yoneda :=
  Functor.isoWhiskerRight
    (((ObjectProperty.fullyFaithfulι (IsIndObject (C := FinVect))).whiskeringRight
      FinVect).preimageIso (X := incl ⋙ ObjectProperty.lift _ restr isIndObject_restr)
      (Y := ObjectProperty.lift _ yoneda isIndObject_yoneda) restrInclIso)
    (Ind.equivalence FinVect).inverse

/-- `Ind FinVect ≌ Vect_ℚ` restricts along `Ind.yoneda` to `incl`. -/
def indYonedaIso : Ind.yoneda ⋙ toInd.asEquivalence.symm.functor ≅ incl :=
  Functor.isoWhiskerRight toIndInclIso.symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft incl toInd.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor incl

end Ind

end FinVect

end

end Canon.Models.VectInd
