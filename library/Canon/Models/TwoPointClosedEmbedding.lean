import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Localization.Adjunction

noncomputable section

namespace TwoPointClosedEmbedding

open CategoryTheory Limits

/-- The ring `ℚ × ℚ` of functions on the discrete two-point space `Y = {a, b}`. -/
abbrev RY : Type := ℚ × ℚ

/-- Restriction to the closed point `Z = {a} ⊆ Y`: `ℚ × ℚ → ℚ`, `f ↦ f(a)`. -/
abbrev restrictToPoint : RY →+* ℚ := RingHom.fst ℚ ℚ

/-- `i^!` on modules: `M ↦ Hom_{ℚ×ℚ}(ℚ, M) = e_a M`. -/
abbrev upperShriekMod : ModuleCat.{0} RY ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.coextendScalars restrictToPoint

/-- `i_*` on modules: restriction of scalars along `ℚ × ℚ → ℚ`. -/
abbrev pushforwardMod : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} RY :=
  ModuleCat.restrictScalars.{0} restrictToPoint

/-- Coextension of scalars is additive. -/
instance : upperShriekMod.Additive := Functor.additive_of_preserves_binary_products _

/-- The point of `Z` as the `ℚ × ℚ`-module `ℚ` (`ℚ × ℚ` acting through `f(a)`). -/
abbrev pointMod : ModuleCat.{0} RY := pushforwardMod.obj (ModuleCat.of ℚ ℚ)

/-- A rational number as an element of `pointMod`. -/
def ofQ (s : ℚ) : pointMod := s

/-- An element of `pointMod` as a rational number. -/
def toQ (s : pointMod) : ℚ := s

/-- `toQ` undoes `ofQ`. -/
@[simp] lemma toQ_ofQ (s : ℚ) : toQ (ofQ s) = s := rfl

/-- `ofQ` undoes `toQ`. -/
@[simp] lemma ofQ_toQ (s : pointMod) : ofQ (toQ s) = s := rfl

/-- `toQ` is additive. -/
lemma toQ_add (s t : pointMod) : toQ (s + t) = toQ s + toQ t := rfl

/-- `ℚ × ℚ` acts on `pointMod` through the first coordinate. -/
lemma smul_ofQ (r : RY) (s : ℚ) : r • ofQ s = ofQ (r.1 * s) := rfl

/-- The `ℚ × ℚ`-linear map `ℚ → M`, `s ↦ (s, 0) • m`. -/
def pointMap (M : ModuleCat.{0} RY) (m : M) : pointMod →ₗ[RY] M where
  toFun s := ((toQ s, (0 : ℚ)) : RY) • m
  map_add' s t := by
    rw [← add_smul, toQ_add]
    congr 1
    ext <;> simp
  map_smul' r s := by
    rw [← ofQ_toQ s, smul_ofQ, toQ_ofQ, RingHom.id_apply, ← mul_smul]
    congr 1
    ext <;> simp

/-- The value of `pointMap M m` at `s` is `(s, 0) • m`. -/
lemma pointMap_apply (M : ModuleCat.{0} RY) (m : M) (s : pointMod) :
    pointMap M m s = ((toQ s, (0 : ℚ)) : RY) • m := rfl

/-- An `ℚ × ℚ`-linear map `φ : ℚ → M` is `s ↦ (s, 0) • φ 1`. -/
lemma eq_pointMap {M : ModuleCat.{0} RY} (φ : pointMod →ₗ[RY] M) :
    φ = pointMap M (φ (ofQ 1)) := by
  ext s
  rw [pointMap_apply, ← φ.map_smul, smul_ofQ, mul_one, ofQ_toQ]

/-- Coextension of scalars along `ℚ × ℚ → ℚ` preserves epimorphisms (`ℚ` is projective). -/
instance : upperShriekMod.PreservesEpimorphisms where
  preserves {M N} g hg := by
    rw [ModuleCat.epi_iff_surjective] at hg ⊢
    intro φ
    obtain ⟨m, hm⟩ := hg ((ModuleCat.CoextendScalars.equiv _ N φ) (ofQ 1))
    refine ⟨(ModuleCat.CoextendScalars.equiv _ M).symm (pointMap M m), ?_⟩
    apply ModuleCat.CoextendScalars.ext
    rw [eq_pointMap (ModuleCat.CoextendScalars.equiv _ N φ), ← hm]
    ext s
    show g (pointMap M m s) = _
    rw [pointMap_apply, pointMap_apply, map_smul]

/-- `i^!` on modules preserves finite limits (it is a right adjoint). -/
instance : PreservesFiniteLimits upperShriekMod := inferInstance

/-- `i^!` on modules preserves homology (it is exact). -/
instance : upperShriekMod.PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels upperShriekMod

/-- `i^!` on modules preserves finite colimits (it is exact). -/
instance : PreservesFiniteColimits upperShriekMod :=
  upperShriekMod.preservesFiniteColimits_of_preservesHomology

/-- `i_*` on modules preserves finite limits. -/
instance : PreservesFiniteLimits pushforwardMod := inferInstance

/-- `i_*` on modules preserves finite colimits. -/
instance : PreservesFiniteColimits pushforwardMod := inferInstance

/-- An adjunction `G ⊣ F` of additive functors induces one on homological complexes. -/
def mapHomologicalComplexAdj {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [F.Additive] (adj : G ⊣ F)
    {ι : Type*} (c : ComplexShape ι) :
    G.mapHomologicalComplex c ⊣ F.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app K :=
            { f i := adj.unit.app (K.X i)
              comm' i j _ := (adj.unit.naturality (K.d i j)).symm }
          naturality K L φ := by ext i; exact adj.unit.naturality (φ.f i) }
      counit :=
        { app K :=
            { f i := adj.counit.app (K.X i)
              comm' i j _ := (adj.counit.naturality (K.d i j)).symm }
          naturality K L φ := by ext i; exact adj.counit.naturality (φ.f i) }
      left_triangle := by
        ext K i
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
          Functor.whiskerLeft_app, Category.id_comp, HomologicalComplex.comp_f,
          Functor.mapHomologicalComplex_map_f]
        exact adj.left_triangle_components (K.X i)
      right_triangle := by
        ext K i
        simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_inv_app,
          Functor.whiskerLeft_app, Category.id_comp, HomologicalComplex.comp_f,
          Functor.mapHomologicalComplex_map_f]
        exact adj.right_triangle_components (K.X i) }

attribute [local instance] HasDerivedCategory.standard

/-- `D(Y)` for the discrete two-point space `Y`: sheaves of `ℚ`-vector spaces on `Y` are
`ℚ × ℚ`-modules. -/
abbrev DY : Type 1 := DerivedCategory (ModuleCat.{0} RY)

/-- `D(Z)` for the point `Z`. -/
abbrev DZ : Type 1 := DerivedCategory (ModuleCat.{0} ℚ)

/-- `i_* = i_!` on derived categories (exact, so no resolution is needed). -/
abbrev pushforwardD : DZ ⥤ DY := pushforwardMod.mapDerivedCategory

/-- `i^!` on derived categories (exact: `ℚ` is a projective `ℚ × ℚ`-module). -/
abbrev upperShriekD : DY ⥤ DZ := upperShriekMod.mapDerivedCategory

/-- `i_*` on complexes and on derived categories commute with the localization functors. -/
instance : CatCommSq (pushforwardMod.mapHomologicalComplex (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q pushforwardD :=
  ⟨pushforwardMod.mapDerivedCategoryFactors.symm⟩

/-- `i^!` on complexes and on derived categories commute with the localization functors. -/
instance : CatCommSq (upperShriekMod.mapHomologicalComplex (ComplexShape.up ℤ))
    DerivedCategory.Q DerivedCategory.Q upperShriekD :=
  ⟨upperShriekMod.mapDerivedCategoryFactors.symm⟩

/-- The adjunction `i_! ⊣ i^!` on derived categories, induced by restriction ⊣ coextension. -/
def adjD : pushforwardD ⊣ upperShriekD :=
  (mapHomologicalComplexAdj (ModuleCat.restrictCoextendScalarsAdj restrictToPoint)
    (ComplexShape.up ℤ)).localization DerivedCategory.Q
      (HomologicalComplex.quasiIso _ _) DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
      pushforwardD upperShriekD

/-- The constant sheaf `ℚ_Y = (ℚ × ℚ)[0]`. -/
abbrev constYD : DY := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of RY RY)

/-- The constant sheaf `ℚ_Z = ℚ[0]`. -/
abbrev constZD : DZ := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)

/-- Restriction of functions `ℚ × ℚ → ℚ`, `f ↦ f(a)`, as a `ℚ × ℚ`-linear map. -/
def restrictLinearMap : RY →ₗ[RY] pointMod where
  toFun r := ofQ r.1
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [smul_ofQ]
    rfl

/-- Restriction of functions `ℚ_Y ⟶ i_* ℚ_Z` on modules. -/
def restrictLin : ModuleCat.of RY RY ⟶ pointMod :=
  (ModuleCat.ofHom restrictLinearMap : ModuleCat.of RY RY ⟶ ModuleCat.of RY pointMod)

/-- `Hom_{ℚ×ℚ}(ℚ, ℚ × ℚ) ≅ ℚ`, `φ ↦ φ(1)(a)`: `i^! ℚ_Y = ℚ_Z` on modules. -/
def upperShriekConstEquiv : upperShriekMod.obj (ModuleCat.of RY RY) ≃ₗ[ℚ] ℚ where
  toFun φ := ((ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1)).1
  invFun a := (ModuleCat.CoextendScalars.equiv _ _).symm
    (pointMap (ModuleCat.of RY RY) ((a, 0) : RY))
  map_add' _ _ := rfl
  map_smul' s φ := by
    change ((ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ (1 * s))).1 =
      s * ((ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1)).1
    rw [one_mul, eq_pointMap (ModuleCat.CoextendScalars.equiv _ _ φ), pointMap_apply,
      pointMap_apply]
    generalize (ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1) = x
    change (((s, 0) : RY) * x).1 = s * (((1, 0) : RY) * x).1
    simp
  left_inv φ := by
    apply (ModuleCat.CoextendScalars.equiv _ _).injective
    rw [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [eq_pointMap (ModuleCat.CoextendScalars.equiv _ _ φ)]
    congr 1
    have hx : (ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1) =
        ((1, 0) : RY) * (ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1) :=
      congrArg (fun ψ => ψ (ofQ 1)) (eq_pointMap (ModuleCat.CoextendScalars.equiv _ _ φ))
    dsimp only
    generalize (ModuleCat.CoextendScalars.equiv _ _ φ) (ofQ 1) = x at hx ⊢
    ext
    · rfl
    · rw [hx]
      simp
  right_inv a := by
    change ((pointMap (ModuleCat.of RY RY) ((a, 0) : RY)) (ofQ 1)).1 = a
    rw [pointMap_apply]
    change (((1, 0) : RY) * (a, 0)).1 = a
    simp

/-- The restriction `ℚ_Y ⟶ i_* ℚ_Z` in `D(Y)`. -/
def restrictionD : constYD ⟶ pushforwardD.obj constZD :=
  (DerivedCategory.singleFunctor _ 0).map restrictLin ≫
    (pushforwardMod.mapDerivedCategorySingleFunctor 0).inv.app (ModuleCat.of ℚ ℚ)

/-- `i^! ω_Y ≅ ω_Z`, with `ω_Y = ℚ_Y` and `ω_Z = ℚ_Z` (`Y`, `Z` are `0`-manifolds). -/
def dualIsoD : upperShriekD.obj constYD ≅ constZD :=
  (upperShriekMod.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of RY RY) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso upperShriekConstEquiv.toModuleIso

end TwoPointClosedEmbedding
