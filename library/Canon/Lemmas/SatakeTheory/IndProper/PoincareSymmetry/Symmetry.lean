import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.SatakeTheory.IndProper.Light.PointPullback
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Diagonal
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Holonomic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Symmetry from a trace

A non-degenerate pairing with the maps to the constant object embeds the maps into the dual of the
opposite maps. For the constant object on a smooth variety of pure dimension `d` these are the
self-extensions of the functions in degrees with sum `2 d`, which therefore have equal ranks.

## Main results

* `SatakeTheory.finrank_ext_symm_of_hasTrace`
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakeTheory

attribute [local instance] sectionsAlgebra hasExt_differentialOperatorSheaf

/-- Two spaces which each embed in the dual of the other have the same rank. -/
theorem finrank_eq_of_injective_dual {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] Module.Dual k W) (hf : Function.Injective f)
    (g : W →ₗ[k] Module.Dual k V) (hg : Function.Injective g) :
    Module.finrank k V = Module.finrank k W := by
  by_cases hW : Module.Finite k W
  · have : Module.Finite k V := Module.Finite.of_injective f hf
    exact le_antisymm ((LinearMap.finrank_le_finrank_of_injective hf).trans_eq
      Subspace.dual_finrank_eq) ((LinearMap.finrank_le_finrank_of_injective hg).trans_eq
      Subspace.dual_finrank_eq)
  · have hV : ¬ Module.Finite k V := fun h => hW (Module.Finite.of_injective g hg)
    rw [Module.finrank_of_not_finite hV, Module.finrank_of_not_finite hW]

section Generic

variable {k : Type*} [Field k] {H P : Type*} [Category H] [Category P] [Preadditive H]
  [Preadditive P] [Linear k H] [Linear k P] {F : P ⥤ H} {G : H ⥤ P} [G.Additive] {U : P} {C : H}

/-- An adjunction whose left adjoint respects the scalars of `U` and a functional on the maps into
`U` pair the maps out of `F U` linearly with the maps to `C`. -/
theorem exists_injective_dual (adj : F ⊣ G) (T : G.obj C ⟶ U)
    (hscal : ∀ c : k, F.map (c • 𝟙 U) = c • 𝟙 (F.obj U))
    (hend : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U) (hU : 𝟙 U ≠ 0)
    (hT : ∀ {M : H} (y : M ⟶ C), y ≠ 0 → ∃ x : F.obj U ⟶ M, adj.homEquiv _ _ (x ≫ y) ≫ T ≠ 0)
    (M : H) : ∃ Φ : (M ⟶ C) →ₗ[k] Module.Dual k (F.obj U ⟶ M), Function.Injective Φ := by
  let Λ : (F.obj U ⟶ C) →ₗ[k] (U ⟶ U) :=
    { toFun := fun z => adj.homEquiv _ _ z ≫ T
      map_add' := fun z z' => by
        simp [Adjunction.homEquiv_unit, Preadditive.comp_add, Preadditive.add_comp]
      map_smul' := fun c z => by
        have h : c • z = F.map (c • 𝟙 U) ≫ z := by
          rw [hscal, Linear.smul_comp, Category.id_comp]
        rw [h, Adjunction.homEquiv_naturality_left, Category.assoc, Linear.smul_comp,
          Category.id_comp, RingHom.id_apply] }
  let ρ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 U))
    ⟨fun a b h => smul_left_injective k hU h,
      fun f => ⟨(hend f).choose, (hend f).choose_spec.symm⟩⟩
  refine ⟨((Linear.comp (F.obj U) M C : (F.obj U ⟶ M) →ₗ[k] (M ⟶ C) →ₗ[k] _).compr₂
      (ρ.symm.toLinearMap ∘ₗ Λ)).flip,
    (injective_iff_map_eq_zero _).2 fun y hy => by_contra fun hne => ?_⟩
  obtain ⟨x, hx⟩ := hT y hne
  exact hx (ρ.symm.injective ((LinearMap.congr_fun hy x).trans (map_zero _).symm))

variable {C' : Type*} [Category C'] [Abelian C'] [Linear k C'] [HasDerivedCategory C']
  [HasExt C'] {T : ObjectProperty (DerivedCategory C')} {O : C'} {A B : T.FullSubcategory}

/-- The maps between two shifts of a module in a full subcategory are an extension group. -/
theorem nonempty_homLinearEquiv_ext {a b : ℤ} (eA : A.obj ≅ ((singleFunctor C' 0).obj O)⟦a⟧)
    (eB : B.obj ≅ ((singleFunctor C' 0).obj O)⟦b⟧) (n : ℕ) (h : (n : ℤ) + a = b) :
    Nonempty ((A ⟶ B) ≃ₗ[k] Abelian.Ext O O n) := by
  let S := (singleFunctor C' 0).obj O
  let ε := (shiftFunctorAdd' (DerivedCategory C') (n : ℤ) a b h).app S
  let e : Abelian.Ext O O n → (S⟦a⟧ ⟶ S⟦b⟧) := fun y => y.hom⟦a⟧' ≫ ε.inv
  have he : Function.Bijective e :=
    ((Abelian.Ext.homEquiv.trans (Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor (DerivedCategory C') a)).homEquiv).trans ε.symm.homToEquiv).bijective
  let E : Abelian.Ext O O n ≃ₗ[k] (S⟦a⟧ ⟶ S⟦b⟧) := LinearEquiv.ofBijective
    { toFun := e
      map_add' := fun y y' => by simp [e]
      map_smul' := fun c y => by simp [e] } he
  let ι : (A ⟶ B) ≃ₗ[k] (A.obj ⟶ B.obj) := LinearEquiv.ofBijective
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (T.fullyFaithfulι.map_bijective A B)
  exact ⟨ι ≪≫ₗ Linear.homCongr k eA eB ≪≫ₗ E.symm⟩

variable [(T : ObjectProperty (DerivedCategory C')).IsStableUnderShift ℤ]

omit [HasExt C'] in
/-- A functor into a full subcategory carrying a scalar to that scalar does so after a shift. -/
theorem shiftMap_smul_id {P' : Type*} [Category P'] [Preadditive P'] [Linear k P']
    {F : P' ⥤ T.FullSubcategory} {U : P'} (c : k) (h : F.map (c • 𝟙 U) = c • 𝟙 (F.obj U)) (n : ℤ) :
    (F ⋙ shiftFunctor T.FullSubcategory n).map (c • 𝟙 U) =
      c • 𝟙 ((F ⋙ shiftFunctor T.FullSubcategory n).obj U) := by
  apply T.ι.map_injective
  rw [Functor.comp_map, h, ← cancel_mono ((T.ι.commShiftIso n).app (F.obj U)).hom]
  refine ((T.ι.commShiftIso n).hom.naturality _).trans ?_
  change _ ≫ (shiftFunctor (DerivedCategory C') n).map (c • 𝟙 (F.obj U).obj) = (c • 𝟙 _) ≫ _
  simp only [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id]
  exact congrArg (c • ·) (Category.id_comp _).symm

omit [HasExt C'] [Linear k C'] in
/-- Shifting an object over a shift of a module adds the shifts. -/
theorem nonempty_shift_obj_iso {a : ℤ} (eA : A.obj ≅ ((singleFunctor C' 0).obj O)⟦a⟧) (m b : ℤ)
    (h : a + m = b) : Nonempty ((A⟦m⟧).obj ≅ ((singleFunctor C' 0).obj O)⟦b⟧) :=
  ⟨(T.ι.commShiftIso m).app A ≪≫ (shiftFunctor _ m).mapIso eA ≪≫
    ((shiftFunctorAdd' _ a m b h).app _).symm⟩

/-- An adjunction between a functor to a full subcategory of the derived category, carrying `U` to
an object over `O⟦-d⟧`, and one carrying `C` over `O⟦d⟧` to `U` by a map non-degenerate for
composition, embeds the extensions in degree `a` into the dual of those in degree `2 d - a`. -/
theorem exists_injective_ext_dual {P' : Type*} [Category P'] [Preadditive P'] [Linear k P']
    {F : P' ⥤ T.FullSubcategory} {G : T.FullSubcategory ⥤ P'} [G.Additive] {U : P'}
    {C : T.FullSubcategory} (adj : F ⊣ G) (τ : G.obj C ⟶ U)
    (hscal : ∀ c : k, F.map (c • 𝟙 U) = c • 𝟙 (F.obj U))
    (hend : ∀ f : U ⟶ U, ∃ c : k, f = c • 𝟙 U) (hU : 𝟙 U ≠ 0)
    (hτ : ∀ {M : T.FullSubcategory} (y : M ⟶ C), y ≠ 0 →
      ∃ x : F.obj U ⟶ M, adj.homEquiv _ _ (x ≫ y) ≫ τ ≠ 0) {d : ℕ}
    (eC : C.obj ≅ ((singleFunctor C' 0).obj O)⟦(d : ℤ)⟧)
    (eL : (F.obj U).obj ≅ ((singleFunctor C' 0).obj O)⟦-(d : ℤ)⟧) {a b : ℕ} (h : a + b = 2 * d) :
    ∃ Φ : Abelian.Ext O O a →ₗ[k] Module.Dual k (Abelian.Ext O O b), Function.Injective Φ := by
  obtain ⟨eM⟩ := nonempty_shift_obj_iso eC ((b : ℤ) - 2 * d) ((b : ℤ) - d) (by omega)
  obtain ⟨E⟩ := nonempty_homLinearEquiv_ext (k := k) eM eC a (by omega)
  obtain ⟨E'⟩ := nonempty_homLinearEquiv_ext (k := k) eL eM b (by omega)
  obtain ⟨Φ, hΦ⟩ := exists_injective_dual (k := k) adj τ hscal hend hU hτ (C⟦(b : ℤ) - 2 * d⟧)
  exact ⟨E'.symm.dualMap.toLinearMap ∘ₗ Φ ∘ₗ E.symm.toLinearMap,
    E'.symm.dualMap.injective.comp (hΦ.comp E.symm.injective)⟩

end Generic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

attribute [local instance high] HolonomicTrace.holHomSMul

omit [IsAlgClosed k] in
/-- The extraordinary inverse image along the map to the point of a scalar of the unit is that
scalar. -/
theorem shriekPullback_map_smul_holUnit (X : SmoothVariety k) (c : k) :
    (shriekPullback (toPoint X).hom).map (c • 𝟙 (holUnit.{w} (k := k)).obj) =
      c • 𝟙 ((shriekPullback (toPoint X).hom).obj (holUnit.{w} (k := k)).obj) := by
  have key : ∀ (Y : Over (Spec (CommRingCat.of k))), Y = Point.point k → ∀ [Smooth Y.hom]
      (p : X.obj ⟶ Y), (shriekPullback p).map
        (c • 𝟙 ((singleFunctor _ 0).obj (structureModule Y))) =
      c • 𝟙 ((shriekPullback p).obj ((singleFunctor _ 0).obj (structureModule Y))) := by
    rintro _ rfl _ p
    exact Point.shriekPullback_map_smul_id p c
  exact key _ obj_point (toPoint X).hom

/-- The constant object of a variety of pure dimension `d` is the functions shifted by `d`. -/
theorem nonempty_constant_iso (X : SmoothVariety k) (d : ℕ)
    [SmoothOfRelativeDimension d X.obj.hom] :
    Nonempty (((traceOperations.{w} (k := k)).constant X).obj ≅
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦(d : ℤ)⟧) := by
  have : SmoothOfRelativeDimension d (toPoint X).hom.left := ‹_›
  exact ⟨(shriekPullbackSmoothIso (toPoint X).hom d).app _ ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso
      (AffineLine.derivedInverseImageUnitIso obj_point (toPoint X).hom)⟩

/-- **Symmetry of de Rham cohomology from a trace.** If the constant object of a smooth variety of
pure dimension `d` has a trace, the self-extensions of its functions have equal ranks in degrees
with sum `2 d`. -/
theorem finrank_ext_symm_of_hasTrace (X : SmoothVariety k) (d : ℕ)
    [hd : SmoothOfRelativeDimension d X.obj.hom] (hX : (traceOperations.{w} (k := k)).HasTrace X)
    {i j : ℕ}
    (hij : i + j = 2 * d) :
    Module.finrank k (Abelian.Ext (structureModule X.obj) (structureModule X.obj) i) =
      Module.finrank k (Abelian.Ext (structureModule X.obj) (structureModule X.obj) j) := by
  let O := traceOperations.{w} (k := k)
  have hd' : SmoothOfRelativeDimension d (toSchemeHom (toPoint X)) := hd
  obtain ⟨T, hT⟩ := O.exists_trace_nondegenerate hX d
  obtain ⟨eC⟩ := nonempty_constant_iso.{w} X d
  have hscal : ∀ c : k, (O.smoothPull (toPoint X) d).map (c • 𝟙 O.unitObject) =
      c • 𝟙 ((O.smoothPull (toPoint X) d).obj O.unitObject) := fun c =>
    shiftMap_smul_id (F := O.pull (toPoint X)) (U := O.unitObject) c
      (ObjectProperty.hom_ext _ (shriekPullback_map_smul_holUnit X c)) _
  obtain ⟨eL⟩ := nonempty_shift_obj_iso eC (-(2 * d : ℤ)) (-(d : ℤ)) (by omega)
  obtain ⟨f, hf⟩ := exists_injective_ext_dual (k := k) (O.smoothAdj (toPoint X) d hd') T hscal
    HolonomicTrace.exists_eq_smul_id_holUnit HolonomicTrace.id_holUnit_ne_zero hT eC eL hij
  obtain ⟨g, hg⟩ := exists_injective_ext_dual (k := k) (O.smoothAdj (toPoint X) d hd') T hscal
    HolonomicTrace.exists_eq_smul_id_holUnit HolonomicTrace.id_holUnit_ne_zero hT eC eL
    ((Nat.add_comm j i).trans hij)
  exact finrank_eq_of_injective_dual f hf g hg

end SatakeTheory
