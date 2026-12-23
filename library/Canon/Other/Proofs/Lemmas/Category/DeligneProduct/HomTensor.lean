import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.ProjectiveGenerator
import Canon.Other.Proofs.Lemmas.Category.FiniteCategory.FiniteAlgebraModules
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The Deligne product of two finite categories

For projective generators `U` of `C` and `V` of `D`, the finitely generated modules over
`End U ⊗ End V` are a Deligne product of `C` and `D`: a pair `(X, Y)` goes to the tensor product
of the morphisms `U ⟶ X` and `V ⟶ Y`.

See more: Deligne, *Catégories tannakiennes*, Proposition 5.13; Douglas, Schommer-Pries, Snyder,
*Dualizable tensor categories*, Theorem 2.2.17.
-/

open CategoryTheory Limits
open scoped TensorProduct ModuleCat

namespace Canon

universe w u₁ u₂

variable (k : Type w) [Field k] {C : Type u₁} [Category.{w} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{w} D] [Abelian D] [Linear k D]

/-- The endomorphisms of `U` act on the morphisms out of `U` by composition. -/
def homRep (U X : C) : (End U)ᵐᵒᵖ →ₐ[k] Module.End k (U ⟶ X) where
  toFun r := Linear.leftComp k X r.unop
  map_one' := LinearMap.ext fun t ↦ Category.id_comp t
  map_mul' r s := LinearMap.ext fun t ↦ Category.assoc _ _ t
  map_zero' := LinearMap.ext fun _ ↦ zero_comp
  map_add' r s := LinearMap.ext fun t ↦ Preadditive.add_comp _ _ _ r.unop s.unop t
  commutes' c := LinearMap.ext fun t ↦ by
    change (c • 𝟙 U) ≫ t = c • t
    rw [Linear.smul_comp, Category.id_comp]

/-- The algebra whose modules form the Deligne product. -/
abbrev PairAlgebra (U : C) (V : D) : Type w :=
  (End U)ᵐᵒᵖ ⊗[k] (End V)ᵐᵒᵖ

variable (U : C) (V : D)

/-- The algebra of a pair acts on the tensor product of two spaces of morphisms. -/
noncomputable def pairRep (X : C) (Y : D) :
    PairAlgebra k U V →ₐ[k] Module.End k ((U ⟶ X) ⊗[k] (V ⟶ Y)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (homRep k U X) (homRep k V Y))

/-- The tensor product of the morphisms out of the two generators. -/
def PairHom (X : C) (Y : D) : Type w :=
  (U ⟶ X) ⊗[k] (V ⟶ Y)

namespace PairHom

variable (X : C) (Y : D)

noncomputable instance : AddCommGroup (PairHom k U V X Y) :=
  inferInstanceAs (AddCommGroup ((U ⟶ X) ⊗[k] (V ⟶ Y)))

noncomputable instance : Module k (PairHom k U V X Y) :=
  inferInstanceAs (Module k ((U ⟶ X) ⊗[k] (V ⟶ Y)))

noncomputable instance : Module (PairAlgebra k U V) (PairHom k U V X Y) :=
  Module.compHom ((U ⟶ X) ⊗[k] (V ⟶ Y)) (pairRep k U V X Y).toRingHom

instance : IsScalarTower k (PairAlgebra k U V) (PairHom k U V X Y) :=
  ⟨fun c a m ↦ LinearMap.congr_fun (map_smul (pairRep k U V X Y) c a) m⟩

variable {k U V X Y}

/-- A pure tensor. -/
noncomputable def tmul (f : U ⟶ X) (g : V ⟶ Y) : PairHom k U V X Y :=
  TensorProduct.tmul k f g

/-- A pure tensor of the algebra acts by composition on pure tensors. -/
theorem tmul_smul_tmul (r : (End U)ᵐᵒᵖ) (s : (End V)ᵐᵒᵖ) (f : U ⟶ X) (g : V ⟶ Y) :
    (r ⊗ₜ[k] s : PairAlgebra k U V) • (tmul f g : PairHom k U V X Y) =
      tmul (r.unop ≫ f) (s.unop ≫ g) :=
  rfl

variable (k U V) in
/-- Composition with morphisms on both factors. -/
noncomputable def map {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    PairHom k U V X Y →ₗ[PairAlgebra k U V] PairHom k U V X' Y' where
  toFun := TensorProduct.map (Linear.rightComp k U f) (Linear.rightComp k V g)
  map_add' := map_add _
  map_smul' a m := by
    change TensorProduct.map _ _ (pairRep k U V X Y a m) =
      pairRep k U V X' Y' a (TensorProduct.map _ _ m)
    induction a using TensorProduct.induction_on with
    | zero =>
      exact (congrArg (TensorProduct.map _ _) (LinearMap.congr_fun
        (map_zero (pairRep k U V X Y)) m)).trans ((map_zero (TensorProduct.map _ _)).trans
          (LinearMap.congr_fun (map_zero (pairRep k U V X' Y')) _).symm)
    | add a b ha hb =>
      exact (congrArg (TensorProduct.map _ _) (LinearMap.congr_fun
        (map_add (pairRep k U V X Y) a b) m)).trans
          ((map_add (TensorProduct.map _ _) _ _).trans ((congrArg₂ (· + ·) ha hb).trans
            (LinearMap.congr_fun (map_add (pairRep k U V X' Y') a b) _).symm))
    | tmul r s =>
      refine LinearMap.congr_fun (f := TensorProduct.map _ _ ∘ₗ pairRep k U V X Y (r ⊗ₜ[k] s))
        (g := pairRep k U V X' Y' (r ⊗ₜ[k] s) ∘ₗ TensorProduct.map _ _) ?_ m
      refine TensorProduct.ext' fun t t' ↦ ?_
      change (_ ⊗ₜ[k] _ : (U ⟶ X') ⊗[k] (V ⟶ Y')) = _
      exact congrArg₂ (· ⊗ₜ[k] ·) (Category.assoc _ _ _) (Category.assoc _ _ _)

theorem map_tmul {X X' : C} {Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (t : U ⟶ X) (t' : V ⟶ Y) :
    map k U V f g (tmul t t') = tmul (t ≫ f) (t' ≫ g) :=
  rfl

theorem map_ext {X X' : C} {Y Y' : D} {F G : PairHom k U V X Y →ₗ[PairAlgebra k U V]
      PairHom k U V X' Y'} (h : ∀ t t', F (tmul t t') = G (tmul t t')) : F = G :=
  LinearMap.ext fun m ↦ LinearMap.congr_fun
    (f := (F.restrictScalars k : (U ⟶ X) ⊗[k] (V ⟶ Y) →ₗ[k] PairHom k U V X' Y'))
    (g := G.restrictScalars k) (TensorProduct.ext' h) m

end PairHom

variable [IsLocallyFinite k C] [IsLocallyFinite k D]

instance (X : C) (Y : D) : Module.Finite (PairAlgebra k U V) (PairHom k U V X Y) :=
  have : Module.Finite k (PairHom k U V X Y) :=
    inferInstanceAs (Module.Finite k ((U ⟶ X) ⊗[k] (V ⟶ Y)))
  Module.Finite.of_restrictScalars_finite k _ _

/-- The algebra of a pair is finite-dimensional. -/
instance : Module.Finite k (PairAlgebra k U V) :=
  have : Module.Finite k (End U) := inferInstanceAs (Module.Finite k (U ⟶ U))
  have : Module.Finite k (End V) := inferInstanceAs (Module.Finite k (V ⟶ V))
  have : Module.Finite k (End U)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k : End U ≃ₗ[k] _)
  have : Module.Finite k (End V)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k : End V ≃ₗ[k] _)
  inferInstance

instance : IsNoetherianRing (PairAlgebra k U V) :=
  FiniteAlgebraModules.isNoetherianRing k _

/-- The functor of pairs into modules over the algebra of the two generators. -/
noncomputable def homTensor : C × D ⥤ FGModuleCat.{w} (PairAlgebra k U V) where
  obj p := FGModuleCat.of _ (PairHom k U V p.1 p.2)
  map f := FGModuleCat.ofHom (PairHom.map k U V f.1 f.2)
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (PairHom.map_ext fun t t' ↦
    congrArg₂ PairHom.tmul (Category.comp_id t) (Category.comp_id t')))
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (PairHom.map_ext fun _ _ ↦
    congrArg₂ PairHom.tmul (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm))

variable {k U V}

omit [IsLocallyFinite k C] [IsLocallyFinite k D] in
/-- Morphisms out of a projective object take exact sequences to exact ones. -/
theorem exact_rightComp [Projective U] {S : ShortComplex C} (hS : S.Exact) :
    Function.Exact (Linear.rightComp k U S.f) (Linear.rightComp k U S.g) := fun t ↦
  ⟨fun h ↦ ⟨hS.liftFromProjective t h, hS.liftFromProjective_comp t h⟩, fun ⟨a, ha⟩ ↦ by
    rw [← ha]
    change (a ≫ S.f) ≫ S.g = 0
    rw [Category.assoc, S.zero, comp_zero]⟩

omit [IsLocallyFinite k C] [IsLocallyFinite k D] in
/-- Morphisms out of a projective object take epimorphisms to surjections. -/
theorem surjective_rightComp [Projective U] {X X' : C} (f : X ⟶ X') [Epi f] :
    Function.Surjective (Linear.rightComp k U f) :=
  fun t ↦ ⟨Projective.factorThru t f, Projective.factorThru_comp t f⟩

omit [IsLocallyFinite k C] [IsLocallyFinite k D] in
variable (k U V) in
/-- Scalars act on a pair through the algebra. -/
theorem algebraMap_smul_pairHom {X : C} {Y : D} (c : k) (m : PairHom k U V X Y) :
    algebraMap k (PairAlgebra k U V) c • m = c • m :=
  algebraMap_smul _ c m

variable (k U V) in
/-- The functor of pairs is right exact and linear in each variable. -/
theorem isRightExactBilinear_homTensor [Projective U] [Projective V] :
    IsRightExactBilinear k (Functor.curry.obj (homTensor k U V)) := by
  let Φ := forget₂ (FGModuleCat.{w} (PairAlgebra k U V)) (ModuleCat.{w} (PairAlgebra k U V))
  have exact : ∀ (S : ShortComplex (FGModuleCat.{w} (PairAlgebra k U V))),
      Function.Exact S.f.hom.hom S.g.hom.hom → S.Exact := fun S h ↦
    (S.exact_map_iff_of_faithful Φ).1
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h)
  have epi : ∀ {M N : FGModuleCat.{w} (PairAlgebra k U V)} (f : M ⟶ N),
      Function.Surjective f.hom.hom → Epi f := fun f h ↦
    Φ.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 h)
  refine ⟨fun X ↦ ?_, fun Y ↦ ?_⟩
  · let G := (Functor.curry.obj (homTensor k U V)).obj X
    have hmap : ∀ {Y Y' : D} (g : Y ⟶ Y'), ((G.map g).hom.hom : _ → _) =
        (Linear.rightComp k V g).lTensor (U ⟶ X) := fun {Y Y'} g ↦ by
      funext m
      change TensorProduct.map (Linear.rightComp k U (𝟙 X)) (Linear.rightComp k V g) m = _
      rw [show Linear.rightComp k U (𝟙 X) = LinearMap.id from
        LinearMap.ext fun t ↦ Category.comp_id t]
      rfl
    have : G.Additive := ⟨fun {Y Y' f g} ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (PairHom.map_ext fun t t' ↦ (congrArg (PairHom.tmul (t ≫ 𝟙 X))
        (Preadditive.comp_add _ _ _ t' f g)).trans (TensorProduct.tmul_add _ _ _)))⟩
    refine ⟨this, ⟨fun {Y Y'} f c ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (PairHom.map_ext fun t t' ↦ ?_))⟩, ?_⟩
    · change (PairHom.tmul (t ≫ 𝟙 X) ((show V ⟶ Y from t') ≫ (c • f)) : PairHom k U V X Y') =
        algebraMap k (PairAlgebra k U V) c •
          (PairHom.tmul (t ≫ 𝟙 X) ((show V ⟶ Y from t') ≫ f) : PairHom k U V X Y')
      rw [algebraMap_smul_pairHom, Linear.comp_smul]
      exact TensorProduct.tmul_smul _ _ _
    · refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).2 fun S hS ↦ ?_
      have := hS.epi_g
      refine ⟨exact _ ?_, epi _ ?_⟩
      · change Function.Exact (G.map S.f).hom.hom (G.map S.g).hom.hom
        rw [hmap, hmap]
        exact lTensor_exact _ (exact_rightComp hS.exact) (surjective_rightComp S.g)
      · rw [hmap]
        exact LinearMap.lTensor_surjective _ (surjective_rightComp S.g)
  · let G := (Functor.curry.obj (homTensor k U V)).flip.obj Y
    have hmap : ∀ {X X' : C} (g : X ⟶ X'), ((G.map g).hom.hom : _ → _) =
        (Linear.rightComp k U g).rTensor (V ⟶ Y) := fun {X X'} g ↦ by
      funext m
      change TensorProduct.map (Linear.rightComp k U g) (Linear.rightComp k V (𝟙 Y)) m = _
      rw [show Linear.rightComp k V (𝟙 Y) = LinearMap.id from
        LinearMap.ext fun t ↦ Category.comp_id t]
      rfl
    have : G.Additive := ⟨fun {X X' f g} ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (PairHom.map_ext fun t t' ↦ (congrArg (PairHom.tmul · (t' ≫ 𝟙 Y))
        (Preadditive.comp_add _ _ _ t f g)).trans (TensorProduct.add_tmul _ _ _)))⟩
    refine ⟨this, ⟨fun {X X'} f c ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (PairHom.map_ext fun t t' ↦ ?_))⟩, ?_⟩
    · change (PairHom.tmul ((show U ⟶ X from t) ≫ (c • f)) (t' ≫ 𝟙 Y) : PairHom k U V X' Y) =
        algebraMap k (PairAlgebra k U V) c •
          (PairHom.tmul ((show U ⟶ X from t) ≫ f) (t' ≫ 𝟙 Y) : PairHom k U V X' Y)
      rw [algebraMap_smul_pairHom, Linear.comp_smul]
      exact (TensorProduct.smul_tmul' _ _ _).symm
    · refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi G).2 fun S hS ↦ ?_
      have := hS.epi_g
      refine ⟨exact _ ?_, epi _ ?_⟩
      · change Function.Exact (G.map S.f).hom.hom (G.map S.g).hom.hom
        rw [hmap, hmap]
        exact rTensor_exact _ (exact_rightComp hS.exact) (surjective_rightComp S.g)
      · rw [hmap]
        exact LinearMap.rTensor_surjective _ (surjective_rightComp S.g)

variable (k U V) in
/-- The identity pair, which generates the module of the two generators. -/
noncomputable def pairUnit : PairHom k U V U V :=
  PairHom.tmul (𝟙 U) (𝟙 V)

variable (k U V) in
/-- The module of the two generators is free of rank one. -/
noncomputable def pairFreeEquiv : PairAlgebra k U V ≃ₗ[PairAlgebra k U V] PairHom k U V U V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (pairUnit k U V)) (by
    let e : PairAlgebra k U V ≃ₗ[k] (U ⟶ U) ⊗[k] (V ⟶ V) :=
      TensorProduct.congr (MulOpposite.opLinearEquiv k : End U ≃ₗ[k] _).symm
        (MulOpposite.opLinearEquiv k : End V ≃ₗ[k] _).symm
    have h : ∀ a, pairRep k U V U V a (𝟙 U ⊗ₜ[k] 𝟙 V) = e a := fun a ↦ by
      induction a using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, LinearMap.zero_apply]
      | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb]
      | tmul r s =>
        exact congrArg₂ (TensorProduct.tmul k) (Category.comp_id r.unop) (Category.comp_id s.unop)
    rw [show ((LinearMap.toSpanSingleton (PairAlgebra k U V) _ (pairUnit k U V) : _ → _)) = e from
      funext h]
    exact e.bijective)

variable (k U V) in
/-- The value of the functor of pairs at the generators is projective. -/
theorem projective_homTensor : Projective ((homTensor k U V).obj (U, V)) := by
  constructor
  intro E X f e he
  have he := (forget₂ (FGModuleCat.{w} (PairAlgebra k U V))
    (ModuleCat.{w} (PairAlgebra k U V))).map_epi e
  have : Module.Projective (PairAlgebra k U V) ((homTensor k U V).obj (U, V)).obj :=
    Module.Projective.of_equiv (pairFreeEquiv k U V)
  obtain ⟨l, hl⟩ := Module.projective_lifting_property e.hom.hom f.hom.hom
    ((ModuleCat.epi_iff_surjective _).1 he)
  exact ⟨FGModuleCat.ofHom l, ObjectProperty.hom_ext _ (ModuleCat.hom_ext hl)⟩

variable (k U V) in
/-- Finitely many morphisms out of the module of the two generators reach every module. -/
theorem homTensor_generates (X : FGModuleCat.{w} (PairAlgebra k U V)) :
    ∃ (n : ℕ) (s : Fin n → ((homTensor k U V).obj (U, V) ⟶ X)),
      ∀ {Z : FGModuleCat.{w} (PairAlgebra k U V)} (f g : X ⟶ Z),
        (∀ i, s i ≫ f = s i ≫ g) → f = g := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := PairAlgebra k U V) (M := X.obj)
  refine ⟨n, fun i ↦ FGModuleCat.ofHom (LinearMap.toSpanSingleton _ X.obj (x i) ∘ₗ
    (pairFreeEquiv k U V).symm.toLinearMap), fun {Z} f g h ↦ ?_⟩
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_on_range hx fun i ↦ ?_))
  have h1 := congrArg (fun t : (homTensor k U V).obj (U, V) ⟶ Z ↦
    t.hom.hom (pairFreeEquiv k U V 1)) (h i)
  change f.hom.hom ((LinearMap.toSpanSingleton _ X.obj (x i))
      ((pairFreeEquiv k U V).symm (pairFreeEquiv k U V 1))) =
    g.hom.hom ((LinearMap.toSpanSingleton _ X.obj (x i))
      ((pairFreeEquiv k U V).symm (pairFreeEquiv k U V 1))) at h1
  simpa using h1

variable (k U V) in
/-- For projective generators the functor of pairs is a Deligne product. -/
theorem isDeligneProduct_homTensor [Projective U] [Projective V]
    (hU : ∀ X : C, ∃ (n : ℕ) (s : Fin n → (U ⟶ X)), ∀ {Z : C} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g)
    (hV : ∀ X : D, ∃ (n : ℕ) (s : Fin n → (V ⟶ X)), ∀ {Z : D} (f g : X ⟶ Z),
      (∀ i, s i ≫ f = s i ≫ g) → f = g) :
    IsDeligneProduct k (Functor.curry.obj (homTensor k U V)) := by
  let Λ := PairAlgebra k U V
  let W := (homTensor k U V).obj (U, V)
  let one : W.obj := pairUnit k U V
  have hgen : ∀ m : W.obj, ∃ a : Λ, a • one = m := fun m ↦
    ⟨(pairFreeEquiv k U V).symm m, (pairFreeEquiv k U V).apply_symm_apply m⟩
  let ev : (W ⟶ W) →ₗ[k] ((U ⟶ U) ⊗[k] (V ⟶ V)) :=
    { toFun := fun f ↦ f.hom.hom one
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ algebraMap_smul_pairHom k U V c (f.hom.hom one) }
  let E : (W ⟶ W) ≃ₗ[k] ((U ⟶ U) ⊗[k] (V ⟶ V)) := LinearEquiv.ofBijective ev
    ⟨fun f g h ↦ ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m ↦ by
      obtain ⟨a, rfl⟩ := hgen m
      rw [map_smul, map_smul]
      exact congrArg (a • ·) h)),
    fun m ↦ ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton Λ (PairHom k U V U V) m ∘ₗ
      (pairFreeEquiv k U V).symm.toLinearMap), by
        let m' : PairHom k U V U V := m
        change ((pairFreeEquiv k U V).symm one) • m' = m'
        rw [show (pairFreeEquiv k U V).symm one = 1 from
          (pairFreeEquiv k U V).symm_apply_eq.2 (one_smul Λ (pairUnit k U V)).symm, one_smul]⟩⟩
  let b := Module.finBasis k (U ⟶ U)
  let c := Module.finBasis k (V ⟶ V)
  refine @isDeligneProduct_of_projective_generator k _ C _ _ _ D _ _ _ _ _ _ _
    (Functor.curry.obj (homTensor k U V)) (isRightExactBilinear_homTensor k U V) U _ V _
    (projective_homTensor k U V) hU hV (homTensor_generates k U V) _ _ b c
    ((b.tensorProduct c).map E.symm) fun i j ↦ ?_
  rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply]
  refine E.symm_apply_eq.2 ?_
  change _ = PairHom.tmul ((𝟙 U ≫ b i) ≫ 𝟙 U) ((𝟙 V ≫ 𝟙 V) ≫ c j)
  simp
  rfl

end Canon
