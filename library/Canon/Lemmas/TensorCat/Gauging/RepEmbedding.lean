/-
The embedding of the representations of the group into the equivariantization.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.Lemmas.RepresentationTheory.FinDimTensor
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.TensorCat.Gauging.UnitMultiple

/-!
# Representations as equivariant multiples of the unit object

Let `T` be an action of a group `G` on a linear monoidal category with finite biproducts by linear
functors.  A finite dimensional representation `V` gives the multiple `V ⊗ 𝟙` of the unit object,
equivariant by the action of `G` on `V`.  This is a linear monoidal functor from `Rep.FinDim k G`
to the equivariantization, full and faithful when the endomorphisms of the unit are the scalars.

* `TensorCat.Gauging.repFunctor T`: the functor, with `repFunctorMonoidal`.
* `TensorCat.Gauging.repVec T V`: the vectors `V → Hom(𝟙, V ⊗ 𝟙)`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w v u

namespace TensorCat

namespace Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]
  (T : GroupAction G C) [∀ g, (T.F g).Additive] [∀ g, Functor.Linear k (T.F g)]

/-- The vectors `ι` of an equivariant object are equivariant for the operators `ρ g` when the
translate of `ι x` followed by the structure isomorphism is `ι (ρ g x)`. -/
def IsEquivariantVec {V : Type*} [AddCommGroup V] [Module k V] (A : Equivariant T)
    (ρ : G → V →ₗ[k] V) (ι : V →ₗ[k] (𝟙_ C ⟶ A.obj)) : Prop :=
  ∀ g x, (T.F g).map (ι x) ≫ (A.u g).hom = η (T.F g) ≫ ι (ρ g x)

variable {T}

omit [∀ g, Functor.Linear k (T.F g)] in
/-- A morphism carrying equivariant vectors to equivariant vectors, intertwining the operators,
is a morphism of equivariant objects. -/
theorem IsEquivariantVec.isHom {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {A B : Equivariant T} {ρ : G → V →ₗ[k] V} {σ : G → W →ₗ[k] W}
    {ι : V →ₗ[k] (𝟙_ C ⟶ A.obj)} {κ : W →ₗ[k] (𝟙_ C ⟶ B.obj)}
    (hι : IsEquivariantVec T A ρ ι) (hκ : IsEquivariantVec T B σ κ) (h : IsUnitMultiple ι)
    (f : A.obj ⟶ B.obj) (φ : V →ₗ[k] W) (hf : ∀ x, ι x ≫ f = κ (φ x))
    (hφ : ∀ g x, φ (ρ g x) = σ g (φ x)) : Equivariant.IsHom A B f := fun g =>
  h.map_hom_ext (T.F g) fun x => by
    rw [← Functor.map_comp_assoc, hf, hκ, reassoc_of% hι g x, hf, hφ]

omit [∀ g, (T.F g).Additive] in
/-- The scalars are equivariant vectors of the unit object. -/
theorem isEquivariantVec_unitVec :
    IsEquivariantVec T (𝟙_ (Equivariant T)) (fun _ => LinearMap.id) (unitVec k C) := fun g a => by
  change (T.F g).map (a • 𝟙 (𝟙_ C)) ≫ η (T.F g) = η (T.F g) ≫ (a • 𝟙 (𝟙_ C))
  simp [Functor.map_smul]

omit [∀ g, Functor.Linear k (T.F g)] in
/-- The tensor products of equivariant vectors are equivariant vectors. -/
theorem IsEquivariantVec.tensor [MonoidalPreadditive C] [MonoidalLinear k C]
    {V W : Type w} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {A B : Equivariant T} {ρ : G → V →ₗ[k] V} {σ : G → W →ₗ[k] W}
    {ι : V →ₗ[k] (𝟙_ C ⟶ A.obj)} {κ : W →ₗ[k] (𝟙_ C ⟶ B.obj)}
    (hι : IsEquivariantVec T A ρ ι) (hκ : IsEquivariantVec T B σ κ) :
    IsEquivariantVec T (A ⊗ B) (fun g => TensorProduct.map (ρ g) (σ g)) (tensorVec ι κ) := by
  intro g z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Functor.map_add, Preadditive.add_comp, ha, hb,
      Preadditive.comp_add]
  | tmul x y =>
    rw [TensorProduct.map_tmul, tensorVec_tmul, tensorVec_tmul, Equivariant.tensorObj_u_hom]
    simp only [Equivariant.tensorObj_obj, Functor.map_comp, Category.assoc]
    have n := δ_natural (T.F g) (ι x) (κ y)
    rw [← reassoc_of% n, tensorHom_comp_tensorHom, hι, hκ, ← tensorHom_comp_tensorHom]
    have hu : (T.F g).map (λ_ (𝟙_ C)).inv ≫ δ (T.F g) (𝟙_ C) (𝟙_ C) ≫
        (η (T.F g) ⊗ₘ η (T.F g)) = η (T.F g) ≫ (λ_ (𝟙_ C)).inv := by
      have h1 := Functor.OplaxMonoidal.left_unitality (T.F g) (𝟙_ C)
      rw [MonoidalCategory.tensorHom_def, ← reassoc_of% h1, leftUnitor_inv_naturality]
    rw [reassoc_of% hu]

variable (T)
variable [HasFiniteBiproducts C]

/-- The multiple of the unit object by a representation. -/
noncomputable def repObjCarrier (V : Rep.FinDim k G) : C :=
  haveI : Module.Finite k V.obj.V := V.property
  (exists_isUnitMultiple k C V.obj.V).choose

variable (C) in
/-- The vectors of the multiple of the unit object by a representation. -/
noncomputable def repVec (V : Rep.FinDim k G) :
    V.obj.V →ₗ[k] (𝟙_ C ⟶ repObjCarrier (C := C) V) :=
  haveI : Module.Finite k V.obj.V := V.property
  (exists_isUnitMultiple k C V.obj.V).choose_spec.choose

/-- The multiple by a representation is a multiple of the unit object. -/
theorem isUnitMultiple_repVec (V : Rep.FinDim k G) : IsUnitMultiple (repVec C V) :=
  haveI : Module.Finite k V.obj.V := V.property
  (exists_isUnitMultiple k C V.obj.V).choose_spec.choose_spec

/-- The structure isomorphism by `g` of the multiple by a representation: on vectors it is the
operator of `g`. -/
noncomputable def repU (V : Rep.FinDim k G) (g : G) :
    (T.F g).obj (repObjCarrier (C := C) V) ≅ repObjCarrier (C := C) V where
  hom := ((isUnitMultiple_repVec V).map (T.F g)).desc ((repVec C V).comp (V.obj.ρ g))
  inv := (isUnitMultiple_repVec V).desc ((mapVec (T.F g) (repVec C V)).comp (V.obj.ρ g⁻¹))
  hom_inv_id := ((isUnitMultiple_repVec V).map (T.F g)).hom_ext fun x => by
    rw [IsUnitMultiple.fac_assoc, Category.comp_id, LinearMap.comp_apply, IsUnitMultiple.fac,
      LinearMap.comp_apply, Representation.inv_self_apply]
  inv_hom_id := (isUnitMultiple_repVec V).hom_ext fun x => by
    rw [IsUnitMultiple.fac_assoc, Category.comp_id, LinearMap.comp_apply, IsUnitMultiple.fac,
      LinearMap.comp_apply, Representation.self_inv_apply]

/-- The translate of a vector followed by the structure isomorphism. -/
@[reassoc]
theorem map_repVec_comp_repU (V : Rep.FinDim k G) (g : G) (x : V.obj.V) :
    (T.F g).map (repVec C V x) ≫ (repU T V g).hom = η (T.F g) ≫ repVec C V (V.obj.ρ g x) := by
  have h := ((isUnitMultiple_repVec V).map (T.F g)).fac ((repVec C V).comp (V.obj.ρ g)) x
  rw [mapVec_apply, Category.assoc, LinearMap.comp_apply] at h
  rw [← h]
  simp [repU]

/-- The multiple of the unit object by a representation, as an equivariant object. -/
noncomputable def repObj (V : Rep.FinDim k G) : Equivariant T where
  obj := repObjCarrier (C := C) V
  u := repU T V
  comm g h := (isUnitMultiple_repVec V).map_hom_ext (T.F h ⋙ T.F g) fun x => by
    rw [Functor.comp_map, ← Functor.map_comp_assoc, map_repVec_comp_repU, Functor.map_comp,
      Category.assoc, map_repVec_comp_repU, ← Functor.comp_map,
      NatTrans.naturality_assoc, map_repVec_comp_repU,
      reassoc_of% T.γ_app_unit g h]
    simp [Module.End.mul_apply]

/-- The vectors of the multiple by a representation are equivariant. -/
theorem isEquivariantVec_repVec (V : Rep.FinDim k G) :
    IsEquivariantVec T (repObj T V) (fun g => V.obj.ρ g) (repVec C V) :=
  map_repVec_comp_repU T V

/-- The morphism of multiples of the unit object given by a morphism of representations. -/
noncomputable def repMap {V W : Rep.FinDim k G} (f : V ⟶ W) :
    repObjCarrier (C := C) V ⟶ repObjCarrier (C := C) W :=
  (isUnitMultiple_repVec V).desc ((repVec C W).comp f.hom.hom.toLinearMap)

/-- The morphism of multiples on vectors: `ι x ≫ F f = ι (f x)`. -/
@[reassoc]
theorem repVec_comp_repMap {V W : Rep.FinDim k G} (f : V ⟶ W) (x : V.obj.V) :
    repVec C V x ≫ repMap f = repVec C W (f.hom.hom x) :=
  (isUnitMultiple_repVec V).fac _ x

/-- The identity gives the identity. -/
theorem repMap_id (V : Rep.FinDim k G) : repMap (C := C) (𝟙 V) = 𝟙 _ :=
  (isUnitMultiple_repVec V).hom_ext fun x => by
    rw [repVec_comp_repMap, Category.comp_id]
    rfl

/-- A composite gives the composite. -/
theorem repMap_comp {U V W : Rep.FinDim k G} (f : U ⟶ V) (f' : V ⟶ W) :
    repMap (C := C) (f ≫ f') = repMap f ≫ repMap f' :=
  (isUnitMultiple_repVec U).hom_ext fun x => by
    rw [repVec_comp_repMap, repVec_comp_repMap_assoc, repVec_comp_repMap]
    rfl

/-- The morphisms of multiples are additive. -/
theorem repMap_add {V W : Rep.FinDim k G} (f f' : V ⟶ W) :
    repMap (C := C) (f + f') = repMap f + repMap f' :=
  (isUnitMultiple_repVec V).hom_ext fun x => by
    rw [Preadditive.comp_add, repVec_comp_repMap, repVec_comp_repMap, repVec_comp_repMap,
      Rep.FinDim.add_hom_apply, map_add]

/-- The morphisms of multiples are linear. -/
theorem repMap_smul {V W : Rep.FinDim k G} (a : k) (f : V ⟶ W) :
    repMap (C := C) (a • f) = a • repMap f :=
  (isUnitMultiple_repVec V).hom_ext fun x => by
    rw [Linear.comp_smul, repVec_comp_repMap, repVec_comp_repMap, Rep.FinDim.smul_hom_apply,
      map_smul]

/-- The functor `V ↦ V ⊗ 𝟙` to the equivariantization. -/
noncomputable def repFunctor : Rep.FinDim k G ⥤ Equivariant T where
  obj := repObj T
  map {V W} f := ⟨repMap f,
    (isEquivariantVec_repVec T V).isHom (isEquivariantVec_repVec T W) (isUnitMultiple_repVec V) _
      f.hom.hom.toLinearMap (fun x => repVec_comp_repMap f x)
      (fun g x => Rep.hom_comm_apply f.hom g x)⟩
  map_id V := Equivariant.hom_ext (repMap_id V)
  map_comp f f' := Equivariant.hom_ext (repMap_comp f f')

/-- The functor is additive. -/
instance repFunctor_additive : (repFunctor (k := k) T).Additive where
  map_add {_ _ f f'} := Equivariant.hom_ext (repMap_add f f')

/-- The functor is linear. -/
instance repFunctor_linear : Functor.Linear k (repFunctor (k := k) T) where
  map_smul f a := Equivariant.hom_ext (repMap_smul a f)

/-- The functor is full and faithful when the endomorphisms of the unit object are the
scalars. -/
theorem repFunctor_fullyFaithful (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    (repFunctor (k := k) T).Full ∧ (repFunctor (k := k) T).Faithful := by
  have hinj : ∀ W : Rep.FinDim k G, Function.Injective (repVec C W) := fun W =>
    ((isUnitMultiple_repVec W).bijective hunit).1
  constructor
  · refine ⟨fun {V W} f => ?_⟩
    obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : repObjCarrier (C := C) V ⟶ repObjCarrier W, φ₀ = f.1 :=
      ⟨f.1, rfl⟩
    have hf : ∀ g, (T.F g).map φ₀ ≫ (repU T W g).hom = (repU T V g).hom ≫ φ₀ := fun g => by
      rw [hφ₀]
      exact f.2 g
    choose φ hφ using fun x : V.obj.V =>
      ((isUnitMultiple_repVec W).bijective hunit).2 (repVec C V x ≫ φ₀)
    let φₗ : V.obj.V →ₗ[k] W.obj.V :=
      { toFun := φ
        map_add' := fun x y => hinj W (by rw [map_add, hφ, hφ, hφ, map_add, Preadditive.add_comp])
        map_smul' := fun a x => hinj W (by
          rw [RingHom.id_apply, map_smul, hφ, hφ, map_smul, Linear.smul_comp]) }
    have hρ : ∀ g x, φ (V.obj.ρ g x) = W.obj.ρ g (φ x) := fun g x => hinj W <| by
      have h1 : (T.F g).map (repVec C V x) ≫ (T.F g).map φ₀ ≫ (repU T W g).hom =
          (T.F g).map (repVec C V x) ≫ (repU T V g).hom ≫ φ₀ := by rw [hf g]
      rw [← Functor.map_comp_assoc, ← hφ, map_repVec_comp_repU,
        map_repVec_comp_repU_assoc, ← hφ] at h1
      exact ((cancel_epi (η (T.F g))).1 h1).symm
    refine ⟨ObjectProperty.homMk (Rep.ofHom ⟨φₗ, fun g => LinearMap.ext fun x => hρ g x⟩), ?_⟩
    exact Equivariant.hom_ext (((isUnitMultiple_repVec V).hom_ext fun x =>
      (repVec_comp_repMap _ x).trans (hφ x)).trans hφ₀)
  · refine ⟨fun {V W f f'} h => ?_⟩
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (Representation.IntertwiningMap.ext
      (LinearMap.ext fun x => hinj W ?_)))
    exact (repVec_comp_repMap f x).symm.trans ((congrArg (fun e => repVec C V x ≫ e)
      (congrArg Subtype.val h : repMap f = repMap f')).trans (repVec_comp_repMap f' x))

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The unit comparison of multiples. -/
noncomputable def repεIso : 𝟙_ C ≅ repObjCarrier (C := C) (𝟙_ (Rep.FinDim k G)) :=
  (isUnitMultiple_unitVec (k := k) (C := C)).compare (isUnitMultiple_repVec (𝟙_ _))

/-- The tensor comparison of multiples. -/
noncomputable def repμIso (V W : Rep.FinDim k G) :
    repObjCarrier (C := C) V ⊗ repObjCarrier (C := C) W ≅ repObjCarrier (V ⊗ W) :=
  ((isUnitMultiple_repVec V).tensor (isUnitMultiple_repVec W)).compare
    (isUnitMultiple_repVec (V ⊗ W))

/-- The tensor comparison on vectors. -/
@[reassoc]
theorem repVec_tensor_comp_repμIso (V W : Rep.FinDim k G) (x : V.obj.V) (y : W.obj.V) :
    (λ_ (𝟙_ C)).inv ≫ (repVec C V x ⊗ₘ repVec C W y) ≫ (repμIso V W).hom =
      repVec C (V ⊗ W) (x ⊗ₜ y) := by
  rw [← Category.assoc, ← tensorVec_tmul]
  exact IsUnitMultiple.comp_compare_hom _ _ _

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The unit comparison on vectors. -/
@[reassoc]
theorem smul_comp_repεIso (a : k) :
    (a • 𝟙 (𝟙_ C)) ≫ (repεIso (k := k) (G := G)).hom = repVec C (𝟙_ (Rep.FinDim k G)) a :=
  IsUnitMultiple.comp_compare_hom (isUnitMultiple_unitVec (k := k) (C := C)) _ a

/-- Morphisms out of a tensor product of two multiples are tested on vectors. -/
theorem repCarrier_tensor_hom_ext {V W : Rep.FinDim k G} {Z : C}
    {f f' : repObjCarrier (C := C) V ⊗ repObjCarrier (C := C) W ⟶ Z}
    (h : ∀ (x : V.obj.V) (y : W.obj.V), (λ_ (𝟙_ C)).inv ≫ (repVec C V x ⊗ₘ repVec C W y) ≫ f =
      (λ_ (𝟙_ C)).inv ≫ (repVec C V x ⊗ₘ repVec C W y) ≫ f') : f = f' :=
  ((isUnitMultiple_repVec V).tensor (isUnitMultiple_repVec W)).hom_ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | tmul x y => simpa using h x y

/-- Morphisms out of a tensor product of three multiples are tested on vectors. -/
theorem repCarrier_tensor₃_hom_ext {U V W : Rep.FinDim k G} {Z : C}
    {f f' : (repObjCarrier (C := C) U ⊗ repObjCarrier (C := C) V) ⊗ repObjCarrier (C := C) W ⟶ Z}
    (h : ∀ (x : U.obj.V) (y : V.obj.V) (z : W.obj.V),
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (repVec C U x ⊗ₘ repVec C V y)) ⊗ₘ repVec C W z) ≫ f =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (repVec C U x ⊗ₘ repVec C V y)) ⊗ₘ repVec C W z) ≫
        f') :
    f = f' :=
  (((isUnitMultiple_repVec U).tensor (isUnitMultiple_repVec V)).tensor
    (isUnitMultiple_repVec W)).hom_ext fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | tmul s z =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, Preadditive.add_comp, ha, hb]
      | tmul x y => simpa using h x y z

/-- The tensor comparison is natural in the first argument. -/
theorem repμIso_natural_left {V V' : Rep.FinDim k G} (f : V ⟶ V') (W : Rep.FinDim k G) :
    repMap f ▷ repObjCarrier (C := C) W ≫ (repμIso V' W).hom =
      (repμIso V W).hom ≫ repMap (f ▷ W) := repCarrier_tensor_hom_ext fun x y => by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, repVec_comp_repMap, Category.comp_id,
    repVec_tensor_comp_repμIso, repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
    Rep.FinDim.whiskerRight_hom_tmul]

/-- The tensor comparison is natural in the second argument. -/
theorem repμIso_natural_right {V V' : Rep.FinDim k G} (W : Rep.FinDim k G) (f : V ⟶ V') :
    repObjCarrier (C := C) W ◁ repMap f ≫ (repμIso W V').hom =
      (repμIso W V).hom ≫ repMap (W ◁ f) := repCarrier_tensor_hom_ext fun x y => by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, repVec_comp_repMap, Category.comp_id,
    repVec_tensor_comp_repμIso, repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
    Rep.FinDim.whiskerLeft_hom_tmul]

/-- The tensor comparisons are associative. -/
theorem repμIso_associativity (U V W : Rep.FinDim k G) :
    (repμIso (C := C) U V).hom ▷ repObjCarrier W ≫ (repμIso (U ⊗ V) W).hom ≫
        repMap (α_ U V W).hom =
      (α_ _ _ _).hom ≫ repObjCarrier U ◁ (repμIso V W).hom ≫ (repμIso U (V ⊗ W)).hom :=
  repCarrier_tensor₃_hom_ext fun x y z => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
      repVec_tensor_comp_repμIso, Category.comp_id, repVec_tensor_comp_repμIso_assoc,
      repVec_comp_repMap]
    have e1 : ((λ_ (𝟙_ C)).inv ≫ (repVec C U x ⊗ₘ repVec C V y)) ⊗ₘ repVec C W z =
        (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ ((repVec C U x ⊗ₘ repVec C V y) ⊗ₘ repVec C W z) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have h3 : (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
        (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by
      monoidal
    rw [e1, Category.assoc, associator_naturality_assoc, reassoc_of% h3, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id, Category.assoc, repVec_tensor_comp_repμIso,
      repVec_tensor_comp_repμIso, Rep.FinDim.associator_hom_hom_tmul]

/-- The comparisons are left unital. -/
theorem repμIso_left_unitality (V : Rep.FinDim k G) :
    (λ_ (repObjCarrier (C := C) V)).hom =
      (repεIso (k := k) (G := G)).hom ▷ repObjCarrier V ≫ (repμIso (𝟙_ _) V).hom ≫
        repMap (λ_ V).hom :=
  (isUnitMultiple_unitVec.tensor (isUnitMultiple_repVec V)).hom_ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | tmul a y =>
      rw [tensorVec_tmul, Category.assoc, Category.assoc, ← tensorHom_id repεIso.hom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id,
        show unitVec k C a = a • 𝟙 (𝟙_ C) from rfl, smul_comp_repεIso,
        repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
        Rep.FinDim.leftUnitor_hom_hom_tmul]
      simp [MonoidalCategory.tensorHom_def]

/-- The comparisons are right unital. -/
theorem repμIso_right_unitality (V : Rep.FinDim k G) :
    (ρ_ (repObjCarrier (C := C) V)).hom =
      repObjCarrier V ◁ (repεIso (k := k) (G := G)).hom ≫ (repμIso V (𝟙_ _)).hom ≫
        repMap (ρ_ V).hom :=
  ((isUnitMultiple_repVec V).tensor isUnitMultiple_unitVec).hom_ext fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
    | tmul y a =>
      rw [tensorVec_tmul, Category.assoc, Category.assoc, ← id_tensorHom _ repεIso.hom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id,
        show unitVec k C a = a • 𝟙 (𝟙_ C) from rfl, smul_comp_repεIso,
        repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap,
        Rep.FinDim.rightUnitor_hom_hom_tmul]
      simp [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, ← unitors_equal]

/-- The unit comparison of the functor. -/
noncomputable def repε : 𝟙_ (Equivariant T) ≅ repObj (k := k) T (𝟙_ _) :=
  Equivariant.isoMk (X := 𝟙_ (Equivariant T)) (Y := repObj (k := k) T (𝟙_ _)) repεIso
    (isEquivariantVec_unitVec.isHom (isEquivariantVec_repVec T (𝟙_ _)) isUnitMultiple_unitVec _
      LinearMap.id (fun x => IsUnitMultiple.comp_compare_hom _ _ x) (fun _ _ => rfl))

/-- The tensor comparison of the functor. -/
noncomputable def repμ (V W : Rep.FinDim k G) :
    repObj T V ⊗ repObj T W ≅ repObj T (V ⊗ W) :=
  Equivariant.isoMk (X := repObj T V ⊗ repObj T W) (Y := repObj T (V ⊗ W)) (repμIso V W)
    (((isEquivariantVec_repVec T V).tensor (isEquivariantVec_repVec T W)).isHom
      (isEquivariantVec_repVec T (V ⊗ W))
      ((isUnitMultiple_repVec V).tensor (isUnitMultiple_repVec W)) _
      LinearMap.id (fun x => IsUnitMultiple.comp_compare_hom _ _ x) (fun _ _ => rfl))

/-- The comparisons make the functor monoidal. -/
noncomputable def repCoreMonoidal : (repFunctor (k := k) T).CoreMonoidal where
  εIso := repε T
  μIso := repμ T
  μIso_hom_natural_left f W := Equivariant.hom_ext (repμIso_natural_left f W)
  μIso_hom_natural_right W f := Equivariant.hom_ext (repμIso_natural_right W f)
  associativity U V W := Equivariant.hom_ext (repμIso_associativity U V W)
  left_unitality V := Equivariant.hom_ext (repμIso_left_unitality V)
  right_unitality V := Equivariant.hom_ext (repμIso_right_unitality V)

/-- The functor `V ↦ V ⊗ 𝟙` is monoidal. -/
noncomputable instance repFunctorMonoidal : (repFunctor (k := k) T).Monoidal :=
  (repCoreMonoidal T).toMonoidal

end Gauging

end TensorCat
