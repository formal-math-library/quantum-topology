/-
The central functor from the representations of a group to the equivariant objects.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber
import Canon.Lemmas.TensorCat.Gauging.RepEmbedding
import Canon.TensorCat.Gauging.RepEmbedding

/-!
# The representations of a group in the Drinfeld centre of the equivariant objects

Let `T` be a linear action of a group `G` on a linear monoidal category `C` with finite direct sums.
The equivariant object `V ⊗ 𝟙` of a representation `V` can be exchanged with every equivariant
object, by exchanging the vectors of `V` with the object. So `V ↦ V ⊗ 𝟙` is a central functor from
the representations to the equivariant objects.

* `Published5.unitMultipleFlip`: the exchange of a multiple of the unit object with an object.
* `Published5.repCentralFunctor T`: the central functor `V ↦ V ⊗ 𝟙`.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.Gauging
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe w w' v u

/-- If the half-braidings of `A` and `B` at `U` exchange `a : 𝟙 ⟶ A` and `b : 𝟙 ⟶ B` with `U`, then
the half-braiding of `A ⊗ B` exchanges `a ⊗ b` with `U`. -/
theorem tensorHom_whiskerRight_halfBraiding {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B U : C} {a : 𝟙_ C ⟶ A} {b : 𝟙_ C ⟶ B} {f : A ⊗ U ⟶ U ⊗ A} {f' : B ⊗ U ⟶ U ⊗ B}
    (ha : a ▷ U ≫ f = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ a)
    (hb : b ▷ U ≫ f' = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ b) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ▷ U ≫ (α_ A B U).hom ≫ A ◁ f' ≫ (α_ A U B).inv ≫ f ▷ B ≫
        (α_ U A B).hom =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) := by
  calc
    _ = 𝟙 _ ⊗≫ a ▷ 𝟙_ C ▷ U ⊗≫ A ◁ (b ▷ U ≫ f') ⊗≫ f ▷ B ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ (𝟙_ C ⊗ U) ≫ A ◁ ((λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ b)) ⊗≫ f ▷ B ⊗≫ 𝟙 _ := by
      rw [hb]
      monoidal
    _ = 𝟙 _ ⊗≫ U ◁ b ⊗≫ (a ▷ U ≫ f) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ha, MonoidalCategory.tensorHom_def']
      monoidal

/-- An isomorphism of the underlying objects that commutes with the half-braidings, as an
isomorphism of the centre. -/
def centerIsoMk {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : Center C} (f : X.1 ≅ Y.1)
    (hf : ∀ U, f.hom ▷ U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ U ◁ f.hom) : X ≅ Y :=
  @Center.isoMk _ _ _ _ _ ⟨f.hom, hf⟩ (inferInstanceAs (IsIso f.hom))

section Flip

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {V : Type w'} [AddCommGroup V]
  [Module k V] {X : C} {ι : V →ₗ[k] (𝟙_ C ⟶ X)} (h : IsUnitMultiple ι)

include h

/-- A multiple of the unit object can be exchanged with every object, by exchanging the vectors. -/
theorem exists_unitMultipleFlip (Y : C) : ∃ f : X ⊗ Y ≅ Y ⊗ X, ∀ x,
    ι x ▷ Y ≫ f.hom = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι x := by
  obtain ⟨n, b, π, hπ, -⟩ := id h
  let a : X ⊗ Y ⟶ Y ⊗ X := ∑ i, π i ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι (b i)
  let a' : Y ⊗ X ⟶ X ⊗ Y := ∑ i, Y ◁ π i ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ ι (b i) ▷ Y
  have h1 (x : V) : ι x ▷ Y ≫ a = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι x := by
    have h2 (i) : ι (b i) ▷ Y ≫ a = (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι (b i) := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · simp [← comp_whiskerRight_assoc, hπ]
      · intro j _ hj
        simp [← comp_whiskerRight_assoc, hπ, hj.symm]
      · simp
    rw [← b.sum_repr x]
    simp [-Module.Basis.sum_repr, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
      Preadditive.sum_comp, h2]
  have h1' (x : V) : Y ◁ ι x ≫ a' = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ ι x ▷ Y := by
    have h2 (i) : Y ◁ ι (b i) ≫ a' = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ ι (b i) ▷ Y := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · simp [← whiskerLeft_comp_assoc, hπ]
      · intro j _ hj
        simp [← whiskerLeft_comp_assoc, hπ, hj.symm]
      · simp
    rw [← b.sum_repr x]
    simp [-Module.Basis.sum_repr, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
      Preadditive.sum_comp, h2]
  exact ⟨⟨a, a', h.map_hom_ext (tensorRight Y) fun x => by
      change ι x ▷ Y ≫ a ≫ a' = ι x ▷ Y ≫ 𝟙 _
      rw [reassoc_of% h1 x, h1' x]
      simp, h.map_hom_ext (tensorLeft Y) fun x => by
      change Y ◁ ι x ≫ a' ≫ a = Y ◁ ι x ≫ 𝟙 _
      rw [reassoc_of% h1' x, h1 x]
      simp⟩, h1⟩

/-- The isomorphism that exchanges a multiple of the unit object with an object. -/
def unitMultipleFlip (Y : C) : X ⊗ Y ≅ Y ⊗ X :=
  (exists_unitMultipleFlip h Y).choose

/-- The isomorphism exchanges the vectors with the object. -/
@[reassoc]
theorem whiskerRight_unitMultipleFlip (Y : C) (x : V) : ι x ▷ Y ≫ (unitMultipleFlip h Y).hom =
    (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ ι x :=
  (exists_unitMultipleFlip h Y).choose_spec x

end Flip

section Central

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]
  [∀ g, Functor.Linear k (T.F g)]

omit [MonoidalLinear k C] in
/-- Morphisms out of `(V ⊗ 𝟙) ⊗ Y` are tested on the vectors of `V`. -/
theorem repVec_whiskerRight_hom_ext {V : Rep.FinDim k G} {Y Z : C}
    {f f' : repObjCarrier (C := C) V ⊗ Y ⟶ Z}
    (h : ∀ x, repVec C V x ▷ Y ≫ f = repVec C V x ▷ Y ≫ f') : f = f' :=
  (isUnitMultiple_repVec V).map_hom_ext (tensorRight Y) h

/-- The exchange of the vectors of `V` with an equivariant object is a morphism of equivariant
objects. -/
theorem isHom_repFlip (V : Rep.FinDim k G) (Y : Equivariant T) :
    Equivariant.IsHom (repObj T V ⊗ Y) (Y ⊗ repObj T V)
      (unitMultipleFlip (isUnitMultiple_repVec V) Y.obj).hom := fun g =>
  (isUnitMultiple_repVec V).map_hom_ext (tensorRight Y.obj ⋙ T.F g) fun x => by
    change (T.F g).map (repVec C V x ▷ Y.obj) ≫ (T.F g).map _ ≫ δ (T.F g) _ _ ≫
        ((Y.u g).hom ⊗ₘ (repU T V g).hom) =
      (T.F g).map (repVec C V x ▷ Y.obj) ≫ (δ (T.F g) _ _ ≫
        ((repU T V g).hom ⊗ₘ (Y.u g).hom)) ≫ _
    have h1 := map_repVec_comp_repU T V g x
    have h2 : (T.F g).map (ρ_ Y.obj).inv ≫ δ (T.F g) Y.obj (𝟙_ C) ≫ _ ◁ η (T.F g) =
        (ρ_ ((T.F g).obj Y.obj)).inv := (Functor.OplaxMonoidal.right_unitality (T.F g) Y.obj).symm
    have h3 : δ (T.F g) (𝟙_ C) Y.obj ≫ η (T.F g) ▷ _ =
        (T.F g).map (λ_ Y.obj).hom ≫ (λ_ ((T.F g).obj Y.obj)).inv := by
      rw [Functor.OplaxMonoidal.left_unitality, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← Functor.map_comp_assoc, whiskerRight_unitMultipleFlip, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, ← δ_natural_right_assoc,
      whiskerLeft_comp_tensorHom, h1, Category.assoc, ← δ_natural_left_assoc,
      whiskerRight_comp_tensorHom_assoc, h1, MonoidalCategory.tensorHom_def',
      MonoidalCategory.tensorHom_def, whiskerLeft_comp_assoc, reassoc_of% h2, comp_whiskerRight,
      Category.assoc, Category.assoc, reassoc_of% h3, ← whisker_exchange_assoc,
      whiskerRight_unitMultipleFlip, whisker_exchange]
    simp

/-- The exchange of the vectors of `V` with the equivariant objects is a half-braiding of the
equivariant object `V ⊗ 𝟙`. -/
def repHalfBraiding (V : Rep.FinDim k G) : HalfBraiding (repObj T V) where
  β Y := Equivariant.isoMk (X := repObj T V ⊗ Y) (Y := Y ⊗ repObj T V)
    (unitMultipleFlip (isUnitMultiple_repVec V) Y.obj) (isHom_repFlip T V Y)
  monoidal Y Z := Equivariant.hom_ext (repVec_whiskerRight_hom_ext fun x => by
    refine (whiskerRight_unitMultipleFlip _ (Y.obj ⊗ Z.obj) x).trans ?_
    change _ = repVec C V x ▷ (Y.obj ⊗ Z.obj) ≫ (α_ _ _ _).inv ≫
      (unitMultipleFlip _ Y.obj).hom ▷ Z.obj ≫ (α_ _ _ _).hom ≫
      Y.obj ◁ (unitMultipleFlip _ Z.obj).hom ≫ (α_ _ _ _).inv
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      whiskerRight_unitMultipleFlip, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      Category.assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      whiskerRight_unitMultipleFlip]
    simp)
  naturality {Y Z} f := Equivariant.hom_ext (repVec_whiskerRight_hom_ext fun x => by
    change _ ≫ _ ◁ f.1 ≫ (unitMultipleFlip _ Z.obj).hom =
      _ ≫ (unitMultipleFlip _ Y.obj).hom ≫ f.1 ▷ _
    rw [← whisker_exchange_assoc, whiskerRight_unitMultipleFlip,
      reassoc_of% whiskerRight_unitMultipleFlip _ Y.obj, whisker_exchange]
    simp)

/-- The equivariant object `V ⊗ 𝟙` with its half-braiding, as a functor to the centre. -/
def repCenter : Rep.FinDim k G ⥤ Center (Equivariant T) where
  obj V := ⟨repObj T V, repHalfBraiding T V⟩
  map {V W} f :=
    { f := (repFunctor T).map f
      comm := fun Y => Equivariant.hom_ext (repVec_whiskerRight_hom_ext fun x => by
        change repVec C V x ▷ Y.obj ≫ repMap f ▷ Y.obj ≫ (unitMultipleFlip _ Y.obj).hom =
          repVec C V x ▷ Y.obj ≫ (unitMultipleFlip _ Y.obj).hom ≫ Y.obj ◁ repMap f
        rw [← comp_whiskerRight_assoc, repVec_comp_repMap, whiskerRight_unitMultipleFlip,
          reassoc_of% whiskerRight_unitMultipleFlip _ Y.obj x, ← whiskerLeft_comp,
          repVec_comp_repMap]) }
  map_id V := Center.ext _ _ ((repFunctor T).map_id V)
  map_comp f g := Center.ext _ _ ((repFunctor T).map_comp f g)

/-- The comparisons for tensor products commute with the half-braidings. -/
theorem repμ_comm (V W : Rep.FinDim k G) (Y : Equivariant T) :
    (repμ T V W).hom ▷ Y ≫ (((repCenter T).obj (V ⊗ W)).2.β Y).hom =
      (((repCenter T).obj V ⊗ (repCenter T).obj W).2.β Y).hom ≫ Y ◁ (repμ T V W).hom :=
  Equivariant.hom_ext (((isUnitMultiple_repVec V).tensor (isUnitMultiple_repVec W)).map_hom_ext
    (tensorRight Y.obj) fun z => by
      change tensorVec (repVec C V) (repVec C W) z ▷ Y.obj ≫ (repμIso V W).hom ▷ Y.obj ≫
          (unitMultipleFlip _ Y.obj).hom =
        tensorVec (repVec C V) (repVec C W) z ▷ Y.obj ≫ ((α_ _ _ _).hom ≫
          repObjCarrier V ◁ (unitMultipleFlip _ Y.obj).hom ≫ (α_ _ _ _).inv ≫
            (unitMultipleFlip _ Y.obj).hom ▷ repObjCarrier W ≫ (α_ _ _ _).hom) ≫
              Y.obj ◁ (repμIso V W).hom
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, MonoidalPreadditive.add_whiskerRight,
          Preadditive.add_comp, ha, hb]
      | tmul x y =>
        have h1 : tensorVec (repVec C V) (repVec C W) (x ⊗ₜ[k] y) ≫ (repμIso V W).hom =
            repVec C (V ⊗ W) (x ⊗ₜ[k] y) :=
          IsUnitMultiple.comp_compare_hom _ _ _
        have h2 := tensorHom_whiskerRight_halfBraiding
          (whiskerRight_unitMultipleFlip (isUnitMultiple_repVec (C := C) V) Y.obj x)
          (whiskerRight_unitMultipleFlip (isUnitMultiple_repVec (C := C) W) Y.obj y)
        rw [← comp_whiskerRight_assoc, h1, whiskerRight_unitMultipleFlip, ← h1, whiskerLeft_comp]
        refine Eq.trans ?_ ((congrArg (· ≫ Y.obj ◁ (repμIso V W).hom) h2.symm).trans
          (Category.assoc _ _ _))
        rw [Category.assoc, Category.assoc]
        rfl)

/-- The comparison for the unit object commutes with the half-braidings. -/
theorem repε_comm (Y : Equivariant T) :
    (repε (k := k) T).hom ▷ Y ≫ (((repCenter T).obj (𝟙_ (Rep.FinDim k G))).2.β Y).hom =
      ((𝟙_ (Center (Equivariant T))).2.β Y).hom ≫ Y ◁ (repε T).hom :=
  Equivariant.hom_ext (by
    have h1 : (repεIso (C := C) (k := k) (G := G)).hom =
        repVec C (𝟙_ (Rep.FinDim k G)) (1 : k) := by
      rw [← smul_comp_repεIso, one_smul, Category.id_comp]
    change (repεIso (C := C) (k := k) (G := G)).hom ▷ Y.obj ≫ (unitMultipleFlip _ Y.obj).hom =
      ((λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv) ≫ Y.obj ◁ (repεIso (C := C) (k := k) (G := G)).hom
    rw [h1, whiskerRight_unitMultipleFlip, Category.assoc])

/-- The comparisons of the functor to the centre. -/
def repCenterCore : (repCenter (k := k) T).CoreMonoidal where
  εIso := centerIsoMk (X := 𝟙_ _) (Y := (repCenter T).obj (𝟙_ _)) (repε T) (repε_comm T)
  μIso V W := centerIsoMk (X := (repCenter T).obj V ⊗ (repCenter T).obj W)
    (Y := (repCenter T).obj (V ⊗ W)) (repμ T V W) (repμ_comm T V W)
  μIso_hom_natural_left f W := Center.ext _ _ ((repCoreMonoidal T).μIso_hom_natural_left f W)
  μIso_hom_natural_right W f := Center.ext _ _ ((repCoreMonoidal T).μIso_hom_natural_right W f)
  associativity U V W := Center.ext _ _ ((repCoreMonoidal T).associativity U V W)
  left_unitality V := Center.ext _ _ ((repCoreMonoidal T).left_unitality V)
  right_unitality V := Center.ext _ _ ((repCoreMonoidal T).right_unitality V)

/-- The exchange of `W ⊗ 𝟙` with `V ⊗ 𝟙` is the one that comes from the flip of the vectors. -/
theorem flip_repμIso_braiding (V W : Rep.FinDim k G) :
    (unitMultipleFlip (isUnitMultiple_repVec W) (repObjCarrier (C := C) V)).hom ≫
        (repμIso V W).hom ≫ repMap (β_ V W).hom = (repμIso W V).hom :=
  repCarrier_tensor_hom_ext fun y x => by
    rw [repVec_tensor_comp_repμIso, MonoidalCategory.tensorHom_def' (repVec C W y), Category.assoc,
      reassoc_of% whiskerRight_unitMultipleFlip (isUnitMultiple_repVec (C := C) W) _ y,
      leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_naturality_assoc,
      ← unitors_inv_equal, ← MonoidalCategory.tensorHom_def_assoc,
      repVec_tensor_comp_repμIso_assoc, repVec_comp_repMap, Rep.FinDim.braiding_hom_hom_tmul]

/-- The functor to the centre is monoidal. -/
instance repCenterMonoidal : (repCenter (k := k) T).Monoidal :=
  (repCenterCore T).toMonoidal

/-- The functor to the centre is braided, for the inverse half-braidings as braiding. -/
theorem repCenter_braided (V W : Rep.FinDim k G) :
    μ (repCenter T) V W ≫ (repCenter T).map (β_ V W).hom =
      (β_ ((repCenter T).obj W) ((repCenter T).obj V)).inv ≫ μ (repCenter T) W V :=
  (Iso.eq_inv_comp _).2 (Center.ext _ _ (Equivariant.hom_ext (flip_repμIso_braiding V W)))

/-- The central functor from the finite dimensional representations to the equivariant objects,
`V ↦ V ⊗ 𝟙` with the exchange of the vectors as half-braiding. -/
def repCentralFunctor : CentralFunctor (Rep.FinDim k G) (Equivariant T) where
  toFunctor := repCenter T
  braided :=
    letI : BraidedCategory (Center (Equivariant T)) := reverseBraiding _
    { toMonoidal := repCenterMonoidal T
      braided := repCenter_braided T }

/-- The functor under the central functor is `V ↦ V ⊗ 𝟙`. -/
theorem isRepEmbeddingVia_repCentralFunctor : Equivariant.IsRepEmbeddingVia
    ((repCentralFunctor (k := k) T).toFunctor ⋙ Center.forget (Equivariant T))
    fun V => repVec C V := by
  refine ⟨fun V V' f x => (repVec_comp_repMap f x).symm, fun V X =>
    ⟨fun h h' e => (isUnitMultiple_repVec V).hom_ext fun x => LinearMap.congr_fun e x,
      fun L => ⟨(isUnitMultiple_repVec V).desc L,
        LinearMap.ext fun x => (isUnitMultiple_repVec V).fac L x⟩⟩,
    fun V g x => ?_, ?_, fun V V' x x' => ?_⟩
  · change ε (T.F g) ≫ (T.F g).map (repVec C V x) ≫ (repU T V g).hom =
      repVec C V (V.obj.ρ g x)
    rw [map_repVec_comp_repU, Functor.Monoidal.ε_η_assoc]
  · change repVec C (𝟙_ (Rep.FinDim k G)) (1 : k) = 𝟙 _ ≫ (repεIso (C := C) (k := k) (G := G)).hom
    rw [← smul_comp_repεIso (C := C) (1 : k), one_smul]
  · change repVec C (V ⊗ V') (x ⊗ₜ[k] x') =
      (λ_ (𝟙_ C)).inv ≫ (repVec C V x ⊗ₘ repVec C V' x') ≫ 𝟙 _ ≫ (repμIso V V').hom
    rw [Category.id_comp, repVec_tensor_comp_repμIso]

/-- The half-braidings exchange the vectors with the objects. -/
theorem whiskerRight_repCentralFunctor (V : Rep.FinDim k G) (x : V.obj.V) (Y : Equivariant T) :
    repVec C V x ▷ Y.obj ≫ (((repCentralFunctor T).toFunctor.obj V).2.β Y).hom.1 =
      (λ_ Y.obj).hom ≫ (ρ_ Y.obj).inv ≫ Y.obj ◁ repVec C V x :=
  whiskerRight_unitMultipleFlip _ Y.obj x

end Central

end Published5
