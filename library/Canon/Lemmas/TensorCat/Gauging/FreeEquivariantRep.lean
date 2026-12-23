/-
The representations of the group inside the free equivariant modules.
-/
import Canon.Lemmas.CategoryTheory.MonoidalOverLax
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariant
import Canon.Lemmas.TensorCat.Gauging.RegularVector

/-!
# The representations as free equivariant modules

Let `ι` be a braided linear functor from the representations of a finite group to `D` and `A` the
image of the functions on the group.  The free equivariant module on `ι V` is the multiple of the
unit module by the space `V`: the vector of `x` is the image of the invariant vector of `x`.
Thus `ι` followed by the free equivariant modules is an embedding of the representations.

## Main definitions

* `TensorCat.Gauging.freeVec`: the vectors of the free module on `ι V`.

## Main results

* `TensorCat.Gauging.isRepVec_freeEquivariant`: they make `ι` followed by the free equivariant
  modules an embedding of the representations.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct Obj

universe v₁ u₁ u

namespace TensorCat.Gauging

/-- The invariant vectors are additive. -/
theorem invariantPoint_add {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
    (V : Rep.FinDim k G) (x y : V.obj.V) :
    invariantPoint V (x + y) = invariantPoint V x + invariantPoint V y := by
  classical
  let := Fintype.ofFinite G
  refine unit_hom_ext ((invariantPoint_one _ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (· + ·) (invariantPoint_one V x) (invariantPoint_one V y)).symm
  simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  rfl

/-- The invariant vectors are homogeneous. -/
theorem invariantPoint_smul {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
    (V : Rep.FinDim k G) (a : k) (x : V.obj.V) :
    invariantPoint V (a • x) = a • invariantPoint V x := by
  classical
  let := Fintype.ofFinite G
  refine unit_hom_ext ((invariantPoint_one _ _).trans ?_)
  refine Eq.trans ?_ (congrArg (a • ·) (invariantPoint_one V x)).symm
  simp only [map_smul, TensorProduct.tmul_smul]
  exact Finset.smul_sum.symm

/-- The tensor product of two morphisms from the unit object under a lax monoidal functor. -/
theorem map_unitPair_lax {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*}
    [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal] {Y Z : C}
    (f : 𝟙_ C ⟶ Y) (g : 𝟙_ C ⟶ Z) :
    (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map f) ⊗ₘ (ε F ≫ F.map g)) ≫ Functor.LaxMonoidal.μ F Y Z =
      ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) := by
  rw [← tensorHom_comp_tensorHom_assoc, μ_natural, MonoidalCategory.tensorHom_def' (ε F),
    Category.assoc, ← leftUnitor_inv_naturality_assoc, F.map_comp,
    ← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc]

section Exchange

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]

omit [BraidedCategory C] [BraidedCategory D] in
/-- The comparisons of a monoidal functor and the inverse associator. -/
theorem μ_map_associator_inv_δ (F : C ⥤ D) [F.Monoidal] (X Y Z : C) :
    Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫ F.map (α_ X Y Z).inv ≫ δ F (X ⊗ Y) Z =
      F.obj X ◁ δ F Y Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        Functor.LaxMonoidal.μ F X Y ▷ F.obj Z := by
  rw [← cancel_epi (δ F X (Y ⊗ Z)), Functor.Monoidal.δ_μ_assoc,
    reassoc_of% Functor.OplaxMonoidal.associativity_inv (F := F) X Y Z, ← comp_whiskerRight,
    Functor.Monoidal.δ_μ, id_whiskerRight, Category.comp_id]

/-- A braided functor carries the product of two free modules to that of the images. -/
theorem map_exchange (F : C ⥤ D) [F.Braided] {A : C} (m : A ⊗ A ⟶ A) (V W : C) :
    F.map ((α_ (A ⊗ V) A W).inv ≫ ((β_ A (A ⊗ V)).inv ≫ (α_ A A V).inv ≫ m ▷ V) ▷ W ≫
        (α_ A V W).hom) ≫ δ F A (V ⊗ W) ≫ F.obj A ◁ δ F V W =
      δ F (A ⊗ V) (A ⊗ W) ≫ (δ F A V ⊗ₘ δ F A W) ≫
        (α_ (F.obj A ⊗ F.obj V) (F.obj A) (F.obj W)).inv ≫
          ((β_ (F.obj A) (F.obj A ⊗ F.obj V)).inv ≫ (α_ _ _ _).inv ≫
            (Functor.LaxMonoidal.μ F A A ≫ F.map m) ▷ F.obj V) ▷ F.obj W ≫
          (α_ _ _ _).hom := by
  have hb : ∀ X Y : C, F.map (β_ X Y).inv =
      δ F Y X ≫ (β_ (F.obj X) (F.obj Y)).inv ≫ Functor.LaxMonoidal.μ F X Y := by
    intro X Y
    rw [← cancel_epi (F.map (β_ X Y).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Functor.map_braiding]
    simp
  have inner : F.map ((β_ A (A ⊗ V)).inv ≫ (α_ A A V).inv ≫ m ▷ V) ≫ δ F A V =
      δ F (A ⊗ V) A ≫ δ F A V ▷ F.obj A ≫ (β_ (F.obj A) (F.obj A ⊗ F.obj V)).inv ≫
        (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ F A A ≫ F.map m) ▷ F.obj V := by
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, ← δ_natural_left, hb]
    simp only [Category.assoc, comp_whiskerRight]
    rw [braiding_inv_naturality_left_assoc]
    rw [reassoc_of% μ_map_associator_inv_δ F A A V]
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc,
    ← Functor.OplaxMonoidal.associativity, ← δ_natural_left_assoc, ← comp_whiskerRight_assoc,
    inner, comp_whiskerRight_assoc, ← Functor.OplaxMonoidal.associativity_inv_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc, associator_inv_naturality_left_assoc]
  simp only [comp_whiskerRight, Category.assoc]

/-- The exchange of two vectors under a braided functor. -/
theorem map_exchange_vectors (F : C ⥤ D) [F.Braided] {A : C} (m : A ⊗ A ⟶ A) {V W : C}
    (f : 𝟙_ C ⟶ A ⊗ V) (g : 𝟙_ C ⟶ A ⊗ W) :
    ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (α_ (A ⊗ V) A W).inv ≫
        ((β_ A (A ⊗ V)).inv ≫ (α_ A A V).inv ≫ m ▷ V) ▷ W ≫ (α_ A V W).hom) ≫ δ F A (V ⊗ W) =
      (λ_ (𝟙_ D)).inv ≫ ((ε F ≫ F.map f ≫ δ F A V) ⊗ₘ (ε F ≫ F.map g ≫ δ F A W)) ≫
        (α_ (F.obj A ⊗ F.obj V) (F.obj A) (F.obj W)).inv ≫
          ((β_ (F.obj A) (F.obj A ⊗ F.obj V)).inv ≫ (α_ _ _ _).inv ≫
            (Functor.LaxMonoidal.μ F A A ≫ F.map m) ▷ F.obj V) ▷ F.obj W ≫
          (α_ _ _ _).hom ≫ F.obj A ◁ Functor.LaxMonoidal.μ F V W := by
  have h1 : (ε F ≫ F.map f ≫ δ F A V) ⊗ₘ (ε F ≫ F.map g ≫ δ F A W) =
      ((ε F ≫ F.map f) ⊗ₘ (ε F ≫ F.map g)) ≫ (δ F A V ⊗ₘ δ F A W) := by
    rw [tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
  have h2 := congrArg (fun t => Functor.LaxMonoidal.μ F (A ⊗ V) (A ⊗ W) ≫ t ≫
    F.obj A ◁ Functor.LaxMonoidal.μ F V W) (map_exchange F m V W)
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.δ_μ, MonoidalCategory.whiskerLeft_id,
    Category.comp_id] at h2
  rw [h1, Category.assoc, ← h2, ← Category.assoc (λ_ (𝟙_ C)).inv, F.map_comp, Category.assoc,
    ← reassoc_of% map_unitPair_lax F f g]

omit [BraidedCategory C] [BraidedCategory D] in
/-- Acting on a vector, under a monoidal functor. -/
theorem map_smul_vector (F : C ⥤ D) [F.Monoidal] {A : C} (m : A ⊗ A ⟶ A) {V : C}
    (v : 𝟙_ C ⟶ A ⊗ V) :
    F.map ((ρ_ A).inv ≫ A ◁ v ≫ (α_ A A V).inv ≫ m ▷ V) ≫ δ F A V =
      (ρ_ (F.obj A)).inv ≫ F.obj A ◁ (ε F ≫ F.map v ≫ δ F A V) ≫ (α_ _ _ _).inv ≫
        (Functor.LaxMonoidal.μ F A A ≫ F.map m) ▷ F.obj V := by
  rw [F.map_comp, F.map_comp, F.map_comp, Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  rw [← δ_natural_left, ← μ_natural_right_assoc, reassoc_of% μ_map_associator_inv_δ F A A V]

end Exchange

section Vectors

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [IsIdempotentComplete D] (ι : Rep.FinDim k G ⥤ D) [ι.Braided]

omit [IsIdempotentComplete D] in
/-- The unit of the algebra. -/
theorem one_deEquivAlgebra :
    η[(centralFunctorOfBraided ι).regularAlgebra.X] =
      ε ι ≫ ι.map η[(Rep.FinDim.regularAlgebraMon k G).X] := by
  change (𝟙 _ ≫ 𝟙 _ ≫ ε ι) ≫ ι.map _ = _
  simp

omit [IsIdempotentComplete D] in
/-- The multiplication of the algebra. -/
theorem mul_deEquivAlgebra :
    μ[(centralFunctorOfBraided ι).regularAlgebra.X] =
      Functor.LaxMonoidal.μ ι (Rep.FinDim.regularAlgebraMon k G).X
          (Rep.FinDim.regularAlgebraMon k G).X ≫
        ι.map μ[(Rep.FinDim.regularAlgebraMon k G).X] := by
  change (𝟙 _ ≫ 𝟙 _ ≫ Functor.LaxMonoidal.μ ι _ _) ≫ ι.map _ = _
  simp

/-- The unit comparison of free modules on the generating object. -/
theorem freeUnit_freeEta :
    letI := freeModOplaxMonoidal (centralFunctorOfBraided ι)
    freeUnit (centralFunctorOfBraided ι).regularAlgebra.X (𝟙_ D) ≫
        (Functor.OplaxMonoidal.η (freeModule (centralFunctorOfBraided ι))).hom =
      ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) := by
  change freeUnit _ (𝟙_ D) ≫ _ ◁ ε (Mod.forget (D := D) _) ≫ _ ◁ 𝟙 _ ≫ _ = _
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (freeHomEquiv _ (𝟙_ D) _).apply_symm_apply _

/-- A morphism from the unit module is given by any morphism from the unit object. -/
theorem exists_unit_extend (M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X)
    (p : 𝟙_ D ⟶ M.X) :
    ∃ φ : 𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) ⟶ M,
      ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫ φ.hom = p := by
  let _ := freeModOplaxMonoidal (centralFunctorOfBraided ι)
  have : IsIso (Functor.OplaxMonoidal.η (freeModule (centralFunctorOfBraided ι))) :=
    isIso_freeModOplax_eta (T := centralFunctorOfBraided ι)
      (centralFunctorOfBraided ι).tensorCategory_spec.1
  refine ⟨inv (Functor.OplaxMonoidal.η (freeModule (centralFunctorOfBraided ι))) ≫
    (freeHomEquiv _ (𝟙_ D) M).symm p, ?_⟩
  rw [← freeUnit_freeEta]
  refine ((Category.assoc _ _ _).trans (congrArg (freeUnit _ _ ≫ ·)
    (congrArg Mod.Hom.hom (IsIso.hom_inv_id_assoc
      (Functor.OplaxMonoidal.η (freeModule (centralFunctorOfBraided ι)))
        ((freeHomEquiv _ (𝟙_ D) M).symm p)) :))).trans ?_
  exact (freeHomEquiv _ (𝟙_ D) M).apply_symm_apply p

variable [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [ι.Additive] [ι.Linear k]

/-- The value at the unit of a morphism from the unit module, a bijection. -/
def unitValue (M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :
    (𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) ⟶ M) ≃ₗ[k] (𝟙_ D ⟶ M.X) :=
  LinearEquiv.ofBijective
    ((Linear.leftComp k M.X
      (ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X))).comp
        ((Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X).mapLinearMap k))
    ⟨fun _ _ h =>
      haveI := Mod.forget_faithful (D := D) (A := (centralFunctorOfBraided ι).regularAlgebra.X)
      unit_hom_ext_of_ε (Mod.forget (D := D) _) h, exists_unit_extend ι M⟩

omit [ι.Additive] [ι.Linear k] in
/-- The value, written out. -/
theorem unitValue_apply {M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (φ : 𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) ⟶ M) :
    unitValue ι M φ =
      ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫ φ.hom :=
  rfl

/-- The image of the invariant vector, a point of the free module on `ι V`. -/
def repPoint (V : Rep.FinDim k G) :
    V.obj.V →ₗ[k] (𝟙_ D ⟶ ι.obj (Rep.FinDim.regularAlgebraMon k G).X ⊗ ι.obj V) where
  toFun x := ε ι ≫ ι.map (invariantPoint V x) ≫ δ ι (Rep.FinDim.regularAlgebraMon k G).X V
  map_add' x y := by rw [invariantPoint_add, ι.map_add, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a x := by
    rw [RingHom.id_apply, invariantPoint_smul, ι.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- The vectors of the free equivariant module on `ι V`. -/
def freeVec (V : Rep.FinDim k G) :
    V.obj.V →ₗ[k] (𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X) ⟶
      ((freeEquivariant (centralFunctorOfBraided ι)).obj (ι.obj V)).obj) :=
  (unitValue ι _).symm.toLinearMap.comp (repPoint ι V)

/-- The vectors, read at the unit. -/
theorem unitValue_freeVec (V : Rep.FinDim k G) (x : V.obj.V) :
    unitValue ι _ (freeVec ι V x) =
      ε ι ≫ ι.map (invariantPoint V x) ≫ δ ι (Rep.FinDim.regularAlgebraMon k G).X V :=
  (unitValue ι _).apply_symm_apply _

/-- The vectors are determined by the images of the invariant vectors. -/
theorem eps_freeVec (V : Rep.FinDim k G) (x : V.obj.V) :
    ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫ (freeVec ι V x).hom =
      ε ι ≫ ι.map (invariantPoint V x) ≫ δ ι (Rep.FinDim.regularAlgebraMon k G).X V :=
  unitValue_freeVec ι V x

/-- The vectors are natural. -/
theorem freeVec_natural {V W : Rep.FinDim k G} (f : V ⟶ W) (x : V.obj.V) :
    freeVec ι W (f.hom.hom x) =
      freeVec ι V x ≫ (freeModule (centralFunctorOfBraided ι)).map (ι.map f) := by
  classical
  let := Fintype.ofFinite G
  refine (unitValue ι _).injective (Eq.trans ?_ (Category.assoc _ _ _))
  refine (eps_freeVec ι W _).trans (Eq.trans ?_ (congrArg (· ≫ _) (eps_freeVec ι V x)).symm)
  rw [invariantPoint_natural, ι.map_comp]
  change _ = (ε ι ≫ ι.map (invariantPoint V x) ≫ δ ι _ V) ≫ ι.obj _ ◁ ι.map f
  simp only [Category.assoc, δ_natural_right]

/-- The vectors are equivariant. -/
theorem freeVec_equivariant (V : Rep.FinDim k G) (g : G) (x : V.obj.V) :
    ε ((centralFunctorOfBraided ι).deEquivAction.F g) ≫
        ((centralFunctorOfBraided ι).deEquivAction.F g).map (freeVec ι V x) ≫
          (freeTranslate (centralFunctorOfBraided ι) g (ι.obj V)).hom =
      freeVec ι V (V.obj.ρ g x) := by
  classical
  let := Fintype.ofFinite G
  refine (unitValue ι _).injective ?_
  have h1 : ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫
        (ε ((centralFunctorOfBraided ι).deEquivAction.F g)).hom =
      ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) :=
    ((centralFunctorOfBraided ι).tensorCategory_spec.2.1 g).1
  change ε (Mod.forget (D := D) _) ≫
      (ε ((centralFunctorOfBraided ι).deEquivAction.F g)).hom ≫
        (freeVec ι V x).hom ≫ (freeTranslateHom (centralFunctorOfBraided ι) g (ι.obj V)).hom = _
  refine ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫
    ((freeVec ι V x).hom ≫ (freeTranslateHom (centralFunctorOfBraided ι) g (ι.obj V)).hom))
      h1)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg
    (· ≫ (freeTranslateHom (centralFunctorOfBraided ι) g (ι.obj V)).hom)
      (eps_freeVec ι V x))).trans ?_
  refine Eq.trans ?_ (eps_freeVec ι V (V.obj.ρ g x)).symm
  change (ε ι ≫ ι.map (invariantPoint V x) ≫ δ ι _ V) ≫
      ι.map (Rep.FinDim.regularAlgebraTranslation k G g⁻¹⁻¹).hom ▷ ι.obj V = _
  rw [inv_inv, ← invariantPoint_translation, ι.map_comp]
  simp only [Category.assoc, δ_natural_left]

variable [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X]

omit [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [ι.Additive]
  [ι.Linear k] in
/-- The unit of the free equivariant modules, read at the unit. -/
theorem eps_freeEquivariant_unit :
    letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
      (centralFunctorOfBraided_regularBraiding ι)
    ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫
        (ε (freeEquivariant (centralFunctorOfBraided ι))).1.hom =
      freeUnit (centralFunctorOfBraided ι).regularAlgebra.X (𝟙_ D) := by
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι)
    (centralFunctorOfBraided_regularBraiding ι)
  have h := congrArg (fun t => t.1.hom)
    (Functor.Monoidal.η_ε (freeEquivariant (centralFunctorOfBraided ι)))
  refine (congrArg (fun t => t ≫ (ε (freeEquivariant (centralFunctorOfBraided ι))).1.hom)
    (freeUnit_freeEta ι).symm).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (freeUnit _ _ ≫ ·) h).trans (Category.comp_id _)

/-- The vector of one is the unit of the composite. -/
theorem freeVec_unit :
    letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
      (centralFunctorOfBraided_regularBraiding ι)
    freeVec ι (𝟙_ (Rep.FinDim k G)) (1 : k) =
      (ε (ι ⋙ freeEquivariant (centralFunctorOfBraided ι))).1 := by
  classical
  let := Fintype.ofFinite G
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι)
    (centralFunctorOfBraided_regularBraiding ι)
  refine (unitValue ι _).injective ((eps_freeVec ι _ _).trans ?_)
  rw [invariantPoint_unit]
  refine Eq.trans ?_ ((congrArg (fun t => t ≫ ((freeModule (centralFunctorOfBraided ι)).map
    (ε ι)).hom) (eps_freeEquivariant_unit ι)).symm.trans (Category.assoc _ _ _))
  change _ = ((λ_ (𝟙_ D)).inv ≫ η[(centralFunctorOfBraided ι).regularAlgebra.X] ▷ 𝟙_ D) ≫
    ι.obj (Rep.FinDim.regularAlgebraMon k G).X ◁ ε ι
  rw [one_deEquivAlgebra, ι.map_comp]
  rw [Functor.Monoidal.map_rightUnitor_inv, MonoidalCategory.unitors_inv_equal]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id,
    rightUnitor_inv_naturality_assoc]
  erw [comp_whiskerRight]
  exact (congrArg ((ρ_ (𝟙_ D)).inv ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

omit [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [ι.Additive]
  [ι.Linear k] [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X] in
/-- The tensor product of two morphisms from the unit module, read at the unit. -/
theorem eps_unit_tensorHom {M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (f : 𝟙_ _ ⟶ M) (g : 𝟙_ _ ⟶ N) :
    ε (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) ≫
        ((λ_ (𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X))).inv ≫ (f ⊗ₘ g)).hom =
      (λ_ (𝟙_ D)).inv ≫
        ((ε (Mod.forget (D := D) _) ≫ f.hom) ⊗ₘ (ε (Mod.forget (D := D) _) ≫ g.hom)) ≫
          proj (centralFunctorOfBraided ι) M N :=
  (map_unitPair_lax (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X) f g).symm

omit [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [ι.Additive]
  [ι.Linear k] in
/-- The product of free equivariant modules, read through the projection. -/
theorem proj_freeMu (X Y : D) :
    letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
      (centralFunctorOfBraided_regularBraiding ι)
    proj (centralFunctorOfBraided ι) ((freeModule (centralFunctorOfBraided ι)).obj X)
        ((freeModule (centralFunctorOfBraided ι)).obj Y) ≫
        (Functor.LaxMonoidal.μ (freeEquivariant (centralFunctorOfBraided ι)) X Y).1.hom =
      nu (centralFunctorOfBraided ι) ((freeModule (centralFunctorOfBraided ι)).obj X) Y ≫
        (α_ (centralFunctorOfBraided ι).regularAlgebra.X X Y).hom := by
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι)
    (centralFunctorOfBraided_regularBraiding ι)
  have h := (centralFunctorOfBraided ι).tensorCategory_spec.1
  have hd : (Functor.LaxMonoidal.μ (freeEquivariant (centralFunctorOfBraided ι)) X Y).1.hom ≫
      (freeDelta (centralFunctorOfBraided ι) X Y).hom = 𝟙 _ := by
    have e := congrArg (fun t => t.1.hom)
      (Functor.Monoidal.μ_δ (freeEquivariant (centralFunctorOfBraided ι)) X Y)
    rw [← freeModOplax_delta]
    exact e
  have := isIso_freeDelta (centralFunctorOfBraided_regularBraiding ι) h X Y
  have : IsIso (freeDelta (centralFunctorOfBraided ι) X Y).hom :=
    inferInstanceAs (IsIso ((Mod.forget (D := D) _).map (freeDelta _ X Y)))
  refine (cancel_mono (freeDelta (centralFunctorOfBraided ι) X Y).hom).1 ?_
  refine (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) hd).trans (Category.comp_id _)).trans ?_)
  erw [freeDelta_hom h, Category.assoc, Iso.hom_inv_id_assoc]
  exact (nu_freeUnit_proj (centralFunctorOfBraided_regularBraiding ι) h _ Y).symm

/-- The vector of a tensor product is the product of the vectors. -/
theorem freeVec_tensor (V W : Rep.FinDim k G) (x : V.obj.V) (y : W.obj.V) :
    letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
      (centralFunctorOfBraided_regularBraiding ι)
    freeVec ι (V ⊗ W) (x ⊗ₜ[k] y) =
      (λ_ (𝟙_ (Mod D (centralFunctorOfBraided ι).regularAlgebra.X))).inv ≫
        (freeVec ι V x ⊗ₘ freeVec ι W y) ≫
          (Functor.LaxMonoidal.μ (ι ⋙ freeEquivariant (centralFunctorOfBraided ι)) V W).1 := by
  classical
  let := Fintype.ofFinite G
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι)
    (centralFunctorOfBraided_regularBraiding ι)
  refine (unitValue ι _).injective ((eps_freeVec ι _ _).trans ?_)
  refine Eq.trans ?_ (((congrArg (fun t : _ ⟶ _ => ε (Mod.forget (D := D) _) ≫ t)
    (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans (congrArg
      (fun t => t ≫ (Functor.LaxMonoidal.μ (freeEquivariant (centralFunctorOfBraided ι))
          (ι.obj V) (ι.obj W)).1.hom ≫
            ι.obj (Rep.FinDim.regularAlgebraMon k G).X ◁ Functor.LaxMonoidal.μ ι V W)
        ((eps_unit_tensorHom ι (freeVec ι V x) (freeVec ι W y)).trans (congrArg₂
          (fun a b => (λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ proj (centralFunctorOfBraided ι) _ _)
            (eps_freeVec ι V x) (eps_freeVec ι W y))))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((λ_ (𝟙_ D)).inv ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫
        ι.obj (Rep.FinDim.regularAlgebraMon k G).X ◁ Functor.LaxMonoidal.μ ι V W)
          (proj_freeMu ι (ι.obj V) (ι.obj W))).trans (Category.assoc _ _ _))))))).symm
  have hn : nu (centralFunctorOfBraided ι)
        ((freeModule (centralFunctorOfBraided ι)).obj (ι.obj V)) (ι.obj W) =
      (α_ (ι.obj (Rep.FinDim.regularAlgebraMon k G).X ⊗ ι.obj V) _ (ι.obj W)).inv ≫
        ((β_ (ι.obj (Rep.FinDim.regularAlgebraMon k G).X)
          (ι.obj (Rep.FinDim.regularAlgebraMon k G).X ⊗ ι.obj V)).inv ≫ (α_ _ _ _).inv ≫
            (Functor.LaxMonoidal.μ ι (Rep.FinDim.regularAlgebraMon k G).X
              (Rep.FinDim.regularAlgebraMon k G).X ≫
                ι.map μ[(Rep.FinDim.regularAlgebraMon k G).X]) ▷ ι.obj V) ▷ ι.obj W := by
    unfold nu
    rw [regularRightAction_eq (centralFunctorOfBraided_regularBraiding ι),
      ← mul_deEquivAlgebra]
    rfl
  rw [hn]
  refine (congrArg (fun t => ε ι ≫ ι.map t ≫ δ ι _ _) (invariantPoint_tensor V W x y)).trans
    ((map_exchange_vectors ι μ[(Rep.FinDim.regularAlgebraMon k G).X]
      (invariantPoint V x) (invariantPoint W y)).trans ?_)
  exact congrArg (fun t => (λ_ (𝟙_ D)).inv ≫ _ ≫ t) (Category.assoc _ _ _).symm

omit [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [ι.Additive]
  [ι.Linear k] [IsIdempotentComplete D]
  [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X] in
/-- A coordinate followed by the action on a vector, in `D`. -/
theorem map_coord_vec (V : Rep.FinDim k G) (c : V ⟶ (Rep.FinDim.regularAlgebraMon k G).X)
    (v : 𝟙_ (Rep.FinDim k G) ⟶ (Rep.FinDim.regularAlgebraMon k G).X ⊗ V) :
    ι.map c ≫ (ρ_ _).inv ≫
        (centralFunctorOfBraided ι).regularAlgebra.X ◁ (ε ι ≫ ι.map v ≫ δ ι _ V) ≫
          ModObj.smul (M := (centralFunctorOfBraided ι).regularAlgebra.X)
            (X := ((freeModule (centralFunctorOfBraided ι)).obj (ι.obj V)).X) =
      ι.map (c ≫ (ρ_ _).inv ≫ (Rep.FinDim.regularAlgebraMon k G).X ◁ v ≫ (α_ _ _ _).inv ≫
        μ[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V) ≫ δ ι _ V := by
  change _ ≫ _ ≫ _ ≫ (α_ _ _ _).inv ≫ μ[(centralFunctorOfBraided ι).regularAlgebra.X] ▷ ι.obj V = _
  rw [mul_deEquivAlgebra, ι.map_comp c, Category.assoc, map_smul_vector]
  rfl

omit [IsIdempotentComplete D] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] [BraidedCategory D] in
/-- A morphism out of the regular module is fixed by its value at the unit. -/
theorem regular_hom_eq {A : D} [MonObj A] {M : Mod D A} (φ : Mod.regular A ⟶ M) :
    φ.hom = (ρ_ A).inv ≫ A ◁ (η[A] ≫ φ.hom) ≫ ModObj.smul (M := A) (X := M.X) := by
  have h : μ[A] ≫ φ.hom = A ◁ φ.hom ≫ ModObj.smul (M := A) (X := M.X) :=
    IsModHom.smul_hom (A := A) (f := φ.hom)
  erw [MonoidalCategory.whiskerLeft_comp_assoc, ← h, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

omit [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X] in
/-- The free module on `ι V` is the multiple of the unit module by the vectors. -/
theorem isUnitMultiple_freeVec (V : Rep.FinDim k G) : IsUnitMultiple (freeVec ι V) := by
  classical
  let := Fintype.ofFinite G
  have : Module.Finite k V.obj.V := V.property
  obtain ⟨u, hu⟩ := (centralFunctorOfBraided ι).tensorCategory_spec.1.1
  let b := Module.finBasis k V.obj.V
  have : ((centralFunctorOfBraided ι).toFunctor ⋙ Center.forget D).Additive :=
    ⟨fun {_ _ _ _} => ι.map_add⟩
  refine ⟨_, b, fun j => (freeHomEquiv _ (ι.obj V) _).symm
    (ι.map (regularCoord V (b.coord j)) ≫ u.hom.hom), fun i j => ?_, ?_⟩
  · refine (unitValue ι _).injective ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ ((freeHomEquiv _ (ι.obj V) _).symm
      (ι.map (regularCoord V (b.coord j)) ≫ u.hom.hom)).hom) (eps_freeVec ι V (b i))).trans ?_
    have hs : μ[(centralFunctorOfBraided ι).regularAlgebra.X] ≫ u.hom.hom =
        (centralFunctorOfBraided ι).regularAlgebra.X ◁ u.hom.hom ≫
          ModObj.smul (M := (centralFunctorOfBraided ι).regularAlgebra.X) (X := (𝟙_ (Mod D _)).X) :=
      IsModHom.smul_hom (A := (centralFunctorOfBraided ι).regularAlgebra.X) (f := u.hom.hom)
    have h1 : (ε ι ≫ ι.map (invariantPoint V (b i)) ≫ δ ι _ V) ≫
        ι.obj (Rep.FinDim.regularAlgebraMon k G).X ◁ ι.map (regularCoord V (b.coord j)) ≫
          μ[(centralFunctorOfBraided ι).regularAlgebra.X] =
        b.coord j (b i) • η[(centralFunctorOfBraided ι).regularAlgebra.X] := by
      have h0 : (ε ι ≫ ι.map (invariantPoint V (b i)) ≫ δ ι _ V) ≫
          ι.obj (Rep.FinDim.regularAlgebraMon k G).X ◁ ι.map (regularCoord V (b.coord j)) ≫
            Functor.LaxMonoidal.μ ι _ _ ≫ ι.map μ[(Rep.FinDim.regularAlgebraMon k G).X] =
          b.coord j (b i) • (ε ι ≫ ι.map η[(Rep.FinDim.regularAlgebraMon k G).X]) := by
        rw [Category.assoc, Category.assoc, δ_natural_right_assoc, Functor.Monoidal.δ_μ_assoc,
          ← ι.map_comp, ← ι.map_comp, invariantPoint_coord, ι.map_smul, Linear.comp_smul]
      exact (congrArg (fun m => _ ≫ _ ≫ m) (mul_deEquivAlgebra ι)).trans
        (h0.trans (congrArg (_ • ·) (one_deEquivAlgebra ι).symm))
    refine Eq.trans ?_ ((congrArg (· ≫ u.hom.hom) h1).trans ?_)
    · rw [freeHomEquiv_symm_hom]
      erw [MonoidalCategory.whiskerLeft_comp_assoc, ← hs]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)) |>.symm
    · refine (Linear.smul_comp _ _ _ _ _ _).trans
        ((congrArg (b.coord j (b i) • ·) hu.symm).trans ?_)
      rw [unitValue_apply]
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs with hij
      · exact (one_smul k _).trans (Category.comp_id _).symm
      · exact (zero_smul k _).trans Limits.comp_zero.symm
  · refine free_hom_ext _ ?_
    have h2 : ∀ j, freeUnit (centralFunctorOfBraided ι).regularAlgebra.X (ι.obj V) ≫
        ((freeHomEquiv _ (ι.obj V) _).symm (ι.map (regularCoord V (b.coord j)) ≫ u.hom.hom) ≫
          freeVec ι V (b j)).hom =
        ι.map (regularCoord V (b.coord j) ≫ (ρ_ _).inv ≫
          (Rep.FinDim.regularAlgebraMon k G).X ◁ invariantPoint V (b j) ≫ (α_ _ _ _).inv ≫
            μ[(Rep.FinDim.regularAlgebraMon k G).X] ▷ V) ≫
          δ ι (Rep.FinDim.regularAlgebraMon k G).X V := by
      intro j
      have h3 := regular_hom_eq (u.hom ≫ freeVec ι V (b j))
      have h4 : η[(centralFunctorOfBraided ι).regularAlgebra.X] ≫
          (u.hom ≫ freeVec ι V (b j)).hom =
            ε ι ≫ ι.map (invariantPoint V (b j)) ≫ δ ι _ V := by
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (· ≫ (freeVec ι V (b j)).hom) hu.symm).trans (eps_freeVec ι V (b j))
      rw [h4] at h3
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (freeVec ι V (b j)).hom)
        ((freeHomEquiv _ (ι.obj V) _).apply_symm_apply
          (ι.map (regularCoord V (b.coord j)) ≫ u.hom.hom))).trans
            ((Category.assoc _ _ _).trans (congrArg (ι.map (regularCoord V (b.coord j)) ≫ ·)
              h3)))).trans ?_
      exact map_coord_vec ι V (regularCoord V (b.coord j)) (invariantPoint V (b j))
    have h5 := congrArg (fun t => t ≫ δ ι (Rep.FinDim.regularAlgebraMon k G).X V)
      (congrArg ι.map (sum_coord_invariantPoint V b))
    simp only [Functor.map_sum, Preadditive.sum_comp] at h5
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (congrArg (freeUnit _ _ ≫ ·) ((Mod.forget (D := D) _).map_sum _ _)).trans ?_
    refine (Preadditive.comp_sum _ _ _).trans ?_
    refine ((Finset.sum_congr rfl fun j _ => h2 j).trans h5).trans ?_
    rw [ι.map_comp, Category.assoc, ← δ_natural_left, Functor.Monoidal.map_leftUnitor_inv]
    change _ = (λ_ _).inv ≫ η[(centralFunctorOfBraided ι).regularAlgebra.X] ▷ ι.obj V
    rw [one_deEquivAlgebra]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact congrArg ((λ_ _).inv ≫ ·) (comp_whiskerRight _ _ _).symm

/-- **The representations inside the free equivariant modules.**  The vectors make `ι` followed
by the free equivariant modules an embedding of the representations. -/
theorem isRepVec_freeEquivariant :
    letI := freeEquivariantMonoidal (centralFunctorOfBraided ι)
      (centralFunctorOfBraided_regularBraiding ι)
    Equivariant.IsRepEmbeddingVia (ι ⋙ freeEquivariant (centralFunctorOfBraided ι)) (freeVec ι) := by
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι)
    (centralFunctorOfBraided_regularBraiding ι)
  refine ⟨fun V W f x => freeVec_natural ι f x, fun V M => ?_,
    fun V g x => freeVec_equivariant ι V g x, freeVec_unit ι,
    fun V W x y => freeVec_tensor ι V W x y⟩
  exact ⟨fun f f' h => (isUnitMultiple_freeVec ι V).hom_ext fun x => LinearMap.congr_fun h x,
    fun L => ⟨(isUnitMultiple_freeVec ι V).desc L,
      LinearMap.ext fun x => (isUnitMultiple_freeVec ι V).fac L x⟩⟩

end Vectors

end TensorCat.Gauging
