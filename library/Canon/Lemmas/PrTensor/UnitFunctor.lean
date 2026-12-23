/-
The unit functor from vector spaces to a cocomplete linear monoidal category, and the
resulting action of vector spaces on a braided tensor category.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.ProdBraided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Vector spaces act on every tensor category

Let `A` be a `k`-linear monoidal category with small coproducts whose tensor product is
bilinear. The functor `x ↦ Hom(𝟙, x)` from `A` to vector spaces is lax monoidal and has a
left adjoint, the unit functor `V ↦ V ⊗ 𝟙`, a coproduct of copies of the unit object
indexed by a basis of `V`. When the tensor product of `A` preserves small colimits in the
first variable, the unit functor is monoidal. For a braided `A` it is then braided and its
values have trivial double braiding with every object, so that `(V, x) ↦ (V ⊗ 𝟙) ⊗ x` is a
monoidal functor of two variables that is braided for the componentwise braiding. In a tensor
category in the presentable setting it is cocontinuous and linear in each variable, and it
restricts to the identity at `V = k`.

* `PrTensorLemmas.homUnit`, `PrTensorLemmas.unitFunctor`, `PrTensorLemmas.unitAdjunction`.
* `PrTensorLemmas.unitFunctorMonoidal`, `PrTensorLemmas.unitFunctorBraided`.
* `PrTensorLemmas.braidedOfMonoidal`, `PrTensorLemmas.braiding_comp_braiding_of_monoidal`: a
  monoidal functor from vector spaces to a braided category that preserves small colimits is
  braided, and the double braiding of each of its values with any object is the identity.
* `PrTensorLemmas.exists_unitTensor`: the functor `(V, x) ↦ (V ⊗ 𝟙) ⊗ x` with its properties.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

variable (k : Type u) [Field k] (A : Type (u + 1)) [Category.{u} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A]

/-- The functor `x ↦ Hom(𝟙, x)` from a linear monoidal category to vector spaces. -/
noncomputable abbrev homUnit : A ⥤ ModuleCat.{u} k where
  obj x := ModuleCat.of k (𝟙_ A ⟶ x)
  map f := ModuleCat.ofHom (Linear.rightComp k _ f)

instance : (homUnit k A).Additive where
  map_add := by
    intro x y f g
    ext a
    exact Preadditive.comp_add _ _ _ a f g

instance : (homUnit k A).Linear k where
  map_smul := by
    intro x y f c
    ext a
    exact Linear.comp_smul _ _ _ a c f

section Lax

variable [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The bilinear map `(f, g) ↦ λ⁻¹ ≫ (f ⊗ g)` on morphisms out of the unit object. -/
noncomputable def homUnitMul (x y : A) :
    (𝟙_ A ⟶ x) →ₗ[k] (𝟙_ A ⟶ y) →ₗ[k] (𝟙_ A ⟶ x ⊗ y) :=
  LinearMap.mk₂ k (fun f g => (λ_ (𝟙_ A)).inv ≫ (f ⊗ₘ g))
    (fun f f' g => by rw [MonoidalPreadditive.add_tensor, Preadditive.comp_add])
    (fun c f g => by
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        ← tensorHom_def])
    (fun f g g' => by rw [MonoidalPreadditive.tensor_add, Preadditive.comp_add])
    (fun c f g => by
      rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
        ← tensorHom_def])

/-- The functor `Hom(𝟙, -)` is lax monoidal: the unit is `c ↦ c • 𝟙` and the tensorator is
`f ⊗ g ↦ λ⁻¹ ≫ (f ⊗ g)`. -/
@[instance_reducible]
noncomputable def homUnitLaxMonoidal : (homUnit k A).LaxMonoidal :=
  Functor.LaxMonoidal.ofTensorHom
    (ε := ModuleCat.ofHom (LinearMap.toSpanSingleton k (𝟙_ A ⟶ 𝟙_ A) (𝟙 _)))
    (μ := fun x y => ModuleCat.ofHom (TensorProduct.lift (homUnitMul k A x y)))
    (μ_natural := fun f g => by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      change (λ_ (𝟙_ A)).inv ≫ ((a ≫ f) ⊗ₘ (b ≫ g)) = ((λ_ (𝟙_ A)).inv ≫ (a ⊗ₘ b)) ≫ (f ⊗ₘ g)
      rw [Category.assoc, tensorHom_comp_tensorHom])
    (associativity := fun x y z => by
      apply ModuleCat.MonoidalCategory.tensor_ext₃'
      intro f g h
      change ((λ_ (𝟙_ A)).inv ≫ (((λ_ (𝟙_ A)).inv ≫ (f ⊗ₘ g)) ⊗ₘ h)) ≫ (α_ x y z).hom =
        (λ_ (𝟙_ A)).inv ≫ (f ⊗ₘ ((λ_ (𝟙_ A)).inv ≫ (g ⊗ₘ h)))
      simp only [Category.assoc, Iso.cancel_iso_inv_left]
      conv_lhs =>
        rw [← Category.id_comp h, ← tensorHom_comp_tensorHom, Category.assoc,
          associator_naturality, ← Category.assoc, unitors_inv_equal, tensorHom_id,
          triangle_assoc_comp_right_inv]
      conv_rhs => rw [← Category.id_comp f, ← tensorHom_comp_tensorHom]
      simp)
    (left_unitality := fun x => by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro c f
      change c • f = ((λ_ (𝟙_ A)).inv ≫ ((c • 𝟙 (𝟙_ A)) ⊗ₘ f)) ≫ (λ_ x).hom
      rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        Linear.smul_comp]
      simp)
    (right_unitality := fun x => by
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro f c
      change c • f = ((λ_ (𝟙_ A)).inv ≫ (f ⊗ₘ (c • 𝟙 (𝟙_ A)))) ≫ (ρ_ x).hom
      rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
        Linear.smul_comp]
      simp [unitors_inv_equal])

end Lax

section UnitFunctor

variable [HasCoproducts.{u} A]

/-- The coproduct of copies of the unit object indexed by a basis of `V`. -/
noncomputable def unitObj (V : ModuleCat.{u} k) : A :=
  ∐ fun _ : Module.Free.ChooseBasisIndex k V => 𝟙_ A

/-- The inclusion of the summand of `unitObj V` at a basis vector. -/
noncomputable def unitObjι (V : ModuleCat.{u} k) (i : Module.Free.ChooseBasisIndex k V) :
    𝟙_ A ⟶ unitObj k A V :=
  Sigma.ι (fun _ : Module.Free.ChooseBasisIndex k V => 𝟙_ A) i

/-- Morphisms out of `unitObj V` are the linear maps from `V` to `Hom(𝟙, x)`. -/
noncomputable def unitObjHomEquiv (V : ModuleCat.{u} k) (x : A) :
    (unitObj k A V ⟶ x) ≃ (V ⟶ (homUnit k A).obj x) where
  toFun g := ModuleCat.ofHom
    ((Module.Free.chooseBasis k V).constr k fun i => unitObjι k A V i ≫ g)
  invFun h := Sigma.desc fun i => h.hom (Module.Free.chooseBasis k V i)
  left_inv g := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc]
    exact (Module.Free.chooseBasis k V).constr_basis k _ i
  right_inv h := by
    ext : 1
    apply (Module.Free.chooseBasis k V).ext
    intro i
    refine ((Module.Free.chooseBasis k V).constr_basis k _ i).trans ?_
    exact Sigma.ι_desc _ i

/-- The linear map attached to a morphism out of `unitObj V` sends a basis vector to the
restriction of the morphism to the corresponding summand. -/
theorem unitObjHomEquiv_apply (V : ModuleCat.{u} k) (x : A) (g : unitObj k A V ⟶ x)
    (i : Module.Free.ChooseBasisIndex k V) :
    (unitObjHomEquiv k A V x g).hom (Module.Free.chooseBasis k V i) = unitObjι k A V i ≫ g :=
  (Module.Free.chooseBasis k V).constr_basis k _ i

/-- The bijection `unitObjHomEquiv` is natural in the target. -/
theorem unitObjHomEquiv_comp (V : ModuleCat.{u} k) (x y : A) (g : x ⟶ y)
    (h : unitObj k A V ⟶ x) :
    unitObjHomEquiv k A V y (h ≫ g) = unitObjHomEquiv k A V x h ≫ (homUnit k A).map g := by
  ext : 1
  apply (Module.Free.chooseBasis k V).ext
  intro i
  rw [unitObjHomEquiv_apply, ModuleCat.hom_comp, LinearMap.comp_apply, unitObjHomEquiv_apply,
    ← Category.assoc]
  rfl

/-- The unit functor `V ↦ V ⊗ 𝟙` from vector spaces to a linear monoidal category with
coproducts: the left adjoint of `Hom(𝟙, -)`. -/
noncomputable def unitFunctor : ModuleCat.{u} k ⥤ A :=
  Adjunction.leftAdjointOfEquiv (G := homUnit k A) (unitObjHomEquiv k A)
    (unitObjHomEquiv_comp k A)

/-- The unit functor is left adjoint to `Hom(𝟙, -)`. -/
noncomputable def unitAdjunction : unitFunctor k A ⊣ homUnit k A :=
  Adjunction.adjunctionOfEquivLeft (unitObjHomEquiv k A) (unitObjHomEquiv_comp k A)

instance : (unitFunctor k A).Additive :=
  (unitAdjunction k A).left_adjoint_additive

instance : (unitFunctor k A).Linear k where
  map_smul := by
    intro V W f c
    apply ((unitAdjunction k A).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      (unitAdjunction k A).unit_naturality, (homUnit k A).map_smul, Linear.comp_smul,
      (unitAdjunction k A).unit_naturality, Linear.smul_comp]

instance : PreservesColimitsOfSize.{u, u} (unitFunctor k A) :=
  (unitAdjunction k A).leftAdjoint_preservesColimits

/-- The morphism `𝟙 ⟶ V ⊗ 𝟙` attached to a vector of `V`. -/
noncomputable def unitVec (V : ModuleCat.{u} k) (v : V) : 𝟙_ A ⟶ (unitFunctor k A).obj V :=
  ((unitAdjunction k A).unit.app V).hom v

/-- The morphisms attached to the vectors of `V` are jointly epimorphic. -/
theorem unitVec_comp_injective (V : ModuleCat.{u} k) {x : A}
    {g g' : (unitFunctor k A).obj V ⟶ x}
    (h : ∀ v : V, unitVec k A V v ≫ g = unitVec k A V v ≫ g') : g = g' := by
  apply ((unitAdjunction k A).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext v
  exact h v

end UnitFunctor

omit [MonoidalCategory A] in
/-- A natural transformation between linear functors on vector spaces that preserve
coproducts is an isomorphism as soon as its component at `k` is. -/
theorem isIso_of_isIso_app_unit (G G' : ModuleCat.{u} k ⥤ A) [G.Additive] [G.Linear k]
    [G'.Additive] [G'.Linear k] [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G'] (α : G ⟶ G')
    [IsIso (α.app (ModuleCat.of k k))] : IsIso α := by
  obtain ⟨β, hβ⟩ := exists_natTrans_app_unit G' G (inv (α.app (ModuleCat.of k k)))
  exact ⟨⟨β, natTrans_ext_of_app_unit (by simp [hβ]), natTrans_ext_of_app_unit (by simp [hβ])⟩⟩

section Monoidal

open Functor.OplaxMonoidal Functor.LaxMonoidal

variable [HasCoproducts.{u} A] [MonoidalPreadditive A] [MonoidalLinear k A]

attribute [local instance] homUnitLaxMonoidal

/-- The unit functor is oplax monoidal, as the left adjoint of a lax monoidal functor. -/
@[instance_reducible]
noncomputable def unitFunctorOplaxMonoidal : (unitFunctor k A).OplaxMonoidal :=
  (unitAdjunction k A).leftAdjointOplaxMonoidal

attribute [local instance] unitFunctorOplaxMonoidal

/-- The morphism `𝟙 ⟶ k ⊗ 𝟙` attached to `1` is a section of the counit. -/
theorem unitVec_one_comp_η :
    unitVec k A (ModuleCat.of k k) (1 : k) ≫ η (unitFunctor k A) = 𝟙 (𝟙_ A) := by
  have h : (unitAdjunction k A).homEquiv _ _ (η (unitFunctor k A)) = ε (homUnit k A) := by
    rw [Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit] at h
  have h1 := congrArg (fun φ : ModuleCat.of k k ⟶ (homUnit k A).obj (𝟙_ A) => φ.hom (1 : k)) h
  refine h1.trans ?_
  change (1 : k) • 𝟙 (𝟙_ A) = 𝟙 (𝟙_ A)
  rw [one_smul]

/-- The morphism `𝟙 ⟶ k ⊗ 𝟙` attached to `1` is a retraction of the counit. -/
theorem η_comp_unitVec_one :
    η (unitFunctor k A) ≫ unitVec k A (ModuleCat.of k k) (1 : k) = 𝟙 _ := by
  apply unitVec_comp_injective k A (ModuleCat.of k k)
  intro v
  have hv : unitVec k A (ModuleCat.of k k) v = v • unitVec k A (ModuleCat.of k k) (1 : k) := by
    change ((unitAdjunction k A).unit.app (ModuleCat.of k k)).hom v =
      v • ((unitAdjunction k A).unit.app (ModuleCat.of k k)).hom (1 : k)
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hv, Linear.smul_comp, Linear.smul_comp]
  congr 1
  exact ((reassoc_of% (unitVec_one_comp_η k A)) _).trans (Category.comp_id _).symm

/-- The counit `k ⊗ 𝟙 ⟶ 𝟙` of the unit functor is an isomorphism. -/
theorem isIso_η_unitFunctor : IsIso (η (unitFunctor k A)) :=
  ⟨⟨unitVec k A (ModuleCat.of k k) (1 : k), η_comp_unitVec_one k A, unitVec_one_comp_η k A⟩⟩

variable [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)]

/-- The comparison `(V ⊗ W) ⊗ 𝟙 ⟶ (V ⊗ 𝟙) ⊗ (W ⊗ 𝟙)` of the unit functor is an
isomorphism, when the tensor product preserves small colimits in the first variable. -/
theorem isIso_δ_unitFunctor (V W : ModuleCat.{u} k) : IsIso (δ (unitFunctor k A) V W) := by
  have := isIso_η_unitFunctor k A
  let F₁ : ModuleCat.{u} k ⥤ A := tensorRight W ⋙ unitFunctor k A
  let F₂ : ModuleCat.{u} k ⥤ A := unitFunctor k A ⋙ tensorRight ((unitFunctor k A).obj W)
  let α : F₁ ⟶ F₂ :=
    { app := fun V => δ (unitFunctor k A) V W
      naturality := fun V V' f => (δ_natural_left (unitFunctor k A) f W).symm }
  have hW : PreservesColimitsOfSize.{u, u} (tensorRight W) :=
    (PrTensor.isPrTensor_moduleCat k).preservesColimits_tensorRight W
  have h2 : δ (unitFunctor k A) (𝟙_ _) W = (unitFunctor k A).map (λ_ W).hom ≫
      (λ_ _).inv ≫ inv (η (unitFunctor k A) ▷ _) := by
    rw [oplax_left_unitality (unitFunctor k A) W]
    simp
  have : IsIso (α.app (ModuleCat.of k k)) := by
    change IsIso (δ (unitFunctor k A) (𝟙_ _) W)
    rw [h2]
    infer_instance
  have := isIso_of_isIso_app_unit k A F₁ F₂ α
  exact NatIso.isIso_app_of_isIso α V

/-- The unit functor is monoidal, when the tensor product preserves small colimits in the
first variable. -/
noncomputable instance unitFunctorMonoidal : (unitFunctor k A).Monoidal :=
  have := isIso_η_unitFunctor k A
  have := isIso_δ_unitFunctor k A
  Functor.Monoidal.ofOplaxMonoidal _

end Monoidal

section Braided

open Functor.OplaxMonoidal Functor.LaxMonoidal

variable {k A}
variable [BraidedCategory A] [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)]
  (F : ModuleCat.{u} k ⥤ A) [F.Monoidal] [PreservesColimitsOfSize.{u, u} F]

omit [Preadditive A] [Linear k A] [BraidedCategory A]
  [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)] [PreservesColimitsOfSize.{u, u} F] in
/-- The comparison of a monoidal functor at a unit object on the left, in terms of the
unitors. -/
theorem δ_unit_left_of_monoidal (W : ModuleCat.{u} k) :
    δ F (𝟙_ _) W = F.map (λ_ W).hom ≫ (λ_ _).inv ≫ inv (η F ▷ _) := by
  rw [oplax_left_unitality F W]
  simp

omit [Preadditive A] [Linear k A] [BraidedCategory A]
  [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)] [PreservesColimitsOfSize.{u, u} F] in
/-- The comparison of a monoidal functor at a unit object on the right, in terms of the
unitors. -/
theorem δ_unit_right_of_monoidal (W : ModuleCat.{u} k) :
    δ F W (𝟙_ _) = F.map (ρ_ W).hom ≫ (ρ_ _).inv ≫ inv (_ ◁ η F) := by
  rw [oplax_right_unitality F W]
  simp

omit [Preadditive A] [Linear k A] [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)] in
/-- A monoidal functor from vector spaces to a braided category that preserves small
colimits carries the flip to the braiding. -/
theorem map_braiding_comp_δ_of_monoidal (V W : ModuleCat.{u} k) :
    F.map (β_ V W).hom ≫ δ F W V = δ F V W ≫ (β_ (F.obj V) (F.obj W)).hom := by
  let F₁ : ModuleCat.{u} k ⥤ A := tensorRight W ⋙ F
  let F₂ : ModuleCat.{u} k ⥤ A := F ⋙ tensorLeft (F.obj W)
  let a : F₁ ⟶ F₂ :=
    { app := fun V => F.map (β_ V W).hom ≫ δ F W V
      naturality := fun V V' f => by
        change F.map (f ▷ W) ≫ F.map (β_ V' W).hom ≫ δ F W V' =
          (F.map (β_ V W).hom ≫ δ F W V) ≫ F.obj W ◁ F.map f
        rw [Category.assoc, δ_natural_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
          BraidedCategory.braiding_naturality_left] }
  let b : F₁ ⟶ F₂ :=
    { app := fun V => δ F V W ≫ (β_ (F.obj V) (F.obj W)).hom
      naturality := fun V V' f => by
        change F.map (f ▷ W) ≫ δ F V' W ≫ (β_ (F.obj V') (F.obj W)).hom =
          (δ F V W ≫ (β_ (F.obj V) (F.obj W)).hom) ≫ F.obj W ◁ F.map f
        rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, ← δ_natural_left_assoc] }
  have hW : PreservesColimitsOfSize.{u, u} (tensorRight W) :=
    (PrTensor.isPrTensor_moduleCat k).preservesColimits_tensorRight W
  have hab : a = b := by
    apply natTrans_ext_of_app_unit
    change F.map (β_ (𝟙_ _) W).hom ≫ δ F W (𝟙_ _) =
      δ F (𝟙_ _) W ≫ (β_ (F.obj (𝟙_ _)) (F.obj W)).hom
    rw [δ_unit_left_of_monoidal, δ_unit_right_of_monoidal, ← Functor.map_comp_assoc,
      braiding_rightUnitor]
    simp only [Category.assoc]
    congr 1
    rw [← cancel_mono (F.obj W ◁ η F)]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← BraidedCategory.braiding_naturality_left, IsIso.inv_hom_id_assoc,
      braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
  exact congrArg (fun t => t.app V) hab

omit [Preadditive A] [Linear k A] [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)] in
/-- A monoidal functor from vector spaces to a braided category that preserves small
colimits is braided. -/
@[instance_reducible]
noncomputable def braidedOfMonoidal : F.Braided where
  braided V W := by
    have h' : μ F V W ≫ (F.map (β_ V W).hom ≫ δ F W V) ≫ μ F W V =
        μ F V W ≫ (δ F V W ≫ (β_ (F.obj V) (F.obj W)).hom) ≫ μ F W V := by
      rw [map_braiding_comp_δ_of_monoidal F V W]
    simpa using h'

omit [Preadditive A] [Linear k A] in
/-- The double braiding of a value of a monoidal functor from vector spaces that preserves
small colimits with any object is the identity, when the tensor product of the target
preserves small colimits in the first variable. -/
theorem braiding_comp_braiding_of_monoidal (V : ModuleCat.{u} k) (x : A) :
    (β_ (F.obj V) x).hom ≫ (β_ x (F.obj V)).hom = 𝟙 _ := by
  let G : ModuleCat.{u} k ⥤ A := F ⋙ tensorRight x
  let a : G ⟶ G :=
    { app := fun V => (β_ (F.obj V) x).hom ≫ (β_ x (F.obj V)).hom
      naturality := fun V V' f => by
        change F.map f ▷ x ≫ (β_ (F.obj V') x).hom ≫ (β_ x (F.obj V')).hom =
          ((β_ (F.obj V) x).hom ≫ (β_ x (F.obj V)).hom) ≫ F.map f ▷ x
        rw [BraidedCategory.braiding_naturality_left_assoc,
          BraidedCategory.braiding_naturality_right, Category.assoc] }
  have ha : a = 𝟙 G := by
    apply natTrans_ext_of_app_unit
    change (β_ (F.obj (𝟙_ _)) x).hom ≫ (β_ x (F.obj (𝟙_ _))).hom = 𝟙 _
    rw [← cancel_mono (η F ▷ x), Category.assoc, ← BraidedCategory.braiding_naturality_right,
      ← BraidedCategory.braiding_naturality_left_assoc, Category.id_comp,
      braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  exact congrArg (fun t => t.app V) ha

end Braided

section UnitTensor

variable [HasCoproducts.{u} A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [∀ x : A, PreservesColimitsOfSize.{u, u} (tensorRight x)]

/-- The unit functor to a braided category is braided. -/
noncomputable instance unitFunctorBraided : (unitFunctor k A).Braided :=
  braidedOfMonoidal (unitFunctor k A)

/-- The functor `(V, x) ↦ (V ⊗ 𝟙) ⊗ x` from pairs of a vector space and an object of a
braided linear monoidal category with coproducts. -/
noncomputable def unitTensor : ModuleCat.{u} k × A ⥤ A :=
  (unitFunctor k A).prod (𝟭 A) ⋙ tensor A

/-- The functor `(V, x) ↦ (V ⊗ 𝟙) ⊗ x` is monoidal: the tensorator exchanges the two middle
factors by the braiding. -/
noncomputable instance : (unitTensor k A).Monoidal :=
  inferInstanceAs (((unitFunctor k A).prod (𝟭 A) ⋙ tensor A).Monoidal)

/-- The functor `(V, x) ↦ (V ⊗ 𝟙) ⊗ x` carries the pairs of the flip of two vector spaces
and the braiding of two objects to the braiding. -/
theorem isProdBraided_unitTensor : TensorCat.IsProdBraided (unitTensor k A) :=
  (TensorCat.prod_comp_tensor_braiding_iff (unitFunctor k A) (𝟭 A)).2 fun V x =>
    braiding_comp_braiding_of_monoidal (unitFunctor k A) V x

/-- The isomorphism `(k ⊗ 𝟙) ⊗ x ≅ x`, natural in `x`. -/
noncomputable def unitTensorUnitIso :
    (Functor.curry.obj (unitTensor k A)).obj (ModuleCat.of k k) ≅ 𝟭 A :=
  NatIso.ofComponents
    (fun x => whiskerRightIso (Functor.Monoidal.εIso (unitFunctor k A)).symm x ≪≫ λ_ x)
    (fun {x y} f => by
      dsimp [unitTensor]
      simp only [Category.assoc, whiskerRightIso_hom, Iso.symm_hom, Functor.Monoidal.εIso_inv]
      have e : (unitFunctor k A).map (𝟙 (ModuleCat.of k k)) ⊗ₘ f =
          (unitFunctor k A).obj (𝟙_ _) ◁ f := by
        rw [CategoryTheory.Functor.map_id]
        exact id_tensorHom _ f
      rw [e, ← leftUnitor_naturality]
      exact whisker_exchange_assoc (Functor.OplaxMonoidal.η (unitFunctor k A)) f _)

end UnitTensor

section Exists

/-- Vector spaces act on every braided tensor category in the presentable setting: there is
a functor `(V, x) ↦ V ⊗ x` of two variables that is monoidal for the componentwise tensor
product, carries the pairs of the flip and the braiding to the braiding, is cocontinuous and
linear in each variable and restricts to the identity functor at `V = k`. -/
theorem exists_unitTensor [BraidedCategory A] (h : PrTensor.IsPrTensor k A) :
    ∃ (T : ModuleCat.{u} k × A ⥤ A) (_ : T.Monoidal), TensorCat.IsProdBraided T ∧
      PrTensor.IsCocontinuousBilinear k (Functor.curry.obj T) ∧
      Nonempty ((Functor.curry.obj T).obj (ModuleCat.of k k) ≅ 𝟭 A) := by
  obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal (C := A)
    (self := h.locallyPresentable)
  have : HasCoproducts.{u} A := fun J => inferInstance
  have := h.monoidalPreadditiveB
  have := h.monoidalLinear
  have := h.preservesColimits_tensorRight
  refine ⟨unitTensor k A, inferInstance, isProdBraided_unitTensor k A, ?_,
    ⟨unitTensorUnitIso k A⟩⟩
  have hC := h.isCocontinuousBilinear_curriedTensor
  have hu : PrTensor.IsCocontinuousLinear k (unitFunctor k A) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨fun V => ?_, fun x => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hC.1 ((unitFunctor k A).obj V)
    let e : (curriedTensor A).obj ((unitFunctor k A).obj V) ≅
        (Functor.curry.obj (unitTensor k A)).obj V :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
        simp [unitTensor])
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hu.comp k (hC.2 x)
    let e : unitFunctor k A ⋙ (curriedTensor A).flip.obj x ≅
        (Functor.curry.obj (unitTensor k A)).flip.obj x :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
        simp [unitTensor])
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

end Exists

end PrTensorLemmas
