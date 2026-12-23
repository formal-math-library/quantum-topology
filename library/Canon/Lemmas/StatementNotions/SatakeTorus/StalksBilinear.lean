import Canon.LanglandsSatake.Torus.Convolution

/-!
# Bilinear maps on the summands of a tensor product of families of stalks

A map out of the tensor product of two families of stalks is a family of bilinear maps on pairs of
stalks, the stalks of the factors being read through given isomorphisms.

## Main definitions

* `StatementNotions.SatakeTorus.summandBilinear`: the bilinear map on a pair of stalks.

## Main statements

* `StatementNotions.SatakeTorus.existsUnique_summandBilinear_factor`: for an isomorphism the
  bilinear maps are universal.
* `StatementNotions.SatakeTorus.summandBilinear_assoc`: the compatibility with associativity.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open LanglandsSatake.Torus GradedObject.Monoidal
open scoped Classical

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {X X' Y Y' Z U U' W W' rX rX' rY rY' rZ rU rU' : Stalks k M}

/-- The bilinear map on a pair of stalks of a map out of a tensor product. -/
def summandBilinear (eX : X ≅ rX) (eY : Y ≅ rY) (θ : X ⊗ Y ⟶ W)
    (a b j : TorusGrassmannianPoints k M) (h : a + b = j) : rX a →ₗ[k] rY b →ₗ[k] W j :=
  ((TensorProduct.mk k (X a) (Y b)).compr₂ (ιTensorObj X Y a b j h ≫ θ j).hom).compl₁₂
    (eX.inv a).hom (eY.inv b).hom

theorem summandBilinear_apply (eX : X ≅ rX) (eY : Y ≅ rY) (θ : X ⊗ Y ⟶ W)
    (a b j : TorusGrassmannianPoints k M) (h : a + b = j) (v : rX a) (w : rY b) :
    summandBilinear eX eY θ a b j h v w =
      (ιTensorObj X Y a b j h ≫ θ j).hom ((eX.inv a).hom v ⊗ₜ[k] (eY.inv b).hom w) :=
  rfl

/-- The stalks of an isomorphism of families are inverse to each other. -/
theorem inv_hom_apply (e : X ≅ rX) (a : TorusGrassmannianPoints k M) (x : X a) :
    (e.inv a).hom ((e.hom a).hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun e.hom_inv_id a)) x

/-- The stalks of an isomorphism of families are inverse to each other. -/
theorem hom_inv_apply (e : X ≅ rX) (a : TorusGrassmannianPoints k M) (x : rX a) :
    (e.hom a).hom ((e.inv a).hom x) = x :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun e.inv_hom_id a)) x

/-- **For an isomorphism the bilinear maps on the pairs of stalks are universal.** -/
theorem existsUnique_summandBilinear_factor (eX : X ≅ rX) (eY : Y ≅ rY) (θ : X ⊗ Y ≅ W)
    (W' : TorusGrassmannianPoints k M → ModuleCat.{u} k)
    (q' : ∀ a b, rX a →ₗ[k] rY b →ₗ[k] W' (a + b)) :
    ∃! f : ∀ y, W y ⟶ W' y, ∀ a b v w,
      (f (a + b)).hom (summandBilinear eX eY θ.hom a b (a + b) rfl v w) = q' a b v w := by
  let D : ∀ j, (X ⊗ Y : Stalks k M) j ⟶ W' j := fun j =>
    tensorObjDesc fun a b h =>
      ModuleCat.ofHom (TensorProduct.lift ((q' a b).compl₁₂ (eX.hom a).hom (eY.hom b).hom)) ≫
        eqToHom (congrArg W' h)
  have hD : ∀ a b, ιTensorObj X Y a b (a + b) rfl ≫ D (a + b) =
      ModuleCat.ofHom (TensorProduct.lift ((q' a b).compl₁₂ (eX.hom a).hom (eY.hom b).hom)) :=
    fun a b => (ι_tensorObjDesc _ a b rfl).trans (Category.comp_id _)
  refine ⟨fun j => θ.inv j ≫ D j, fun a b v w => ?_, fun f hf => funext fun j => ?_⟩
  · have h1 : (ιTensorObj X Y a b (a + b) rfl ≫ θ.hom (a + b)) ≫ θ.inv (a + b) ≫ D (a + b) =
        ModuleCat.ofHom (TensorProduct.lift ((q' a b).compl₁₂ (eX.hom a).hom (eY.hom b).hom)) := by
      rw [Category.assoc, ← Category.assoc (θ.hom (a + b)),
        show θ.hom (a + b) ≫ θ.inv (a + b) = 𝟙 _ from congrFun θ.hom_inv_id _, Category.id_comp,
        hD]
    refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
      ((eX.inv a).hom v ⊗ₜ[k] (eY.inv b).hom w)).trans ?_
    change q' a b ((eX.hom a).hom ((eX.inv a).hom v)) ((eY.hom b).hom ((eY.inv b).hom w)) = _
    rw [hom_inv_apply, hom_inv_apply]
  · have h2 : θ.hom j ≫ f j = D j := tensorObj_ext _ _ fun a b h => by
      subst h
      rw [hD]
      refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      refine Eq.trans ?_ (hf a b ((eX.hom a).hom x) ((eY.hom b).hom y))
      rw [summandBilinear_apply, inv_hom_apply, inv_hom_apply]
      rfl
    rw [← h2, ← Category.assoc, show θ.inv j ≫ θ.hom j = 𝟙 _ from congrFun θ.inv_hom_id j,
      Category.id_comp]

/-- The bilinear maps commute with maps of families. -/
theorem map_summandBilinear {eX : X ≅ rX} {eY : Y ≅ rY} {eX' : X' ≅ rX'} {eY' : Y' ≅ rY'}
    {θ : X ⊗ Y ⟶ W} {θ' : X' ⊗ Y' ⟶ W'} (f : X ⟶ X') (g : Y ⟶ Y') (V : W ⟶ W')
    (hV : θ ≫ V = (f ⊗ₘ g) ≫ θ') {fX : rX ⟶ rX'} {gY : rY ⟶ rY'}
    (hf : f ≫ eX'.hom = eX.hom ≫ fX) (hg : g ≫ eY'.hom = eY.hom ≫ gY)
    (a b j : TorusGrassmannianPoints k M) (h : a + b = j) (v : rX a) (w : rY b) :
    (V j).hom (summandBilinear eX eY θ a b j h v w) =
      summandBilinear eX' eY' θ' a b j h ((fX a).hom v) ((gY b).hom w) := by
  have hf' : eX.inv ≫ f = fX ≫ eX'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hf]
  have hg' : eY.inv ≫ g = gY ≫ eY'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hg]
  have h1 : (ιTensorObj X Y a b j h ≫ θ j) ≫ V j =
      (f a ⊗ₘ g b) ≫ ιTensorObj X' Y' a b j h ≫ θ' j := by
    rw [Category.assoc, show θ j ≫ V j = GradedObject.Monoidal.tensorHom f g j ≫ θ' j from congrFun hV j,
      ι_tensorHom_assoc]
  have e1 : (f a).hom ((eX.inv a).hom v) = (eX'.inv a).hom ((fX a).hom v) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun hf' a)) v
  have e2 : (g b).hom ((eY.inv b).hom w) = (eY'.inv b).hom ((gY b).hom w) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrFun hg' b)) w
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
    ((eX.inv a).hom v ⊗ₜ[k] (eY.inv b).hom w)).trans ?_
  rw [summandBilinear_apply, ← e1, ← e2]
  rfl

/-- **The bilinear maps are associative as far as the maps of the families are.** -/
theorem summandBilinear_assoc {eX : X ≅ rX} {eY : Y ≅ rY} {eZ : Z ≅ rZ} {eU : U ≅ rU}
    {eU' : U' ≅ rU'} {τ : X ⊗ Y ⟶ U} {τ' : Y ⊗ Z ⟶ U'} {θ : U ⊗ Z ⟶ W} {θ' : X ⊗ U' ⟶ W'}
    (V : W ⟶ W') (hV : (τ ⊗ₘ 𝟙 Z) ≫ θ ≫ V = (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ τ') ≫ θ')
    (a b c j : TorusGrassmannianPoints k M) (h : a + b + c = j) (h' : a + (b + c) = j)
    (v : rX a) (w : rY b) (x : rZ c) :
    (V j).hom (summandBilinear eU eZ θ (a + b) c j h
        (summandBilinear eX eY (τ ≫ eU.hom) a b (a + b) rfl v w) x) =
      summandBilinear eX eU' θ' a (b + c) j h' v
        (summandBilinear eY eZ (τ' ≫ eU'.hom) b c (b + c) rfl w x) := by
  have h1 : (ιTensorObj X Y a b (a + b) rfl ▷ Z c) ≫ (τ (a + b) ⊗ₘ 𝟙 (Z c)) ≫
        ιTensorObj U Z (a + b) c j h ≫ θ j ≫ V j =
      (α_ (X a) (Y b) (Z c)).hom ≫ (X a ◁ ιTensorObj Y Z b c (b + c) rfl) ≫
        (𝟙 (X a) ⊗ₘ τ' (b + c)) ≫ ιTensorObj X U' a (b + c) j h' ≫ θ' j := by
    have := congrArg (ιTensorObj₃' X Y Z a b c j h ≫ ·) (congrFun hV j)
    change ιTensorObj₃' X Y Z a b c j h ≫ GradedObject.Monoidal.tensorHom τ (𝟙 Z) j ≫ θ j ≫ V j =
      ιTensorObj₃' X Y Z a b c j h ≫ (GradedObject.Monoidal.associator X Y Z).hom j ≫
        GradedObject.Monoidal.tensorHom (𝟙 X) τ' j ≫ θ' j
      at this
    rw [ιTensorObj₃'_associator_hom_assoc] at this
    unfold ιTensorObj₃' ιTensorObj₃ at this
    rw [Category.assoc, Category.assoc, ι_tensorHom_assoc, ι_tensorHom_assoc] at this
    exact this
  have key := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1)
    (((eX.inv a).hom v ⊗ₜ[k] (eY.inv b).hom w) ⊗ₜ[k] (eZ.inv c).hom x)
  simp only [summandBilinear_apply, GradedObject.categoryOfGradedObjects_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  rw [inv_hom_apply, inv_hom_apply]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.associator_hom_apply, ModuleCat.id_apply] at key
  exact key

end StatementNotions.SatakeTorus

end
