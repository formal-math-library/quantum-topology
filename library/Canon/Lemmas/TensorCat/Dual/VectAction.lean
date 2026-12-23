/-
A tensoring of a linear category by vector spaces is an action of the monoidal category of
finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.Dual.VectTensorator
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The action of vector spaces given by a tensoring

Let `M` be a `k`-linear category and `T : M × Vect → M` a functor, right exact and linear in
each variable, with a natural isomorphism `p m : T (m, k) ≅ m`. There is exactly one family
of morphisms `T (T (m, V), W) ⟶ T (m, V ⊗ W)`, natural in the two vector spaces, which at
`V = W = k` is given by `p`. It is an isomorphism, natural in `m`, associative and unital:
the functor `V ↦ T (-, V)` from vector spaces to the endofunctors of `M` is monoidal
(`TensorCat.vectTensoringEndCoreMonoidal`). Hence the monoidal category of
finite-dimensional vector spaces acts on `M` from the right
(`TensorCat.vectRightActionOfTensoring`) and, its tensor product being symmetric, from the
left (`TensorCat.vectLeftActionOfTensoring`), by `T`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section Multiplication

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]

/-- The functor of two vector space variables `(V, W) ↦ T (T (m, V), W)`. -/
abbrev iteratedTensoring (T : M ⥤ FGModuleCat.{w} k ⥤ M) (m : M) :
    FGModuleCat.{w} k ⥤ FGModuleCat.{w} k ⥤ M :=
  T.obj m ⋙ T

variable {T : M ⥤ FGModuleCat.{w} k ⥤ M} (hT : IsRightExactBilinear k T)

include hT in
/-- The functor `(V, W) ↦ T (T (m, V), W)` is right exact and linear in each variable. -/
theorem isRightExactBilinear_iteratedTensoring (m : M) :
    IsRightExactBilinear k (iteratedTensoring T m) :=
  ⟨fun _ => hT.1 _, fun W => (hT.1 m).comp (hT.2 W)⟩

variable (p : ∀ m : M, (T.obj m).obj (𝟙_ (FGModuleCat.{w} k)) ≅ m)

include hT in
/-- There is a natural transformation `T (T (m, V), W) ⟶ T (m, V ⊗ W)` in the two vector
spaces whose value at the pair of one-dimensional spaces is given by `p`. -/
theorem exists_vectActionMul (m : M) :
    ∃ μ : iteratedTensoring T m ⟶ tensorTarget T m,
      (μ.app (𝟙_ (FGModuleCat.{w} k))).app (𝟙_ (FGModuleCat.{w} k)) =
        (p ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫
          (T.obj m).map (λ_ (𝟙_ (FGModuleCat.{w} k))).inv :=
  exists_natTrans₂_app_unit (isRightExactBilinear_iteratedTensoring hT m)
    (isRightExactBilinear_tensorTarget hT m) _

/-- The multiplication of a tensoring by vector spaces, as a natural transformation in the
two vector spaces. -/
noncomputable def vectActionMulNat (m : M) : iteratedTensoring T m ⟶ tensorTarget T m :=
  (exists_vectActionMul hT p m).choose

/-- The multiplication `T (T (m, V), W) ⟶ T (m, V ⊗ W)` of a tensoring by vector spaces. -/
noncomputable def vectActionMul (m : M) (V W : FGModuleCat.{w} k) :
    (T.obj ((T.obj m).obj V)).obj W ⟶ (T.obj m).obj (V ⊗ W) :=
  ((vectActionMulNat hT p m).app V).app W

/-- At the pair of one-dimensional spaces the multiplication is `p` followed by the
isomorphism `k ≅ k ⊗ k`. -/
theorem vectActionMul_unit (m : M) :
    vectActionMul hT p m (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      (p ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫
        (T.obj m).map (λ_ (𝟙_ (FGModuleCat.{w} k))).inv :=
  (exists_vectActionMul hT p m).choose_spec

/-- The multiplication is natural in the first vector space. -/
@[reassoc]
theorem vectActionMul_naturality_left (m : M) {V V₁ : FGModuleCat.{w} k} (g : V ⟶ V₁)
    (W : FGModuleCat.{w} k) :
    (T.map ((T.obj m).map g)).app W ≫ vectActionMul hT p m V₁ W =
      vectActionMul hT p m V W ≫ (T.obj m).map (g ▷ W) :=
  congrArg (fun t => t.app W) ((vectActionMulNat hT p m).naturality g)

/-- The multiplication is natural in the second vector space. -/
@[reassoc]
theorem vectActionMul_naturality_right (m : M) (V : FGModuleCat.{w} k)
    {W W₁ : FGModuleCat.{w} k} (g : W ⟶ W₁) :
    (T.obj ((T.obj m).obj V)).map g ≫ vectActionMul hT p m V W₁ =
      vectActionMul hT p m V W ≫ (T.obj m).map (V ◁ g) :=
  ((vectActionMulNat hT p m).app V).naturality g

/-- The multiplication is an isomorphism. -/
instance isIso_vectActionMul (m : M) (V W : FGModuleCat.{w} k) :
    IsIso (vectActionMul hT p m V W) := by
  refine isIso_app_app_of_isIso_app_unit (isRightExactBilinear_iteratedTensoring hT m)
    (isRightExactBilinear_tensorTarget hT m) (vectActionMulNat hT p m) ?_ V W
  change IsIso (vectActionMul hT p m (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)))
  rw [vectActionMul_unit]
  infer_instance

variable (hp : ∀ {m m' : M} (f : m ⟶ m'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p m').hom = (p m).hom ≫ f)

include hp in
/-- The multiplication is natural in the object of `M`. -/
@[reassoc]
theorem vectActionMul_naturality_obj {m m' : M} (f : m ⟶ m') (V W : FGModuleCat.{w} k) :
    (T.map ((T.map f).app V)).app W ≫ vectActionMul hT p m' V W =
      vectActionMul hT p m V W ≫ (T.map f).app (V ⊗ W) := by
  have key : Functor.whiskerRight (T.map f) T ≫ vectActionMulNat hT p m' =
      vectActionMulNat hT p m ≫ Functor.whiskerLeft (curriedTensor (FGModuleCat.{w} k))
        ((Functor.whiskeringRight _ _ _).map (T.map f)) := by
    apply natTrans₂_ext_of_app_unit (isRightExactBilinear_iteratedTensoring hT m)
    change (T.map ((T.map f).app (𝟙_ (FGModuleCat.{w} k)))).app (𝟙_ (FGModuleCat.{w} k)) ≫
        vectActionMul hT p m' (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      vectActionMul hT p m (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
        (T.map f).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k))
    have h3 := (T.map f).naturality (λ_ (𝟙_ (FGModuleCat.{w} k))).inv
    rw [vectActionMul_unit, vectActionMul_unit, reassoc_of% (hp ((T.map f).app _)),
      Category.assoc, h3]
  exact congrArg (fun t => (t.app V).app W) key

end Multiplication

section Laws

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable {T : M ⥤ FGModuleCat.{w} k ⥤ M} (hT : IsRightExactBilinear k T)
variable (p : ∀ m : M, (T.obj m).obj (𝟙_ (FGModuleCat.{w} k)) ≅ m)

/-- The composite of two multiplications `T (T (T (m, X), Y), Z) ⟶ T (m, X ⊗ (Y ⊗ Z))` that
first multiplies `X` and `Y`. -/
noncomputable def vectActionMulAssocLeft (m : M) (X Y Z : FGModuleCat.{w} k) :
    (T.obj ((T.obj ((T.obj m).obj X)).obj Y)).obj Z ⟶ (T.obj m).obj (X ⊗ Y ⊗ Z) :=
  (T.map (vectActionMul hT p m X Y)).app Z ≫ vectActionMul hT p m (X ⊗ Y) Z ≫
    (T.obj m).map (α_ X Y Z).hom

/-- The composite of two multiplications `T (T (T (m, X), Y), Z) ⟶ T (m, X ⊗ (Y ⊗ Z))` that
first multiplies `Y` and `Z`. -/
noncomputable def vectActionMulAssocRight (m : M) (X Y Z : FGModuleCat.{w} k) :
    (T.obj ((T.obj ((T.obj m).obj X)).obj Y)).obj Z ⟶ (T.obj m).obj (X ⊗ Y ⊗ Z) :=
  vectActionMul hT p ((T.obj m).obj X) Y Z ≫ vectActionMul hT p m X (Y ⊗ Z)

/-- The first composite of two multiplications is natural in the first vector space. -/
theorem vectActionMulAssocLeft_naturality_left (m : M) {X X₁ : FGModuleCat.{w} k}
    (g : X ⟶ X₁) (Y Z : FGModuleCat.{w} k) :
    (T.map ((T.map ((T.obj m).map g)).app Y)).app Z ≫
        vectActionMulAssocLeft hT p m X₁ Y Z =
      vectActionMulAssocLeft hT p m X Y Z ≫ (T.obj m).map (g ▷ (Y ⊗ Z)) := by
  unfold vectActionMulAssocLeft
  rw [← NatTrans.comp_app_assoc, ← T.map_comp, vectActionMul_naturality_left, T.map_comp,
    NatTrans.comp_app_assoc, vectActionMul_naturality_left_assoc, ← Functor.map_comp,
    associator_naturality_left, Functor.map_comp]
  simp only [Category.assoc]

/-- The first composite of two multiplications is natural in the second vector space. -/
theorem vectActionMulAssocLeft_naturality_middle (m : M) (X : FGModuleCat.{w} k)
    {Y Y₁ : FGModuleCat.{w} k} (g : Y ⟶ Y₁) (Z : FGModuleCat.{w} k) :
    (T.map ((T.obj ((T.obj m).obj X)).map g)).app Z ≫
        vectActionMulAssocLeft hT p m X Y₁ Z =
      vectActionMulAssocLeft hT p m X Y Z ≫ (T.obj m).map (X ◁ g ▷ Z) := by
  unfold vectActionMulAssocLeft
  rw [← NatTrans.comp_app_assoc, ← T.map_comp, vectActionMul_naturality_right, T.map_comp,
    NatTrans.comp_app_assoc, vectActionMul_naturality_left_assoc, ← Functor.map_comp,
    associator_naturality_middle, Functor.map_comp]
  simp only [Category.assoc]

/-- The first composite of two multiplications is natural in the third vector space. -/
theorem vectActionMulAssocLeft_naturality_right (m : M) (X Y : FGModuleCat.{w} k)
    {Z Z₁ : FGModuleCat.{w} k} (g : Z ⟶ Z₁) :
    (T.obj ((T.obj ((T.obj m).obj X)).obj Y)).map g ≫
        vectActionMulAssocLeft hT p m X Y Z₁ =
      vectActionMulAssocLeft hT p m X Y Z ≫ (T.obj m).map (X ◁ Y ◁ g) := by
  unfold vectActionMulAssocLeft
  rw [NatTrans.naturality_assoc, vectActionMul_naturality_right_assoc, ← Functor.map_comp,
    associator_naturality_right, Functor.map_comp]
  simp only [Category.assoc]

/-- The second composite of two multiplications is natural in the second vector space. -/
theorem vectActionMulAssocRight_naturality_middle (m : M) (X : FGModuleCat.{w} k)
    {Y Y₁ : FGModuleCat.{w} k} (g : Y ⟶ Y₁) (Z : FGModuleCat.{w} k) :
    (T.map ((T.obj ((T.obj m).obj X)).map g)).app Z ≫
        vectActionMulAssocRight hT p m X Y₁ Z =
      vectActionMulAssocRight hT p m X Y Z ≫ (T.obj m).map (X ◁ g ▷ Z) := by
  unfold vectActionMulAssocRight
  rw [vectActionMul_naturality_left_assoc, vectActionMul_naturality_right]
  simp only [Category.assoc]

/-- The second composite of two multiplications is natural in the third vector space. -/
theorem vectActionMulAssocRight_naturality_right (m : M) (X Y : FGModuleCat.{w} k)
    {Z Z₁ : FGModuleCat.{w} k} (g : Z ⟶ Z₁) :
    (T.obj ((T.obj ((T.obj m).obj X)).obj Y)).map g ≫
        vectActionMulAssocRight hT p m X Y Z₁ =
      vectActionMulAssocRight hT p m X Y Z ≫ (T.obj m).map (X ◁ Y ◁ g) := by
  unfold vectActionMulAssocRight
  rw [vectActionMul_naturality_right_assoc, vectActionMul_naturality_right]
  simp only [Category.assoc]

variable (hp : ∀ {m m' : M} (f : m ⟶ m'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p m').hom = (p m).hom ≫ f)

include hp in
/-- The second composite of two multiplications is natural in the first vector space. -/
theorem vectActionMulAssocRight_naturality_left (m : M) {X X₁ : FGModuleCat.{w} k}
    (g : X ⟶ X₁) (Y Z : FGModuleCat.{w} k) :
    (T.map ((T.map ((T.obj m).map g)).app Y)).app Z ≫
        vectActionMulAssocRight hT p m X₁ Y Z =
      vectActionMulAssocRight hT p m X Y Z ≫ (T.obj m).map (g ▷ (Y ⊗ Z)) := by
  unfold vectActionMulAssocRight
  rw [vectActionMul_naturality_obj_assoc hT p hp, vectActionMul_naturality_left]
  simp only [Category.assoc]

include hp in
/-- At one-dimensional spaces the first composite of two multiplications is given by `p`. -/
theorem vectActionMulAssocLeft_unit (m : M) :
    vectActionMulAssocLeft hT p m (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))
        (𝟙_ (FGModuleCat.{w} k)) =
      (p ((T.obj ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫
        (p ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫ (T.obj m).map
          ((λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
            𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv) := by
  have hcoh : (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
      (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ▷ 𝟙_ (FGModuleCat.{w} k) ≫
        (α_ (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))).hom =
      (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
        𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv := by
    monoidal
  unfold vectActionMulAssocLeft
  rw [vectActionMul_unit, T.map_comp, NatTrans.comp_app, Category.assoc,
    vectActionMul_naturality_left_assoc, vectActionMul_unit, Category.assoc,
    reassoc_of% (hp (p ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).hom), ← Functor.map_comp,
    ← Functor.map_comp, hcoh]

/-- At one-dimensional spaces the second composite of two multiplications is given by
`p`. -/
theorem vectActionMulAssocRight_unit (m : M) :
    vectActionMulAssocRight hT p m (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))
        (𝟙_ (FGModuleCat.{w} k)) =
      (p ((T.obj ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫
        (p ((T.obj m).obj (𝟙_ (FGModuleCat.{w} k)))).hom ≫ (T.obj m).map
          ((λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
            𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv) := by
  unfold vectActionMulAssocRight
  rw [vectActionMul_unit, Category.assoc, vectActionMul_naturality_right, vectActionMul_unit,
    Category.assoc, ← Functor.map_comp]

include hp in
/-- The multiplication of a tensoring by vector spaces is associative. -/
theorem vectActionMul_associativity (m : M) (X Y Z : FGModuleCat.{w} k) :
    (T.map (vectActionMul hT p m X Y)).app Z ≫ vectActionMul hT p m (X ⊗ Y) Z ≫
        (T.obj m).map (α_ X Y Z).hom =
      vectActionMul hT p ((T.obj m).obj X) Y Z ≫ vectActionMul hT p m X (Y ⊗ Z) := by
  change vectActionMulAssocLeft hT p m X Y Z = vectActionMulAssocRight hT p m X Y Z
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj ((T.obj ((T.obj m).obj X)).obj Y))
    (G' := tensorLeft Y ⋙ tensorLeft X ⋙ T.obj m) (hT.1 _)
    (a := fun Z => vectActionMulAssocLeft hT p m X Y Z)
    (b := fun Z => vectActionMulAssocRight hT p m X Y Z)
    (fun g => vectActionMulAssocLeft_naturality_right hT p m X Y g)
    (fun g => vectActionMulAssocRight_naturality_right hT p m X Y g) ?_ Z
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj ((T.obj m).obj X) ⋙ T.flip.obj (𝟙_ (FGModuleCat.{w} k)))
    (G' := tensorRight (𝟙_ (FGModuleCat.{w} k)) ⋙ tensorLeft X ⋙ T.obj m)
    ((hT.1 _).comp (hT.2 _))
    (a := fun Y => vectActionMulAssocLeft hT p m X Y (𝟙_ (FGModuleCat.{w} k)))
    (b := fun Y => vectActionMulAssocRight hT p m X Y (𝟙_ (FGModuleCat.{w} k)))
    (fun g => vectActionMulAssocLeft_naturality_middle hT p m X g _)
    (fun g => vectActionMulAssocRight_naturality_middle hT p m X g _) ?_ Y
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj m ⋙ T.flip.obj (𝟙_ (FGModuleCat.{w} k)) ⋙
      T.flip.obj (𝟙_ (FGModuleCat.{w} k)))
    (G' := tensorRight (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ⋙ T.obj m)
    ((hT.1 m).comp ((hT.2 _).comp (hT.2 _)))
    (a := fun X => vectActionMulAssocLeft hT p m X (𝟙_ (FGModuleCat.{w} k))
      (𝟙_ (FGModuleCat.{w} k)))
    (b := fun X => vectActionMulAssocRight hT p m X (𝟙_ (FGModuleCat.{w} k))
      (𝟙_ (FGModuleCat.{w} k)))
    (fun g => vectActionMulAssocLeft_naturality_left hT p m g _ _)
    (fun g => vectActionMulAssocRight_naturality_left hT p hp m g _ _) ?_ X
  exact (vectActionMulAssocLeft_unit hT p hp m).trans (vectActionMulAssocRight_unit hT p m).symm

include hp in
/-- The left unit law of the multiplication of a tensoring by vector spaces. -/
theorem vectActionMul_left_unitality (m : M) (X : FGModuleCat.{w} k) :
    (T.map (p m).inv).app X ≫ vectActionMul hT p m (𝟙_ (FGModuleCat.{w} k)) X ≫
        (T.obj m).map (λ_ X).hom = 𝟙 ((T.obj m).obj X) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := T.obj m) (G' := T.obj m) (hT.1 m)
    (a := fun X => (T.map (p m).inv).app X ≫
      vectActionMul hT p m (𝟙_ (FGModuleCat.{w} k)) X ≫ (T.obj m).map (λ_ X).hom)
    (b := fun X => 𝟙 ((T.obj m).obj X)) (fun {X X₁} g => ?_)
    (fun g => by rw [Category.comp_id, Category.id_comp]) ?_ X
  · rw [NatTrans.naturality_assoc, vectActionMul_naturality_right_assoc, ← Functor.map_comp,
      leftUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]
  · rw [vectActionMul_unit, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, hp (p m).inv, Iso.hom_inv_id]

include hp in
/-- The right unit law of the multiplication of a tensoring by vector spaces. -/
theorem vectActionMul_right_unitality (m : M) (X : FGModuleCat.{w} k) :
    (p ((T.obj m).obj X)).inv ≫ vectActionMul hT p m X (𝟙_ (FGModuleCat.{w} k)) ≫
        (T.obj m).map (ρ_ X).hom = 𝟙 ((T.obj m).obj X) := by
  refine FiniteModules.eq_of_naturality_of_unit (G := T.obj m) (G' := T.obj m) (hT.1 m)
    (a := fun X => (p ((T.obj m).obj X)).inv ≫
      vectActionMul hT p m X (𝟙_ (FGModuleCat.{w} k)) ≫ (T.obj m).map (ρ_ X).hom)
    (b := fun X => 𝟙 ((T.obj m).obj X)) (fun {X X₁} g => ?_)
    (fun g => by rw [Category.comp_id, Category.id_comp]) ?_ X
  · rw [unitIso_inv_naturality_assoc p hp, vectActionMul_naturality_left_assoc,
      ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]
  · rw [vectActionMul_unit, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp,
      ← unitors_equal, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

end Laws

section Action

variable {k : Type w} [Field k]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
variable {T : M ⥤ FGModuleCat.{w} k ⥤ M} (hT : IsRightExactBilinear k T)
variable (p : ∀ m : M, (T.obj m).obj (𝟙_ (FGModuleCat.{w} k)) ≅ m)
variable (hp : ∀ {m m' : M} (f : m ⟶ m'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p m').hom = (p m).hom ≫ f)

attribute [local instance] endofunctorMonoidalCategory

/-- A tensoring `T : M × Vect → M` by vector spaces, right exact and linear in each variable,
with a natural isomorphism `p m : T (m, k) ≅ m`, is a monoidal functor `V ↦ T (-, V)` from
vector spaces to the endofunctors of `M`, with their composition as tensor product. -/
noncomputable def vectTensoringEndCoreMonoidal : T.flip.CoreMonoidal where
  εIso := (NatIso.ofComponents p fun f => hp f).symm
  μIso V W := NatIso.ofComponents (fun m => asIso (vectActionMul hT p m V W)) fun f =>
    vectActionMul_naturality_obj hT p hp f V W
  μIso_hom_natural_left g W := by
    ext m
    exact vectActionMul_naturality_left hT p m g W
  μIso_hom_natural_right V g := by
    ext m
    exact vectActionMul_naturality_right hT p m V g
  associativity X Y Z := by
    ext m
    change (T.map (vectActionMul hT p m X Y)).app Z ≫ vectActionMul hT p m (X ⊗ Y) Z ≫
        (T.obj m).map (α_ X Y Z).hom =
      𝟙 _ ≫ vectActionMul hT p ((T.obj m).obj X) Y Z ≫ vectActionMul hT p m X (Y ⊗ Z)
    rw [Category.id_comp]
    exact vectActionMul_associativity hT p hp m X Y Z
  left_unitality X := by
    ext m
    exact (vectActionMul_left_unitality hT p hp m X).symm
  right_unitality X := by
    ext m
    exact (vectActionMul_right_unitality hT p hp m X).symm

/-- The right action of the monoidal category of finite-dimensional vector spaces on `M`
given by a tensoring `T` with a natural isomorphism `p m : T (m, k) ≅ m`:
`m ⊙ᵣ V = T (m, V)`. -/
@[reducible]
noncomputable def vectRightActionOfTensoring : MonoidalRightAction (FGModuleCat.{w} k) M :=
  letI := (vectTensoringEndCoreMonoidal hT p hp).toMonoidal
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor T.flip

/-- The left action of the monoidal category of finite-dimensional vector spaces on `M`
given by a tensoring `T` with a natural isomorphism `p m : T (m, k) ≅ m`:
`V ⊙ₗ m = T (m, V)`. The tensor product of vector spaces being symmetric, it is the right
action with the two sides exchanged. -/
@[reducible]
noncomputable def vectLeftActionOfTensoring : MonoidalLeftAction (FGModuleCat.{w} k) M :=
  letI := (vectTensoringEndCoreMonoidal hT p hp).toMonoidal
  letI : MonoidalRightAction (FGModuleCat.{w} k)ᴹᵒᵖ M :=
    MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
      (unmopFunctor (FGModuleCat.{w} k) ⋙ T.flip)
  MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction (FGModuleCat.{w} k) M

/-- The right action of vector spaces given by a tensoring is right exact and linear in each
variable. -/
theorem isRightExactBilinear_vectRightActionOfTensoring :
    letI := vectRightActionOfTensoring hT p hp
    IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M) :=
  hT.flip

/-- The left action of vector spaces given by a tensoring is right exact and linear in each
variable. -/
theorem isRightExactBilinear_vectLeftActionOfTensoring :
    letI := vectLeftActionOfTensoring hT p hp
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) M) :=
  hT.flip

open scoped MonoidalLeftAction MonoidalRightAction

end Action

end TensorCat
