/-
The tensorator of a tensoring by vector spaces is associative and unital.
-/
import Canon.Lemmas.TensorCat.Dual.VectTensorator

/-!
# Associativity and unit laws of the tensorator of a tensoring by vector spaces

Let `C` be a `k`-linear monoidal category whose tensor product is right exact and linear in
each variable, `T : C × Vect → C` a functor, right exact and linear in each variable, and
`p c : T (c, k) ≅ c` a natural isomorphism. The tensorator
`T (c, V) ⊗ T (c', V') ⟶ T (c ⊗ c', V ⊗ V')` of `TensorCat.vectTensorator` satisfies the
associativity law and the two unit laws of a monoidal structure on `T`, for the
componentwise tensor product of `C × Vect`, the unit being the inverse of `p` at the unit
object. Each law is an equation between families of morphisms that are natural in the vector
spaces, so it is enough to check it at one-dimensional spaces, where the tensorator is given
by `p`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section Laws

variable {k : Type w} [Field k]
variable {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {T : C ⥤ FGModuleCat.{w} k ⥤ C} (hT : IsRightExactBilinear k T)
variable (hC : IsRightExactBilinear k (curriedTensor C))
variable (p : ∀ c : C, (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ≅ c)

/-- The composite of two tensorators
`(T (c, V) ⊗ T (c', V')) ⊗ T (c'', V'') ⟶ T (c ⊗ (c' ⊗ c''), V ⊗ (V' ⊗ V''))` that first
multiplies the two factors on the left. -/
noncomputable def vectTensoratorAssocLeft (c c' c'' : C) (V V' V'' : FGModuleCat.{w} k) :
    ((T.obj c).obj V ⊗ (T.obj c').obj V') ⊗ (T.obj c'').obj V'' ⟶
      (T.obj (c ⊗ c' ⊗ c'')).obj (V ⊗ V' ⊗ V'') :=
  vectTensorator hT hC p c c' V V' ▷ (T.obj c'').obj V'' ≫
    vectTensorator hT hC p (c ⊗ c') c'' (V ⊗ V') V'' ≫
      (T.map (α_ c c' c'').hom).app ((V ⊗ V') ⊗ V'') ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (α_ V V' V'').hom

/-- The composite of two tensorators
`(T (c, V) ⊗ T (c', V')) ⊗ T (c'', V'') ⟶ T (c ⊗ (c' ⊗ c''), V ⊗ (V' ⊗ V''))` that first
multiplies the two factors on the right. -/
noncomputable def vectTensoratorAssocRight (c c' c'' : C) (V V' V'' : FGModuleCat.{w} k) :
    ((T.obj c).obj V ⊗ (T.obj c').obj V') ⊗ (T.obj c'').obj V'' ⟶
      (T.obj (c ⊗ c' ⊗ c'')).obj (V ⊗ V' ⊗ V'') :=
  (α_ ((T.obj c).obj V) ((T.obj c').obj V') ((T.obj c'').obj V'')).hom ≫
    (T.obj c).obj V ◁ vectTensorator hT hC p c' c'' V' V'' ≫
      vectTensorator hT hC p c (c' ⊗ c'') V (V' ⊗ V'')

/-- The first composite of two tensorators is natural in the first vector space. -/
theorem vectTensoratorAssocLeft_naturality_left (c c' c'' : C) {V V₁ : FGModuleCat.{w} k}
    (g : V ⟶ V₁) (V' V'' : FGModuleCat.{w} k) :
    ((T.obj c).map g ▷ (T.obj c').obj V') ▷ (T.obj c'').obj V'' ≫
        vectTensoratorAssocLeft hT hC p c c' c'' V₁ V' V'' =
      vectTensoratorAssocLeft hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (g ▷ (V' ⊗ V'')) := by
  unfold vectTensoratorAssocLeft
  rw [← comp_whiskerRight_assoc, vectTensorator_naturality_left, comp_whiskerRight_assoc,
    vectTensorator_naturality_left_assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
    associator_naturality_left, Functor.map_comp]
  simp only [Category.assoc]

/-- The first composite of two tensorators is natural in the second vector space. -/
theorem vectTensoratorAssocLeft_naturality_middle (c c' c'' : C) (V : FGModuleCat.{w} k)
    {V' V₁' : FGModuleCat.{w} k} (g : V' ⟶ V₁') (V'' : FGModuleCat.{w} k) :
    ((T.obj c).obj V ◁ (T.obj c').map g) ▷ (T.obj c'').obj V'' ≫
        vectTensoratorAssocLeft hT hC p c c' c'' V V₁' V'' =
      vectTensoratorAssocLeft hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (V ◁ g ▷ V'') := by
  unfold vectTensoratorAssocLeft
  rw [← comp_whiskerRight_assoc, vectTensorator_naturality_right, comp_whiskerRight_assoc,
    vectTensorator_naturality_left_assoc, NatTrans.naturality_assoc, ← Functor.map_comp,
    associator_naturality_middle, Functor.map_comp]
  simp only [Category.assoc]

/-- The first composite of two tensorators is natural in the third vector space. -/
theorem vectTensoratorAssocLeft_naturality_right (c c' c'' : C) (V V' : FGModuleCat.{w} k)
    {V'' V₁'' : FGModuleCat.{w} k} (g : V'' ⟶ V₁'') :
    ((T.obj c).obj V ⊗ (T.obj c').obj V') ◁ (T.obj c'').map g ≫
        vectTensoratorAssocLeft hT hC p c c' c'' V V' V₁'' =
      vectTensoratorAssocLeft hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (V ◁ V' ◁ g) := by
  unfold vectTensoratorAssocLeft
  rw [whisker_exchange_assoc, vectTensorator_naturality_right_assoc,
    NatTrans.naturality_assoc, ← Functor.map_comp, associator_naturality_right,
    Functor.map_comp]
  simp only [Category.assoc]

/-- The second composite of two tensorators is natural in the first vector space. -/
theorem vectTensoratorAssocRight_naturality_left (c c' c'' : C) {V V₁ : FGModuleCat.{w} k}
    (g : V ⟶ V₁) (V' V'' : FGModuleCat.{w} k) :
    ((T.obj c).map g ▷ (T.obj c').obj V') ▷ (T.obj c'').obj V'' ≫
        vectTensoratorAssocRight hT hC p c c' c'' V₁ V' V'' =
      vectTensoratorAssocRight hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (g ▷ (V' ⊗ V'')) := by
  unfold vectTensoratorAssocRight
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    vectTensorator_naturality_left]
  simp only [Category.assoc]

/-- The second composite of two tensorators is natural in the second vector space. -/
theorem vectTensoratorAssocRight_naturality_middle (c c' c'' : C) (V : FGModuleCat.{w} k)
    {V' V₁' : FGModuleCat.{w} k} (g : V' ⟶ V₁') (V'' : FGModuleCat.{w} k) :
    ((T.obj c).obj V ◁ (T.obj c').map g) ▷ (T.obj c'').obj V'' ≫
        vectTensoratorAssocRight hT hC p c c' c'' V V₁' V'' =
      vectTensoratorAssocRight hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (V ◁ g ▷ V'') := by
  unfold vectTensoratorAssocRight
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    vectTensorator_naturality_left, whiskerLeft_comp_assoc, vectTensorator_naturality_right]
  simp only [Category.assoc]

/-- The second composite of two tensorators is natural in the third vector space. -/
theorem vectTensoratorAssocRight_naturality_right (c c' c'' : C) (V V' : FGModuleCat.{w} k)
    {V'' V₁'' : FGModuleCat.{w} k} (g : V'' ⟶ V₁'') :
    ((T.obj c).obj V ⊗ (T.obj c').obj V') ◁ (T.obj c'').map g ≫
        vectTensoratorAssocRight hT hC p c c' c'' V V' V₁'' =
      vectTensoratorAssocRight hT hC p c c' c'' V V' V'' ≫
        (T.obj (c ⊗ c' ⊗ c'')).map (V ◁ V' ◁ g) := by
  unfold vectTensoratorAssocRight
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    vectTensorator_naturality_right, whiskerLeft_comp_assoc, vectTensorator_naturality_right]
  simp only [Category.assoc]

variable (hp : ∀ {c c' : C} (f : c ⟶ c'),
  (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (p c').hom = (p c).hom ≫ f)

include hp in
/-- At one-dimensional spaces the first composite of two tensorators is given by `p`. -/
theorem vectTensoratorAssocLeft_unit (c c' c'' : C) :
    vectTensoratorAssocLeft hT hC p c c' c'' (𝟙_ (FGModuleCat.{w} k))
        (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      (((p c).hom ⊗ₘ (p c').hom) ⊗ₘ (p c'').hom) ≫ (α_ c c' c'').hom ≫
        (p (c ⊗ c' ⊗ c'')).inv ≫ (T.obj (c ⊗ c' ⊗ c'')).map
          ((λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
            𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv) := by
  have hcoh : (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
      (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ▷ 𝟙_ (FGModuleCat.{w} k) ≫
        (α_ (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k))).hom =
      (λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
        𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv := by
    monoidal
  unfold vectTensoratorAssocLeft
  rw [vectTensorator_unit, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    vectTensorator_naturality_left_assoc, vectTensorator_unit, Category.assoc, Category.assoc,
    whiskerRight_comp_tensorHom_assoc, Iso.inv_hom_id, whiskerRight_comp_tensorHom_assoc,
    Category.comp_id, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    ← unitIso_inv_naturality_assoc p hp, ← Functor.map_comp, ← Functor.map_comp, hcoh]

/-- At one-dimensional spaces the second composite of two tensorators is given by `p`. -/
theorem vectTensoratorAssocRight_unit (c c' c'' : C) :
    vectTensoratorAssocRight hT hC p c c' c'' (𝟙_ (FGModuleCat.{w} k))
        (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) =
      (((p c).hom ⊗ₘ (p c').hom) ⊗ₘ (p c'').hom) ≫ (α_ c c' c'').hom ≫
        (p (c ⊗ c' ⊗ c'')).inv ≫ (T.obj (c ⊗ c' ⊗ c'')).map
          ((λ_ (𝟙_ (FGModuleCat.{w} k))).inv ≫
            𝟙_ (FGModuleCat.{w} k) ◁ (λ_ (𝟙_ (FGModuleCat.{w} k))).inv) := by
  unfold vectTensoratorAssocRight
  rw [vectTensorator_unit, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    vectTensorator_naturality_right, vectTensorator_unit, Category.assoc, Category.assoc,
    whiskerLeft_comp_tensorHom_assoc, Iso.inv_hom_id, whiskerLeft_comp_tensorHom_assoc,
    Category.comp_id, ← associator_naturality_assoc, ← Functor.map_comp]

include hp in
/-- The tensorator of a tensoring by vector spaces is associative: the two ways of
multiplying three factors `T (c, V)`, `T (c', V')`, `T (c'', V'')` agree, up to the
associators of `C` and of vector spaces. -/
theorem vectTensorator_associativity (c c' c'' : C) (V V' V'' : FGModuleCat.{w} k) :
    vectTensorator hT hC p c c' V V' ▷ (T.obj c'').obj V'' ≫
        vectTensorator hT hC p (c ⊗ c') c'' (V ⊗ V') V'' ≫
          (T.map (α_ c c' c'').hom).app ((V ⊗ V') ⊗ V'') ≫
            (T.obj (c ⊗ c' ⊗ c'')).map (α_ V V' V'').hom =
      (α_ ((T.obj c).obj V) ((T.obj c').obj V') ((T.obj c'').obj V'')).hom ≫
        (T.obj c).obj V ◁ vectTensorator hT hC p c' c'' V' V'' ≫
          vectTensorator hT hC p c (c' ⊗ c'') V (V' ⊗ V'') := by
  change vectTensoratorAssocLeft hT hC p c c' c'' V V' V'' =
    vectTensoratorAssocRight hT hC p c c' c'' V V' V''
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj c'' ⋙ tensorLeft ((T.obj c).obj V ⊗ (T.obj c').obj V'))
    (G' := tensorLeft V' ⋙ tensorLeft V ⋙ T.obj (c ⊗ c' ⊗ c''))
    ((hT.1 c'').comp (hC.1 _))
    (a := fun V'' => vectTensoratorAssocLeft hT hC p c c' c'' V V' V'')
    (b := fun V'' => vectTensoratorAssocRight hT hC p c c' c'' V V' V'')
    (fun g => vectTensoratorAssocLeft_naturality_right hT hC p c c' c'' V V' g)
    (fun g => vectTensoratorAssocRight_naturality_right hT hC p c c' c'' V V' g) ?_ V''
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj c' ⋙ tensorLeft ((T.obj c).obj V) ⋙
      tensorRight ((T.obj c'').obj (𝟙_ (FGModuleCat.{w} k))))
    (G' := tensorRight (𝟙_ (FGModuleCat.{w} k)) ⋙ tensorLeft V ⋙ T.obj (c ⊗ c' ⊗ c''))
    ((hT.1 c').comp ((hC.1 _).comp (hC.2 _)))
    (a := fun V' => vectTensoratorAssocLeft hT hC p c c' c'' V V' (𝟙_ (FGModuleCat.{w} k)))
    (b := fun V' => vectTensoratorAssocRight hT hC p c c' c'' V V' (𝟙_ (FGModuleCat.{w} k)))
    (fun g => vectTensoratorAssocLeft_naturality_middle hT hC p c c' c'' V g _)
    (fun g => vectTensoratorAssocRight_naturality_middle hT hC p c c' c'' V g _) ?_ V'
  refine FiniteModules.eq_of_naturality_of_unit
    (G := T.obj c ⋙ tensorRight ((T.obj c').obj (𝟙_ (FGModuleCat.{w} k))) ⋙
      tensorRight ((T.obj c'').obj (𝟙_ (FGModuleCat.{w} k))))
    (G' := tensorRight (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ⋙
      T.obj (c ⊗ c' ⊗ c''))
    ((hT.1 c).comp ((hC.2 _).comp (hC.2 _)))
    (a := fun V => vectTensoratorAssocLeft hT hC p c c' c'' V (𝟙_ (FGModuleCat.{w} k))
      (𝟙_ (FGModuleCat.{w} k)))
    (b := fun V => vectTensoratorAssocRight hT hC p c c' c'' V (𝟙_ (FGModuleCat.{w} k))
      (𝟙_ (FGModuleCat.{w} k)))
    (fun g => vectTensoratorAssocLeft_naturality_left hT hC p c c' c'' g _ _)
    (fun g => vectTensoratorAssocRight_naturality_left hT hC p c c' c'' g _ _) ?_ V
  exact (vectTensoratorAssocLeft_unit hT hC p hp c c' c'').trans
    (vectTensoratorAssocRight_unit hT hC p c c' c'').symm

include hp in
/-- The left unit law of the tensorator of a tensoring by vector spaces, the unit being the
inverse of `p` at the unit object. -/
theorem vectTensorator_left_unitality (c : C) (V : FGModuleCat.{w} k) :
    (λ_ ((T.obj c).obj V)).hom =
      (p (𝟙_ C)).inv ▷ (T.obj c).obj V ≫
        vectTensorator hT hC p (𝟙_ C) c (𝟙_ (FGModuleCat.{w} k)) V ≫
          (T.map (λ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ V) ≫ (T.obj c).map (λ_ V).hom := by
  refine FiniteModules.eq_of_naturality_of_unit (G := T.obj c ⋙ tensorLeft (𝟙_ C))
    (G' := T.obj c) ((hT.1 c).comp (hC.1 _))
    (a := fun V => (λ_ ((T.obj c).obj V)).hom)
    (b := fun V => (p (𝟙_ C)).inv ▷ (T.obj c).obj V ≫
        vectTensorator hT hC p (𝟙_ C) c (𝟙_ (FGModuleCat.{w} k)) V ≫
          (T.map (λ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ V) ≫ (T.obj c).map (λ_ V).hom)
    (fun g => leftUnitor_naturality _) (fun {V V'} g => ?_) ?_ V
  · change 𝟙_ C ◁ (T.obj c).map g ≫ (p (𝟙_ C)).inv ▷ (T.obj c).obj V' ≫
        vectTensorator hT hC p (𝟙_ C) c (𝟙_ (FGModuleCat.{w} k)) V' ≫
          (T.map (λ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ V') ≫ (T.obj c).map (λ_ V').hom =
      ((p (𝟙_ C)).inv ▷ (T.obj c).obj V ≫
        vectTensorator hT hC p (𝟙_ C) c (𝟙_ (FGModuleCat.{w} k)) V ≫
          (T.map (λ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ V) ≫ (T.obj c).map (λ_ V).hom) ≫
        (T.obj c).map g
    rw [whisker_exchange_assoc, vectTensorator_naturality_right_assoc,
      NatTrans.naturality_assoc, ← Functor.map_comp, leftUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]
  · change (λ_ ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))).hom =
      (p (𝟙_ C)).inv ▷ (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ≫
        vectTensorator hT hC p (𝟙_ C) c (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (λ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫
            (T.obj c).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom
    rw [vectTensorator_unit, Category.assoc, Category.assoc, whiskerRight_comp_tensorHom_assoc,
      Iso.inv_hom_id, id_tensorHom, NatTrans.naturality_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id, ← unitIso_inv_naturality p hp,
      leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

include hp in
/-- The right unit law of the tensorator of a tensoring by vector spaces, the unit being the
inverse of `p` at the unit object. -/
theorem vectTensorator_right_unitality (c : C) (V : FGModuleCat.{w} k) :
    (ρ_ ((T.obj c).obj V)).hom =
      (T.obj c).obj V ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p c (𝟙_ C) V (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (ρ_ c).hom).app (V ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫ (T.obj c).map (ρ_ V).hom := by
  refine FiniteModules.eq_of_naturality_of_unit (G := T.obj c ⋙ tensorRight (𝟙_ C))
    (G' := T.obj c) ((hT.1 c).comp (hC.2 _))
    (a := fun V => (ρ_ ((T.obj c).obj V)).hom)
    (b := fun V => (T.obj c).obj V ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p c (𝟙_ C) V (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (ρ_ c).hom).app (V ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫ (T.obj c).map (ρ_ V).hom)
    (fun g => rightUnitor_naturality _) (fun {V V'} g => ?_) ?_ V
  · change (T.obj c).map g ▷ 𝟙_ C ≫ (T.obj c).obj V' ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p c (𝟙_ C) V' (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (ρ_ c).hom).app (V' ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫ (T.obj c).map (ρ_ V').hom =
      ((T.obj c).obj V ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p c (𝟙_ C) V (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (ρ_ c).hom).app (V ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫ (T.obj c).map (ρ_ V).hom) ≫
        (T.obj c).map g
    rw [← whisker_exchange_assoc, vectTensorator_naturality_left_assoc,
      NatTrans.naturality_assoc, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp]
    simp only [Category.assoc]
  · change (ρ_ ((T.obj c).obj (𝟙_ (FGModuleCat.{w} k)))).hom =
      (T.obj c).obj (𝟙_ (FGModuleCat.{w} k)) ◁ (p (𝟙_ C)).inv ≫
        vectTensorator hT hC p c (𝟙_ C) (𝟙_ (FGModuleCat.{w} k)) (𝟙_ (FGModuleCat.{w} k)) ≫
          (T.map (ρ_ c).hom).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫
            (T.obj c).map (ρ_ (𝟙_ (FGModuleCat.{w} k))).hom
    rw [vectTensorator_unit, Category.assoc, Category.assoc, whiskerLeft_comp_tensorHom_assoc,
      Iso.inv_hom_id, tensorHom_id, NatTrans.naturality_assoc, ← Functor.map_comp,
      ← unitors_equal, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id,
      ← unitIso_inv_naturality p hp, rightUnitor_naturality_assoc, Iso.hom_inv_id,
      Category.comp_id]

end Laws

end TensorCat
