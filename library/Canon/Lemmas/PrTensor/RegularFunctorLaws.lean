/-
The regular central functor of a braided monoidal category in formulas, and the inverse
tensorators of a monoidal functor of two variables, braided for the componentwise braiding,
as a comparison of regular central functors.
-/
import Canon.Lemmas.PrTensor.CentralFunctor

/-!
# The regular central functors of a product: the laws for plain categories

Let `T : C × D ⥤ E` be a monoidal functor of two variables between braided monoidal
categories that is braided for the componentwise braiding, and let
`(x, y) ↦ (x, β_{x,-}) ⊗ (y, β_{-,y}⁻¹)` be the regular central functors of `C`, `D` and `E`.
The inverse tensorators `δ : T (x ⊗ y, x' ⊗ y') ⟶ T (x, x') ⊗ T (y, y')` of `T` are
natural, compatible with the tensorators and the units of the three regular central
functors, and carry the pair of half-braidings to the half-braiding.

* `PrTensorLemmas.regularFunctor_map_f`, `regularFunctor_obj_β_hom`, `regularFunctor_ε_f`,
  `regularFunctor_μ_f`: the regular central functor in formulas.
* `PrTensorLemmas.map_regularFunctor_map_comp_δ`, `ε_comp_map_regularFunctor_ε_comp_δ`,
  `μ_comp_map_regularFunctor_μ_comp_δ`, `δ_whiskerRight_comp_regularFunctor_β`: the four
  laws for a functor `T` of plain braided monoidal categories.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

section Hexagon

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] {P : Type u₂} [Category.{v₂} P]
  [MonoidalCategory P] (G : D ⥤ P) [G.Monoidal]

/-- A monoidal functor `G` that carries two exchange maps `s₁ : V ⊗ U ⟶ U ⊗ V` and
`s₂ : W ⊗ U ⟶ U ⊗ W` to exchange maps `s₁'` and `s₂'` of its values, through its
tensorators, carries the composite exchange `(W ⊗ V) ⊗ U ⟶ U ⊗ (W ⊗ V)` built from `s₁` and
`s₂` to the one built from `s₁'` and `s₂'`. -/
theorem μ_comp_map_swap_composite {W V U : D} (s₁ : V ⊗ U ⟶ U ⊗ V)
    (s₁' : G.obj V ⊗ G.obj U ⟶ G.obj U ⊗ G.obj V) (h₁ : μ G V U ≫ G.map s₁ = s₁' ≫ μ G U V)
    (s₂ : W ⊗ U ⟶ U ⊗ W) (s₂' : G.obj W ⊗ G.obj U ⟶ G.obj U ⊗ G.obj W)
    (h₂ : μ G W U ≫ G.map s₂ = s₂' ≫ μ G U W) :
    (μ G W V ▷ G.obj U) ≫ μ G (W ⊗ V) U ≫
        G.map ((α_ W V U).hom ≫ (W ◁ s₁) ≫ (α_ W U V).inv ≫ (s₂ ▷ V) ≫ (α_ U W V).hom) =
      (α_ (G.obj W) (G.obj V) (G.obj U)).hom ≫ (G.obj W ◁ s₁') ≫
        (α_ (G.obj W) (G.obj U) (G.obj V)).inv ≫ (s₂' ▷ G.obj V) ≫
          (α_ (G.obj U) (G.obj W) (G.obj V)).hom ≫ (G.obj U ◁ μ G W V) ≫ μ G U (W ⊗ V) := by
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_assoc, ← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, h₁, MonoidalCategory.whiskerLeft_comp_assoc,
    Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, h₂, comp_whiskerRight_assoc, Functor.LaxMonoidal.associativity]

/-- For a monoidal functor `G`, the unit map followed by the image of the inverse unitor of
the unit object and the inverse tensorator at two unit objects is the inverse unitor
followed by the unit map on both factors. -/
theorem ε_comp_map_leftUnitor_inv_comp_δ :
    ε G ≫ G.map (λ_ (𝟙_ D)).inv ≫ δ G (𝟙_ D) (𝟙_ D) = (λ_ (𝟙_ P)).inv ≫ (ε G ⊗ₘ ε G) := by
  have h : G.map (λ_ (𝟙_ D)).inv ≫ δ G (𝟙_ D) (𝟙_ D) =
      (λ_ (G.obj (𝟙_ D))).inv ≫ (ε G ▷ G.obj (𝟙_ D)) := by
    rw [Functor.OplaxMonoidal.left_unitality G (𝟙_ D), Category.assoc, Category.assoc,
      ← comp_whiskerRight, Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  rw [h, leftUnitor_inv_naturality_assoc, tensorHom_def']

end Hexagon

section ReverseProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  (T : C × D ⥤ E) [T.Monoidal]

/-- The direct product of two braidings. -/
@[instance_reducible]
private def prodBraidingOf (bC : BraidedCategory C) (bD : BraidedCategory D) :
    BraidedCategory (C × D) where
  braiding p q := (bC.braiding p.1 q.1).prod (bD.braiding p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (bC.braiding_naturality_right p.1 f.1) (bD.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (bC.braiding_naturality_left f.1 r.1) (bD.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (bC.hexagon_forward p.1 q.1 r.1) (bD.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (bC.hexagon_reverse p.1 q.1 r.1) (bD.hexagon_reverse p.2 q.2 r.2)

variable {T}

/-- A monoidal functor of two variables that is braided for the componentwise braiding is
also braided for the reversed braidings: its tensorators intertwine the image of the pair of
inverse braidings with the inverse braiding. -/
theorem μ_comp_map_braiding_inv_of_isProdBraided (hT : TensorCat.IsProdBraided T)
    (a b : C × D) :
    μ T a b ≫ T.map (Prod.mkHom (β_ b.1 a.1).inv (β_ b.2 a.2).inv) =
      (β_ (T.obj b) (T.obj a)).inv ≫ μ T b a := by
  have h := hT b.1 a.1 b.2 a.2
  have h1 : T.map (Prod.mkHom (β_ b.1 a.1).hom (β_ b.2 a.2).hom) ≫
      T.map (Prod.mkHom (β_ b.1 a.1).inv (β_ b.2 a.2).inv) = 𝟙 _ := by
    rw [← Functor.map_comp]
    have : (Prod.mkHom (β_ b.1 a.1).hom (β_ b.2 a.2).hom :
        ((b.1 ⊗ a.1, b.2 ⊗ a.2) : C × D) ⟶ (a.1 ⊗ b.1, a.2 ⊗ b.2)) ≫
        Prod.mkHom (β_ b.1 a.1).inv (β_ b.2 a.2).inv = 𝟙 _ :=
      Prod.ext (Iso.hom_inv_id _) (Iso.hom_inv_id _)
    rw [this, CategoryTheory.Functor.map_id]
  rw [Iso.eq_inv_comp, ← reassoc_of% h, h1]
  exact Category.comp_id _

/-- A monoidal functor `T` of two variables that is braided for the componentwise braiding
carries the pair of middle-four exchanges `(a ⊗ b) ⊗ (c ⊗ d) ⟶ (a ⊗ c) ⊗ (b ⊗ d)` for the
reversed braidings to the middle-four exchange of the values for the reversed braiding,
through its tensorators and inverse tensorators. -/
theorem μ_comp_map_tensorμ_reverse_comp_δ_of_isProdBraided (hT : TensorCat.IsProdBraided T)
    (a b c d : C × D) :
    μ T (a ⊗ b) (c ⊗ d) ≫
        T.map (Prod.mkHom (@tensorμ C _ _ (reverseBraiding C) a.1 b.1 c.1 d.1)
          (@tensorμ D _ _ (reverseBraiding D) a.2 b.2 c.2 d.2)) ≫ δ T (a ⊗ c) (b ⊗ d) =
      (δ T a b ⊗ₘ δ T c d) ≫
        @tensorμ E _ _ (reverseBraiding E) (T.obj a) (T.obj b) (T.obj c) (T.obj d) ≫
          (μ T a c ⊗ₘ μ T b d) := by
  have h : @tensorμ E _ _ (reverseBraiding E) (T.obj a) (T.obj b) (T.obj c) (T.obj d) ≫
        (μ T a c ⊗ₘ μ T b d) ≫ μ T (a ⊗ c) (b ⊗ d) =
      (μ T a b ⊗ₘ μ T c d) ≫ μ T (a ⊗ b) (c ⊗ d) ≫
        T.map (Prod.mkHom (@tensorμ C _ _ (reverseBraiding C) a.1 b.1 c.1 d.1)
          (@tensorμ D _ _ (reverseBraiding D) a.2 b.2 c.2 d.2)) :=
    @tensorμ_comp_μ_tensorHom_μ_comp_μ (C × D) _ _
      (prodBraidingOf (reverseBraiding C) (reverseBraiding D)) E _ _ (reverseBraiding E) T
      (@Functor.LaxBraided.mk (C × D) _ _
        (prodBraidingOf (reverseBraiding C) (reverseBraiding D)) E _ _ (reverseBraiding E) T
        inferInstance (fun a b => μ_comp_map_braiding_inv_of_isProdBraided hT a b)) a b c d
  rw [← cancel_epi (μ T a b ⊗ₘ μ T c d), ← reassoc_of% h, Functor.Monoidal.μ_δ,
    Category.comp_id, tensorHom_comp_tensorHom_assoc, Functor.Monoidal.μ_δ,
    Functor.Monoidal.μ_δ, id_tensorHom_id, Category.id_comp]

/-- A monoidal functor `T` of two variables that is braided for the componentwise braiding
carries the pair of exchanges `(w ⊗ v) ⊗ u ⟶ u ⊗ (w ⊗ v)`, given by the braiding of `w`
with `u` and the inverse braiding of `u` with `v`, to the same exchange of the values,
through its tensorators and inverse tensorators. -/
theorem δ_whiskerRight_comp_swap_composite_of_isProdBraided (hT : TensorCat.IsProdBraided T)
    (w v u : C × D) :
    (δ T w v ▷ T.obj u) ≫ (α_ (T.obj w) (T.obj v) (T.obj u)).hom ≫
        (T.obj w ◁ (β_ (T.obj u) (T.obj v)).inv) ≫ (α_ (T.obj w) (T.obj u) (T.obj v)).inv ≫
          ((β_ (T.obj w) (T.obj u)).hom ▷ T.obj v) ≫ (α_ (T.obj u) (T.obj w) (T.obj v)).hom =
      μ T (w ⊗ v) u ≫
        T.map (Prod.mkHom
          ((α_ w.1 v.1 u.1).hom ≫ (w.1 ◁ (β_ u.1 v.1).inv) ≫ (α_ w.1 u.1 v.1).inv ≫
            ((β_ w.1 u.1).hom ▷ v.1) ≫ (α_ u.1 w.1 v.1).hom)
          ((α_ w.2 v.2 u.2).hom ≫ (w.2 ◁ (β_ u.2 v.2).inv) ≫ (α_ w.2 u.2 v.2).inv ≫
            ((β_ w.2 u.2).hom ▷ v.2) ≫ (α_ u.2 w.2 v.2).hom)) ≫
          δ T u (w ⊗ v) ≫ (T.obj u ◁ δ T w v) := by
  have h : (μ T w v ▷ T.obj u) ≫ μ T (w ⊗ v) u ≫
        T.map (Prod.mkHom
          ((α_ w.1 v.1 u.1).hom ≫ (w.1 ◁ (β_ u.1 v.1).inv) ≫ (α_ w.1 u.1 v.1).inv ≫
            ((β_ w.1 u.1).hom ▷ v.1) ≫ (α_ u.1 w.1 v.1).hom)
          ((α_ w.2 v.2 u.2).hom ≫ (w.2 ◁ (β_ u.2 v.2).inv) ≫ (α_ w.2 u.2 v.2).inv ≫
            ((β_ w.2 u.2).hom ▷ v.2) ≫ (α_ u.2 w.2 v.2).hom)) =
      (α_ (T.obj w) (T.obj v) (T.obj u)).hom ≫ (T.obj w ◁ (β_ (T.obj u) (T.obj v)).inv) ≫
        (α_ (T.obj w) (T.obj u) (T.obj v)).inv ≫ ((β_ (T.obj w) (T.obj u)).hom ▷ T.obj v) ≫
          (α_ (T.obj u) (T.obj w) (T.obj v)).hom ≫ (T.obj u ◁ μ T w v) ≫ μ T u (w ⊗ v) :=
    μ_comp_map_swap_composite T (W := w) (V := v) (U := u)
      (Prod.mkHom (β_ u.1 v.1).inv (β_ u.2 v.2).inv) (β_ (T.obj u) (T.obj v)).inv
      (μ_comp_map_braiding_inv_of_isProdBraided hT v u)
      (Prod.mkHom (β_ w.1 u.1).hom (β_ w.2 u.2).hom) (β_ (T.obj w) (T.obj u)).hom
      (hT w.1 u.1 w.2 u.2)
  rw [← cancel_epi (μ T w v ▷ T.obj u), reassoc_of% h, Functor.Monoidal.μ_δ_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ, MonoidalCategory.whiskerLeft_id,
    Category.comp_id, ← comp_whiskerRight_assoc, Functor.Monoidal.μ_δ, id_whiskerRight,
    Category.id_comp]

end ReverseProduct

section RegularFunctor

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The regular central functor carries a pair of morphisms to their tensor product. -/
theorem regularFunctor_map_f {p q : C × C} (f : p ⟶ q) :
    ((regularFunctor C).map f).f = f.1 ⊗ₘ f.2 :=
  rfl

/-- The half-braiding of the value `x ⊗ y` of the regular central functor with an object
`c`: the braiding of `x` with `c` and the inverse braiding of `c` with `y`. -/
theorem regularFunctor_obj_β_hom (x y c : C) :
    (((regularFunctor C).obj (x, y)).2.β c).hom =
      (α_ x y c).hom ≫ (x ◁ (β_ c y).inv) ≫ (α_ x c y).inv ≫ ((β_ x c).hom ▷ y) ≫
        (α_ c x y).hom :=
  rfl

/-- The unit map of the regular central functor is the inverse unitor `𝟙 ⟶ 𝟙 ⊗ 𝟙`. -/
theorem regularFunctor_ε_f :
    (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (regularFunctor C)
      (regularFunctorMonoidal C).toLaxMonoidal).f = (λ_ (𝟙_ C)).inv := by
  have h := Functor.LaxMonoidal.comp_ε
    ((Center.ofBraided C).prod (@Center.ofBraided C _ _ (reverseBraiding C)))
    (tensor (Center C))
  have h' := congrArg Center.Hom.f h
  refine Eq.trans h' ?_
  simp
  change (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C)) = (λ_ (𝟙_ C)).inv
  simp

/-- The tensorator of the regular central functor at `(x, y)` and `(x', y')` is the
middle-four exchange `(x ⊗ y) ⊗ (x' ⊗ y') ⟶ (x ⊗ x') ⊗ (y ⊗ y')` for the reversed
braiding, which uses the inverse braiding of `x'` with `y`. -/
theorem regularFunctor_μ_f (p q : C × C) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor C)
      (regularFunctorMonoidal C).toLaxMonoidal p q).f =
      @tensorμ C _ _ (reverseBraiding C) p.1 p.2 q.1 q.2 := by
  have h := Functor.LaxMonoidal.comp_μ
    ((Center.ofBraided C).prod (@Center.ofBraided C _ _ (reverseBraiding C)))
    (tensor (Center C)) p q
  have h' := congrArg Center.Hom.f h
  refine Eq.trans h' ?_
  simp [tensorμ]
  change (α_ p.1 p.2 (q.1 ⊗ q.2)).hom ≫ (p.1 ◁ (α_ p.2 q.1 q.2).inv) ≫
    (p.1 ◁ (β_ q.1 p.2).inv ▷ q.2) ≫ (p.1 ◁ (α_ q.1 p.2 q.2).hom) ≫
      (α_ p.1 q.1 (p.2 ⊗ q.2)).inv ≫ (𝟙 (p.1 ⊗ q.1) ⊗ₘ 𝟙 (p.2 ⊗ q.2)) = _
  simp
  rfl

end RegularFunctor

section RegularProduct

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  (T : C × D ⥤ E) [T.Monoidal]

/-- The inverse tensorators `T (x ⊗ y, x' ⊗ y') ⟶ T (x, x') ⊗ T (y, y')` of a monoidal
functor of two variables are natural for the regular central functors. -/
theorem map_regularFunctor_map_comp_δ {p q : C × C} {p' q' : D × D} (f : p ⟶ q)
    (f' : p' ⟶ q') :
    T.map (Prod.mkHom ((regularFunctor C).map f).f ((regularFunctor D).map f').f) ≫
        δ T (q.1, q'.1) (q.2, q'.2) =
      δ T (p.1, p'.1) (p.2, p'.2) ≫
        ((regularFunctor E).map (Prod.mkHom (T.map (Prod.mkHom f.1 f'.1))
          (T.map (Prod.mkHom f.2 f'.2)))).f :=
  (δ_natural T (Prod.mkHom f.1 f'.1) (Prod.mkHom f.2 f'.2)).symm

/-- The inverse tensorator of a monoidal functor `T` of two variables at the unit objects
is compatible with the unit maps of `T` and of the regular central functors. -/
theorem ε_comp_map_regularFunctor_ε_comp_δ :
    ε T ≫ T.map (Prod.mkHom
          (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (regularFunctor C)
            (regularFunctorMonoidal C).toLaxMonoidal).f
          (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (regularFunctor D)
            (regularFunctorMonoidal D).toLaxMonoidal).f) ≫
        δ T (𝟙_ C, 𝟙_ D) (𝟙_ C, 𝟙_ D) =
      (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (regularFunctor E)
          (regularFunctorMonoidal E).toLaxMonoidal).f ≫
        ((regularFunctor E).map (Prod.mkHom (ε T) (ε T))).f := by
  rw [regularFunctor_ε_f, regularFunctor_ε_f, regularFunctor_ε_f]
  exact ε_comp_map_leftUnitor_inv_comp_δ T

variable {T}

/-- The inverse tensorators `T (x ⊗ y, x' ⊗ y') ⟶ T (x, x') ⊗ T (y, y')` of a monoidal
functor `T` of two variables that is braided for the componentwise braiding are compatible
with the tensorators of `T` and of the regular central functors. -/
theorem μ_comp_map_regularFunctor_μ_comp_δ (hT : TensorCat.IsProdBraided T) (p q : C × C)
    (p' q' : D × D) :
    μ T (p.1 ⊗ p.2, p'.1 ⊗ p'.2) (q.1 ⊗ q.2, q'.1 ⊗ q'.2) ≫
        T.map (Prod.mkHom
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor C)
            (regularFunctorMonoidal C).toLaxMonoidal p q).f
          (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor D)
            (regularFunctorMonoidal D).toLaxMonoidal p' q').f) ≫
          δ T (p.1 ⊗ q.1, p'.1 ⊗ q'.1) (p.2 ⊗ q.2, p'.2 ⊗ q'.2) =
      (δ T (p.1, p'.1) (p.2, p'.2) ⊗ₘ δ T (q.1, q'.1) (q.2, q'.2)) ≫
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (regularFunctor E)
            (regularFunctorMonoidal E).toLaxMonoidal (T.obj (p.1, p'.1), T.obj (p.2, p'.2))
            (T.obj (q.1, q'.1), T.obj (q.2, q'.2))).f ≫
          ((regularFunctor E).map (Prod.mkHom (μ T (p.1, p'.1) (q.1, q'.1))
            (μ T (p.2, p'.2) (q.2, q'.2)))).f := by
  rw [regularFunctor_μ_f, regularFunctor_μ_f, regularFunctor_μ_f, regularFunctor_map_f]
  exact μ_comp_map_tensorμ_reverse_comp_δ_of_isProdBraided hT (p.1, p'.1) (p.2, p'.2)
    (q.1, q'.1) (q.2, q'.2)

/-- Under the inverse tensorators `T (x ⊗ y, x' ⊗ y') ⟶ T (x, x') ⊗ T (y, y')` of a
monoidal functor `T` of two variables that is braided for the componentwise braiding, the
half-braiding of the value of the regular central functor at `(T (x, x'), T (y, y'))` with
`T (c, c')` is the image of the pair of half-braidings of the values at `(x, y)` with `c`
and at `(x', y')` with `c'`. -/
theorem δ_whiskerRight_comp_regularFunctor_β (hT : TensorCat.IsProdBraided T) (p : C × C)
    (p' : D × D) (c : C) (c' : D) :
    (δ T (p.1, p'.1) (p.2, p'.2) ▷ T.obj (c, c')) ≫
        (((regularFunctor E).obj (T.obj (p.1, p'.1), T.obj (p.2, p'.2))).2.β
          (T.obj (c, c'))).hom =
      μ T (p.1 ⊗ p.2, p'.1 ⊗ p'.2) (c, c') ≫
        T.map (Prod.mkHom (((regularFunctor C).obj p).2.β c).hom
            (((regularFunctor D).obj p').2.β c').hom) ≫
          δ T (c, c') (p.1 ⊗ p.2, p'.1 ⊗ p'.2) ≫
            (T.obj (c, c') ◁ δ T (p.1, p'.1) (p.2, p'.2)) := by
  exact δ_whiskerRight_comp_swap_composite_of_isProdBraided hT (p.1, p'.1) (p.2, p'.2) (c, c')

end RegularProduct

end PrTensorLemmas
