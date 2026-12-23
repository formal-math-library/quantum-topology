/-
The regular central functor restricted along a braided functor, and the two central functors
from the representations of the group of signs to the Drinfeld centre of the representations
of the Klein four-group given by the flip and by the twisted braiding.
-/
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.TensorCat.FunctorExamples

/-!
# Central functors restricted along a braided functor

* `PrTensorLemmas.restrictedRegularFunctor J`: for a braided functor `J : C ⥤ D`, the functor
  `(a, b) ↦ (J a, β_{J a,-}) ⊗ (J b, β_{-,J b}⁻¹)` from `C × C` to the Drinfeld centre of
  `D`. It is monoidal, braided for the braiding of `C` and its reverse, and cocontinuous and
  linear in each variable when `J` is cocontinuous and linear.
* `PrTensorLemmas.inflSnd k`: inflation of the representations of the group of signs `ℤˣ` to
  the Klein four-group `ℤˣ × ℤˣ` along the second projection. It is braided for the flips
  (`TensorCat.FunctorExamples.resBraided`), and also from the flip to the twisted braiding
  of the Klein four-group (`inflSndBraidedKlein`), because the twisted braiding of an
  inflated representation with any representation is the flip (`kleinBraiding_inflSnd`).
* `PrTensorLemmas.inflFlipFunctor k`, `PrTensorLemmas.inflKleinFunctor k`: the regular
  central functors of the flip and of the twisted braiding of the representations of the
  Klein four-group, restricted along `inflSnd k`. They have the same tensorators
  (`inflFlipFunctor_μ_f`, `inflKleinFunctor_μ_f`) and the same unit maps
  (`inflFlipFunctor_ε_f`, `inflKleinFunctor_ε_f`).
* `PrTensorLemmas.inflFlipHalfBraiding k x y`, `PrTensorLemmas.inflKleinHalfBraiding k x y`:
  the half-braidings of their values at `(x, y)`, two half-braidings of the same object;
  they differ (`inflFlipHalfBraiding_β_hom_ne`).
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open Functor.LaxMonoidal

universe u

section Unit

variable {E : Type*} [Category* E] [MonoidalCategory E]

/-- Two morphisms that agree after tensoring on the left with an object isomorphic to the
unit object are equal. -/
theorem eq_of_whiskerLeft_eq {u w w' : E} (i : 𝟙_ E ≅ u) (f g : w ⟶ w')
    (h : u ◁ f = u ◁ g) : f = g := by
  have h1 := whisker_exchange i.hom f
  have h2 := whisker_exchange i.hom g
  rw [h] at h1
  have h3 : 𝟙_ E ◁ f = 𝟙_ E ◁ g := (cancel_mono (i.hom ▷ w')).1 (h1.trans h2.symm)
  rw [id_whiskerLeft, id_whiskerLeft] at h3
  exact (cancel_mono (λ_ w').inv).1 ((cancel_epi (λ_ w).hom).1 h3)

end Unit

section Res

variable (k : Type u) [Field k] {G H : Type} [Monoid G] [Monoid H] (f : G →* H)

/-- Restriction of representations along a monoid homomorphism is cocontinuous and linear. -/
theorem isCocontinuousLinear_res :
    PrTensor.IsCocontinuousLinear k (Action.res (ModuleCat.{u} k) f) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have h : PreservesColimitsOfSize.{u, u}
      (Action.res (ModuleCat.{u} k) f ⋙ Action.forget (ModuleCat.{u} k) G) :=
    (inferInstance : PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) H))
  exact preservesColimits_of_reflects_of_preserves (Action.res (ModuleCat.{u} k) f)
    (Action.forget (ModuleCat.{u} k) G)

end Res

section Restricted

variable {C : Type*} [Category* C] [MonoidalCategory C] [bC : BraidedCategory C]
  {D : Type*} [Category* D] [MonoidalCategory D] [bD : BraidedCategory D]

/-- A braided functor is compatible with the inverse braidings. -/
theorem μ_comp_map_braiding_inv (J : C ⥤ D) [J.Braided] (X Y : C) :
    μ J X Y ≫ J.map (β_ Y X).inv = (β_ (J.obj Y) (J.obj X)).inv ≫ μ J Y X := by
  have h := Functor.LaxBraided.braided (F := J) Y X
  rw [Iso.eq_inv_comp, ← reassoc_of% h, ← J.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- A braided functor is braided for the reverse braidings of its source and target. -/
@[instance_reducible]
def braidedReverse (J : C ⥤ D) [J.Braided] :
    @Functor.Braided C _ _ (reverseBraiding C) D _ _ (reverseBraiding D) J :=
  letI : BraidedCategory C := reverseBraiding C
  letI : BraidedCategory D := reverseBraiding D
  { braided := fun X Y => @μ_comp_map_braiding_inv C _ _ bC D _ _ bD J _ X Y }

variable (J : C ⥤ D)

/-- The regular central functor of `D` restricted along a functor `J : C ⥤ D`:
`(a, b) ↦ (J a, β_{J a,-}) ⊗ (J b, β_{-,J b}⁻¹)`, from `C × C` to the Drinfeld centre
of `D`. -/
noncomputable def restrictedRegularFunctor : C × C ⥤ Center D :=
  J.prod J ⋙ regularFunctor D

variable [J.Braided]

/-- The regular central functor restricted along a braided functor is monoidal. -/
@[instance_reducible]
noncomputable def restrictedRegularFunctorMonoidal :
    (restrictedRegularFunctor J).Monoidal :=
  letI := regularFunctorMonoidal D
  inferInstanceAs ((J.prod J ⋙ regularFunctor D).Monoidal)

/-- The regular central functor of `D` restricted along a braided functor `J : C ⥤ D` is
braided on `C × C` with the braiding of `C` on the first factor and its reverse on the
second. -/
theorem isProdBraided_restrictedRegularFunctor :
    @TensorCat.IsProdBraided C _ _ _ C _ _ (reverseBraiding C) (Center D) _ _ _
      (restrictedRegularFunctor J) (restrictedRegularFunctorMonoidal J) :=
  @TensorCat.prod_braided_comp_braiding D _ _ D _ _ (Center D) _ _ _ (reverseBraiding D) _
    C _ _ _ C _ _ (reverseBraiding C) J J _ (braidedReverse J) (regularFunctor D)
    (regularFunctorMonoidal D) (isProdBraided_regularFunctor D)

/-- The tensorator of the regular central functor of `D` restricted along a braided functor
`J` is, on underlying morphisms, the exchange of the two middle factors by the inverse
braiding of `D` followed by the tensorators of `J`. -/
theorem restrictedRegularFunctor_μ_f (p q : C × C) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (restrictedRegularFunctor J)
      (restrictedRegularFunctorMonoidal J).toLaxMonoidal p q).f =
      @tensorμ D _ _ (reverseBraiding D) (J.obj p.1) (J.obj p.2) (J.obj q.1) (J.obj q.2) ≫
        (μ J p.1 q.1 ⊗ₘ μ J p.2 q.2) := by
  let := regularFunctorMonoidal D
  have h := Functor.LaxMonoidal.comp_μ (J.prod J) (regularFunctor D) p q
  refine (congrArg Center.Hom.f h).trans ?_
  exact congrArg₂ (· ≫ ·) (regularFunctor_μ_f D _ _) rfl

/-- The unit map of the regular central functor of `D` restricted along a braided functor
`J` is, on underlying morphisms, the inverse unitor of the unit object of `D` followed by
the unit maps of `J`. -/
theorem restrictedRegularFunctor_ε_f :
    (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (restrictedRegularFunctor J)
      (restrictedRegularFunctorMonoidal J).toLaxMonoidal).f =
      (λ_ (𝟙_ D)).inv ≫ (ε J ⊗ₘ ε J) := by
  let := regularFunctorMonoidal D
  have h := Functor.LaxMonoidal.comp_ε (J.prod J) (regularFunctor D)
  refine (congrArg Center.Hom.f h).trans ?_
  exact congrArg₂ (· ≫ ·) (regularFunctor_ε_f D) rfl

end Restricted

section RestrictedBilinear

open PrTensor

variable {k : Type u} [Field k] (S B : BrTensCat k) (J : S.carrier ⥤ B.carrier)

/-- The regular central functor of a braided tensor category `B` in the presentable setting,
restricted along a cocontinuous linear functor, is, after forgetting the half-braidings,
cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_restrictedRegularFunctor (hJ : IsCocontinuousLinear k J) :
    IsCocontinuousBilinear k (Functor.curry.obj
      (restrictedRegularFunctor J ⋙ Center.forget B.carrier)) := by
  obtain ⟨hl, hr⟩ := B.isPrTensor.isCocontinuousBilinear_curriedTensor
  refine ⟨fun a => isCocontinuousLinear_of_iso k ?_ (hJ.comp k (hl (J.obj a))),
    fun b => isCocontinuousLinear_of_iso k ?_ (hJ.comp k (hr (J.obj b)))⟩
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      change (J.obj a ◁ J.map f) ≫ 𝟙 _ = 𝟙 _ ≫ (J.map (𝟙 a) ⊗ₘ J.map f)
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, id_tensorHom])
  · exact NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      change (J.map f ▷ J.obj b) ≫ 𝟙 _ = 𝟙 _ ≫ (J.map f ⊗ₘ J.map (𝟙 b))
      rw [Category.comp_id, Category.id_comp, CategoryTheory.Functor.map_id, tensorHom_id])

end RestrictedBilinear

section Klein

variable (k : Type u) [Field k]

/-- Inflation of the representations of the group of signs `ℤˣ` to the Klein four-group
`ℤˣ × ℤˣ` along the second projection. -/
noncomputable abbrev inflSnd :
    Action (ModuleCat.{u} k) ℤˣ ⥤ Action (ModuleCat.{u} k) (ℤˣ × ℤˣ) :=
  Action.res (ModuleCat.{u} k) (MonoidHom.snd ℤˣ ℤˣ)

attribute [local instance] TensorCat.FunctorExamples.resMonoidal
  TensorCat.FunctorExamples.resBraided

/-- The regular central functor of the representations of the Klein four-group with the
flip, restricted along inflation along the second projection: a functor from pairs of
representations of the group of signs to the Drinfeld centre of the representations of the
Klein four-group. -/
noncomputable def inflFlipFunctor :
    Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ ⥤
      Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :=
  restrictedRegularFunctor (inflSnd k)

/-- The functor `inflFlipFunctor k` is monoidal. -/
@[instance_reducible]
noncomputable def inflFlipFunctorMonoidal : (inflFlipFunctor k).Monoidal :=
  restrictedRegularFunctorMonoidal (inflSnd k)

/-- The functor `inflFlipFunctor k` is braided, for the flip on the first factor and its
reverse on the second. -/
theorem isProdBraided_inflFlipFunctor :
    @TensorCat.IsProdBraided (Action (ModuleCat.{u} k) ℤˣ) _ _ _ (Action (ModuleCat.{u} k) ℤˣ)
      _ _ (reverseBraiding (Action (ModuleCat.{u} k) ℤˣ))
      (Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) _ _ _ (inflFlipFunctor k)
      (inflFlipFunctorMonoidal k) :=
  isProdBraided_restrictedRegularFunctor (inflSnd k)

/-- The functor `inflFlipFunctor k` is, after forgetting the half-braidings, cocontinuous
and linear in each variable. -/
theorem isCocontinuousBilinear_inflFlipFunctor :
    PrTensor.IsCocontinuousBilinear k (Functor.curry.obj
      (inflFlipFunctor k ⋙ Center.forget (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))) :=
  isCocontinuousBilinear_restrictedRegularFunctor (repBrTensCat k ℤˣ)
    (repBrTensCat k (ℤˣ × ℤˣ)) (inflSnd k) (isCocontinuousLinear_res k _)

/-- The tensorator of `inflFlipFunctor k` is, on underlying morphisms, the exchange of the
two middle factors by the flip. -/
theorem inflFlipFunctor_μ_f (x y : Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (inflFlipFunctor k)
      (inflFlipFunctorMonoidal k).toLaxMonoidal x y).f =
      @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj x.1) ((inflSnd k).obj x.2) ((inflSnd k).obj y.1)
        ((inflSnd k).obj y.2) :=
  (restrictedRegularFunctor_μ_f (inflSnd k) x y).trans
    ((congrArg (fun t => @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj x.1) ((inflSnd k).obj x.2) ((inflSnd k).obj y.1)
        ((inflSnd k).obj y.2) ≫ t)
      (id_tensorHom_id ((inflSnd k).obj x.1 ⊗ (inflSnd k).obj y.1)
        ((inflSnd k).obj x.2 ⊗ (inflSnd k).obj y.2))).trans (Category.comp_id _))

/-- The unit map of `inflFlipFunctor k` is, on underlying morphisms, the inverse unitor of
the unit object. -/
theorem inflFlipFunctor_ε_f :
    (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (inflFlipFunctor k)
      (inflFlipFunctorMonoidal k).toLaxMonoidal).f =
      (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv :=
  (restrictedRegularFunctor_ε_f (inflSnd k)).trans
    ((congrArg (fun t => (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv ≫ t)
      (id_tensorHom_id (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))))).trans (Category.comp_id _))

/-- The half-braiding of the value of `inflFlipFunctor k` at a pair `(x, y)` of
representations of the group of signs, as a half-braiding of the tensor product of their
inflations: `β_{x,-}` followed by `β_{-,y}⁻¹` for the flip `β`. -/
noncomputable def inflFlipHalfBraiding (x y : Action (ModuleCat.{u} k) ℤˣ) :
    HalfBraiding ((inflSnd k).obj x ⊗ (inflSnd k).obj y) :=
  ((inflFlipFunctor k).obj (x, y)).2

/-- The half-braiding `inflFlipHalfBraiding k x y` with a representation `U` of the Klein
four-group, in terms of the flip. -/
theorem inflFlipHalfBraiding_β_hom (x y : Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((inflFlipHalfBraiding k x y).β U).hom =
      (α_ ((inflSnd k).obj x) ((inflSnd k).obj y) U).hom ≫
        ((inflSnd k).obj x ◁ (β_ U ((inflSnd k).obj y)).inv) ≫
          (α_ ((inflSnd k).obj x) U ((inflSnd k).obj y)).inv ≫
            ((β_ ((inflSnd k).obj x) U).hom ▷ (inflSnd k).obj y) ≫
              (α_ U ((inflSnd k).obj x) ((inflSnd k).obj y)).hom :=
  regularFunctor_obj_β_hom (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ((inflSnd k).obj x)
    ((inflSnd k).obj y) U

variable [NeZero (2 : k)]

/-- The twisted braiding of the representations of the Klein four-group, of a representation
inflated along the second projection with any representation, is the flip: the generator
`(-1, 1)` acts trivially on an inflated representation. -/
theorem kleinBraiding_inflSnd (a : Action (ModuleCat.{u} k) ℤˣ)
    (y : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    (kleinBraiding k).braiding ((inflSnd k).obj a) y = β_ ((inflSnd k).obj a) y := by
  refine Iso.ext (Action.Hom.ext (ModuleCat.hom_ext ?_))
  have h1 : (((inflSnd k).obj a).ρ ((-1, 1) : ℤˣ × ℤˣ)).hom = LinearMap.id := by
    change (a.ρ (1 : ℤˣ)).hom = LinearMap.id
    rw [map_one]
    rfl
  change twistedFlipₗ (((inflSnd k).obj a).ρ ((-1, 1) : ℤˣ × ℤˣ)).hom
    (y.ρ ((1, -1) : ℤˣ × ℤˣ)).hom = _
  rw [h1, twistedFlipₗ_id_left]
  rfl

/-- Inflation along the second projection is braided from the flip of the representations
of the group of signs to the twisted braiding of the representations of the Klein
four-group. -/
@[instance_reducible]
noncomputable def inflSndBraidedKlein :
    letI : BraidedCategory (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) := kleinBraiding k
    (inflSnd k).Braided :=
  letI : BraidedCategory (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) := kleinBraiding k
  { braided := fun X Y =>
      ((TensorCat.FunctorExamples.resBraided (ModuleCat.{u} k)
          (MonoidHom.snd ℤˣ ℤˣ)).braided X Y).trans
        (congrArg (fun b : (inflSnd k).obj X ⊗ (inflSnd k).obj Y ≅
            (inflSnd k).obj Y ⊗ (inflSnd k).obj X => b.hom ≫ μ (inflSnd k) Y X)
          (kleinBraiding_inflSnd k X ((inflSnd k).obj Y)).symm) }

/-- The regular central functor of the representations of the Klein four-group with the
twisted braiding, restricted along inflation along the second projection: a functor from
pairs of representations of the group of signs to the Drinfeld centre of the representations
of the Klein four-group. -/
noncomputable def inflKleinFunctor :
    Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ ⥤
      Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :=
  @restrictedRegularFunctor _ _ _ _ _ (kleinBraiding k) (inflSnd k)

/-- The functor `inflKleinFunctor k` is monoidal. -/
@[instance_reducible]
noncomputable def inflKleinFunctorMonoidal : (inflKleinFunctor k).Monoidal :=
  @restrictedRegularFunctorMonoidal _ _ _ _ _ _ _ (kleinBraiding k) (inflSnd k)
    (inflSndBraidedKlein k)

/-- The functor `inflKleinFunctor k` is braided, for the flip on the first factor and its
reverse on the second. -/
theorem isProdBraided_inflKleinFunctor :
    @TensorCat.IsProdBraided (Action (ModuleCat.{u} k) ℤˣ) _ _ _ (Action (ModuleCat.{u} k) ℤˣ)
      _ _ (reverseBraiding (Action (ModuleCat.{u} k) ℤˣ))
      (Center (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) _ _ _ (inflKleinFunctor k)
      (inflKleinFunctorMonoidal k) :=
  @isProdBraided_restrictedRegularFunctor _ _ _ _ _ _ _ (kleinBraiding k) (inflSnd k)
    (inflSndBraidedKlein k)

/-- The functor `inflKleinFunctor k` is, after forgetting the half-braidings, cocontinuous
and linear in each variable. -/
theorem isCocontinuousBilinear_inflKleinFunctor :
    PrTensor.IsCocontinuousBilinear k (Functor.curry.obj
      (inflKleinFunctor k ⋙ Center.forget (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))) :=
  isCocontinuousBilinear_restrictedRegularFunctor (repBrTensCat k ℤˣ) (kleinBrTensCat k)
    (inflSnd k) (isCocontinuousLinear_res k _)

/-- The exchange of the two middle factors by the inverse of the twisted braiding is the
exchange by the flip when the third factor is an inflated representation. -/
theorem tensorμ_reverse_klein_inflSnd (x₁ x₂ y₂ : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))
    (a : Action (ModuleCat.{u} k) ℤˣ) :
    @tensorμ _ _ _ (@reverseBraiding _ _ _ (kleinBraiding k)) x₁ x₂ ((inflSnd k).obj a) y₂ =
      @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))) x₁ x₂
        ((inflSnd k).obj a) y₂ :=
  congrArg (fun b : x₂ ⊗ (inflSnd k).obj a ≅ (inflSnd k).obj a ⊗ x₂ =>
    (α_ x₁ x₂ ((inflSnd k).obj a ⊗ y₂)).hom ≫ (x₁ ◁ (α_ x₂ ((inflSnd k).obj a) y₂).inv) ≫
      (x₁ ◁ b.hom ▷ y₂) ≫ (x₁ ◁ (α_ ((inflSnd k).obj a) x₂ y₂).hom) ≫
        (α_ x₁ ((inflSnd k).obj a) (x₂ ⊗ y₂)).inv)
    (congrArg Iso.symm (kleinBraiding_inflSnd k a x₂))

/-- The tensorator of `inflKleinFunctor k` is, on underlying morphisms, the exchange of the
two middle factors by the flip: the same as for `inflFlipFunctor k`. -/
theorem inflKleinFunctor_μ_f
    (x y : Action (ModuleCat.{u} k) ℤˣ × Action (ModuleCat.{u} k) ℤˣ) :
    (@Functor.LaxMonoidal.μ _ _ _ _ _ _ (inflKleinFunctor k)
      (inflKleinFunctorMonoidal k).toLaxMonoidal x y).f =
      @tensorμ _ _ _ (reverseBraiding (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        ((inflSnd k).obj x.1) ((inflSnd k).obj x.2) ((inflSnd k).obj y.1)
        ((inflSnd k).obj y.2) :=
  (@restrictedRegularFunctor_μ_f (Action (ModuleCat.{u} k) ℤˣ) _ _ _
    (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) _ _ (kleinBraiding k) (inflSnd k)
    (inflSndBraidedKlein k) x y).trans
    (((congrArg (fun t => @tensorμ _ _ _ (@reverseBraiding _ _ _ (kleinBraiding k))
        ((inflSnd k).obj x.1) ((inflSnd k).obj x.2) ((inflSnd k).obj y.1)
        ((inflSnd k).obj y.2) ≫ t)
      (id_tensorHom_id ((inflSnd k).obj x.1 ⊗ (inflSnd k).obj y.1)
        ((inflSnd k).obj x.2 ⊗ (inflSnd k).obj y.2))).trans (Category.comp_id _)).trans
      (tensorμ_reverse_klein_inflSnd k _ _ _ _))

/-- The unit map of `inflKleinFunctor k` is, on underlying morphisms, the inverse unitor of
the unit object: the same as for `inflFlipFunctor k`. -/
theorem inflKleinFunctor_ε_f :
    (@Functor.LaxMonoidal.ε _ _ _ _ _ _ (inflKleinFunctor k)
      (inflKleinFunctorMonoidal k).toLaxMonoidal).f =
      (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv :=
  (@restrictedRegularFunctor_ε_f (Action (ModuleCat.{u} k) ℤˣ) _ _ _
    (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) _ _ (kleinBraiding k) (inflSnd k)
    (inflSndBraidedKlein k)).trans
    ((congrArg (fun t => (λ_ (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))).inv ≫ t)
      (id_tensorHom_id (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)))
        (𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ))))).trans (Category.comp_id _))

/-- The half-braiding of the value of `inflKleinFunctor k` at a pair `(x, y)` of
representations of the group of signs, as a half-braiding of the tensor product of their
inflations: `β_{x,-}` followed by `β_{-,y}⁻¹` for the twisted braiding `β`. It is a
half-braiding of the same object as `inflFlipHalfBraiding k x y`. -/
noncomputable def inflKleinHalfBraiding (x y : Action (ModuleCat.{u} k) ℤˣ) :
    HalfBraiding ((inflSnd k).obj x ⊗ (inflSnd k).obj y) :=
  ((inflKleinFunctor k).obj (x, y)).2

/-- The half-braiding `inflKleinHalfBraiding k x y` with a representation `U` of the Klein
four-group: the flip of the inflation of `x` with `U`, and the inverse of the twisted
braiding of `U` with the inflation of `y`. -/
theorem inflKleinHalfBraiding_β_hom (x y : Action (ModuleCat.{u} k) ℤˣ)
    (U : Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) :
    ((inflKleinHalfBraiding k x y).β U).hom =
      (α_ ((inflSnd k).obj x) ((inflSnd k).obj y) U).hom ≫
        ((inflSnd k).obj x ◁ ((kleinBraiding k).braiding U ((inflSnd k).obj y)).inv) ≫
          (α_ ((inflSnd k).obj x) U ((inflSnd k).obj y)).inv ≫
            ((β_ ((inflSnd k).obj x) U).hom ▷ (inflSnd k).obj y) ≫
              (α_ U ((inflSnd k).obj x) ((inflSnd k).obj y)).hom :=
  (@regularFunctor_obj_β_hom (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) _ _ (kleinBraiding k)
    ((inflSnd k).obj x) ((inflSnd k).obj y) U).trans
    (congrArg (fun b : (inflSnd k).obj x ⊗ U ≅ U ⊗ (inflSnd k).obj x =>
      (α_ ((inflSnd k).obj x) ((inflSnd k).obj y) U).hom ≫
        ((inflSnd k).obj x ◁ ((kleinBraiding k).braiding U ((inflSnd k).obj y)).inv) ≫
          (α_ ((inflSnd k).obj x) U ((inflSnd k).obj y)).inv ≫
            (b.hom ▷ (inflSnd k).obj y) ≫
              (α_ U ((inflSnd k).obj x) ((inflSnd k).obj y)).hom)
      (kleinBraiding_inflSnd k x U))

/-- For representations `x` and `y` of the group of signs with the inflation of `x`
isomorphic to the unit object and that of `y` to the second sign character of the Klein
four-group, the half-braidings `inflFlipHalfBraiding k x y` and `inflKleinHalfBraiding k x y`
differ at the first sign character: otherwise the twisted braiding of the two sign
characters would be the flip. -/
theorem inflFlipHalfBraiding_β_hom_ne (x y : Action (ModuleCat.{u} k) ℤˣ)
    (i : 𝟙_ (Action (ModuleCat.{u} k) (ℤˣ × ℤˣ)) ≅ (inflSnd k).obj x)
    (e : (inflSnd k).obj y ≅ charRep (kleinChar₂ k)) :
    ((inflFlipHalfBraiding k x y).β (charRep (kleinChar₁ k))).hom ≠
      ((inflKleinHalfBraiding k x y).β (charRep (kleinChar₁ k))).hom := by
  intro h1
  have h2 := (inflFlipHalfBraiding_β_hom k x y (charRep (kleinChar₁ k))).symm.trans
    (h1.trans (inflKleinHalfBraiding_β_hom k x y (charRep (kleinChar₁ k))))
  have h3 := (cancel_mono _).1 ((cancel_epi _).1 h2)
  have h4 := eq_of_whiskerLeft_eq i _ _ h3
  have h5 : (β_ (charRep (kleinChar₁ k)) ((inflSnd k).obj y)).hom =
      ((kleinBraiding k).braiding (charRep (kleinChar₁ k)) ((inflSnd k).obj y)).hom :=
    (Iso.inv_eq_inv _ _).1 h4
  have n1 := BraidedCategory.braiding_naturality_right (charRep (kleinChar₁ k)) e.hom
  have n2 := @BraidedCategory.braiding_naturality_right _ _ _ (kleinBraiding k)
    (charRep (kleinChar₁ k)) _ _ e.hom
  rw [h5] at n1
  have h6 : (β_ (charRep (kleinChar₁ k)) (charRep (kleinChar₂ k))).hom =
      ((kleinBraiding k).braiding (charRep (kleinChar₁ k)) (charRep (kleinChar₂ k))).hom :=
    (cancel_epi (charRep (kleinChar₁ k) ◁ e.hom)).1 (n1.trans n2.symm)
  have h7 : (kleinBraiding k).braiding (charRep (kleinChar₂ k)) (charRep (kleinChar₁ k)) =
      β_ (charRep (kleinChar₂ k)) (charRep (kleinChar₁ k)) :=
    kleinBraiding_inflSnd k (charRep ((Int.castRingHom k : ℤ →* k).comp (Units.coeHom ℤ)))
      (charRep (kleinChar₁ k))
  refine kleinBraiding_not_symmetric k ?_
  rw [← h6, h7]
  exact SymmetricCategory.symmetry _ _

end Klein

end PrTensorLemmas
