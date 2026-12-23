/-
Local modules over a separable commutative algebra and the centralizer of the central functor:
the braided equivalence and the free local modules.
-/
import Canon.Lemmas.DrinfeldCenter.CentralizerNatIso
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.TensorCat.FreeMod.CentralRevCentralizer
import Canon.Lemmas.TensorCat.LocalBridge.CenterLift
import Canon.Lemmas.TensorCat.LocalBridge.FreeMonoidal
import Canon.Lemmas.TensorCat.LocalBridge.Monoidal

/-!
# Local modules are the centralizer of the central functor, as braided categories

Let `A` be a commutative separable algebra of a braided monoidal category `C` with coequalizers
preserved by the tensor product, and let `K'` be the centralizer, in the Drinfeld centre of the
category `TensorCat.ProjMod A` of retracts of free `A`-modules, of the image of the central
functor `TensorCat.ProjMod.central A`.

The functor `TensorCat.LocalMod.centerLift hA` from the local `A`-modules to the centre is
monoidal, with the tensorators of `TensorCat.LocalMod.toProjMod hA`: these are morphisms of the
centre because their source and target lie in `K'`.  It carries the inverse of the braiding of
local modules to the braiding of the centre (`TensorCat.LocalMod.μ_comp_map_braiding_inv`), so
the functor `TensorCat.LocalMod.toCentralizer hA` to `K'` with the reverse braiding is braided
monoidal.

Let `G : D ⥤ C` be a braided functor whose values centralize `A`.  The functor
`toCentralizer hA` carries the free local module functor along `G` to the second central
functor `TensorCat.ProjMod.centralRevCentralizer G h`, by a monoidal natural isomorphism
(`TensorCat.LocalMod.freeFunctorToCentralizerIso`).  So, when idempotents split in `C`, the two
are equivalent extensions of `D`:
`TensorCat.LocalMod.isEquivalentExtension_freeFunctor_centralRevCentralizer`.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory MonObj Idempotents Limits

namespace CategoryTheory.Idempotents.Karoubi

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local instance] monoidalCategory

/-- The tensorator of the functor between the centres induced by the Karoubi envelope is the
identity on the underlying objects. -/
theorem centerFunctor_μ_f_f (T T' : Center C) :
    (Functor.LaxMonoidal.μ (centerFunctor C) T T').f.f = 𝟙 (T.1 ⊗ T'.1) := by
  change (Functor.LaxMonoidal.μ (Center.forget C ⋙ toKaroubi C) T T').f = 𝟙 (T.1 ⊗ T'.1)
  rw [Functor.LaxMonoidal.comp_μ, comp_f, toKaroubi_μ_f]
  exact Category.id_comp _

/-- The unit morphism of the functor between the centres induced by the Karoubi envelope is
the identity on the underlying objects. -/
theorem centerFunctor_ε_f_f :
    (Functor.LaxMonoidal.ε (centerFunctor C)).f.f = 𝟙 (𝟙_ C) := by
  change (Functor.LaxMonoidal.ε (Center.forget C ⋙ toKaroubi C)).f = 𝟙 (𝟙_ C)
  rw [Functor.LaxMonoidal.comp_ε, comp_f, toKaroubi_ε_f]
  exact Category.id_comp _

end CategoryTheory.Idempotents.Karoubi

namespace TensorCat

namespace ProjMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (G : D ⥤ C) [G.Monoidal]
  (h : ∀ d, Centralize (G.obj d) A)

/-- The tensorator of the second central functor is, on the underlying retracts of free
modules, the tensorator of the free module functor on the values of `G`. -/
theorem forget_map_μ_centralRev (X Y : D) :
    (DrinfeldCenter.forget (ProjMod A)).map (Functor.LaxMonoidal.μ (centralRev G h) X Y) =
      Functor.LaxMonoidal.μ (G ⋙ free A) X Y := by
  apply Karoubi.Hom.ext
  change (Functor.LaxMonoidal.μ
    (FreeMod.centerFunctorRev G h ⋙ Karoubi.centerFunctor (FreeMod A)) X Y).f.f =
    (Functor.LaxMonoidal.μ (G ⋙ FreeMod.free A ⋙ toKaroubi (FreeMod A)) X Y).f
  have h1 : (Functor.LaxMonoidal.μ (FreeMod.centerFunctorRev G h) X Y).f =
      Functor.LaxMonoidal.μ (G ⋙ FreeMod.free A) X Y := rfl
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ,
    Center.comp_f, Karoubi.comp_f, Karoubi.centerFunctor_μ_f_f, Karoubi.centerFunctor_map_f_f, h1,
    Functor.LaxMonoidal.comp_μ, Karoubi.comp_f, Karoubi.comp_f, Karoubi.toKaroubi_μ_f]
  exact (Category.assoc _ _ _).symm

/-- The unit morphism of the second central functor is, on the underlying retracts of free
modules, the unit morphism of the free module functor on the values of `G`. -/
theorem forget_map_ε_centralRev :
    (DrinfeldCenter.forget (ProjMod A)).map (Functor.LaxMonoidal.ε (centralRev G h)) =
      Functor.LaxMonoidal.ε (G ⋙ free A) := by
  apply Karoubi.Hom.ext
  change (Functor.LaxMonoidal.ε
    (FreeMod.centerFunctorRev G h ⋙ Karoubi.centerFunctor (FreeMod A))).f.f =
    (Functor.LaxMonoidal.ε (G ⋙ FreeMod.free A ⋙ toKaroubi (FreeMod A))).f
  have h1 : (Functor.LaxMonoidal.ε (FreeMod.centerFunctorRev G h)).f =
      Functor.LaxMonoidal.ε (G ⋙ FreeMod.free A) := rfl
  rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε,
    Center.comp_f, Karoubi.comp_f, Karoubi.centerFunctor_ε_f_f, Karoubi.centerFunctor_map_f_f, h1,
    Functor.LaxMonoidal.comp_ε, Karoubi.comp_f, Karoubi.comp_f, Karoubi.toKaroubi_ε_f]
  exact (Category.assoc _ _ _).symm

end ProjMod

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {A : C} [MonObj A] [IsCommMonObj A]

omit [BraidedCategory C] [MonObj A] [IsCommMonObj A] in
/-- A computation in a monoidal category: a morphism `q` into `Y ⊗ A`, moved along `b` and
evaluated by `t'` through an action `a'`, is its evaluation by `t` through `a` followed by a
morphism `g` of actions with `b ≫ t' = t ≫ g`. -/
private theorem whiskerRight_comp_whiskerRight_act {X Y Y' Z Z' : C} (q : X ⟶ Y ⊗ A)
    (b : Y ⟶ Y') (t' : Y' ⟶ Z') (t : Y ⟶ Z) (g : Z ⟶ Z') (a : Z ⊗ A ⟶ Z) (a' : Z' ⊗ A ⟶ Z')
    (t₀ : X ⟶ Z) (h1 : b ≫ t' = t ≫ g) (h2 : a ≫ g = g ▷ A ≫ a') (h3 : q ≫ t ▷ A ≫ a = t₀) :
    (q ≫ b ▷ A) ≫ t' ▷ A ≫ a' = t₀ ≫ g := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, h1, comp_whiskerRight, Category.assoc, ← h2,
    ← h3, Category.assoc, Category.assoc]

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The unit morphism of `toProjMod hA` commutes with the half-braidings of the unit of the
centre and of the unit local module. -/
theorem ε_whiskerRight_comp_halfBraiding (hA : IsSeparableAlgebra A) (U : ProjMod A) :
    Functor.LaxMonoidal.ε (toProjMod hA) ▷ U ≫ ((halfBraiding hA (𝟙_ (LocalMod A))).β U).hom =
      ((𝟙_ (Center (ProjMod A))).2.β U).hom ≫ U ◁ Functor.LaxMonoidal.ε (toProjMod hA) :=
  DrinfeldCenter.whiskerRight_comp_halfBraiding_of_centralizer_essImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central
    (Y := 𝟙_ (DrinfeldCenter (ProjMod A))) (centralizer_unit _) (centralizer_mk hA _)
    (Functor.LaxMonoidal.ε (toProjMod hA)) U

/-- The tensorators of `toProjMod hA` commute with the half-braidings of the tensor product,
in the centre, of two local modules and of their tensor product over `A`. -/
theorem μ_whiskerRight_comp_halfBraiding (hA : IsSeparableAlgebra A) (M N : LocalMod A)
    (U : ProjMod A) :
    Functor.LaxMonoidal.μ (toProjMod hA) M N ▷ U ≫ ((halfBraiding hA (M ⊗ N)).β U).hom =
      ((α_ ((toProjMod hA).obj M) ((toProjMod hA).obj N) U).hom ≫
        (toProjMod hA).obj M ◁ ((halfBraiding hA N).β U).hom ≫
          (α_ ((toProjMod hA).obj M) U ((toProjMod hA).obj N)).inv ≫
            ((halfBraiding hA M).β U).hom ▷ (toProjMod hA).obj N ≫
              (α_ U ((toProjMod hA).obj M) ((toProjMod hA).obj N)).hom) ≫
        U ◁ Functor.LaxMonoidal.μ (toProjMod hA) M N :=
  DrinfeldCenter.whiskerRight_comp_halfBraiding_of_centralizer_essImage (ProjMod.central A)
    ProjMod.exists_retract_forget_central
    (Y := DrinfeldCenter.mk _ (halfBraiding hA M) ⊗ DrinfeldCenter.mk _ (halfBraiding hA N))
    (centralizer_tensor (centralizer_mk hA M) (centralizer_mk hA N)) (centralizer_mk hA _)
    (Functor.LaxMonoidal.μ (toProjMod hA) M N) U

/-- The functor from the local modules to the Drinfeld centre of the retracts of free modules
is monoidal, with the structure morphisms of `toProjMod hA`. -/
noncomputable instance centerLiftMonoidal (hA : IsSeparableAlgebra A) :
    (centerLift hA).Monoidal :=
  Center.liftFunctorMonoidal (toProjMod hA) (halfBraiding hA)
    (map_whiskerRight_comp_halfBraiding hA) (ε_whiskerRight_comp_halfBraiding hA)
    (μ_whiskerRight_comp_halfBraiding hA)

/-- The inverse braiding of local modules is induced by the inverse braiding of the ambient
category. -/
theorem tensorπ_braiding_inv (M N : LocalMod A) :
    tensorπ N M ≫ (β_ M N).inv.1 = (β_ M.X N.X).inv ≫ tensorπ M N :=
  tensorπ_desc _ (braid_inv_condition M N)

/-- The tensorators of `toProjMod hA` carry the inverse of the braiding of two local modules to
the half-braiding of the first at the second. -/
theorem μ_comp_map_braiding_inv (hA : IsSeparableAlgebra A) (M N : LocalMod A) :
    Functor.LaxMonoidal.μ (toProjMod hA) M N ≫ (toProjMod hA).map (β_ N M).inv =
      ((halfBraiding hA M).β ((toProjMod hA).obj N)).hom ≫
        Functor.LaxMonoidal.μ (toProjMod hA) N M := by
  apply toProjMod_hom_ext
  rw [ev_comp_map, ev_comp, ev_μ, ev_μ]
  have hp := p_ev hA (Functor.LaxMonoidal.μ (toProjMod hA) M N)
  rw [ev_μ] at hp
  have hb : ((halfBraiding hA M).β ((toProjMod hA).obj N)).hom.f.hom =
      ((toProjMod hA).obj M ⊗ (toProjMod hA).obj N).p.hom ≫ (β_ N.X M.X).inv ▷ A := by
    rw [halfBraiding_β_hom_f]
    exact FreeMod.comp_inc_hom (V := FreeMod.of M.X ⊗ FreeMod.of N.X)
      (W := FreeMod.of M.X ⊗ FreeMod.of N.X) (U := FreeMod.of N.X ⊗ FreeMod.of M.X) _ _
  rw [hb]
  exact (whiskerRight_comp_whiskerRight_act _ _ _ _ _ _ _ _ (tensorπ_braiding_inv N M).symm
    (β_ N M).inv.2 hp).symm

/-- The functor from the local modules to the Drinfeld centre of the retracts of free modules
is braided for the reverse braiding of the local modules. -/
@[instance_reducible]
noncomputable def centerLiftBraided (hA : IsSeparableAlgebra A) :
    @Functor.Braided (LocalMod A) _ _ (reverseBraiding (LocalMod A))
      (DrinfeldCenter (ProjMod A)) _ _ _ (centerLift hA) :=
  @Center.liftFunctorBraided (LocalMod A) _ (ProjMod A) _ _ (toProjMod hA) (halfBraiding hA)
    (map_whiskerRight_comp_halfBraiding hA) _ _ (ε_whiskerRight_comp_halfBraiding hA)
    (μ_whiskerRight_comp_halfBraiding hA) (reverseBraiding (LocalMod A))
    (μ_comp_map_braiding_inv hA)

/-- The functor from the local modules to the centralizer of the image of the central functor
is monoidal, with the structure morphisms of `toProjMod hA`. -/
noncomputable instance toCentralizerMonoidal (hA : IsSeparableAlgebra A) :
    (toCentralizer hA).Monoidal :=
  SubcategoryLift.monoidal (centralizer (ProjMod.central A).essImage) (centerLift hA)
    (centralizer_centerLift hA)

/-- The functor from the local modules to the centralizer of the image of the central functor,
taken with the reverse braiding, is braided. -/
noncomputable instance toCentralizerBraided (hA : IsSeparableAlgebra A) :
    (toCentralizer hA).Braided where
  braided X Y := by
    have hb : Functor.LaxMonoidal.μ (centerLift hA) Y X ≫ (centerLift hA).map (β_ X Y).inv =
        (β_ ((centerLift hA).obj Y) ((centerLift hA).obj X)).hom ≫
          Functor.LaxMonoidal.μ (centerLift hA) X Y :=
      (centerLiftBraided hA).braided Y X
    refine ObjectProperty.hom_ext (centralizer (ProjMod.central A).essImage) ?_
    change Functor.LaxMonoidal.μ (centerLift hA) X Y ≫ (centerLift hA).map (β_ X Y).hom =
      (β_ ((centerLift hA).obj Y) ((centerLift hA).obj X)).inv ≫
        Functor.LaxMonoidal.μ (centerLift hA) Y X
    rw [Iso.eq_inv_comp, ← reassoc_of% hb, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] (G : D ⥤ C)
  [G.Braided] (h : ∀ d, Centralize (G.obj d) A)

/-- The functor from the local modules to the centralizer of the image of the central functor
carries the free local module functor along `G` to the second central functor. -/
noncomputable def freeFunctorToCentralizerIso (hA : IsSeparableAlgebra A) :
    freeFunctor G h ⋙ toCentralizer hA ≅ ProjMod.centralRevCentralizer G h :=
  NatIso.ofComponents
    (fun d => (centralizer (ProjMod.central A).essImage).isoMk
      ((DrinfeldCenter.natIsoOfCentralizerEssImage (ProjMod.central A)
        ProjMod.exists_retract_forget_central (P := freeFunctor G h ⋙ centerLift hA)
        (Q := ProjMod.centralRev G h) (fun _ => centralizer_centerLift hA _)
        (ProjMod.centralizer_essImage_centralRev G h) (freeFunctorToProjModIso G h hA)).app d))
    (fun f => ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext
      ((freeFunctorToProjModIso G h hA).hom.naturality f)))

instance freeFunctorToCentralizerIso_isMonoidal (hA : IsSeparableAlgebra A) :
    NatTrans.IsMonoidal (freeFunctorToCentralizerIso G h hA).hom where
  unit := by
    refine ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext ?_)
    have h1 := (isMonoidal_freeFunctorToProjModIso_hom G h hA (ev_μ hA) (ev_ε hA)).unit
    rw [Functor.LaxMonoidal.comp_ε] at h1
    rw [Functor.LaxMonoidal.comp_ε]
    exact h1.trans (ProjMod.forget_map_ε_centralRev G h).symm
  tensor X Y := by
    refine ObjectProperty.hom_ext _ (DrinfeldCenter.hom_ext ?_)
    have h1 := (isMonoidal_freeFunctorToProjModIso_hom G h hA (ev_μ hA) (ev_ε hA)).tensor X Y
    rw [Functor.LaxMonoidal.comp_μ] at h1
    rw [Functor.LaxMonoidal.comp_μ]
    exact h1.trans (congrArg (_ ≫ ·) (ProjMod.forget_map_μ_centralRev G h X Y).symm)

/-- **Local modules are the centralizer of the central functor.**  Let `A` be a commutative
separable algebra of a braided linear monoidal category `C` in which idempotents split, and
`G : D ⥤ C` a braided functor whose values centralize `A`.  The free local module functor along
`G` and the second central functor, to the centralizer of the image of the central functor in
the Drinfeld centre of the retracts of free `A`-modules, taken with the reverse braiding, are
equivalent extensions of `D`. -/
theorem isEquivalentExtension_freeFunctor_centralRevCentralizer [IsIdempotentComplete C]
    [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (hA : IsSeparableAlgebra A) :
    IsEquivalentExtension (freeFunctor G h) (ProjMod.centralRevCentralizer G h) :=
  ⟨toCentralizer hA, inferInstance, inferInstance, inferInstance, inferInstance,
    freeFunctorToCentralizerIso G h hA, inferInstance⟩

end LocalMod

end TensorCat
