/-
The functor to the right modules of the algebra of internal endomorphisms is a module functor.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor

/-!
# The module structure of the functor to right modules

Let a monoidal category `C` act on `M`, with a choice `ih` of internal Homs out of an object
`m`, and let `A = Hom(m, m)` be the algebra of internal endomorphisms. The bimodules over the
trivial algebra act on the right `A`-modules by the tensor product over the trivial algebra,
and on `M` through their underlying objects (`TensorCat.RestrictAlong` the forgetful functor).
When the lineators `TensorCat.Ostrik.tau` are isomorphisms, the functor `n ↦ Hom(m, n)` to the
right `A`-modules commutes with these actions: the structure isomorphism
`P ⊗ Hom(m, n) ≅ Hom(m, P.X ⊙ₗ n)` is the inverse of the projection
`P.X ⊗ Hom(m, n) ⟶ P ⊗ Hom(m, n)` followed by the lineator.

* `TensorCat.Ostrik.forgetTrivialMonoidal`: the monoidal structure of the forgetful functor
  from the bimodules over the trivial algebra.
* `TensorCat.Ostrik.toRightModRestrict ih`: the functor `n ↦ Hom(m, n)` on `M` with the action
  of the bimodules over the trivial algebra.
* `TensorCat.Ostrik.toRightModLeftLinear ih hiso`: its module structure.
-/

universe v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] {m : M}
  (ih : ∀ n : M, InternalHom C m n)

/-- The monoidal structure of the forgetful functor from the bimodules over the trivial
algebra: the tensor product over the trivial algebra is the tensor product. -/
@[instance_reducible]
noncomputable def forgetTrivialMonoidal : (BimodCatB.forget (Mon.trivial C)).Monoidal :=
  BimodCatB.forgetTrivialCoreMonoidal.toMonoidal

attribute [local instance] forgetTrivialMonoidal Bimod.rightModuleAction

/-- The functor `n ↦ Hom(m, n)` to the right modules of the algebra of internal endomorphisms,
on `M` with the action of the bimodules over the trivial algebra through their underlying
objects. -/
def toRightModRestrict :
    RestrictAlong (BimodCatB.forget (Mon.trivial C)) M ⥤ Bimod (Mon.trivial C) (endMon ih) :=
  toRightMod ih

section Lineator

/-- The projection of `P.X ⊗ L.X` onto the tensor product of `P` and `L` over the trivial
algebra, as an isomorphism. -/
noncomputable def projIso {T : Mon C} (P : Bimod (Mon.trivial C) (Mon.trivial C))
    (L : Bimod (Mon.trivial C) T) : P.X ⊗ L.X ≅ (P.tensorBimod L).X :=
  @asIso _ _ _ _ (coequalizer.π (P.actRight ▷ L.X)
    ((α_ P.X (Mon.trivial C).X L.X).hom ≫ P.X ◁ L.actLeft)) (Bimod.Trivial.isIso_π P L)

variable {ih} (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n))

/-- The lineator of the internal Hom functor as an isomorphism between the underlying objects
of right modules. -/
noncomputable def tauIso (X : C) (n : M) :
    X ⊗ ((toRightMod ih).obj n).X ≅ ((toRightMod ih).obj (X ⊙ₗ n)).X :=
  @asIso _ _ _ _ (tau ih X n) (hiso X n)

/-- The isomorphism `P ⊗ Hom(m, n) ≅ Hom(m, P.X ⊙ₗ n)` between the underlying objects: the
inverse of the projection followed by the lineator. -/
noncomputable def lineatorObjIso (P : Bimod (Mon.trivial C) (Mon.trivial C)) (n : M) :
    (P.tensorBimod ((toRightMod ih).obj n)).X ≅ ((toRightMod ih).obj (P.X ⊙ₗ n)).X :=
  (projIso P ((toRightMod ih).obj n)).symm ≪≫ tauIso hiso P.X n

/-- The structure isomorphism `P ⊗ Hom(m, n) ≅ Hom(m, P.X ⊙ₗ n)` of right modules. -/
noncomputable def lineatorIso (P : Bimod (Mon.trivial C) (Mon.trivial C)) (n : M) :
    P.tensorBimod ((toRightMod ih).obj n) ≅ (toRightMod ih).obj (P.X ⊙ₗ n) :=
  Bimod.isoOfIso (lineatorObjIso hiso P n)
    (by
      rw [Bimod.Trivial.actLeft_eq, Bimod.Trivial.actLeft_eq]
      exact (leftUnitor_naturality _).symm)
    (by
      have h : (projIso P ((toRightMod ih).obj n)).hom ▷ (endMon ih).X ≫
          (P.tensorBimod ((toRightMod ih).obj n)).actRight =
            (α_ P.X ((toRightMod ih).obj n).X (endMon ih).X).hom ≫
              P.X ◁ ((toRightMod ih).obj n).actRight ≫ (projIso P ((toRightMod ih).obj n)).hom :=
        Bimod.TensorBimod.π_tensor_id_actRight P ((toRightMod ih).obj n)
      rw [← cancel_epi ((projIso P ((toRightMod ih).obj n)).hom ▷ (endMon ih).X), reassoc_of% h,
        lineatorObjIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]
      exact (tau_ract ih P.X n).symm)

/-- The structure isomorphism read on `P.X ⊗ Hom(m, n)` is the lineator. -/
@[reassoc]
theorem projIso_hom_lineatorObjIso_hom (P : Bimod (Mon.trivial C) (Mon.trivial C)) (n : M) :
    (projIso P ((toRightMod ih).obj n)).hom ≫ (lineatorObjIso hiso P n).hom =
      (tauIso hiso P.X n).hom := by
  rw [lineatorObjIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

/-- The structure isomorphism is natural in the bimodule. -/
theorem lineatorObjIso_naturality_left {P P' : Bimod (Mon.trivial C) (Mon.trivial C)}
    (f : P ⟶ P') (n : M) :
    (Bimod.whiskerRight f ((toRightMod ih).obj n)).hom ≫ (lineatorObjIso hiso P' n).hom =
      (lineatorObjIso hiso P n).hom ≫ ((toRightMod ih).map (f.hom ⊵ₗ n)).hom := by
  have h : (projIso P ((toRightMod ih).obj n)).hom ≫
      (Bimod.whiskerRight f ((toRightMod ih).obj n)).hom =
        f.hom ▷ ((toRightMod ih).obj n).X ≫ (projIso P' ((toRightMod ih).obj n)).hom :=
    Bimod.Trivial.π_whiskerRight_hom f ((toRightMod ih).obj n)
  rw [← cancel_epi (projIso P ((toRightMod ih).obj n)).hom, reassoc_of% h,
    projIso_hom_lineatorObjIso_hom, projIso_hom_lineatorObjIso_hom_assoc]
  exact tau_naturality_left ih f.hom n

/-- The structure isomorphism is natural in the object acted on. -/
theorem lineatorObjIso_naturality_right (P : Bimod (Mon.trivial C) (Mon.trivial C)) {n n' : M}
    (g : n ⟶ n') :
    (Bimod.whiskerLeft P ((toRightMod ih).map g)).hom ≫ (lineatorObjIso hiso P n').hom =
      (lineatorObjIso hiso P n).hom ≫ ((toRightMod ih).map (P.X ⊴ₗ g)).hom := by
  have h : (projIso P ((toRightMod ih).obj n)).hom ≫
      (Bimod.whiskerLeft P ((toRightMod ih).map g)).hom =
        P.X ◁ ((toRightMod ih).map g).hom ≫ (projIso P ((toRightMod ih).obj n')).hom :=
    Bimod.Trivial.π_whiskerLeft_hom P ((toRightMod ih).map g)
  rw [← cancel_epi (projIso P ((toRightMod ih).obj n)).hom, reassoc_of% h,
    projIso_hom_lineatorObjIso_hom, projIso_hom_lineatorObjIso_hom_assoc]
  exact tau_naturality_right ih P.X g

/-- The lineator at a tensor product over the trivial algebra, read on `P.X ⊗ Q.X`: the
compatibility of the lineators with the associativity constraints. -/
theorem projIso_hom_whiskerRight_tau (P Q : Bimod (Mon.trivial C) (Mon.trivial C)) (n : M) :
    (projIso P Q).hom ▷ (ih n).obj ≫ tau ih (P.tensorBimod Q).X n ≫
        ihomMap ih ((projIso P Q).inv ⊵ₗ n ≫ (αₗ P.X Q.X n).hom) =
      (α_ P.X Q.X (ih n).obj).hom ≫ P.X ◁ tau ih Q.X n ≫ tau ih P.X (Q.X ⊙ₗ n) := by
  rw [tau_naturality_left_assoc, ← ihomMap_comp, ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
    id_actionHomLeft, Category.id_comp, tau_associativity]

/-- The structure isomorphism is compatible with the associativity constraints. -/
theorem lineatorObjIso_associativity (P Q : Bimod (Mon.trivial C) (Mon.trivial C)) (n : M) :
    (lineatorObjIso hiso (P.tensorBimod Q) n).hom ≫
        ((toRightMod ih).map ((projIso P Q).inv ⊵ₗ n ≫ (αₗ P.X Q.X n).hom)).hom =
      (Bimod.associatorBimod P Q ((toRightMod ih).obj n)).hom.hom ≫
        (Bimod.whiskerLeft P (lineatorIso hiso Q n).hom).hom ≫
          (lineatorObjIso hiso P (Q.X ⊙ₗ n)).hom := by
  have h₁ : (projIso P Q).hom ▷ ((toRightMod ih).obj n).X ≫
      (projIso (P.tensorBimod Q) ((toRightMod ih).obj n)).hom ≫
        (Bimod.associatorBimod P Q ((toRightMod ih).obj n)).hom.hom =
      (α_ P.X Q.X ((toRightMod ih).obj n).X).hom ≫
        P.X ◁ (projIso Q ((toRightMod ih).obj n)).hom ≫
          (projIso P (Q.tensorBimod ((toRightMod ih).obj n))).hom :=
    Bimod.Trivial.π_associator_hom P Q ((toRightMod ih).obj n)
  have h₂ : (projIso P (Q.tensorBimod ((toRightMod ih).obj n))).hom ≫
      (Bimod.whiskerLeft P (lineatorIso hiso Q n).hom).hom =
        P.X ◁ (lineatorObjIso hiso Q n).hom ≫
          (projIso P ((toRightMod ih).obj (Q.X ⊙ₗ n))).hom :=
    Bimod.Trivial.π_whiskerLeft_hom P (lineatorIso hiso Q n).hom
  rw [← cancel_epi (projIso (P.tensorBimod Q) ((toRightMod ih).obj n)).hom,
    ← cancel_epi ((projIso P Q).hom ▷ ((toRightMod ih).obj n).X), reassoc_of% h₁,
    reassoc_of% h₂, projIso_hom_lineatorObjIso_hom, projIso_hom_lineatorObjIso_hom_assoc,
    ← whiskerLeft_comp_assoc, projIso_hom_lineatorObjIso_hom]
  exact projIso_hom_whiskerRight_tau P Q n

/-- The structure isomorphism is compatible with the unit constraints. -/
theorem lineatorObjIso_unitality (n : M) :
    (Bimod.leftUnitorBimod ((toRightMod ih).obj n)).hom.hom =
      (lineatorObjIso hiso (Bimod.regular (Mon.trivial C)) n).hom ≫
        ((toRightMod ih).map (𝟙 (𝟙_ C) ⊵ₗ n ≫ (λₗ n).hom)).hom :=
  (cancel_epi (projIso (Bimod.regular (Mon.trivial C)) ((toRightMod ih).obj n)).hom).1
    ((Bimod.Trivial.π_leftUnitor_hom ((toRightMod ih).obj n)).trans
      (((tau_unitality ih n).trans (congrArg (fun g => tau ih (𝟙_ C) n ≫ ihomMap ih g)
        ((Category.id_comp _).symm.trans
          (congrArg (· ≫ (λₗ n).hom) (id_actionHomLeft (𝟙_ C) n).symm)))).trans
        (projIso_hom_lineatorObjIso_hom_assoc hiso (Bimod.regular (Mon.trivial C)) n _).symm))

end Lineator

/-- The functor to right modules commutes with the actions of the bimodules over the trivial
algebra, when the lineators of the internal Hom functor are isomorphisms. -/
@[instance_reducible]
noncomputable def toRightModLeftLinear (hiso : ∀ (X : C) (n : M), IsIso (tau ih X n)) :
    (toRightModRestrict ih).LeftLinear (BimodCatB (Mon.trivial C)) :=
  TensorCat.FiniteModules.leftLinearOfLineator (toRightModRestrict ih)
    (fun P n => lineatorIso hiso P n)
    (fun f n => Bimod.hom_ext _ _ (lineatorObjIso_naturality_left hiso f n))
    (fun P _ _ g => Bimod.hom_ext _ _ (lineatorObjIso_naturality_right hiso P g))
    (fun P Q n => Bimod.hom_ext _ _ (lineatorObjIso_associativity hiso P Q n))
    (fun n => Bimod.hom_ext _ _ (lineatorObjIso_unitality hiso n))

end TensorCat.Ostrik
