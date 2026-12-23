import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Separable

/-!
# The identity of a separable module category

If the internal endomorphism algebra of an object `g` with split evaluations is separable, the
identity module functor is a direct summand of `m ↦ U m ⊙ₗ g`, where `U` is the internal Hom out of
`g`. Hence every cocontinuous module functor `F` out of the category is a direct summand of the
one that `F g` induces.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Theorem 2.5.5;
Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.11.1.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon.CocontinuousModuleFunctor

universe w v u₁ u₂

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  {g : M} {U : M ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)
  [∀ c m, IsIso (InternalEnd.tau adj c m)] (hU : IsCocontinuousLinear k U)
  (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C m : C ⥤ M))
  (hL : ∀ x : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C x : C ⥤ L))
  (hsplit : ∀ m, ∃ s : m ⟶ U.obj m ⊙ₗ g, s ≫ InternalEnd.ev adj m = 𝟙 m)

/-- Composing the internal Hom out of `g` with acting on `g` is the free module functor on `g`. -/
noncomputable def compHomActIso :
    comp (comp (idObj k C M) (homObj adj hU)) (actObj hM g) ≅ free adj hU hM g :=
  isoMk (Iso.refl _) fun c m ↦ by
    change ((αₗ c (U.obj m) g).inv ≫ (InternalEnd.tau adj c m ≫ U.map (𝟙 _)) ⊵ₗ g) ≫ 𝟙 _ =
      c ⊴ₗ 𝟙 (U.obj m ⊙ₗ g) ≫ (αₗ c (U.obj m) g).inv ≫ InternalEnd.tau adj c m ⊵ₗ g
    simp

/-- Following a free module functor by a module functor gives a free module functor. -/
noncomputable def freeCompIso (F : CocontinuousModuleFunctor k C M L) :
    free adj hU hL (F.obj.functor.obj g) ≅ comp (free adj hU hM g) F :=
  isoMk (NatIso.ofComponents (fun m ↦ @asIso _ _ _ _ (μₗ F.obj.functor (U.obj m) g)
      (inferInstanceAs (IsIso (Functor.LaxLeftLinear.μₗ F.obj.functor (U.obj m) g))))
    fun f ↦ μₗ_naturality_left F.obj.functor (U.map f) g) fun c m ↦ by
    change ((αₗ c (U.obj m) (F.obj.functor.obj g)).inv ≫
        InternalEnd.tau adj c m ⊵ₗ F.obj.functor.obj g) ≫ μₗ F.obj.functor (U.obj (c ⊙ₗ m)) g =
      c ⊴ₗ μₗ F.obj.functor (U.obj m) g ≫ μₗ F.obj.functor c (U.obj m ⊙ₗ g) ≫
        F.obj.functor.map ((αₗ c (U.obj m) g).inv ≫ InternalEnd.tau adj c m ⊵ₗ g)
    rw [Category.assoc, μₗ_naturality_left, Functor.map_comp, μₗ_associativity_inv_assoc]

include hsplit in
/-- With a bimodule section of the multiplication of the internal endomorphisms, the identity is
a direct summand of the free module functor on `g`. -/
theorem exists_retract_idObj {s : U.obj g ⟶ U.obj g ⊗ U.obj g}
    (hl : InternalEnd.act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫
      InternalEnd.act adj g ▷ U.obj g)
    (hr : InternalEnd.act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫
      U.obj g ◁ InternalEnd.act adj g)
    (hs : s ≫ InternalEnd.act adj g = 𝟙 _) :
    Nonempty (Retract (idObj k C M) (free adj hU hM g)) := by
  have := locallySmall (k := k) (L := C) adj hsplit
  have := locallySmall (k := k) (L := M) adj hsplit
  let N := ShrinkHoms (CocontinuousModuleFunctor k C M C)
  let X := (ShrinkHoms.functor (CocontinuousModuleFunctor k C M M)).obj (idObj k C M)
  let K := toAlgebra (M := M) adj hU
  have := faithful_toAlgebra (M := M) adj hU hsplit
  have := full_toAlgebra (M := M) adj hU hsplit
  obtain ⟨σ, hσ⟩ := InternalEnd.exists_counit_section adj N hl hr hs
  let Y := (homPostcomp adj hU).obj X
  let ff := Functor.FullyFaithful.ofFullyFaithful K
  let T := ((tensorShrink hM).obj Y).obj g
  let a : ((InternalEnd.monad adj N).forget ⋙ (InternalEnd.monad adj N).free).obj (K.obj X) ≅
      K.obj T := toAlgebraTensorIso adj hU hM Y g
  let R : Retract X T :=
    { i := ff.preimage (σ.app (K.obj X) ≫ a.hom)
      r := ff.preimage (a.inv ≫ (InternalEnd.monad adj N).adj.counit.app (K.obj X))
      retract := ff.map_injective (by
        rw [Functor.map_comp, ff.map_preimage, ff.map_preimage, Category.assoc,
          Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id]
        exact congrArg (fun t ↦ t.app (K.obj X)) hσ) }
  exact ⟨(R.map (ShrinkHoms.inverse _)).trans (Retract.ofIso (compHomActIso adj hU hM))⟩

include hM hsplit in
/-- With a separable internal endomorphism algebra of `g`, every module functor is a direct
summand of the free one on its value at `g`. -/
theorem exists_retract_free {s : U.obj g ⟶ U.obj g ⊗ U.obj g}
    (hl : InternalEnd.act adj g ≫ s = U.obj g ◁ s ≫ (α_ _ _ _).inv ≫
      InternalEnd.act adj g ▷ U.obj g)
    (hr : InternalEnd.act adj g ≫ s = s ▷ U.obj g ≫ (α_ _ _ _).hom ≫
      U.obj g ◁ InternalEnd.act adj g)
    (hs : s ≫ InternalEnd.act adj g = 𝟙 _) (F : CocontinuousModuleFunctor k C M L) :
    Nonempty (Retract F (free adj hU hL (F.obj.functor.obj g))) := by
  obtain ⟨R⟩ := exists_retract_idObj adj hU hM hsplit hl hr hs
  let e : F ≅ comp (idObj k C M) F := isoMk (Iso.refl _) fun c m ↦ by
    change μₗ F.obj.functor c m ≫ 𝟙 _ =
      c ⊴ₗ 𝟙 (F.obj.functor.obj m) ≫ μₗ F.obj.functor c m ≫ F.obj.functor.map (𝟙 _)
    simp
  exact ⟨(Retract.ofIso e).trans
    ((R.map (compFunctor.flip.obj F)).trans (Retract.ofIso (freeCompIso adj hU hM hL F).symm))⟩

end Canon.CocontinuousModuleFunctor
