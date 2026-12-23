/-
Agreement of the functors from module functors to modules over the internal endomorphisms.
-/
import Canon.Lemmas.Links3.Proofs.TensorCat.InternalHomComparison
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Product
import Canon.Published3.ModuleCategory.InternalHomFunctor

/-!
# Module functors as modules over the internal endomorphisms

Let a monoidal category `C` act on a category `L` and let `U` be right adjoint to the action on an
object `g` of `L`, so that the objects `U l` are internal Homs out of `g`.  A proof in the library
carries a cocontinuous module functor `G` into `L` to `U G`, with the action of the internal
endomorphisms of `g`.  This is the official functor from the module functors into `L` to the modules
over the internal endomorphisms.

## Main definitions

* `Published3.Links.InternalHomAlgebra.underlying`: the module functor underlying a cocontinuous
  linear one.
* `Published3.Links.InternalHomAlgebra.underlyingAlgebra`: the same for modules over the internal
  endomorphisms.

## Main result

* `Published3.Links.InternalHomAlgebra.exists_iso_toAlgebra`: the two functors agree.
-/

open CategoryTheory Limits MonoidalCategory Canon Canon.CocontinuousModuleFunctor TensorCat
open MonoidalLeftAction MonoidalRightAction Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace Published3.Links.InternalHomAlgebra

universe w v u

section InternalHom

variable {A : Type*} [Category A] [MonoidalCategory A] {N : Type*} [Category N]
  [MonoidalLeftAction A N] {g : N} {U : N ⥤ A} (adj : MonoidalLeftAction.actionRight A g ⊣ U)

/-- The evaluations agree. -/
theorem ev_eq (n : N) : (internalHomOfAdjunction adj n).ev = Canon.InternalEnd.ev adj n := by
  change (adj.homEquiv (U.obj n) n).symm (𝟙 _) = _
  rw [adj.homEquiv_counit]
  simp [Canon.InternalEnd.ev]

/-- The internal Hom functor is the right adjoint, on morphisms. -/
theorem ihomMap_eq {n n' : N} (f : n ⟶ n') :
    Ostrik.ihomMap (internalHomOfAdjunction adj) f = U.map f :=
  (internalHomOfAdjunction adj n').hom_ext_ev ((Ostrik.ihomMap_ev _ f).trans
    ((congrArg (· ≫ f) (ev_eq adj n)).trans ((Canon.InternalEnd.map_ev adj f).symm.trans
      (congrArg (U.map f ⊵ₗ g ≫ ·) (ev_eq adj n').symm))))

/-- The actions of the internal endomorphisms agree. -/
theorem ract_eq (n : N) :
    Ostrik.ract (internalHomOfAdjunction adj) n = Canon.InternalEnd.act adj n :=
  (internalHomOfAdjunction adj n).hom_ext_ev ((Ostrik.ract_ev _ n).trans
    ((congrArg₂ (fun s t ↦ (αₗ (U.obj n) (U.obj g) g).hom ≫ U.obj n ⊴ₗ s ≫ t) (ev_eq adj g)
      (ev_eq adj n)).trans ((Canon.InternalEnd.act_ev adj n).symm.trans
        (congrArg (Canon.InternalEnd.act adj n ⊵ₗ g ≫ ·) (ev_eq adj n).symm))))

/-- The comparison maps of the internal Homs are the lineators of the right adjoint. -/
theorem internalHomComparison_eq (c : A) (n : N) :
    internalHomComparison (internalHomOfAdjunction adj) c n = Canon.InternalEnd.tau adj c n :=
  congrArg (fun t ↦ adj.homEquiv _ _ ((αₗ c (U.obj n) g).hom ≫ c ⊴ₗ t)) (ev_eq adj n)

/-- The comparison maps of the internal Homs are invertible. -/
theorem isIso_internalHomComparison [h : ∀ c n, IsIso (Canon.InternalEnd.tau adj c n)] (c : A)
    (n : N) : IsIso (internalHomComparison (internalHomOfAdjunction adj) c n) :=
  (congrArg (fun t : c ⊗ U.obj n ⟶ U.obj (c ⊙ₗ n) ↦ IsIso t)
    (internalHomComparison_eq adj c n)).mpr (h c n)

end InternalHom

attribute [local instance] shrinkHomsRightAction shrinkHomsRightActionStruct
  Canon.BimoduleCategory.regular ModuleFunctorAction.rightAction

variable {k : Type w} [CommRing k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u} [Category.{v} L] [MonoidalLeftAction C L]

variable (k C M L) in
/-- The module functor underlying a cocontinuous linear one. -/
def underlying [Preadditive L] [Linear k L] [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)] :
    ShrinkHoms (CocontinuousModuleFunctor k C M L) ⥤ CategoryTheory.ModuleFunctor C M L where
  obj G := ⟨(ShrinkHoms.fromShrinkHoms G).obj.functor⟩
  map f := ⟨((ShrinkHoms.inverse _).map f).hom.natTrans, ((ShrinkHoms.inverse _).map f).hom.comm⟩
  map_id G := CategoryTheory.ModuleFunctor.hom_ext (NatTrans.ext (funext (app_inverse_map_id G)))
  map_comp f f' :=
    CategoryTheory.ModuleFunctor.hom_ext (NatTrans.ext (funext (app_inverse_map_comp f f')))

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  {g : L} {U : L ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)

section Components

variable (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (m : M)

/-- The unit of the monad of acting by the internal endomorphisms, at an object. -/
theorem app_monad_η :
    app ((ShrinkHoms.inverse _).map ((Canon.InternalEnd.monad adj _).η.app X)) m =
      (ρ_ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m)).inv ≫
        (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ◁ Canon.InternalEnd.one adj :=
  (app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
    (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _))
    (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)))

/-- The multiplication of the monad of acting by the internal endomorphisms, at an object. -/
theorem app_monad_μ :
    app ((ShrinkHoms.inverse _).map ((Canon.InternalEnd.monad adj _).μ.app X)) m =
      (α_ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) (U.obj g) (U.obj g)).hom ≫
        (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ◁ Canon.InternalEnd.act adj g :=
  (app_inverse_map_comp _ _ m).trans (congrArg₂ (· ≫ ·)
    (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _))
    (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)))

variable {X} in
/-- The monad of acting by the internal endomorphisms on morphisms, at an object. -/
theorem app_monad_map {Y : ShrinkHoms (CocontinuousModuleFunctor k C M C)} (f : X ⟶ Y) :
    app ((ShrinkHoms.inverse _).map ((Canon.InternalEnd.monad adj _).map f)) m =
      app ((ShrinkHoms.inverse _).map f) m ▷ U.obj g :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

end Components

/-- The module over the internal endomorphisms underlying one of cocontinuous linear functors. -/
def underlyingAlgebra :
    (Canon.InternalEnd.monad adj (ShrinkHoms (CocontinuousModuleFunctor k C M C))).Algebra ⥤
      (rightActionMonad (CategoryTheory.ModuleFunctor C M C)
        (Ostrik.endMon (internalHomOfAdjunction adj)).X).Algebra where
  obj X :=
    { A := (underlying k C M C).obj X.A
      a := ⟨((ShrinkHoms.inverse _).map X.a).hom.natTrans, fun c m ↦ by
        let x := (ShrinkHoms.fromShrinkHoms X.A).obj.functor
        let a (m : M) : x.obj m ⊗ U.obj g ⟶ x.obj m := app ((ShrinkHoms.inverse _).map X.a) m
        have h : ((α_ c (x.obj m) (U.obj g)).inv ≫ μₗ x c m ▷ U.obj g) ≫ a (c ⊙ₗ m) =
            c ◁ a m ≫ μₗ x c m := app_μₗ ((ShrinkHoms.inverse _).map X.a) c m
        change a (c ⊙ₗ m) ≫ δₗ x c m =
          (δₗ x c m ▷ U.obj g ≫ (α_ c (x.obj m) (U.obj g)).hom) ≫ c ◁ a m
        rw [← cancel_mono (μₗ x c m), Category.assoc, Category.assoc, ← h]
        simp [← comp_whiskerRight_assoc]⟩
      unit := by
        ext m
        have h := congrArg (fun t ↦ app ((ShrinkHoms.inverse _).map t) m) X.unit
        exact (congrArg (· ≫ _) (app_monad_η adj X.A m).symm).trans
          ((app_inverse_map_comp _ _ m).symm.trans (h.trans (app_inverse_map_id _ m)))
      assoc := by
        ext m
        have h := congrArg (fun t ↦ app ((ShrinkHoms.inverse _).map t) m) X.assoc
        refine Eq.trans ?_ (((app_inverse_map_comp _ _ m).symm.trans (h.trans
          (app_inverse_map_comp _ _ m))).trans (congrArg (· ≫ _) (app_monad_map adj m X.a)))
        exact congrArg (· ≫ app ((ShrinkHoms.inverse _).map X.a) m)
          ((congrArg (fun t ↦ (α_ _ _ _).hom ≫ _ ◁ t) (ract_eq adj g)).trans
            (app_monad_μ adj X.A m).symm) }
  map f :=
    { f := (underlying k C M C).map f.f
      h := by
        ext m
        have h := congrArg (fun t ↦ app ((ShrinkHoms.inverse _).map t) m) f.h
        exact (congrArg (· ≫ _) (app_monad_map adj m f.f).symm).trans
          ((app_inverse_map_comp _ _ m).symm.trans (h.trans (app_inverse_map_comp _ _ m))) }
  map_id X := by
    ext m
    exact app_inverse_map_id X.A m
  map_comp f f' := by
    ext m
    exact app_inverse_map_comp f.f f'.f m

variable [∀ c l, IsIso (Canon.InternalEnd.tau adj c l)] [Preadditive L] [Linear k L]
  (hU : IsCocontinuousLinear k U) [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

/-- Following a module functor by the right adjoint is following it by the internal Hom functor. -/
def homPostcompIso (G : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    (underlying k C M C).obj ((homPostcomp adj hU).obj G) ≅
      ((internalHomAlgebraFunctor (internalHomOfAdjunction adj)
        (isIso_internalHomComparison adj)).obj ((underlying k C M L).obj G)).A :=
  CategoryTheory.ModuleFunctor.isoMk (NatIso.ofComponents
    (fun m ↦ Iso.refl (U.obj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m)))
      fun f ↦ (Category.comp_id _).trans ((ihomMap_eq adj _).symm.trans (Category.id_comp _).symm))
    fun c m ↦ by
      let x := (ShrinkHoms.fromShrinkHoms G).obj.functor
      have := isIso_internalHomComparison adj c (x.obj m)
      have h {X Y : C} {f f' : X ⟶ Y} (e : f = f') (_ : IsIso f) (_ : IsIso f') :
          inv f = inv f' := IsIso.inv_eq_inv.mpr e
      change 𝟙 _ ≫ Ostrik.ihomMap (internalHomOfAdjunction adj) (δₗ x c m) ≫
          inv (internalHomComparison (internalHomOfAdjunction adj) c (x.obj m)) =
        (U.map (δₗ x c m) ≫ inv (Canon.InternalEnd.tau adj c (x.obj m))) ≫ c ◁ 𝟙 _
      rw [Category.id_comp, MonoidalCategory.whiskerLeft_id]
      exact (congrArg₂ (· ≫ ·) (ihomMap_eq adj _)
        (h (internalHomComparison_eq adj c _) _ _)).trans (Category.comp_id _).symm

/-- **The functor from module functors to modules over the internal endomorphisms.**  On the
cocontinuous linear module functors, the functor of the library is the official one, up to an
isomorphism whose components are identities. -/
theorem exists_iso_toAlgebra :
    ∃ i : toAlgebra (M := M) adj hU ⋙ underlyingAlgebra adj ≅ underlying k C M L ⋙
        internalHomAlgebraFunctor (internalHomOfAdjunction adj) (isIso_internalHomComparison adj),
      ∀ G m, (i.hom.app G).f.natTrans.app m =
        𝟙 (U.obj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m)) := by
  refine ⟨NatIso.ofComponents (fun G ↦ Monad.Algebra.isoMk (homPostcompIso adj hU G) ?_)
    fun {G G'} f ↦ ?_, fun G m ↦ rfl⟩
  · ext m
    exact (congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
      ((Category.id_comp _).trans ((ract_eq adj _).trans
        ((app_homAct adj hU G m).symm.trans (Category.comp_id _).symm)))
  · ext m
    exact (Category.comp_id _).trans ((app_homPostcomp_map adj hU f m).trans
      ((ihomMap_eq adj _).symm.trans (Category.id_comp _).symm))

end Published3.Links.InternalHomAlgebra

end
