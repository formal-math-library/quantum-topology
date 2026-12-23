import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Tensor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Existence

/-!
# Module functors as a balanced Deligne–Kelly product

Let `g` be an object of a `C`-module category `L` with a cocontinuous internal Hom `U`, invertible
lineators and split evaluations. Following by `U` identifies the module functors from `M` to `L`
with the module functors from `M` to `C` acted on by the internal endomorphisms of `g`, so the
module functors from `M` to `L` are the balanced product of those from `M` to `C` with `L`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Proposition 7.11.1; Douglas,
Schommer-Pries, Snyder, *The balanced tensor product of module categories*, Theorem 3.3.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear

namespace Canon

universe w v u₁ u₂

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

namespace InternalEnd

variable {A : Type*} [Category A] [MonoidalCategory A]
  {N : Type*} [Category N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)
  (hsplit : ∀ n, ∃ s : n ⟶ U.obj n ⊙ₗ g, s ≫ ev adj n = 𝟙 n)

include adj hsplit in
/-- With split evaluations the internal Hom is faithful. -/
theorem faithful : U.Faithful :=
  ⟨fun {n n'} f f' h ↦ by
    obtain ⟨s, hs⟩ := hsplit n
    rw [← Category.id_comp f, ← Category.id_comp f', ← hs, Category.assoc, Category.assoc,
      ← map_ev, ← map_ev, h]⟩

include hsplit in
/-- With split evaluations, a morphism of internal Homs linear over the internal endomorphisms
comes from a morphism. -/
theorem exists_map_eq [∀ c n, IsIso (tau adj c n)] {n n' : N} (h : U.obj n ⟶ U.obj n')
    (hh : act adj n ≫ h = h ▷ U.obj g ≫ act adj n') : ∃ d : n ⟶ n', U.map d = h := by
  have ht : U.map (ev adj n) ⊵ₗ g ≫ h ⊵ₗ g ≫ ev adj n' =
      ev adj (U.obj n ⊙ₗ g) ≫ h ⊵ₗ g ≫ ev adj n' := by
    rw [← cancel_epi (tau adj (U.obj n) g ⊵ₗ g), tau_ev_assoc,
      ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    change act adj n ⊵ₗ g ≫ _ = _
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, hh,
      MonoidalLeftAction.comp_actionHomLeft, Category.assoc, act_ev,
      MonoidalLeftAction.action_exchange_assoc]
    simp
  obtain ⟨s, hs⟩ := hsplit n
  obtain ⟨s', hs'⟩ := hsplit (U.obj n ⊙ₗ g)
  refine ⟨s ≫ h ⊵ₗ g ≫ ev adj n', ext adj ?_⟩
  rw [map_ev]
  calc ev adj n ≫ s ≫ h ⊵ₗ g ≫ ev adj n'
      = s' ≫ ev adj (U.obj n ⊙ₗ g) ≫ (ev adj n ≫ s) ≫ h ⊵ₗ g ≫ ev adj n' := by
        rw [reassoc_of% hs']; simp
    _ = _ := by
        rw [← map_ev_assoc adj (ev adj n ≫ s), ← ht, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
          ← U.map_comp, Category.assoc, hs, Category.comp_id, ht, reassoc_of% hs']

end InternalEnd

namespace CocontinuousModuleFunctor

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular InternalEnd.algebraLinear

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]
  {g : L} {U : L ⥤ C} (adj : MonoidalLeftAction.actionRight C g ⊣ U)
  [∀ c l, IsIso (InternalEnd.tau adj c l)] (hU : IsCocontinuousLinear k U)

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [Preadditive L] [Linear k L]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)] [∀ c l, IsIso (InternalEnd.tau adj c l)] in
/-- The internal Hom is lax linear. -/
@[instance_reducible]
def homLaxLeftLinear : U.LaxLeftLinear C where
  μₗ := InternalEnd.tau adj
  μₗ_naturality_left f l := InternalEnd.tau_naturality_left adj f l
  μₗ_naturality_right c {_ _} f := InternalEnd.tau_naturality_right adj c f
  μₗ_associativity c c' l := InternalEnd.tau_assoc adj c c' l
  μₗ_unitality l := (InternalEnd.tau_unit adj l).symm

/-- The internal Hom, as a module functor. -/
noncomputable def homObj : CocontinuousModuleFunctor k C L C :=
  letI := homLaxLeftLinear adj
  letI : U.LeftLinear C := leftLinearOfIsIsoμ _ fun c l ↦
    inferInstanceAs (IsIso (InternalEnd.tau adj c l))
  of U hU

variable [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M C)]
  [LocallySmall.{v} (CocontinuousModuleFunctor k C M L)]

/-- Following module functors by the internal Hom. -/
noncomputable def homPostcomp : ShrinkHoms (CocontinuousModuleFunctor k C M L) ⥤
    ShrinkHoms (CocontinuousModuleFunctor k C M C) :=
  (ShrinkHoms.equivalence _).inverse ⋙ compFunctor.flip.obj (homObj adj hU) ⋙
    (ShrinkHoms.equivalence _).functor

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)] in
theorem app_homPostcomp_map {G G' : ShrinkHoms (CocontinuousModuleFunctor k C M L)} (f : G ⟶ G')
    (m : M) : app ((ShrinkHoms.inverse _).map ((homPostcomp adj hU).map f)) m =
      U.map (app ((ShrinkHoms.inverse _).map f) m) :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- The internal endomorphisms of `g` act on a module functor followed by the internal Hom. -/
noncomputable def homAct (G : ShrinkHoms (CocontinuousModuleFunctor k C M L)) :
    (homPostcomp adj hU).obj G ⊙ᵣ U.obj g ⟶ (homPostcomp adj hU).obj G :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).map (homMk
    (F := comp (ShrinkHoms.fromShrinkHoms G) (homObj adj hU) ⊙ᵣ U.obj g)
    (G := comp (ShrinkHoms.fromShrinkHoms G) (homObj adj hU))
    { app := fun m ↦ InternalEnd.act adj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m)
      naturality := fun _ _ f ↦ (InternalEnd.act_naturality adj _).symm }
    fun c m ↦ by
      let x := (ShrinkHoms.fromShrinkHoms G).obj.functor
      change ((α_ c (U.obj (x.obj m)) (U.obj g)).inv ≫
          (InternalEnd.tau adj c (x.obj m) ≫ U.map (μₗ x c m)) ▷ U.obj g) ≫
            InternalEnd.act adj (x.obj (c ⊙ₗ m)) =
        c ◁ InternalEnd.act adj (x.obj m) ≫ InternalEnd.tau adj c (x.obj m) ≫ U.map (μₗ x c m)
      rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
        ← InternalEnd.act_naturality, reassoc_of% (InternalEnd.tau_act adj c (x.obj m)),
        Iso.inv_hom_id_assoc])

theorem app_homAct (G : ShrinkHoms (CocontinuousModuleFunctor k C M L)) (m : M) :
    app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m =
      InternalEnd.act adj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m) :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- Module functors into `L` as algebras in module functors into `C`. -/
noncomputable def toAlgebra : ShrinkHoms (CocontinuousModuleFunctor k C M L) ⥤
    (InternalEnd.monad adj (ShrinkHoms (CocontinuousModuleFunctor k C M C))).Algebra where
  obj G :=
    { A := (homPostcomp adj hU).obj G
      a := homAct adj hU G
      unit := shrink_hom_ext fun m ↦ by
        change app ((ShrinkHoms.inverse _).map
          (((MonoidalRightAction.actionUnitIso ((homPostcomp adj hU).obj G)).inv ≫
            (homPostcomp adj hU).obj G ⊴ᵣ InternalEnd.one adj) ≫ homAct adj hU G)) m = _
        rw [app_inverse_map_comp, app_inverse_map_comp, shrinkHoms_inverse_rightActionHomRight]
        have hinv : app ((ShrinkHoms.inverse _).map (MonoidalRightAction.actionUnitIso (C := C)
            ((homPostcomp adj hU).obj G)).inv) m =
              (ρ_ (U.obj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m))).inv :=
          congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)
        rw [hinv, app_homAct]
        change ((ρ_ (U.obj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m))).inv ≫
          U.obj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m) ◁ InternalEnd.one adj) ≫
            InternalEnd.act adj ((ShrinkHoms.fromShrinkHoms G).obj.functor.obj m) = _
        rw [Category.assoc, InternalEnd.act_one, Iso.inv_hom_id]
        exact (app_inverse_map_id ((homPostcomp adj hU).obj G) m).symm
      assoc := shrink_hom_ext fun m ↦ by
        change app ((ShrinkHoms.inverse _).map
            (((MonoidalRightAction.actionAssocIso ((homPostcomp adj hU).obj G) (U.obj g)
              (U.obj g)).inv ≫ (homPostcomp adj hU).obj G ⊴ᵣ InternalEnd.act adj g) ≫
                homAct adj hU G)) m =
          app ((ShrinkHoms.inverse _).map (homAct adj hU G ⊵ᵣ U.obj g ≫ homAct adj hU G)) m
        rw [app_inverse_map_comp, app_inverse_map_comp, app_inverse_map_comp,
          shrinkHoms_inverse_rightActionHomRight, shrinkHoms_inverse_rightAssoc_inv,
          shrinkHoms_inverse_rightActionHomLeft]
        let n := (ShrinkHoms.fromShrinkHoms G).obj.functor.obj m
        change ((α_ (U.obj n) (U.obj g) (U.obj g)).hom ≫ U.obj n ◁ InternalEnd.act adj g) ≫
            app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m =
          app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m ▷ U.obj g ≫
            app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m
        rw [app_homAct]
        exact (Category.assoc _ _ _).trans (InternalEnd.act_mul adj n) }
  map {G G'} f :=
    { f := (homPostcomp adj hU).map f
      h := shrink_hom_ext fun m ↦ by
        change app ((ShrinkHoms.inverse _).map
            ((homPostcomp adj hU).map f ⊵ᵣ U.obj g ≫ homAct adj hU G')) m =
          app ((ShrinkHoms.inverse _).map (homAct adj hU G ≫ (homPostcomp adj hU).map f)) m
        rw [app_inverse_map_comp, app_inverse_map_comp, shrinkHoms_inverse_rightActionHomLeft]
        change app ((ShrinkHoms.inverse _).map ((homPostcomp adj hU).map f)) m ▷ U.obj g ≫
            app ((ShrinkHoms.inverse _).map (homAct adj hU G')) m =
          app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m ≫
            app ((ShrinkHoms.inverse _).map ((homPostcomp adj hU).map f)) m
        rw [app_homPostcomp_map, app_homAct, app_homAct]
        exact (InternalEnd.act_naturality adj _).symm }
  map_id G := Monad.Algebra.Hom.ext ((homPostcomp adj hU).map_id G)
  map_comp f f' := Monad.Algebra.Hom.ext ((homPostcomp adj hU).map_comp f f')

variable (hsplit : ∀ l, ∃ s : l ⟶ U.obj l ⊙ₗ g, s ≫ InternalEnd.ev adj l = 𝟙 l)

include hsplit in
/-- Following by the internal Hom with the action of the internal endomorphisms is faithful. -/
theorem faithful_toAlgebra : (toAlgebra (M := M) adj hU).Faithful := by
  have := InternalEnd.faithful adj hsplit
  refine ⟨fun {G G'} f f' h ↦ shrink_hom_ext fun m ↦ U.map_injective ?_⟩
  have h' : (homPostcomp adj hU).map f = (homPostcomp adj hU).map f' :=
    congrArg Monad.Algebra.Hom.f h
  rw [← app_homPostcomp_map adj hU, ← app_homPostcomp_map adj hU, h']

include hsplit in
/-- Following by the internal Hom with the action of the internal endomorphisms is full. -/
theorem full_toAlgebra : (toAlgebra (M := M) adj hU).Full := by
  have := InternalEnd.faithful adj hsplit
  refine ⟨fun {G G'} h ↦ ?_⟩
  let α : comp (ShrinkHoms.fromShrinkHoms G) (homObj adj hU) ⟶
      comp (ShrinkHoms.fromShrinkHoms G') (homObj adj hU) := (ShrinkHoms.inverse _).map h.f
  let x := (ShrinkHoms.fromShrinkHoms G).obj.functor
  let y := (ShrinkHoms.fromShrinkHoms G').obj.functor
  have hd : ∀ m, ∃ d : x.obj m ⟶ y.obj m, U.map d = app α m := fun m ↦ by
    refine InternalEnd.exists_map_eq adj hsplit _ ?_
    have e := congrArg (fun t ↦ app ((ShrinkHoms.inverse _).map t) m) h.h
    change app ((ShrinkHoms.inverse _).map (h.f ⊵ᵣ U.obj g ≫ homAct adj hU G')) m =
      app ((ShrinkHoms.inverse _).map (homAct adj hU G ≫ h.f)) m at e
    replace e := ((app_inverse_map_comp _ _ m).symm.trans e).trans (app_inverse_map_comp _ _ m)
    rw [shrinkHoms_inverse_rightActionHomLeft] at e
    change app α m ▷ U.obj g ≫ app ((ShrinkHoms.inverse _).map (homAct adj hU G')) m =
      app ((ShrinkHoms.inverse _).map (homAct adj hU G)) m ≫ app α m at e
    rw [app_homAct, app_homAct] at e
    exact e.symm
  choose d hd using hd
  refine ⟨(ShrinkHoms.functor (CocontinuousModuleFunctor k C M L)).map (homMk
    (F := ShrinkHoms.fromShrinkHoms G) (G := ShrinkHoms.fromShrinkHoms G')
    { app := d
      naturality := fun m m' f ↦ U.map_injective (by
        rw [U.map_comp, U.map_comp, hd, hd]
        exact α.hom.natTrans.naturality f) }
    fun c m ↦ U.map_injective ((cancel_epi (InternalEnd.tau adj c (x.obj m))).1 ?_)),
    Monad.Algebra.Hom.ext (shrink_hom_ext fun m ↦ ?_)⟩
  · have e := app_μₗ α c m
    change (InternalEnd.tau adj c (x.obj m) ≫ U.map (μₗ x c m)) ≫ app α (c ⊙ₗ m) =
      c ◁ app α m ≫ InternalEnd.tau adj c (y.obj m) ≫ U.map (μₗ y c m) at e
    change InternalEnd.tau adj c (x.obj m) ≫ U.map (μₗ x c m ≫ d (c ⊙ₗ m)) =
      InternalEnd.tau adj c (x.obj m) ≫ U.map (c ⊴ₗ d m ≫ μₗ y c m)
    rw [U.map_comp, U.map_comp, hd, ← reassoc_of% (InternalEnd.tau_naturality_right adj c (d m)),
      hd]
    exact (Category.assoc _ _ _).symm.trans e
  · change app ((ShrinkHoms.inverse _).map ((homPostcomp adj hU).map _)) m = app α m
    exact (app_homPostcomp_map adj hU _ m).trans ((congrArg U.map
      (congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _))).trans (hd m))

variable (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))

/-- On a tensor product, following by the internal Hom is acting by it. -/
noncomputable def homTensorIso (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (l : L) :
    X ⊙ᵣ U.obj l ≅ (homPostcomp adj hU).obj (((tensorShrink hL).obj X).obj l) :=
  (ShrinkHoms.functor (CocontinuousModuleFunctor k C M C)).mapIso (isoMk
    (F := ShrinkHoms.fromShrinkHoms X ⊙ᵣ U.obj l)
    (G := comp (comp (ShrinkHoms.fromShrinkHoms X) (actObj hL l)) (homObj adj hU))
    (NatIso.ofComponents
      (fun m ↦ @asIso _ _ _ _
        (InternalEnd.tau adj ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) l)
        (‹∀ c l, IsIso (InternalEnd.tau adj c l)› _ _))
      fun {m m'} f ↦ InternalEnd.tau_naturality_left adj _ l)
    fun c m ↦ by
      let x := (ShrinkHoms.fromShrinkHoms X).obj.functor
      change ((α_ c (x.obj m) (U.obj l)).inv ≫ μₗ x c m ▷ U.obj l) ≫
          InternalEnd.tau adj (x.obj (c ⊙ₗ m)) l =
        c ◁ InternalEnd.tau adj (x.obj m) l ≫ InternalEnd.tau adj c (x.obj m ⊙ₗ l) ≫
          U.map ((αₗ c (x.obj m) l).inv ≫ μₗ x c m ⊵ₗ l)
      rw [U.map_comp, ← cancel_epi (α_ c (x.obj m) (U.obj l)).hom, Category.assoc,
        Iso.hom_inv_id_assoc, ← reassoc_of% (InternalEnd.tau_assoc adj c (x.obj m) l),
        ← U.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
      exact InternalEnd.tau_naturality_left adj _ l)

theorem app_homTensorIso_hom (X : ShrinkHoms (CocontinuousModuleFunctor k C M C)) (l : L)
    (m : M) : app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l).hom) m =
      InternalEnd.tau adj ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) l :=
  congrArg (fun t ↦ app t m) (shrinkHoms_inverse_map_functor_map _)

/-- On a tensor product, the algebra of the internal Hom is the pure tensor. -/
noncomputable def toAlgebraTensorIso (X : ShrinkHoms (CocontinuousModuleFunctor k C M C))
    (l : L) : InternalEnd.pureTensor adj X l ≅
      (toAlgebra adj hU).obj (((tensorShrink hL).obj X).obj l) :=
  Monad.Algebra.isoMk (homTensorIso adj hU hL X l) (shrink_hom_ext fun m ↦ by
    change app ((ShrinkHoms.inverse _).map ((homTensorIso adj hU hL X l).hom ⊵ᵣ U.obj g ≫
        homAct adj hU _)) m =
      app ((ShrinkHoms.inverse _).map (((MonoidalRightAction.actionAssocIso X (U.obj l)
        (U.obj g)).inv ≫ X ⊴ᵣ InternalEnd.act adj l) ≫ (homTensorIso adj hU hL X l).hom)) m
    rw [app_inverse_map_comp, app_inverse_map_comp, app_inverse_map_comp,
      shrinkHoms_inverse_rightActionHomLeft, shrinkHoms_inverse_rightAssoc_inv,
      shrinkHoms_inverse_rightActionHomRight]
    let x := (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m
    change app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l).hom) m ▷ U.obj g ≫
        app ((ShrinkHoms.inverse _).map (homAct adj hU (((tensorShrink hL).obj X).obj l))) m =
      ((α_ x (U.obj l) (U.obj g)).hom ≫ x ◁ InternalEnd.act adj l) ≫
        app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l).hom) m
    rw [app_homAct, app_homTensorIso_hom]
    exact (InternalEnd.tau_act adj x l).trans (Category.assoc _ _ _).symm)

variable [HasColimitsOfSize.{v, v} C] [HasColimitsOfSize.{v, v} L]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft C c)]
  [IsBilinearAction k C C] [IsBilinearAction k C L]
  (hLl : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft L c))

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  [∀ c : C, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight C c)] in
include hLl in
/-- Following by the internal Hom is cocontinuous and linear. -/
theorem isCocontinuousLinear_homPostcomp :
    IsCocontinuousLinear k (homPostcomp (M := M) adj hU) := by
  have := fun c ↦ (hLl c).preservesColimits
  have := hU.additive
  have := hU.linear
  have := hU.preservesColimits
  refine ⟨⟨fun {G G' f f'} ↦ shrink_hom_ext fun m ↦ ?_⟩,
    ⟨fun {G G'} f r ↦ shrink_hom_ext fun m ↦ ?_⟩,
    preservesColimitsOfSize_of_evaluation _ fun m ↦ ⟨fun {J} _ ↦ ?_⟩⟩
  · exact (app_homPostcomp_map adj hU (f + f') m).trans
      ((congrArg U.map (app_inverse_map_add f f' m)).trans (U.map_add.trans
      ((congrArg₂ (· + ·) (app_homPostcomp_map adj hU f m).symm
        (app_homPostcomp_map adj hU f' m).symm).trans (app_inverse_map_add _ _ m).symm)))
  · exact (app_homPostcomp_map adj hU (r • f) m).trans
      ((congrArg U.map (app_inverse_map_smul r f m)).trans ((U.map_smul r _).trans
      ((congrArg (r • ·) (app_homPostcomp_map adj hU f m).symm).trans
        (app_inverse_map_smul r _ m).symm)))
  · have := preservesColimitsOfShape_evaluation (k := k) (C := C) (M := M) (L := L) (J := J) m
    let e : ((ShrinkHoms.equivalence _).inverse ⋙ forget k C M L ⋙ (evaluation M L).obj m) ⋙ U ≅
      homPostcomp adj hU ⋙ (ShrinkHoms.equivalence _).inverse ⋙ forget k C M C ⋙
        (evaluation M C).obj m :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
        (Category.comp_id _).trans ((app_homPostcomp_map adj hU f m).symm.trans
          (Category.id_comp _).symm)
    exact preservesColimitsOfShape_of_natIso (J := J) e

include hLl in
/-- The comparison with the algebras of the internal endomorphism monad carries the tensor product
to the pure tensor. -/
theorem exists_comparisonIso
    [(InternalEnd.monad adj (ShrinkHoms (CocontinuousModuleFunctor k C M C)) :
      ShrinkHoms (CocontinuousModuleFunctor k C M C) ⥤
        ShrinkHoms (CocontinuousModuleFunctor k C M C)).Additive]
    [(InternalEnd.monad adj (ShrinkHoms (CocontinuousModuleFunctor k C M C)) :
      ShrinkHoms (CocontinuousModuleFunctor k C M C) ⥤
        ShrinkHoms (CocontinuousModuleFunctor k C M C)).Linear k]
    [HasColimitsOfSize.{v, v} (ShrinkHoms (CocontinuousModuleFunctor k C M C))]
    (hr : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight
      (ShrinkHoms (CocontinuousModuleFunctor k C M C)) c))
    (hl : ∀ X : ShrinkHoms (CocontinuousModuleFunctor k C M C),
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft C X)) :
    ∃ hK : IsCocontinuousLinear k (toAlgebra (M := M) adj hU),
      Nonempty ((tensorBalanced (M := M) hL hLl).postcompObj
        (BalancedFunctor.rightExactOfCocontinuous ⟨toAlgebra adj hU, hK⟩) ≅
          InternalEnd.balancedPureTensor adj hr hl hU) := by
  let N := ShrinkHoms (CocontinuousModuleFunctor k C M C)
  have hT := InternalEnd.monad_isCocontinuousLinear adj N hr
  have := hT.preservesColimits
  have hR := isCocontinuousLinear_homPostcomp (M := M) adj hU hLl
  have hK : IsCocontinuousLinear k (toAlgebra (M := M) adj hU) := by
    have := hR.additive
    have := hR.linear
    have := hR.preservesColimits
    have : PreservesColimitsOfSize.{v, v} (toAlgebra adj hU ⋙
        (InternalEnd.monad adj N).forget) :=
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (homPostcomp adj hU))
    exact ⟨⟨fun {_ _ f f'} ↦ Monad.Algebra.Hom.ext (homPostcomp adj hU).map_add⟩,
      ⟨fun {_ _} f r ↦ Monad.Algebra.Hom.ext ((homPostcomp adj hU).map_smul r f)⟩,
      preservesColimits_of_reflects_of_preserves _ (InternalEnd.monad adj N).forget⟩
  let K : CocontinuousLinearFunctor k (ShrinkHoms (CocontinuousModuleFunctor k C M L))
    (InternalEnd.monad adj N).Algebra := ⟨toAlgebra adj hU, hK⟩
  let F := (tensorBalanced (M := M) hL hLl).postcompObj
    (BalancedFunctor.rightExactOfCocontinuous K)
  let F₀ := InternalEnd.balancedPureTensor adj hr hl hU
  let i : F₀.toFunctor ≅ F.toFunctor := NatIso.ofComponents (fun X ↦ NatIso.ofComponents
    (fun l ↦ toAlgebraTensorIso adj hU hL X l)
      fun {l l'} f ↦ Monad.Algebra.Hom.ext (shrink_hom_ext fun m ↦ by
        change app ((ShrinkHoms.inverse _).map (X ⊴ᵣ U.map f ≫
            (homTensorIso adj hU hL X l').hom)) m =
          app ((ShrinkHoms.inverse _).map ((homTensorIso adj hU hL X l).hom ≫
            (homPostcomp adj hU).map (((tensorShrink hL).obj X).map f))) m
        rw [app_inverse_map_comp, app_inverse_map_comp, shrinkHoms_inverse_rightActionHomRight]
        change (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ◁ U.map f ≫
            app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l').hom) m =
          app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l).hom) m ≫
            app ((ShrinkHoms.inverse _).map
              ((homPostcomp adj hU).map (((tensorShrink hL).obj X).map f))) m
        rw [app_homTensorIso_hom, app_homTensorIso_hom, app_homPostcomp_map,
          app_tensorShrink_obj_map]
        exact InternalEnd.tau_naturality_right adj _ f))
    fun {X X'} f ↦ NatTrans.ext (funext fun l ↦ Monad.Algebra.Hom.ext
      (shrink_hom_ext fun m ↦ by
        change app ((ShrinkHoms.inverse _).map (f ⊵ᵣ U.obj l ≫
            (homTensorIso adj hU hL X' l).hom)) m =
          app ((ShrinkHoms.inverse _).map ((homTensorIso adj hU hL X l).hom ≫
            (homPostcomp adj hU).map (((tensorShrink hL).map f).app l))) m
        rw [app_inverse_map_comp, app_inverse_map_comp, shrinkHoms_inverse_rightActionHomLeft]
        change app ((ShrinkHoms.inverse _).map f) m ▷ U.obj l ≫
            app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X' l).hom) m =
          app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X l).hom) m ≫
            app ((ShrinkHoms.inverse _).map
              ((homPostcomp adj hU).map (((tensorShrink hL).map f).app l))) m
        rw [app_homTensorIso_hom, app_homTensorIso_hom, app_homPostcomp_map, app_tensorShrink_map]
        exact InternalEnd.tau_naturality_left adj _ l))
  have hc : ∀ X c l, (F₀.balance X c l).hom ≫ (i.hom.app X).app (c ⊙ₗ l) =
      (i.hom.app (X ⊙ᵣ c)).app l ≫ (F.balance X c l).hom := fun X c l ↦
    Monad.Algebra.Hom.ext (shrink_hom_ext fun m ↦ by
      change app ((ShrinkHoms.inverse _).map
          (((MonoidalRightAction.actionAssocIso X c (U.obj l)).inv ≫
            X ⊴ᵣ InternalEnd.tau adj c l) ≫ (homTensorIso adj hU hL X (c ⊙ₗ l)).hom)) m =
        app ((ShrinkHoms.inverse _).map ((homTensorIso adj hU hL (X ⊙ᵣ c) l).hom ≫
          (homPostcomp adj hU).map (tensorBalance hL X c l).hom)) m
      rw [app_inverse_map_comp, app_inverse_map_comp, app_inverse_map_comp,
        shrinkHoms_inverse_rightAssoc_inv, shrinkHoms_inverse_rightActionHomRight]
      change ((α_ ((ShrinkHoms.fromShrinkHoms X).obj.functor.obj m) c (U.obj l)).hom ≫
          (ShrinkHoms.fromShrinkHoms X).obj.functor.obj m ◁ InternalEnd.tau adj c l) ≫
            app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL X (c ⊙ₗ l)).hom) m =
        app ((ShrinkHoms.inverse _).map (homTensorIso adj hU hL (X ⊙ᵣ c) l).hom) m ≫
          app ((ShrinkHoms.inverse _).map
            ((homPostcomp adj hU).map (tensorBalance hL X c l).hom)) m
      rw [app_homTensorIso_hom, app_homTensorIso_hom, app_homPostcomp_map, app_tensorBalance_hom]
      exact (Category.assoc _ _ _).trans (InternalEnd.tau_assoc adj _ c l).symm)
  exact ⟨hK, ⟨
    { hom :=
        { toNatTrans := i.inv
          comm := fun X c l ↦ by
            rw [← cancel_epi ((i.hom.app (X ⊙ᵣ c)).app l), ← reassoc_of% (hc X c l),
              ← NatTrans.comp_app, Iso.hom_inv_id_app, NatTrans.id_app, Category.comp_id,
              ← NatTrans.comp_app_assoc, Iso.hom_inv_id_app, NatTrans.id_app, Category.id_comp] }
      inv := { toNatTrans := i.hom, comm := hc }
      hom_inv_id := BalancedFunctor.hom_ext i.inv_hom_id
      inv_hom_id := BalancedFunctor.hom_ext i.hom_inv_id }⟩⟩

include hLl in
/-- With split evaluations the comparison with the algebras is an equivalence. -/
theorem isEquivalence_toAlgebra
    [IsLocallyPresentable.{v} (ShrinkHoms (CocontinuousModuleFunctor k C M C))]
    (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight C l : C ⥤ L))
    (hr : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight
      (ShrinkHoms (CocontinuousModuleFunctor k C M C)) c))
    (hl : ∀ X : ShrinkHoms (CocontinuousModuleFunctor k C M C),
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft C X))
    (hsplit : ∀ l, ∃ s : l ⟶ U.obj l ⊙ₗ g, s ≫ InternalEnd.ev adj l = 𝟙 l) :
    (toAlgebra (M := M) adj hU).IsEquivalence := by
  let N := ShrinkHoms (CocontinuousModuleFunctor k C M C)
  let P := ShrinkHoms (CocontinuousModuleFunctor k C M L)
  have hT := InternalEnd.monad_isCocontinuousLinear adj N hr
  have := hT.additive
  have := hT.linear
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} N
  have : HasColimitsOfSize.{v, v} N := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  have := fun c ↦ (hLl c).preservesColimits
  have : HasColimitsOfSize.{v, v} (CocontinuousModuleFunctor k C M L) :=
    ⟨fun _ _ ↦ hasColimitsOfShape⟩
  have : HasColimitsOfSize.{v, v} P :=
    Adjunction.has_colimits_of_equivalence (ShrinkHoms.equivalence _).inverse
  have : HasColimitsOfSize.{0, 0} P := hasSmallestColimitsOfHasColimits P
  obtain ⟨hK, ⟨e⟩⟩ := exists_comparisonIso adj hU hL hLl hr hl
  have := faithful_toAlgebra (M := M) adj hU hsplit
  have := full_toAlgebra (M := M) adj hU hsplit
  exact ((InternalEnd.isBalancedDeligneKellyProduct adj hr hl hU hsplit).exists_inverse_comparison
    (InternalEnd.isEquivalence_cocontinuousPostcomp adj hr hl hU hsplit P)
    (isCocontinuousBilinear_tensorShrink hL hLl) ⟨_, hK⟩ e).1

include hU hLl in
/-- The module functors into `L` are the balanced Deligne–Kelly product of the module functors
into `C` with `L`. -/
theorem isBalancedDeligneKellyProduct_tensor
    [IsLocallyPresentable.{v} (ShrinkHoms (CocontinuousModuleFunctor k C M L))]
    [IsLocallyPresentable.{v} (ShrinkHoms (CocontinuousModuleFunctor k C M C))]
    (hr : ∀ c : C, IsCocontinuousLinear k (MonoidalRightAction.actionRight
      (ShrinkHoms (CocontinuousModuleFunctor k C M C)) c))
    (hl : ∀ X : ShrinkHoms (CocontinuousModuleFunctor k C M C),
      IsCocontinuousLinear k (MonoidalRightAction.actionLeft C X))
    (hsplit : ∀ l, ∃ s : l ⟶ U.obj l ⊙ₗ g, s ≫ InternalEnd.ev adj l = 𝟙 l) :
    (tensorBalanced (M := M) hL hLl).IsBalancedDeligneKellyProduct := by
  let N := ShrinkHoms (CocontinuousModuleFunctor k C M C)
  have hT := InternalEnd.monad_isCocontinuousLinear adj N hr
  have := hT.additive
  have := hT.linear
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} N
  have : HasColimitsOfSize.{v, v} N := IsCardinalLocallyPresentable.toHasColimitsOfSize κ
  obtain ⟨hK, ⟨e⟩⟩ := exists_comparisonIso adj hU hL hLl hr hl
  have := faithful_toAlgebra (M := M) adj hU hsplit
  have := full_toAlgebra (M := M) adj hU hsplit
  exact (InternalEnd.isBalancedDeligneKellyProduct adj hr hl hU hsplit).of_comparison
    (isCocontinuousBilinear_tensorShrink hL hLl) ⟨_, hK⟩ e

end CocontinuousModuleFunctor

end Canon
