import Canon.Lemmas.HigherCat.UniversalFamilyCells
import Canon.Lemmas.Supplements.CobordismAction.LiftParameter
import Canon.Lemmas.Supplements.CobordismAction.PointEndomorphisms

/-!
# The 2-endomorphisms of base points in a family of spaces

Let `q : U ⟶ V` be a family of spaces with a map from the universal family.  The product of the
first space of a chain of pointed spaces with a simplex maps to `U`.  So the 2-endomorphisms of its
base point give 2-endomorphisms of the objects of `U`.

## Main definition

* `Supplements.cellEndomorphisms`

## Main result

* `Supplements.cellEndomorphisms_restrict`: this is natural in the chain and in the multi-index.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The base point of a pointed space as a coherent transformation from the point. -/
abbrev baseObject (X : PointedSpace) : (coherentNat pointUple (constUple.{1} X)) _⦋0⦌ :=
  coherentNat.ofNatTrans (basePoint.app X)

/-- Pointed maps keep the base point. -/
theorem postcomp_baseObject {X Y : PointedSpace} (f : X ⟶ Y) :
    (coherentNat.postcomp pointUple (constUpleMap f)).app _ (baseObject X) = baseObject Y :=
  objectEndomorphisms.postcomp_object (constUpleMap f) (app_comp_map basePoint f)

variable {U V : SSet.{1}} {q : U ⟶ V} (u : universalFamily ⟶ U)
  (v : nerve (AsSmall.{1} KanSpace) ⟶ V) (h : u ≫ q = homotopyColimit.toNerve _ ≫ v)
  {l : ℕ} (c : ComposableArrows PointedSpace l)

/-- The points of the first space of a chain, with a simplex, as points of the family `U`. -/
def cellUple : constUple.{1} (c.obj 0) ⊗ (Functor.const _).obj Δ[l] ⟶ (Functor.const _).obj U where
  app _ := pointedCell c ≫ u
  naturality _ _ _ := rfl

/-- The spaces of a chain, as points of `V`. -/
def chainUple : pointUple.{1} ⊗ (Functor.const _).obj Δ[l] ⟶ (Functor.const _).obj V where
  app _ := snd _ _ ≫ SSet.yonedaEquiv.symm
    (c ⋙ PointedSpace.forget ⋙ AsSmall.up : ComposableArrows _ l) ≫ v
  naturality _ _ _ := rfl

include h in
/-- The points lie over the spaces. -/
theorem cellUple_comp : cellUple u c ≫ (Functor.const _).map q =
    toPointUple _ ▷ _ ≫ chainUple v c := by
  refine NatTrans.ext (funext fun K => ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (pointedCell c ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) (pointedCell_toNerve c)).trans ?_)
  rfl

section Reindex

variable {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋l⦌)

/-- The points over a part of a chain. -/
theorem cellUple_reindex :
    constUple.{1} (c.obj 0) ◁ (Functor.const _).map (SSet.stdSimplex.map θ) ≫ cellUple u c =
      constUpleMap (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Functor.const _).obj Δ[m] ≫
        cellUple u ((nerve PointedSpace).map θ.op c) := by
  refine NatTrans.ext (funext fun K => ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ u) (pointedCell_reindex c θ)).trans (Category.assoc _ _ _))

/-- The spaces of a part of a chain. -/
theorem chainUple_reindex :
    pointUple.{1} ◁ (Functor.const _).map (SSet.stdSimplex.map θ) ≫ chainUple v c =
      𝟙 pointUple ▷ (Functor.const _).obj Δ[m] ≫
        chainUple v ((nerve PointedSpace).map θ.op c) := by
  let σ : ComposableArrows _ l := c ⋙ PointedSpace.forget ⋙ AsSmall.up
  have e : SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ =
      SSet.yonedaEquiv.symm ((nerve _).map θ.op σ) := SSet.yonedaEquiv_symm_naturality_left _ _
  exact NatTrans.ext (funext fun K => congrArg (fun t => snd _ _ ≫ t ≫ v) e)

end Reindex

/-- The base points of a chain of pointed spaces, in the family `U`. -/
theorem withParameter_baseObject :
    (coherentNat.withParameter (𝟙 _) (cellUple u c)).app _
      ((coherentNat.precomp (toPointUple _) _).app _ (baseObject (c.obj 0))) =
      coherentNat.ofNatTrans ((Functor.const _).map
        (SSet.yonedaEquiv.symm (u.app _ (pointedSpaces.app (op ⦋l⦌) c))) ≫
          degenerateCells ((Functor.const _).obj U)) := by
  let α : (Functor.const _).obj Δ[l] ⟶ constUple.{1} (c.obj 0) :=
    toPointUple _ ≫ (Functor.const _).map (SSet.yonedaEquiv.symm (ULift.up (c.obj 0).point))
  have e : (coherentNat.precomp (toPointUple ((Functor.const _).obj Δ[l]))
      (constUple.{1} (c.obj 0))).app _ (baseObject (c.obj 0)) = coherentNat.ofNatTrans α :=
    coherentNat.precomp_ofNatTrans _ _
  have e' := coherentNat.withParameter_ofNatTrans (𝟙 ((Functor.const _).obj Δ[l])) (cellUple u c) α
  rw [e]
  refine e'.trans ?_
  refine congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun K => ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) (point_pointedCell c)).trans ?_)
  exact SSet.yonedaEquiv_symm_comp _ _

/-- The looped part of a shape lies over the looped part of the cell. -/
theorem loopedFamilyShape_ι_fst (K : Fin 3 → SimplexCategory) (l : SimplexCategory) :
    loopedFamilyShape.ι.{1}.app (K, l) ≫ fst (cellDiscrete.obj K) (familyParam.obj (K, l)) =
      fst (loopedDiscrete.obj K) (familyParam.obj (K, l)) ≫ loopedDiscrete.ι.app K :=
  rfl

/-- The 2-endomorphisms of a base point, with a simplex of parameters. -/
def parameterEndomorphisms (X : PointedSpace) (K : Fin 3 → SimplexCategory) (l : SimplexCategory) :
    (pointEndomorphisms.{1}.obj X).obj (op K) ⟶ liftSpace (toPointUple (constUple.{1} X))
      (loopedFamilyShape.ι.app (K, l)) (familyShape.param.app (K, l))
        ((coherentNat.precomp (toPointUple _) _).app _ (baseObject X)) :=
  liftSpace.restrict (toPointUple (constUple.{1} X)) (fst _ _) (fst _ _) (toPointUple _)
    (loopedFamilyShape_ι_fst K l) (hom_pointUple_ext _ _) rfl

section Shapes

variable {K K' : Fin 3 → SimplexCategory} {l l' : SimplexCategory} (γ : K' ⟶ K) (θ : l' ⟶ l)

/-- The constant base points restrict to constant base points. -/
theorem precomp_precomp_baseObject (X : PointedSpace) :
    (coherentNat.precomp (familyParam.{1}.map (Prod.mkHom γ θ)) (constUple.{1} X)).app _
      ((coherentNat.precomp (toPointUple _) _).app _ (baseObject X)) =
        (coherentNat.precomp (toPointUple _) _).app _ (baseObject X) := by
  rw [← NatTrans.comp_app_apply, ← coherentNat.precomp_comp]
  rfl

/-- They are natural in the multi-index and in the simplex. -/
theorem parameterEndomorphisms_restrict (X : PointedSpace) : parameterEndomorphisms X K l ≫
    liftSpace.restrict _ (loopedFamilyShape.map (Prod.mkHom γ θ)) (familyShape.map (Prod.mkHom γ θ))
      (familyParam.map (Prod.mkHom γ θ)) (loopedFamilyShape.ι.naturality _).symm
        (familyShape.param.naturality _).symm (precomp_precomp_baseObject γ θ X) =
    (pointEndomorphisms.{1}.obj X).map γ.op ≫ parameterEndomorphisms X K' l' := by
  refine liftSpace.restrict_square (b₂ := 𝟙 pointUple) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact tensorHom_fst _ _
  · exact tensorHom_fst _ _
  · exact hom_pointUple_ext _ _
  · exact hom_pointUple_ext _ _
  · exact ((objectPoints (basePoint.app X)).map γ.op).2

/-- They are natural in the pointed space. -/
theorem parameterEndomorphisms_postcomp {X Y : PointedSpace} (f : X ⟶ Y) (hz) :
    (pointEndomorphisms.{1}.map f).app (op K) ≫ parameterEndomorphisms Y K l =
      parameterEndomorphisms X K l ≫
        liftSpace.postcomp (constUpleMap f) (𝟙 pointUple) (hom_pointUple_ext _ _)
          (loopedFamilyShape.ι.app (K, l)) (familyShape.param.app (K, l)) hz :=
  (liftSpace.restrict_postcomp (constUpleMap f) (𝟙 pointUple) (hom_pointUple_ext _ _) _ _ _
    (loopedFamilyShape_ι_fst K l) (hom_pointUple_ext _ _) _ _ (postcomp_baseObject f) _).symm

end Shapes

/-- The 2-endomorphisms of the base point of the first space of a chain, as 2-endomorphisms of the
family `U`. -/
def cellEndomorphisms (K : Fin 3 → SimplexCategory) :
    (pointEndomorphisms.{1}.obj (c.obj 0)).obj (op K) ⟶
      liftSpace ((Functor.const _).map q) (loopedFamilyShape.ι.app (K, ⦋l⦌))
        (familyShape.param.app (K, ⦋l⦌)) (coherentNat.ofNatTrans ((Functor.const _).map
          (SSet.yonedaEquiv.symm (u.app _ (pointedSpaces.app (op ⦋l⦌) c))) ≫
            degenerateCells ((Functor.const _).obj U))) :=
  parameterEndomorphisms (c.obj 0) K ⦋l⦌ ≫
    liftSpace.withParameter (cellUple u c) (chainUple v c) (cellUple_comp u v h c)
      (loopedFamilyShape.ι.app (K, ⦋l⦌)) (familyShape.param.app (K, ⦋l⦌)) (𝟙 _)
      (withParameter_baseObject u c)

/-- They are natural in the chain and in the multi-index. -/
theorem cellEndomorphisms_restrict {K K' : Fin 3 → SimplexCategory} {m : ℕ} (γ : K' ⟶ K)
    (θ : ⦋m⦌ ⟶ ⦋l⦌) (hz) : cellEndomorphisms u v h c K ≫
    liftSpace.restrict ((Functor.const _).map q) (loopedFamilyShape.map (Prod.mkHom γ θ))
      (familyShape.map (Prod.mkHom γ θ)) (familyParam.map (Prod.mkHom γ θ))
        (loopedFamilyShape.ι.naturality _).symm (familyShape.param.naturality _).symm hz =
    (pointEndomorphisms.{1}.map (c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op K) ≫
      (pointEndomorphisms.{1}.obj _).map γ.op ≫
        cellEndomorphisms u v h ((nerve PointedSpace).map θ.op c) K' := by
  let f := c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  let c' : ComposableArrows PointedSpace m := (nerve PointedSpace).map θ.op c
  let b : familyParam.{1}.obj (K', ⦋m⦌) ⟶ familyParam.obj (K, ⦋l⦌) :=
    familyParam.map (Prod.mkHom γ θ)
  have hf : (coherentNat.postcomp _ (constUpleMap.{1} f)).app _
      ((coherentNat.precomp (toPointUple (familyParam.obj (K', ⦋m⦌))) _).app _
        (baseObject (c.obj 0))) =
      (coherentNat.precomp (toPointUple _) _).app _ (baseObject (c'.obj 0)) := by
    rw [← NatTrans.comp_app_apply, ← coherentNat.precomp_postcomp, NatTrans.comp_app_apply]
    exact congrArg ((coherentNat.precomp _ _).app _) (postcomp_baseObject f)
  have hc : (coherentNat.withParameter (b ≫ 𝟙 _) (cellUple u c)).app _
      ((coherentNat.precomp (toPointUple _) _).app _ (baseObject (c.obj 0))) =
        coherentNat.ofNatTrans ((Functor.const _).map
          (SSet.yonedaEquiv.symm (u.app _ (pointedSpaces.app (op ⦋m⦌) c'))) ≫
            degenerateCells ((Functor.const _).obj U)) := by
    refine Eq.trans ?_ hz
    rw [← precomp_precomp_baseObject γ θ, ← NatTrans.comp_app_apply,
      ← coherentNat.withParameter_precomp, NatTrans.comp_app_apply]
    exact congrArg ((coherentNat.precomp b _).app _) (withParameter_baseObject u c)
  have e₁ := liftSpace.restrict_withParameter (cellUple u c) (chainUple v c) (cellUple_comp u v h c)
    (loopedFamilyShape.map (Prod.mkHom γ θ)) (familyShape.map (Prod.mkHom γ θ)) b
    (loopedFamilyShape.ι.naturality _).symm (familyShape.param.naturality _).symm (𝟙 _)
    (precomp_precomp_baseObject γ θ (c.obj 0)) hz (withParameter_baseObject u c) hc
  have e₂ : liftSpace.withParameter (cellUple u c) (chainUple v c) (cellUple_comp u v h c)
      (loopedFamilyShape.ι.app (K', ⦋m⦌)) (familyShape.param.app (K', ⦋m⦌)) (b ≫ 𝟙 _) hc =
      liftSpace.postcomp (constUpleMap f) (𝟙 pointUple) (hom_pointUple_ext _ _)
        (loopedFamilyShape.ι.app (K', ⦋m⦌)) (familyShape.param.app (K', ⦋m⦌)) hf ≫
      liftSpace.withParameter (cellUple u c') (chainUple v c') (cellUple_comp u v h c')
        (loopedFamilyShape.ι.app (K', ⦋m⦌)) (familyShape.param.app (K', ⦋m⦌)) (𝟙 _)
        (withParameter_baseObject u c') := by
    have k₁ : (constUple.{1} (c.obj 0) ◁ b ≫ cellUple u c) ≫ (Functor.const _).map q =
        toPointUple _ ▷ _ ≫ pointUple ◁ b ≫ chainUple v c :=
      (Category.assoc _ _ _).trans ((congrArg (_ ◁ b ≫ ·) (cellUple_comp u v h c)).trans
        (whisker_exchange_assoc _ _ _))
    have k₂ : (constUpleMap f ▷ familyParam.obj (K', ⦋m⦌) ≫ cellUple u c') ≫
        (Functor.const _).map q = toPointUple _ ▷ _ ≫ 𝟙 pointUple ▷ _ ≫ chainUple v c' :=
      (congrArg (· ≫ (Functor.const _).map q) (cellUple_reindex u c θ)).symm.trans
        (k₁.trans (congrArg (toPointUple _ ▷ _ ≫ ·) (chainUple_reindex v c θ)))
    have h₀ : b ≫ 𝟙 _ = 𝟙 _ ≫ b := (Category.comp_id b).trans (Category.id_comp b).symm
    have z₁ := h₀ ▸ hc
    have z₂ := coherentNat.withParameter_comp (𝟙 _) b (cellUple u c) ▸ z₁
    have z₃ := cellUple_reindex u c θ ▸ z₂
    refine Eq.trans ?_ (liftSpace.postcomp_withParameter (cellUple u c') (chainUple v c')
      (cellUple_comp u v h c') _ _ (constUpleMap f) (𝟙 pointUple) (hom_pointUple_ext _ _) k₂ (𝟙 _)
      hf (withParameter_baseObject u c') z₃).symm
    refine (liftSpace.withParameter_congr rfl rfl _ (cellUple_comp u v h c) _ _ h₀ _ z₁).trans ?_
    refine (liftSpace.withParameter_comp _ _ (cellUple_comp u v h c) b k₁ (𝟙 _) _ z₂).trans ?_
    exact liftSpace.withParameter_congr (cellUple_reindex u c θ) (chainUple_reindex v c θ)
      _ _ _ _ rfl _ _
  have e₃ := parameterEndomorphisms_restrict γ θ (c.obj 0)
  have e₄ := parameterEndomorphisms_postcomp (K := K') (l := ⦋m⦌) f hf
  have e₅ := (pointEndomorphisms.{1}.map f).naturality γ.op
  refine (Category.assoc _ _ _).trans ((congrArg (parameterEndomorphisms _ _ _ ≫ ·) e₁.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) e₃ e₂).trans ?_)))
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₅).trans (Category.assoc _ _ _))))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₄.symm).trans (Category.assoc _ _ _))

end Supplements

end
