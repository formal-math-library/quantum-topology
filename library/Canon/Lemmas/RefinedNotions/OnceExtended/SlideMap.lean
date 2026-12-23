import Canon.Lemmas.RefinedNotions.OnceExtended.Fibrant
import Canon.Lemmas.RefinedNotions.OnceExtended.Slide

/-!
# Strict functors on closed bordisms and on loops

Let `g` be a strict functor on framed bordisms whose target has a single cell over `⟨0⟩` in every
level. All empty bordisms have the same value under `g`, so `g` does not see the paths of the
sliding map: on the loops at the empty manifold that come from closed bordisms it is the restriction
to these.

## Main result

* `RefinedNotions.OnceExtended.slide_comp_loopGammaMap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open MonoidalCategory
open AdditionalLemmas AdditionalLemmas.Discs HigherFusion
open CartesianMonoidalCategory (lift snd comp_lift lift_map lift_snd hom_ext)

noncomputable section

namespace RefinedNotions.OnceExtended

/-- An arrow with a constant path is a strict one. -/
theorem isStrict_mk {K X Y Z : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} {a : K ⟶ X} {b : K ⟶ Y}
    {p : K ⟶ pathSpace Z} (h₀ : a ≫ f = p ≫ pathSpace.ev Z 0) (h₁ : b ≫ g = p ≫ pathSpace.ev Z 1)
    (hp : p = a ≫ f ≫ pathSpace.const Z) : IsStrict (hoPullback.mk a b p h₀ h₁) a := by
  have w : a ≫ f = b ≫ g := by
    rw [h₁, hp, Category.assoc, Category.assoc, pathSpace.const_ev, Category.comp_id]
  refine ⟨b, w, hoPullback.hom_ext ?_ ?_ ?_⟩
  · rw [hoPullback.mk_fst, hoPullback.lift_fst]
  · rw [hoPullback.mk_snd, hoPullback.lift_snd]
  · rw [hoPullback.mk_path, hoPullback.lift_path, hp]

/-- An empty bordism is one without labels. -/
theorem exists_unitHom_eq {m : SegalGamma} {K L} (p : (((PBordFrGamma 3 3).obj m).obj K).obj L)
    (hp : p.1.2 = fun _ => ∅) :
    ∃ y, (((PBordFrGamma 3 3).map (SegalGamma.unitHom m)).app K).app L y = p := by
  refine ⟨⟨(p.1.1, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, ?_⟩
  refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ hp.symm))
  funext β
  refine Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_
  obtain ⟨β', -⟩ := Set.mem_iUnion.1 hz
  exact β'.elim0

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (g : PBordFrGamma 3 3 ⟶ R)

include hR in
/-- All empty bordisms have the same value. -/
theorem app_eq_of_isEmpty {m : SegalGamma} {K L} {p q : (((PBordFrGamma 3 3).obj m).obj K).obj L}
    (hp : p.1.2 = fun _ => ∅) (hq : q.1.2 = fun _ => ∅) :
    ((g.app m).app K).app L p = ((g.app m).app K).app L q := by
  obtain ⟨y, rfl⟩ := exists_unitHom_eq p hp
  obtain ⟨y', rfl⟩ := exists_unitHom_eq q hq
  have h := g.naturality (SegalGamma.unitHom m)
  have h' (y) := congrArg (fun t => (t.app K).app L y) h
  refine (h' y).trans (Eq.trans ?_ (h' y').symm)
  exact congrArg (((R.map (SegalGamma.unitHom m)).app K).app L) ((hR K L).elim _ _)

include hR in
/-- The path of an end has constant value. -/
theorem endPath_comp (m : SegalGamma) (i : Fin 2) (k) :
    endPath m i k ≫ ((curryMap (g.app m)).app (op ⦋0⦌)).app k =
      snd _ _ ≫ (closedEnd m i).app k ≫ ((curryMap (g.app m)).app (op ⦋0⦌)).app k := by
  ext l p
  exact app_eq_of_isEmpty hR g rfl (isEmpty_of_hasUnitEnd (p.2.2 i))

/-- A constant path of images. -/
theorem curry_snd_comp {X Z : SSet.{0}} (c : X ⟶ Z) :
    MonoidalClosed.curry (snd Δ[1] X ≫ c) = c ≫ pathSpace.const Z :=
  (congrArg MonoidalClosed.curry (CartesianMonoidalCategory.whiskerLeft_snd _ c)).symm.trans
    (MonoidalClosed.curry_natural_left c (snd Δ[1] Z))

/-- An arrow whose path becomes constant is sent to a strict one. -/
theorem isStrict_hoPullbackFunctorMk_comp {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    (φ : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    {T : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {a : T ⟶ curry X _⦋1⦌}
    {p : T ⟶ (curry X _⦋0⦌ ⊗ curry X _⦋0⦌) ⋙ ihom Δ[1]} {h₀ h₁} {k}
    (hp : p.app k ≫ (ihom Δ[1]).map
        ((((curryMap φ).app (op ⦋0⦌)).app k) ⊗ₘ (((curryMap φ).app (op ⦋0⦌)).app k)) =
      (a.app k ≫ ((curryMap φ).app (op ⦋1⦌)).app k) ≫
        (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k ≫ pathSpace.const _) :
    IsStrict (((hoPullbackFunctorMk a (AdditionalLemmas.toPoint _) p h₀ h₁ : T ⟶ X.homSpace x y) ≫
      homSpaceMapOfEq φ hx hy).app k) (a.app k ≫ ((curryMap φ).app (op ⦋1⦌)).app k) := by
  subst hx hy
  have hf : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) = (curryMap φ).app (op ⦋1⦌) ≫
          lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by ext : 1 <;> simp
  have hg : lift (X.objPoint x) (X.objPoint y) ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ x)) (Y.objPoint (objMap φ y)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  have h := hoPullback.mk_map _ _ _ (h₀ k) (h₁ k) _ _ _ (congr_app hf k) (congr_app hg k)
  exact (congrArg (IsStrict · _) h).mpr (isStrict_mk _ _ (hp.trans (Category.assoc _ _ _)))

include hR in
/-- The paths of the ends have constant values. -/
theorem endPaths_comp (m : SegalGamma) (k) :
    (endPaths m).app k ≫ (ihom Δ[1]).map ((((curryMap (g.app m)).app (op ⦋0⦌)).app k) ⊗ₘ
        (((curryMap (g.app m)).app (op ⦋0⦌)).app k)) =
      lift ((closedEnd m 0).app k ≫ ((curryMap (g.app m)).app (op ⦋0⦌)).app k)
        ((closedEnd m 1).app k ≫ ((curryMap (g.app m)).app (op ⦋0⦌)).app k) ≫
          pathSpace.const _ := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans (Eq.trans ?_ (curry_snd_comp _))
  refine congrArg MonoidalClosed.curry ((lift_map _ _ _ _).trans (Eq.trans ?_
    (comp_lift _ _ _).symm))
  exact congrArg₂ lift (endPath_comp hR g m 0 k) (endPath_comp hR g m 1 k)

/-- The ends of the value of a closed bordism. -/
theorem closedEnd_comp (m : SegalGamma) (i : Fin 2) (k) :
    (closedEnd m i).app k ≫ ((curryMap (g.app m)).app (op ⦋0⦌)).app k =
      ((loopCellsι (PBordFrGamma 3 3) m).app k ≫ ((curryMap (g.app m)).app (op ⦋1⦌)).app k) ≫
        (((R.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).app k :=
  congrArg (fun t => (loopCellsι (PBordFrGamma 3 3) m ≫ t).app k)
    (curryMap_naturality (g.app m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)

/-- The sliding map followed by a strict functor, over a finite set. -/
theorem slideApp_comp_homSpaceMapOfEq {e : (R.obj (0 : ℕ)).Obj}
    (he : ((g.app (0 : ℕ)).app (op fun _ : Fin 3 => ⦋0⦌)).app (op ⦋0⦌) emptyBord = e)
    (m : SegalGamma) :
    slideApp m ≫ homSpaceMapOfEq (g.app m) (objMap_app_gammaBase_of_eq g he m)
        (objMap_app_gammaBase_of_eq g he m) =
      loopCellsMap (m := m) g ≫ loopCellsToHom hR e := by
  ext k : 2
  refine IsStrict.eq (a := (loopCellsι (PBordFrGamma 3 3) m).app k ≫
    ((curryMap (g.app m)).app (op ⦋1⦌)).app k) ?_
      ((isStrict_loopCellsToHom (m := m) hR e k).precomp ((loopCellsMap (m := m) g).app k))
  refine isStrict_hoPullbackFunctorMk_comp _ _ _ ((endPaths_comp hR g m k).trans ?_)
  refine (congrArg (· ≫ pathSpace.const _) ?_).trans (Category.assoc _ _ _)
  exact (congrArg₂ lift (closedEnd_comp g m 0 k) (closedEnd_comp g m 1 k)).trans
    (comp_lift _ _ _).symm

/-- **The sliding map followed by a strict functor** is the restriction of the functor to closed
bordisms, if the target has a single cell over `⟨0⟩` in every level. -/
theorem slide_comp_loopGammaMap {e : (R.obj (0 : ℕ)).Obj}
    (he : ((g.app (0 : ℕ)).app (op fun _ : Fin 3 => ⦋0⦌)).app (op ⦋0⦌) emptyBord = e) :
    slide ≫ loopGammaMap 1 g he = strictLoopsMap g ≫ strictToLoops hR e :=
  NatTrans.ext (funext fun m =>
    (toLooping_comp (slideApp m) (g.app m) (objMap_app_gammaBase_of_eq g he m)).trans
      ((congrArg toLooping (slideApp_comp_homSpaceMapOfEq hR g he m)).trans
        (comp_toLooping _ _).symm))

end RefinedNotions.OnceExtended

end
