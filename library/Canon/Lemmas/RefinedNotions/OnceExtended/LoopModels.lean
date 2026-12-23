import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism
import Canon.Lemmas.RefinedNotions.OnceExtended.Homotopy
import Canon.Lemmas.RefinedNotions.OnceExtended.SlideMap

/-!
# Theories on loops and on closed bordisms

Let `f` be a strict framed theory whose restriction to the loops at the empty manifold is a given
once-extended theory, up to an equivalence of targets. Then its restriction to closed bordisms is a
strict model of this theory.

## Main results

* `RefinedNotions.OnceExtended.exists_isStrictModel_slide`
* `RefinedNotions.OnceExtended.isWeakEquivalence_strictLoopsMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open Published3 (IsInjectivelyFibrant)

universe u

noncomputable section

namespace RefinedNotions.OnceExtended

section Maps

variable {n : ℕ} {Q R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hQ : ∀ K L, Subsingleton (((Q.obj (0 : ℕ)).obj K).obj L))
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))

/-- Reading arrows with the unit at both ends as loops is natural in the target, over a finite set.
-/
theorem loopCellsMap_comp_loopCellsToHom (r : Q ⟶ R) {e : (Q.obj (0 : ℕ)).Obj}
    {e' : (R.obj (0 : ℕ)).Obj}
    (he : ((r.app (0 : ℕ)).app (op fun _ : Fin (n + 2) => ⦋0⦌)).app (op ⦋0⦌) e = e')
    (m : SegalGamma) : loopCellsMap (m := m) r ≫ loopCellsToHom hR e' =
      loopCellsToHom hQ e ≫ homSpaceMapOfEq (r.app m) (objMap_app_gammaBase_of_eq r he m)
        (objMap_app_gammaBase_of_eq r he m) := by
  ext k : 2
  have h₁ := (isStrict_loopCellsToHom (m := m) hR e' k).precomp ((loopCellsMap (m := m) r).app k)
  have h₂ := isStrict_mapOfEq (r.app m) (objMap_app_gammaBase_of_eq r he m)
    (objMap_app_gammaBase_of_eq r he m) (isStrict_loopCellsToHom (m := m) hQ e k)
  have h₃ : (loopCellsMap (m := m) r).app k ≫ (loopCellsι R m).app k =
      (loopCellsι Q m).app k ≫ ((curryMap (r.app m)).app (op ⦋1⦌)).app k := rfl
  exact h₁.eq ((congrArg (IsStrict _) h₃).mpr h₂)

/-- Reading arrows with the unit at both ends as loops is natural in the target. -/
theorem strictLoopsMap_comp_strictToLoops (r : Q ⟶ R) {e : (Q.obj (0 : ℕ)).Obj}
    {e' : (R.obj (0 : ℕ)).Obj}
    (he : ((r.app (0 : ℕ)).app (op fun _ : Fin (n + 2) => ⦋0⦌)).app (op ⦋0⦌) e = e') :
    strictLoopsMap r ≫ strictToLoops hR e' = strictToLoops hQ e ≫ loopGammaMap 1 r he :=
  NatTrans.ext (funext fun m => (comp_toLooping _ _).trans
    ((congrArg toLooping (loopCellsMap_comp_loopCellsToHom hQ hR r he m)).trans
      (toLooping_comp _ _ _).symm))

include hQ hR in
/-- **An equivalence of targets is an equivalence on the arrows with the unit at both ends.** -/
theorem isWeakEquivalence_strictLoopsMap (hQ' : IsInjectivelyFibrant (Functor.uncurry.obj Q))
    (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) {r : Q ⟶ R}
    (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) (e : (Q.obj (0 : ℕ)).Obj) (m : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((strictLoopsMap r).app m).app K) := by
  refine .of_comp_right (isWeakEquivalence_strictToLoops hR
    (((r.app (0 : ℕ)).app (op fun _ : Fin (n + 2) => ⦋0⦌)).app (op ⦋0⦌) e) hR' m K) ?_
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, strictLoopsMap_comp_strictToLoops hQ hR r rfl]
  refine (isWeakEquivalence_strictToLoops hQ e hQ' m K).comp ?_
  exact isWeakEquivalence_iteratedLoopingMap_app 1 (r.app m) (objMap_app_gammaBase_of_eq r rfl m)
    (fun K => kanComplex_obj hQ' (m, K))
    (fun K => kanComplex_obj hR' (m, K)) (hr m) K

end Maps

/-- Restriction and composition with a map of targets commute. -/
theorem postcomp_objMap_precomp {n : ℕ} {A A' D R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : A ⟶ A') (q : D ⟶ R) (F : (symmMonoidalFun A' D).Obj) :
    (symmMonoidalFun.postcomp A q).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι D) F) =
      objMap (symmMonoidalFun.precomp ι R) ((symmMonoidalFun.postcomp A' q).app (op ⦋0⦌) F) :=
  Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- If `F` is the strict functor `l` up to an equivalence `k` of targets, then its restriction along
`s`, followed by `q`, is the composite of strict functors. -/
theorem π₀_mk_postcomp_precomp {n : ℕ} {S P D L M : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {F : (symmMonoidalFun P D).Obj} {k : D ⟶ L} {l : P ⟶ L} (s : S ⟶ P) (q : L ⟶ M)
    (h : SSet.π₀.mk ((symmMonoidalFun.postcomp P k).app (op ⦋0⦌) F) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans l)) :
    SSet.π₀.mk ((symmMonoidalFun.postcomp S (k ≫ q)).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.precomp s D) F)) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (s ≫ l ≫ q)) := by
  refine (congrArg SSet.π₀.mk ((postcomp_objMap_precomp s (k ≫ q) F).trans
    (congrArg (objMap (symmMonoidalFun.precomp s M)) (postcomp_postcomp F k q).symm))).trans
      ((congrArg (SSet.mapπ₀ (symmMonoidalFun.postcomp P q ≫
        (symmMonoidalFun.precomp s M).app (op (zeroIndex n)))) h).trans (congrArg SSet.π₀.mk ?_))
  exact (congrArg _ (FurtherTheory.postcompObj_ofNatTrans l q)).trans
    (FurtherTheory.objMap_precomp_ofNatTrans s (l ≫ q))

section Slide

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {F : (symmMonoidalFun (loopGamma 1 (PBordFrGamma 3 3) emptyBord) D).Obj}
  {k : D ⟶ loopGamma 1 R (objMap (f.app (0 : ℕ)) emptyBord)}

/-- Over the unit there is one arrow with the unit at both ends. -/
theorem nonempty_unique_strictLoops (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (K L) : Nonempty (Unique ((((strictLoops R).obj (0 : ℕ)).obj K).obj L)) := by
  obtain ⟨a⟩ := h₀ (op ((consFunctor 2).obj (⦋1⦌, K.unop))) L
  refine ⟨⟨⟨a.default, fun i => ⟨(h₀ _ L).some.default, ?_⟩⟩⟩, fun x => Subtype.ext (a.eq_default _)⟩
  exact (h₀ _ L).some.instSubsingleton.elim _ _

/-- The same for any retraction `q` of a map `t` from the arrows with the unit at both ends. -/
theorem isStrictModel_of_retraction {S P L M : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {F : (symmMonoidalFun P D).Obj} {k : D ⟶ L} {l : P ⟶ L} {s : S ⟶ P} {t : M ⟶ L} {q : L ⟶ M}
    {g : S ⟶ M} (hM : IsInjectivelyFibrant (Functor.uncurry.obj M))
    (hM₀ : ∀ K L, Nonempty (Unique (((M.obj (0 : ℕ)).obj K).obj L))) (hs : s ≫ l = g ≫ t)
    (hq : t ≫ q = 𝟙 M) (hq' : ∀ m K, IsWeakEquivalence ((q.app m).app K))
    (hk : ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hF : SSet.π₀.mk ((symmMonoidalFun.postcomp P k).app (op ⦋0⦌) F) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans l)) :
    IsStrictModel (objMap (symmMonoidalFun.precomp s D) F) (k ≫ q) g := by
  refine ⟨hM, hM₀, fun m K => (hk m K).comp (hq' m K), (π₀_mk_postcomp_precomp s q hF).trans ?_⟩
  rw [← Category.assoc, hs, Category.assoc, hq, Category.comp_id]

/-- **A theory whose restriction to loops is given restricts to a model on closed bordisms.** -/
theorem exists_isStrictModel_slide
    (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hk : ∀ m K, IsWeakEquivalence ((k.app m).app K))
    (hF : SSet.π₀.mk ((symmMonoidalFun.postcomp _ k).app (op ⦋0⦌) F) =
      SSet.π₀.mk (symmMonoidalFun.ofNatTrans (loopGammaMap 1 f rfl))) :
    ∃ j, IsStrictModel (objMap (symmMonoidalFun.precomp slide D) F) j (strictLoopsMap f) :=
  have hR₀ (K L) := (h₀ K L).some.instSubsingleton
  let ⟨_, hq, hq'⟩ := exists_loops_retraction hR₀ (objMap (f.app (0 : ℕ)) emptyBord) hR h₀
  ⟨_, isStrictModel_of_retraction (isInjectivelyFibrant_strictLoops h₀ hR)
    (nonempty_unique_strictLoops h₀) (slide_comp_loopGammaMap hR₀ f rfl) hq hq' hk hF⟩

end Slide

end RefinedNotions.OnceExtended
