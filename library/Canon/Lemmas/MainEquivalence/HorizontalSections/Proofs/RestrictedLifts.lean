import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.SpreadMapAffine
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Lifts of restricted families of maps

Let `f : W ⟶ V` be a left fibration of left fibrations over `S`, and let `N₁ ⟶ N` lie over a map
`S' ⟶ S`.  A family of maps `N ⟶ V` with lifts to `W` restricts to a family of maps out of `N₁` with
lifts.  This does not change the lifts when restriction of the values along `N₁ ⟶ N` does not.

## Main results

* `InfinityCat.mappingFibration.comap_postcomp`: restriction commutes with maps of targets.
* `InfinityCat.mappingFibration.comp_evalMap_comap`: values of a restricted family.
* `MainEquivalence.bijective_mapπ₀_liftsAlong_comap`: the lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N W V : Over S} {N₁ : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N)

/-- Maps to a mapping object are equal when they are equal out of the triples. -/
theorem hom_ext_of_adjunctMap {T : Over S} {a b : T ⟶ mappingFibration N W}
    (h : adjunctMap a = adjunctMap b) : a = b := by
  rw [← ofAdjunct_adjunct a, ← ofAdjunct_adjunct b]
  exact congrArg ofAdjunct (Over.OverMorphism.ext h)

/-- Restriction to a new base commutes with maps of targets. -/
theorem comap_postcomp (f : W ⟶ V) :
    comap s g W ≫ postcomp N₁ ((Over.pullback s).map f) =
      (Over.pullback s).map (postcomp N f) ≫ comap s g V := by
  refine hom_ext_of_adjunctMap ?_
  have h₁ := adjunctMap_comp_postcomp (𝟙 _ ≫ comap s g W) ((Over.pullback s).map f)
  rw [adjunctMap_comap] at h₁
  rw [adjunctMap_comap]
  refine (congrArg (fun a ↦ adjunctMap (a ≫ _)) (Category.id_comp _).symm).trans (h₁.trans ?_)
  have e : overOld s ((Over.pullback s).map (postcomp N f)) =
      overOld s (𝟙 ((Over.pullback s).obj (mappingFibration N W))) ≫ postcomp N f := by
    refine Over.OverMorphism.ext ?_
    exact (pullback.lift_fst _ _ _).trans (congrArg (· ≫ (postcomp N f).left)
      (Category.id_comp _)).symm
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.left)
      (pullback.lift_fst _ _ _)).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((congrArg adjunctMap e).trans (adjunctMap_comp_postcomp _ f)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- The value of a family of maps is the value of the map to the mapping object. -/
theorem comp_uncurry {T : Over S} (f : T ⟶ mappingFibration N W) {Γ : SSet.{u}}
    {l : Γ ⟶ pullback T.hom N.hom} {l' : Γ ⟶ pullback (mappingFibration N W).hom N.hom}
    (h₁ : l' ≫ pullback.fst _ _ = (l ≫ pullback.fst _ _) ≫ f.left)
    (h₂ : l' ≫ pullback.snd _ _ = l ≫ pullback.snd _ _) :
    l ≫ (uncurry f).left = l' ≫ evalMap N W := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalMap N W) (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans h₁.symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).trans h₂.symm)

/-- **Values of a restricted family of maps** are the values of the family. -/
theorem comp_evalMap_comap {Γ : SSet.{u}} {m : Γ ⟶ pullback (mappingFibration N W).hom s}
    {n : Γ ⟶ N₁.left} {l₁ : Γ ⟶ pullback (mappingFibration N₁ ((Over.pullback s).obj W)).hom N₁.hom}
    (h₁ : l₁ ≫ pullback.fst _ _ = m ≫ (comap s g W).left) (h₂ : l₁ ≫ pullback.snd _ _ = n)
    {l₀ : Γ ⟶ pullback (mappingFibration N W).hom N.hom}
    (h₃ : l₀ ≫ pullback.fst _ _ = m ≫ pullback.fst _ _)
    (h₄ : l₀ ≫ pullback.snd _ _ = n ≫ g.left) :
    l₁ ≫ evalMap N₁ _ ≫ pullback.fst W.hom s = l₀ ≫ evalMap N W := by
  let T := (Over.pullback s).obj (mappingFibration N W)
  have hm : m ≫ T.hom = n ≫ N₁.hom := by
    rw [← Over.w (comap s g W), ← Category.assoc, ← h₁, Category.assoc, pullback.condition,
      ← Category.assoc, h₂]
  let l : Γ ⟶ pullback T.hom N₁.hom := pullback.lift m n hm
  have hl : l ≫ pullback.fst _ _ = m := pullback.lift_fst _ _ _
  have hl' : l ≫ pullback.snd _ _ = n := pullback.lift_snd _ _ _
  have e₁ : l ≫ (uncurry (𝟙 T ≫ comap s g W)).left = l₁ ≫ evalMap N₁ _ :=
    comp_uncurry _ (by rw [h₁, hl, Category.id_comp]) (h₂.trans hl'.symm)
  have e₂ : (l ≫ alongPairs s g) ≫ (uncurry (overOld s (𝟙 T))).left = l₀ ≫ evalMap N W := by
    refine comp_uncurry _ ?_ ?_
    · rw [h₃]
      refine Eq.trans ?_ (congrArg₂ (· ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (l ≫ ·)
        (pullback.lift_fst _ _ _)).trans hl)) (Category.id_comp _)).symm
      rfl
    · rw [h₄]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (l ≫ ·) (pullback.lift_snd _ _ _))).symm
      exact (congrArg (· ≫ g.left) hl').symm.trans (Category.assoc _ _ _)
  rw [← Category.assoc, ← e₁, ← e₂, Category.assoc, Category.assoc]
  exact congrArg (l ≫ ·) (uncurry_comap s g (𝟙 T))

end InfinityCat.mappingFibration

namespace MainEquivalence

open InfinityCat.mappingFibration LanglandsSpectral

/-- A simplex of lifts goes to its base change, followed by `c`. -/
theorem exists_liftsAlong_app {K K' P P' Z T T' : SSet.{u}} {f : K' ⟶ K} {q : P ⟶ K}
    {q' : P' ⟶ K'} {gP : P' ⟶ P} (sq : IsPullback gP q' q f) {r : Z ⟶ K'} (c : P' ⟶ Z)
    (hc : c ≫ r = q') {z : T ⟶ K} {z' : T' ⟶ K'} {g : T' ⟶ T} (w : z' ≫ f = g ≫ z)
    {n : SimplexCategoryᵒᵖ} (x : (mapOver z q).obj n) :
    ∃ l : T' ⊗ SSet.stdSimplex.obj n.unop ⟶ P', l ≫ gP = g ▷ _ ≫ x.1 ∧
      l ≫ q' = fst _ _ ≫ z' ∧ ((liftsAlong sq c hc w).app n x).1 = l ≫ c :=
  ⟨_, sq.lift_fst _ _ _, sq.lift_snd _ _ _, liftsAlong_app_val sq c hc w x⟩

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N W V : Over S} {N₁ : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N) {Γ Γ₁ : SSet.{u}} {z : Γ ⟶ (mappingFibration N V).left}
  {n : Γ ⟶ N.left} (w : z ≫ (mappingFibration N V).hom = n ≫ N.hom)
  {z₁ : Γ₁ ⟶ pullback (mappingFibration N V).hom s} {n₁ : Γ₁ ⟶ N₁.left}
  (w₁ : z₁ ≫ pullback.snd _ _ = n₁ ≫ N₁.hom) {m : Γ₁ ⟶ Γ}
  (hm : m ≫ z = z₁ ≫ pullback.fst _ _) (hm' : m ≫ n = n₁ ≫ g.left)

/-- The values of a family of maps out of `N`, restricted to `N₁`. -/
abbrev restrictedValue : Γ₁ ⟶ pullback V.hom s :=
  valueOfMaps (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) w₁

include hm hm' in
/-- The values of a restricted family of maps. -/
theorem restrictedValue_fst : restrictedValue s g w₁ ≫ pullback.fst V.hom s =
    m ≫ valueOfMaps (𝟙 (mappingFibration N V)) w := by
  refine (Category.assoc _ _ _).trans
    ((comp_evalMap_comap s g (m := z₁) (n := n₁) ?_ ?_ ?_ ?_).trans (Category.assoc _ _ _))
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _
  · rw [Category.assoc, pullback.lift_fst]
    exact (congrArg (m ≫ ·) (Category.comp_id z)).trans hm
  · rw [Category.assoc, pullback.lift_snd, hm']

variable {f : W ⟶ V} {A : SSet.{u}} {u : A ⟶ (mappingFibration N₁ ((Over.pullback s).obj W)).left}
  {a : A ⟶ pullback (mappingFibration N V).hom s}
  (sq : IsPullback u a (postcomp N₁ ((Over.pullback s).map f)).left (comap s g V).left)
  {q : pullback (mappingFibration N W).hom s ⟶ pullback (mappingFibration N V).hom s}
  (sqP : IsPullback (pullback.fst _ _) q (postcomp N f).left (pullback.fst _ _))
  {c : pullback (mappingFibration N W).hom s ⟶ A} (hc : c ≫ a = q)
  (hc' : c ≫ u = (comap s g W).left)

include hm' hc' in
/-- The values of a restricted family of maps with lifts. -/
theorem comp_liftValue_comap {B : SSet.{u}} {b : B ⟶ pullback (mappingFibration N W).hom s}
    {y : B ⟶ Γ₁} {l₁ : B ⟶ pullback a z₁} (h₁ : l₁ ≫ pullback.fst _ _ = b ≫ c)
    (h₂ : l₁ ≫ pullback.snd _ _ = y) {l₀ : B ⟶ pullback (postcomp N f).left z}
    (h₃ : l₀ ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) (h₄ : l₀ ≫ pullback.snd _ _ = y ≫ m) :
    (l₁ ≫ liftValue (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) sq w₁) ≫
        pullback.fst _ _ ≫ pullback.fst W.hom s =
      (l₀ ≫ liftValue (𝟙 (mappingFibration N V))
        (IsPullback.of_id_fst (f := (postcomp N f).left)) w) ≫ pullback.fst _ _ := by
  have e₁ : liftValue (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) sq w₁ ≫
      pullback.fst _ _ = _ := pullback.lift_fst _ _ _
  have e₂ : liftValue (𝟙 (mappingFibration N V))
      (IsPullback.of_id_fst (f := (postcomp N f).left)) w ≫ pullback.fst _ _ = _ :=
    pullback.lift_fst _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (l₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst W.hom s) e₁).trans (Category.assoc _ _ _)))).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans ?_).trans ((Category.assoc _ _ _).trans
    ((congrArg (l₀ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)).symm
  refine comp_evalMap_comap s g (m := b) (n := y ≫ n₁) ?_ ?_ ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, reassoc_of% h₁, hc']
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% h₂]
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, h₃]
  · rw [Category.assoc, pullback.lift_snd, reassoc_of% h₄, hm', Category.assoc]

variable {T T' : SSet.{u}} {t : T ⟶ (mappingFibration N V).left}
  {t' : T' ⟶ pullback (mappingFibration N V).hom s} {r : T' ⟶ T}
  (ht : t' ≫ pullback.fst _ _ = r ≫ t)

include hm' in
/-- The values of a restricted family of points, over those of the family. -/
theorem pairsMap_value : pullback.map t' z₁ t z r m (pullback.fst _ _) ht hm.symm ≫
    pullback.snd t z ≫ valueOfMaps (𝟙 (mappingFibration N V)) w =
      pullback.snd t' z₁ ≫ restrictedValue s g w₁ ≫ pullback.fst V.hom s := by
  rw [restrictedValue_fst s g w w₁ hm hm', pullback.lift_snd_assoc, Category.assoc]

include hc' in
/-- The values of lifts of the restricted families are those of lifts of the families. -/
theorem liftsAlong_comap_liftValue :
    liftsAlong sqP c hc ht ≫ liftsAlong (IsPullback.of_hasPullback a z₁)
        (liftValue (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) sq w₁)
        (pullback.lift_snd _ _ _) (z := t') (z' := pullback.snd t' z₁) (g := pullback.fst t' z₁)
        pullback.condition.symm ≫
        (mapOverIsoOfIsPullback ((IsPullback.of_hasPullback ((Over.pullback s).map f).left
          (restrictedValue s g w₁)).paste_horiz (isPullback_baseChange s f))
            (pullback.snd t' z₁)).hom =
      (liftsAlong (IsPullback.of_hasPullback (postcomp N f).left z)
        (liftValue (𝟙 (mappingFibration N V)) (IsPullback.of_id_fst (f := (postcomp N f).left)) w)
        (pullback.lift_snd _ _ _) (z := t) (z' := pullback.snd t z) (g := pullback.fst t z)
        pullback.condition.symm ≫
        (mapOverIsoOfIsPullback (IsPullback.of_hasPullback f.left
          (valueOfMaps (𝟙 (mappingFibration N V)) w)) (pullback.snd t z)).hom) ≫
        mapOver.precomp _ (pairsMap_value s g w w₁ hm hm' ht) f.left := by
  refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  obtain ⟨b, hb, -, hb'⟩ := exists_liftsAlong_app sqP c hc ht x
  obtain ⟨l₁, h₁, h₁', e₁⟩ := exists_liftsAlong_app (IsPullback.of_hasPullback a z₁)
    (liftValue (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) sq w₁)
    (pullback.lift_snd _ _ _) (z := t') (z' := pullback.snd t' z₁) (g := pullback.fst t' z₁)
    pullback.condition.symm ((liftsAlong sqP c hc ht).app i x)
  obtain ⟨l₀, h₀, h₀', e₀⟩ := exists_liftsAlong_app
    (IsPullback.of_hasPullback (postcomp N f).left z) (liftValue (𝟙 (mappingFibration N V))
      (IsPullback.of_id_fst (f := (postcomp N f).left)) w) (pullback.lift_snd _ _ _) (z := t)
    (z' := pullback.snd t z) (g := pullback.fst t z) pullback.condition.symm x
  refine (mapOverIsoOfIsPullback_hom_app_val ((IsPullback.of_hasPullback _ _).paste_horiz
    (isPullback_baseChange s f)) _ _).trans ((congrArg (· ≫ _) e₁).trans (Eq.trans ?_
    (congrArg (pullback.map t' z₁ t z r m (pullback.fst _ _) ht hm.symm ▷ _ ≫ ·)
      ((mapOverIsoOfIsPullback_hom_app_val (IsPullback.of_hasPullback _ _) _ _).trans
        (congrArg (· ≫ pullback.fst _ _) e₀))).symm))
  refine (comp_liftValue_comap s g w w₁ hm' sq hc' (b := pullback.fst t' z₁ ▷ _ ≫ b)
    (y := fst _ _ ≫ pullback.snd t' z₁) ?_ h₁' (l₀ := pullback.map t' z₁ t z r m
      (pullback.fst _ _) ht hm.symm ▷ _ ≫ l₀) ?_ ?_).trans ?_
  · rw [h₁, hb', Category.assoc]
  · rw [Category.assoc, h₀, Category.assoc, hb, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, pullback.lift_fst]
  · rw [Category.assoc, h₀', whiskerRight_fst_assoc, pullback.lift_snd, Category.assoc]
  · exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)

include hc' sq in
/-- **Restriction to a new base does not change the lifts** of families of maps, when it does not
change the lifts of their values. -/
theorem bijective_mapπ₀_liftsAlong_comap [SSet.Quasicategory S]
    (hN : IsPullback z n (mappingFibration N V).hom N.hom)
    (hN₁ : IsPullback z₁ n₁ (pullback.snd (mappingFibration N V).hom s) N₁.hom)
    (hW : SSet.leftFibrations W.hom) (hV : SSet.leftFibrations V.hom)
    (hf : SSet.leftFibrations f.left) (hs : SSet.leftFibrations t) (hs' : SSet.leftFibrations t')
    (hM : Function.Bijective (SSet.mapπ₀ (mapOver.precomp _
      (pairsMap_value s g hN.w hN₁.w hm hm' ht) f.left))) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc ht)) := by
  have hP {U : Over S} (hU : SSet.leftFibrations U.hom) :
      SSet.leftFibrations ((Over.pullback s).obj U).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hU
  have hM' := mappingFibration.leftFibrations_hom (N := N) hV
  refine bijective_mapπ₀_of_square
    (liftsAlong_comap_liftValue s g hN.w hN₁.w hm hm' sq sqP hc hc' ht)
    (bijective_mapπ₀_comp (bijective_mapπ₀_liftsAlong_liftValue (𝟙 (mappingFibration N V))
      (IsPullback.of_id_fst (f := (postcomp N f).left)) hN hW hV hf
      (T := Over.mk (t ≫ (mappingFibration N V).hom)) (Over.homMk t rfl)
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hs hM'))
        (bijective_mapπ₀_of_isIso _))
    (bijective_mapπ₀_comp (bijective_mapπ₀_liftsAlong_liftValue
      (K := (Over.pullback s).obj (mappingFibration N V)) (comap s g V) sq hN₁ (hP hW) (hP hV)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_baseChange s f) hf)
      (T := Over.mk (t' ≫ pullback.snd (mappingFibration N V).hom s)) (Over.homMk t' rfl)
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hs' (hP hM')))
        (bijective_mapπ₀_of_isIso _)) hM

end MainEquivalence

end
