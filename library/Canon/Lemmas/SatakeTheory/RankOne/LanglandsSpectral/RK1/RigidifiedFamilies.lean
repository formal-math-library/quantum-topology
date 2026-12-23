import Canon.Lemmas.DerivedGeometry.Postnikov.TranslatedComparison
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.RigidifiedOperation

/-!
# The universal family on a product of rigidified families

Let the mapping object of `N` and `W` be the product of the maps rigidified at a section with `W`
by a pointwise commutative operation `m` of `W`.  A pair of families of rigidified maps and a
point of `W` then give a map to the mapping object, whose family is, up to homotopy, the product
under `m` of the two families and the point.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_lift_comp`, `LanglandsSpectral.comp_translation`,
  `LanglandsSpectral.areNaturallyEquivalentOver_lift_neutral`: homotopies of pairs.
* `LanglandsSpectral.areNaturallyEquivalentOver_uncurry_rigidified_prod`
-/

universe u

open CategoryTheory Limits
open InfinityCat InfinityCat.mappingFibration SatakeTheory.RankOne.InfinityCat.mappingFibration
open SSet (leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {S : SSet.{u}} [SSet.Quasicategory S] {T N W J O : Over S}

/-- Homotopic pairs have homotopic values of a map out of the product. -/
theorem areNaturallyEquivalentOver_lift_comp {J O W : Over S} (hJ : leftFibrations J.hom)
    (hO : leftFibrations O.hom) (hW : leftFibrations W.hom) {f f' : T ⟶ J} {g g' : T ⟶ O}
    (n : baseProd J O ⟶ W) (h₁ : AreNaturallyEquivalentOver J.hom f.left f'.left)
    (h₂ : AreNaturallyEquivalentOver O.hom g.left g'.left) :
    AreNaturallyEquivalentOver W.hom (baseProd.lift f g ≫ n).left
      (baseProd.lift f' g' ≫ n).left := by
  have := hW.innerFibration
  exact CatTransfer.areNaturallyEquivalentOver_comp_right n.left (Over.w n)
    (InfinityCat.areNaturallyEquivalentOver_pairs hJ hO (F := (baseProd.lift f g).left)
      (G := (baseProd.lift f' g').left)
      (by
        change AreNaturallyEquivalentOver _ (pullback.lift _ _ _ ≫ _) (pullback.lift _ _ _ ≫ _)
        rwa [pullback.lift_fst, pullback.lift_fst])
      (by
        change AreNaturallyEquivalentOver _ (pullback.lift _ _ _ ≫ _) (pullback.lift _ _ _ ≫ _)
        rwa [pullback.lift_snd, pullback.lift_snd]))

omit [SSet.Quasicategory S] in
/-- Translation is the operation with one argument constant. -/
theorem comp_translation (m : baseProd W W ⟶ W) (e : Over.mk (𝟙 S) ⟶ W) (g : T ⟶ W) :
    g ≫ pathFibreProduct.translation m e =
      baseProd.lift (pathFibreProduct.toBase T ≫ e) g ≫ m := by
  have h : pathFibreProduct.translation m e =
      baseProd.lift (pathFibreProduct.toBase W ≫ e) (𝟙 W) ≫ m := Over.OverMorphism.ext rfl
  rw [h, ← Category.assoc, baseProd.comp_lift, Category.comp_id, ← Category.assoc,
    show g ≫ pathFibreProduct.toBase W = pathFibreProduct.toBase T from
      Over.OverMorphism.ext (Over.w g)]

omit [SSet.Quasicategory S] in
/-- A commutative operation with `e` neutral on the left has it neutral on the right. -/
theorem areNaturallyEquivalentOver_lift_neutral (hW : leftFibrations W.hom)
    {m : baseProd W W ⟶ W} {e : Over.mk (𝟙 S) ⟶ W}
    (he : AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left (𝟙 W.left))
    (hc : AreNaturallyEquivalentOver W.hom (baseProd.swap W W ≫ m).left m.left) (g : T ⟶ W) :
    AreNaturallyEquivalentOver W.hom
      (baseProd.lift g (pathFibreProduct.toBase T ≫ e) ≫ m).left g.left := by
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left g.left he
  rw [Category.comp_id, ← Over.comp_left, comp_translation] at h₁
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (baseProd.lift (pathFibreProduct.toBase T ≫ e) g).left hc
  rw [← Over.comp_left, ← Over.comp_left, ← Category.assoc, baseProd.comp_lift,
    baseProd.lift_snd, baseProd.lift_fst] at h₂
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h₂ h₁

/-- Homotopic maps to a mapping object have homotopic families. -/
theorem areNaturallyEquivalentOver_uncurry (hN : leftFibrations N.hom)
    (hW : leftFibrations W.hom) {f g : T ⟶ mappingFibration N W}
    (h : AreNaturallyEquivalentOver (mappingFibration N W).hom f.left g.left) :
    AreNaturallyEquivalentOver W.hom (uncurry f).left (uncurry g).left := by
  have := hN.innerFibration
  have key : ∀ t : T ⟶ mappingFibration N W, uncurry t = baseProd.lift (baseProd.fst T N ≫ t)
      (baseProd.snd T N) ≫ uncurry (𝟙 (mappingFibration N W)) := fun t => by
    conv_lhs => rw [← Category.comp_id t, uncurry_comp]
    rfl
  rw [key f, key g]
  exact areNaturallyEquivalentOver_lift_comp (leftFibrations_hom hW) hN hW _
    (CatTransfer.areNaturallyEquivalentOver_comp_left (baseProd.fst T N).left h)
    (CatTransfer.areNaturallyEquivalentOver_rfl _)

variable {R : Over S} {e : Over.mk (𝟙 S) ⟶ W} {m : baseProd W W ⟶ W}

/-- **The family of a pair of rigidified families and a point** is the product of the two
families and the point under the operation. -/
theorem areNaturallyEquivalentOver_uncurry_rigidified_prod (hN : leftFibrations N.hom)
    (hW : leftFibrations W.hom)
    (he : AreNaturallyEquivalentOver W.hom (pathFibreProduct.translation m e).left (𝟙 W.left))
    (hc : AreNaturallyEquivalentOver W.hom (baseProd.swap W W ≫ m).left m.left)
    {M : baseProd (mappingFibration N W) (mappingFibration N W) ⟶ mappingFibration N W}
    (hM : uncurry M = baseProd.lift (uncurry (baseProd.fst _ _)) (uncurry (baseProd.snd _ _)) ≫ m)
    (ι : R ⟶ mappingFibration N W) {Φ : baseProd R W ⟶ mappingFibration N W}
    {a : pairObj N W ⟶ mappingFibration N W} (ha : (uncurry a).left = pairValue N W ≫ m.left)
    (hΦ : AreNaturallyEquivalentOver (mappingFibration N W).hom Φ.left
      ((pathFibreProduct.overSourceMap ι W).left ≫ a.left))
    {μ : baseProd R R ⟶ R}
    (hμ : AreNaturallyEquivalentOver (mappingFibration N W).hom
      (μ ≫ baseProd.lift (𝟙 R) (pathFibreProduct.toBase R ≫ e) ≫ Φ).left
      (baseProd.lift
        (baseProd.fst R R ≫ baseProd.lift (𝟙 R) (pathFibreProduct.toBase R ≫ e) ≫ Φ)
        (baseProd.snd R R ≫ baseProd.lift (𝟙 R) (pathFibreProduct.toBase R ≫ e) ≫ Φ) ≫ M).left)
    (f : J ⟶ R) (g : O ⟶ R) :
    AreNaturallyEquivalentOver W.hom
      (uncurry (baseProd.lift (baseProd.fst (baseProd J O) W ≫ translated μ f g)
        (baseProd.snd (baseProd J O) W) ≫ Φ)).left
      (baseProd.lift
        (baseProd.lift (uncurry (baseProd.fst (baseProd J O) W ≫ baseProd.fst J O ≫ f ≫ ι))
          (uncurry (baseProd.fst (baseProd J O) W ≫ baseProd.snd J O ≫ g ≫ ι)) ≫ m)
        (baseProd.fst (baseProd (baseProd J O) W) N ≫ baseProd.snd (baseProd J O) W) ≫ m).left := by
  let L := mappingFibration N W
  have hL : leftFibrations L.hom := leftFibrations_hom hW
  have := hL.innerFibration
  have := hW.innerFibration
  have hq := SSet.leftFibrations.isCoCartesianFibration hW
  -- the family of a pair is the product of the family and the point
  have action : ∀ {T : Over S} (r : T ⟶ R) (w : T ⟶ W), AreNaturallyEquivalentOver W.hom
      (uncurry (baseProd.lift r w ≫ Φ)).left
      (baseProd.lift (uncurry (r ≫ ι)) (baseProd.fst T N ≫ w) ≫ m).left := fun {T} r w => by
    have h := areNaturallyEquivalentOver_uncurry hN hW (f := baseProd.lift r w ≫ Φ)
      (g := baseProd.lift (r ≫ ι) w ≫ a) (by
        have h := CatTransfer.areNaturallyEquivalentOver_comp_left (baseProd.lift r w).left hΦ
        refine (congrArg (AreNaturallyEquivalentOver _ _) ?_).mp h
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ a.left) (pullback.hom_ext ?_ ?_))
        · exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·)
            (pathFibreProduct.overSourceMap_left_fst _ _)).trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ ι.left) (pullback.lift_fst _ _ _)))).trans
                  (pullback.lift_fst _ _ _).symm)
        · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            (pathFibreProduct.overSourceMap_left_snd _ _)).trans
              ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)))
    refine (congrArg (AreNaturallyEquivalentOver _ _) ?_).mp h
    rw [uncurry_comp_left, ha, ← Category.assoc]
    refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pairValue_fst]
      refine (uncurry_comp_left _ _).symm.trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
      exact congrArg (fun t => (uncurry t).left) (baseProd.lift_fst (r ≫ ι) w)
    · rw [Category.assoc, pairValue_snd]
      refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  -- the product with the neutral point changes no family
  let i : R ⟶ L := baseProd.lift (𝟙 R) (pathFibreProduct.toBase R ≫ e) ≫ Φ
  have unit : ∀ {T : Over S} (x : T ⟶ R),
      AreNaturallyEquivalentOver W.hom (uncurry (x ≫ i)).left (uncurry (x ≫ ι)).left :=
    fun {T} x => by
    have h := action x (x ≫ pathFibreProduct.toBase R ≫ e)
    rw [show x ≫ i = baseProd.lift x (x ≫ pathFibreProduct.toBase R ≫ e) ≫ Φ by
      rw [← Category.assoc, baseProd.comp_lift, Category.comp_id]]
    refine CatTransfer.areNaturallyEquivalentOver_trans hq h ?_
    rw [show baseProd.fst T N ≫ x ≫ pathFibreProduct.toBase R ≫ e =
        pathFibreProduct.toBase (baseProd T N) ≫ e by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ e) (Over.OverMorphism.ext (Over.w _))]
    exact areNaturallyEquivalentOver_lift_neutral hW he hc _
  have prod : ∀ {T : Over S} (s t : T ⟶ L),
      uncurry (baseProd.lift s t ≫ M) = baseProd.lift (uncurry s) (uncurry t) ≫ m := fun s t => by
    rw [uncurry_comp, hM, ← Category.assoc, baseProd.comp_lift, ← uncurry_comp, ← uncurry_comp,
      baseProd.lift_fst, baseProd.lift_snd]
  let P := baseProd (baseProd J O) W
  let r : P ⟶ R := baseProd.fst (baseProd J O) W ≫ translated μ f g
  have := hW.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_trans hq (action r (baseProd.snd _ W))
    (areNaturallyEquivalentOver_lift_comp hW hW hW m ?_
        (CatTransfer.areNaturallyEquivalentOver_rfl _))
  refine CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq (unit r)) ?_
  let x : P ⟶ baseProd R R := baseProd.fst (baseProd J O) W ≫
    baseProd.lift (baseProd.fst J O ≫ f) (baseProd.snd J O ≫ g)
  have h : AreNaturallyEquivalentOver W.hom (uncurry (r ≫ i)).left
      (uncurry (x ≫ baseProd.lift (baseProd.fst R R ≫ i) (baseProd.snd R R ≫ i) ≫ M)).left := by
    refine areNaturallyEquivalentOver_uncurry hN hW ?_
    rw [show r ≫ i = x ≫ μ ≫ i by simp only [r, x, translated, Category.assoc]]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left x.left hμ
  refine CatTransfer.areNaturallyEquivalentOver_trans hq h ?_
  rw [← Category.assoc x, baseProd.comp_lift, prod]
  refine areNaturallyEquivalentOver_lift_comp hW hW hW m ?_ ?_
  · rw [show x ≫ baseProd.fst R R ≫ i =
        (baseProd.fst (baseProd J O) W ≫ baseProd.fst J O ≫ f) ≫ i by
      rw [← Category.assoc x, show x ≫ baseProd.fst R R =
        baseProd.fst (baseProd J O) W ≫ baseProd.fst J O ≫ f by
          rw [Category.assoc, baseProd.lift_fst]]]
    simpa only [Category.assoc] using unit (baseProd.fst (baseProd J O) W ≫ baseProd.fst J O ≫ f)
  · rw [show x ≫ baseProd.snd R R ≫ i =
        (baseProd.fst (baseProd J O) W ≫ baseProd.snd J O ≫ g) ≫ i by
      rw [← Category.assoc x, show x ≫ baseProd.snd R R =
        baseProd.fst (baseProd J O) W ≫ baseProd.snd J O ≫ g by
          rw [Category.assoc, baseProd.lift_snd]]]
    simpa only [Category.assoc] using unit (baseProd.fst (baseProd J O) W ≫ baseProd.snd J O ≫ g)

end SatakeTheory.RankOne.LanglandsSpectral

end
