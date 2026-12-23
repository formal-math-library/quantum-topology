import Canon.Lemmas.MainEquivalence.MovingDivisors.ModificationsOverExtensions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ChainModifications
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.PairsAsChains

/-!
# Chains of pairs over an extension of the parameters

Pairs of bundles on the product of a curve with an affine scheme, with an isomorphism off some
points, are chains with labels.  The chains of the pairs over an extension of the parameters are
those of the pairs over the given parameters.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_labelledPairs_hom`: the chains of the pairs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel LanglandsTheory.Hecke LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Inverses of maps that agree after an isomorphism. -/
theorem comp_eq_of_comp_eq_id {C : Type*} [Category* C] {a b b' : C} {t : a ⟶ b} {t' : a ⟶ b'}
    {θ : b' ⟶ b} {r : b ⟶ a} {r' : b' ⟶ a} (_ : IsIso t') (h : t' ≫ θ = t) (hr : t ≫ r = 𝟙 a)
    (hr' : t' ≫ r' = 𝟙 a) : θ ≫ r = r' := by
  rw [← cancel_epi t', reassoc_of% h, hr, hr']

section Prestacks

variable {k : Type u} [CommRing k]

/-- **Transformations of maps to a prestack** that is determined by two maps from it, from those of
the composites. -/
theorem exists_transformation_of_composites {V Z Y : ClassicalPrestack k}
    {s t : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hst : ∀ {a b : Z.obj} {μ ν : a ⟶ b}, s.map μ = s.map ν → t.map μ = t.map ν → μ = ν)
    {F F' : V.toBasedCategory ⥤ᵇ Z.toBasedCategory} {A B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {σ : F.comp s ⟶ A} {σ' : F'.comp s ⟶ A} {τ : F.comp t ⟶ B} {τ' : F'.comp t ⟶ B}
    (h : ∀ y, ∃ θ : F.obj y ⟶ F'.obj y, s.map θ ≫ σ'.toNatTrans.app y = σ.toNatTrans.app y ∧
      t.map θ ≫ τ'.toNatTrans.app y = τ.toNatTrans.app y) :
    ∃ α : F ⟶ F', ∀ y, s.map (α.toNatTrans.app y) ≫ σ'.toNatTrans.app y = σ.toNatTrans.app y ∧
      t.map (α.toNatTrans.app y) ≫ τ'.toNatTrans.app y = τ.toNatTrans.app y := by
  choose θ h using h
  have hσ (y : V.obj) : s.map (θ y) = (σ ≫ inv σ').toNatTrans.app y := by
    have := isIso_transformation_app σ' y
    refine (cancel_mono (σ'.toNatTrans.app y)).1 ((h y).1.trans ?_)
    have e : (σ ≫ inv σ') ≫ σ' = σ := (Category.assoc _ _ _).trans
      ((congrArg (σ ≫ ·) (IsIso.inv_hom_id σ')).trans (Category.comp_id σ))
    exact (congrArg (fun t => t.toNatTrans.app y) e).symm
  have hτ (y : V.obj) : t.map (θ y) = (τ ≫ inv τ').toNatTrans.app y := by
    have := isIso_transformation_app τ' y
    refine (cancel_mono (τ'.toNatTrans.app y)).1 ((h y).2.trans ?_)
    have e : (τ ≫ inv τ') ≫ τ' = τ := (Category.assoc _ _ _).trans
      ((congrArg (τ ≫ ·) (IsIso.inv_hom_id τ')).trans (Category.comp_id τ))
    exact (congrArg (fun t => t.toNatTrans.app y) e).symm
  refine ⟨⟨⟨θ, fun y y' φ => hst ?_ ?_⟩, fun y => ?_⟩, h⟩
  · rw [s.map_comp, s.map_comp, hσ, hσ]
    exact (σ ≫ inv σ').toNatTrans.naturality φ
  · rw [t.map_comp, t.map_comp, hτ, hτ]
    exact (τ ≫ inv τ').toNatTrans.naturality φ
  · exact (s.isHomLift_iff _ _).1 ((hσ y).symm ▸ (σ ≫ inv σ').isHomLift' y)

/-- Two transformations of maps to a functor of points are equal. -/
theorem transformation_eq_of_ofFunctor {Φ : CommAlgCat.{u} k ⥤ Type u} {V : ClassicalPrestack k}
    {F G : V.toBasedCategory ⥤ᵇ (ofFunctor Φ).toBasedCategory} (α β : F ⟶ G) : α = β :=
  have : (ofFunctor Φ).p.Faithful := inferInstanceAs (CategoryOfElements.π Φ).Faithful
  BasedNatTrans.ext _ _ (NatTrans.ext (funext fun a => (ofFunctor Φ).p.map_injective
    ((@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (α.isHomLift' a)).trans
      (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ (β.isHomLift' a)).symm)))

/-- **Maps to a 2-fibre product** with transformations of both components. -/
theorem nonempty_pairLift_hom {V W X Y Z : ClassicalPrestack k}
    {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory} {B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {θ : A.comp p ⟶ B.comp q} {I : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {A' : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {B' : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {θ' : A'.comp p ⟶ B'.comp q} (α : A' ⟶ I.comp A) (β : B' ⟶ I.comp B)
    (h : BasedCategory.whiskerRight α p ≫ BasedCategory.whiskerLeft I θ =
      θ' ≫ BasedCategory.whiskerRight β q) :
    Nonempty (pairLift A' B' θ' ⟶ I.comp (pairLift A B θ)) :=
  ⟨CoarseFunctor.pairLiftMap _ α β fun y => congrArg (fun t => t.toNatTrans.app y) h⟩

end Prestacks

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H]
  [HopfAlgebra k H] (L : StackLine (bunStack X (hopfGroup k H))) {S R : CommAlgCat.{u} k}
  {f : S ⟶ R} {U U' : Over (Spec (CommRingCat.of k))} {p : U ⟶ (algSpec (.of k)).obj (op S)}
  {p' : U' ⟶ (algSpec (.of k)).obj (op R)} {q : U' ⟶ U}
  (hq : IsPullback q p' p ((algSpec (.of k)).map f.op)) {v : U ⟶ X}

section Modifications

variable [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι]
  {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)} (c : graphsComplement x ⟶ U)
  (hc : c ≫ lift v p = graphsComplementι x) {x' : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (hx : ∀ i, x' i = (algSpec (.of k)).map f.op ≫ x i)
  (c' : graphsComplement x' ⟶ U') (hc' : c' ≫ lift (q ≫ v) p' = graphsComplementι x')
  [Mono (lift v p)]

include hx in
theorem exists_pairModification_hom (y : (rootedPairsOff L p' (q ≫ v)).obj) :
    ∃ θ : (partModifications (hopfGroup k H) c' hc').obj ((forgetRoots L p' (q ≫ v)).obj y) ⟶
      (partModifications (hopfGroup k H) c hc).obj
        ((forgetRoots L p v).obj ((extendPairs L hq v).obj y)),
      (heckeSource X (hopfGroup k H) ι).map θ ≫ 𝟙 y.fst.point.fst = 𝟙 y.fst.point.fst ∧
        (heckeModified X (hopfGroup k H) ι).map θ ≫
            (partModificationsModified (hopfGroup k H) c hc).toNatTrans.app
              ((forgetRoots L p v).obj ((extendPairs L hq v).obj y)) =
          (partModificationsModified (hopfGroup k H) c' hc').toNatTrans.app
            ((forgetRoots L p' (q ≫ v)).obj y) := by
  obtain ⟨θ, h₁, h₂⟩ := exists_heckePointOfPart_hom hq c hc hx c' hc' (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm (agreement_extendPairs hq y)
  have : IsIso (agreement y) := inferInstanceAs (IsIso ((forgetRoots L p' (q ≫ v)).obj y).iso.inv)
  exact ⟨θ, (Category.comp_id _).trans h₁, comp_eq_of_comp_eq_id
    (t' := toModified c' hc' (agreement y)) (isIso_toModified c' hc' (agreement y)) h₂
      (toModified_comp_app c hc ((forgetRoots L p v).obj ((extendPairs L hq v).obj y)))
        (toModified_comp_app c' hc' ((forgetRoots L p' (q ≫ v)).obj y))⟩

include hx in
/-- **The modifications of pairs over an extension of the parameters** are those of the pairs over
the given parameters. -/
theorem exists_pairModifications : ∃ α : (forgetRoots L p' (q ≫ v)).comp
      (partModifications (hopfGroup k H) c' hc') ⟶ (extendPairs L hq v).comp
        ((forgetRoots L p v).comp (partModifications (hopfGroup k H) c hc)), ∀ y,
      (heckeSource X (hopfGroup k H) ι).map (α.toNatTrans.app y) ≫ 𝟙 y.fst.point.fst =
        𝟙 y.fst.point.fst ∧
      (heckeModified X (hopfGroup k H) ι).map (α.toNatTrans.app y) ≫
          (partModificationsModified (hopfGroup k H) c hc).toNatTrans.app
            ((forgetRoots L p v).obj ((extendPairs L hq v).obj y)) =
        (partModificationsModified (hopfGroup k H) c' hc').toNatTrans.app
          ((forgetRoots L p' (q ≫ v)).obj y) := by
  let F := (forgetRoots L p' (q ≫ v)).comp (partModifications (hopfGroup k H) c' hc')
  let F' := (extendPairs L hq v).comp
    ((forgetRoots L p v).comp (partModifications (hopfGroup k H) c hc))
  let A := (fiberProductFst (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
    ((squareRootGerbeProj _).comp (fiberProductFst _ _))
  let B := (fiberProductSnd (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
    ((squareRootGerbeProj _).comp (fiberProductFst _ _))
  let σ : F.comp (heckeSource X (hopfGroup k H) ι) ⟶ A := 𝟙 A
  let σ' : F'.comp (heckeSource X (hopfGroup k H) ι) ⟶ A := 𝟙 A
  let τ : F.comp (heckeModified X (hopfGroup k H) ι) ⟶ B :=
    BasedCategory.whiskerLeft (forgetRoots L p' (q ≫ v))
      (partModificationsModified (hopfGroup k H) c' hc')
  let τ' : F'.comp (heckeModified X (hopfGroup k H) ι) ⟶ B :=
    BasedCategory.whiskerLeft ((extendPairs L hq v).comp (forgetRoots L p v))
      (partModificationsModified (hopfGroup k H) c hc)
  exact exists_transformation_of_composites (V := rootedPairsOff L p' (q ≫ v))
    (Z := heckeStack X (hopfGroup k H) ι) (s := heckeSource X (hopfGroup k H) ι)
    (t := heckeModified X (hopfGroup k H) ι) heckePoint_hom_ext (F := F) (F' := F') (A := A)
    (B := B) (σ := σ) (σ' := σ') (τ := τ) (τ' := τ')
      (exists_pairModification_hom L hq c hc hx c' hc')

include hx in
/-- **The modifications with roots of pairs over an extension of the parameters** are those of the
pairs over the given parameters. -/
theorem nonempty_rootedPairsModification_hom : Nonempty (rootedPairsModification L c' hc' ⟶
    (extendPairs L hq v).comp (rootedPairsModification L c hc)) := by
  obtain ⟨α, h⟩ := exists_pairModifications L hq c hc hx c' hc'
  let β₁ : (fiberProductSnd (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
      (rootOver L) ⟶ (extendPairs L hq v).comp ((fiberProductSnd _ _).comp (rootOver L)) :=
    𝟙 ((fiberProductSnd (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
      (rootOver L))
  let β₂ : (fiberProductFst (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
      (rootOver L) ⟶ (extendPairs L hq v).comp ((fiberProductFst _ _).comp (rootOver L)) :=
    𝟙 ((fiberProductFst (restrictRoots L p' (q ≫ v)) (restrictRoots L p' (q ≫ v))).comp
      (rootOver L))
  refine ⟨CoarseFunctor.pairLiftMap _ (CoarseFunctor.pairLiftMap _ α β₁ fun y => ?_) β₂ fun y => ?_⟩
  · exact (h y).2.trans (Category.comp_id _).symm
  · exact (h y).1.trans (Category.comp_id _).symm

end Modifications

/-- Points over an extension of the parameters. -/
theorem pointsOver_extend {ι : Type u} {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)}
    {x' : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (hx : ∀ i, x' i = (algSpec (.of k)).map f.op ≫ x i) :
    pointsOver x' = (ofFunctorMap (coyoneda.map f.op)).comp (pointsOver x) := by
  obtain rfl : x' = fun i => (algSpec (.of k)).map f.op ≫ x i := funext hx
  have h : coyonedaEquiv.symm (show ((algSpec (.of k)).rightOp ⋙ markedPoints X ι).obj R from
      markedPointsMk X fun i => (algSpec (.of k)).map f.op ≫ x i) = coyoneda.map f.op ≫
        coyonedaEquiv.symm (show ((algSpec (.of k)).rightOp ⋙ markedPoints X ι).obj S from
          markedPointsMk X x) := by
    refine coyonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, ← coyonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  exact congrArg (fun a => ofFunctorMap a) h

theorem pairsToBase_comp_pointsOver {ι : Type u} {x : ι → ((algSpec (.of k)).obj (op S) ⟶ X)}
    {x' : ι → ((algSpec (.of k)).obj (op R) ⟶ X)}
    (hx : ∀ i, x' i = (algSpec (.of k)).map f.op ≫ x i) :
    (pairsToBase L (p := p') (v := q ≫ v)).comp (pointsOver x') =
      ((extendPairs L hq v).comp (pairsToBase L)).comp (pointsOver x) :=
  congrArg (pairsToBase L (p := p') (v := q ≫ v)).comp (pointsOver_extend hx)

variable [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι] {ρ : ModuleOperation.{u + 1}}
  {l : ι → Fin ρ.tgt.size} {z : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op S) ⟶ X)}
  {z' : Fin ρ.tgt.size → ((algSpec (.of k)).obj (op R) ⟶ X)}
  (hz : ∀ i, z' i = (algSpec (.of k)).map f.op ≫ z i)
  (d : graphsComplement (fun i => z (l i)) ⟶ U)
  (hd : d ≫ lift v p = graphsComplementι fun i => z (l i))
  (d' : graphsComplement (fun i => z' (l i)) ⟶ U')
  (hd' : d' ≫ lift (q ≫ v) p' = graphsComplementι fun i => z' (l i))

include hz in
/-- **The chains of pairs over an extension of the parameters** are those of the pairs over the
given parameters. -/
theorem nonempty_labelledPairs_hom [Mono (lift v p)] : Nonempty (labelledPairs L d' hd' ⟶
    (extendPairs L hq v).comp (labelledPairs L d hd)) := by
  obtain ⟨α⟩ := nonempty_rootedPairsModification_hom L hq d hd (fun i => hz (l i)) d' hd'
  let β : (pairsToBase L (p := p') (v := q ≫ v)).comp
      (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z' i.down) ⟶
      (extendPairs L hq v).comp ((pairsToBase L).comp
        (pointsOver fun i : ULift.{u} (Fin ρ.tgt.size) => z i.down)) :=
    eqToHom (pairsToBase_comp_pointsOver L hq fun i : ULift.{u} (Fin ρ.tgt.size) => hz i.down)
  have h : BasedCategory.whiskerRight α (rootedModificationPoints L) ≫
      BasedCategory.whiskerLeft (extendPairs L hq v) (rootedPairsPoints L d hd) =
    rootedPairsPoints L d' hd' ≫ BasedCategory.whiskerRight β (stepTuple X l) :=
    transformation_eq_of_ofFunctor _ _
  exact nonempty_pairLift_hom α β h

end SatakeTheory.MainEquivalence

end
