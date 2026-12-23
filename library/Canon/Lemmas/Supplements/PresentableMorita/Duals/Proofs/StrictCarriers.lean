import Canon.Lemmas.ComplementaryLemmas.DualFibration.RelativeNerveDiagram
import Canon.Lemmas.InfinityCat.CatTransfer.ClassifiedHomotopy
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.EquivalenceOverFibration
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidLines

/-!
# The lifts of a diagram that is given strictly

If a diagram of infinity-categories is given strictly, its fibration has as lifts the values of the
diagram.  So these form a rigid monoidal infinity-category exactly if the values do.

## Main results

* `Supplements.exists_hom_straighten`
* `Supplements.exists_hom_liftDiagram`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.Rectification
open SSet hiding core coreMap

noncomputable section

namespace Supplements

variable {I : Type u} [Category.{0} I] {E : SSet.{u}} {p : E ⟶ nerve I}

/-- **A diagram whose objects move strictly along the arrows of the base** maps to the rectified
diagram of the fibration; if its values are the fibres, this is an equivalence. -/
theorem exists_hom_straighten (hp : IsCoCartesianFibration p) (F : I ⥤ SSet.{u})
    (τ : ∀ i : I, F.obj i ⊗ nerve (Under i) ⟶ E)
    (hτp : ∀ i, τ i ≫ p = snd _ _ ≫ nerveMap (Under.forget i))
    (hτ : ∀ {i j : I} (f : i ⟶ j),
      F.map f ▷ nerve (Under j) ≫ τ j = F.obj i ◁ nerveMap (Under.map f) ≫ τ i)
    (hτc : ∀ (i : I) (x : (F.obj i) _⦋0⦌) (v : (nerve (Under i)) _⦋1⦌),
      IsCoCartesianEdge p ((τ i).app _ ((F.obj i).σ 0 x, v)))
    (hτi : ∀ i : I, ∃ J : F.obj i ⟶ (fibre p (nervePoint i) : SSet.{u}), IsEquivalence J ∧
      J ≫ (fibre p (nervePoint i)).ι =
        lift (𝟙 _) (SSet.const (nervePoint (Under.mk (𝟙 i)))) ≫ τ i) :
    ∃ α : F ⟶ straighten p, ∀ i, IsEquivalence (α.app i) := by
  have hs (i : I) {m : SimplexCategoryᵒᵖ} (x : (F.obj i).obj m) :
      IsUnderSection p i (SSet.yonedaEquiv.symm x ▷ nerve (Under i) ≫ τ i) := by
    refine ⟨by rw [Category.assoc, hτp, whiskerRight_snd_assoc], fun v e => ?_⟩
    have h := hτc i ((SSet.yonedaEquiv.symm x).app _ v) e
    refine (congrArg (fun y => IsCoCartesianEdge p ((τ i).app _ (y, e))) ?_).mp h
    exact (σ_naturality_apply (SSet.yonedaEquiv.symm x) 0 v).symm
  let α : F ⟶ straighten p :=
    { app := fun i =>
        { app := fun m => ↾fun x => ⟨_, hs i x⟩
          naturality := fun m m' g => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <| by
            refine Eq.trans (congrArg (· ▷ nerve (Under i) ≫ τ i)
              (stdSimplex_map_yonedaEquiv_symm g.unop x).symm) ?_
            rw [comp_whiskerRight, Category.assoc]
            rfl }
      naturality := fun i j f => NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x =>
        Subtype.ext <| by
          refine Eq.trans (congrArg (· ▷ nerve (Under j) ≫ τ j)
            (SSet.yonedaEquiv_symm_comp x (F.map f)).symm) ?_
          rw [comp_whiskerRight, Category.assoc, hτ, ← whisker_exchange_assoc]
          rfl) }
  refine ⟨α, fun i => ?_⟩
  obtain ⟨J, hJ, hJτ⟩ := hτi i
  refine (isEquivalence_evalPoint hp i).of_comp_right ?_
  have e : α.app i ≫ evalPoint p i = J := by
    refine (cancel_mono (fibre p (nervePoint i)).ι).1 (Eq.trans ?_ hJτ.symm)
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine congrArg ((τ i).app m) (Prod.ext ?_ ?_)
    · exact (F.obj i).map_id_apply m x
    · exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  rwa [e]

/-- The infinity-categories of a strict diagram, as simplicial sets. -/
abbrev catCarrier : CatObj.{u} ⥤ SSet.{u} where
  obj X := X.carrier
  map f := f

/-- **A fibration classified by a strict diagram has the values of the diagram as lifts.** -/
theorem exists_hom_straighten_strictDiagram {G : I ⥤ CatObj.{u}}
    {m : catElements (strictDiagram G) ⟶ E}
    (hm : IsClassifyingEquivalence (strictDiagram G) p m) :
    ∃ α : G ⋙ catCarrier ⟶ straighten p, ∀ i, IsEquivalence (α.app i) := by
  let U : I ⥤ AsSmall.{u} I := AsSmall.up
  let F : AsSmall.{u} I ⥤ SSet.{u} := AsSmall.down ⋙ G ⋙ catCarrier
  have hF (i) : Quasicategory (F.obj i) := (G.obj (AsSmall.down.obj i)).toQCat.property
  let e : nerve (AsSmall.{u} I) ≅ (nerve I : SSet.{u}) :=
    { hom := { app := fun d => ↾fun x => (show ComposableArrows (AsSmall.{u} I) d.unop.len from x) ⋙
        AsSmall.down }
      inv := { app := fun d => ↾fun x => (show ComposableArrows I d.unop.len from x) ⋙
        AsSmall.up } }
  have he {n : ℕ} (c : ComposableArrows I n) : e.hom.app (op ⦋n⦌) (c ⋙ U) = c := rfl
  have : IsIso e.hom := e.isIso_hom
  obtain ⟨f, hf⟩ := ComplementaryLemmas.exists_isClassifyingEquivalence_valuesAlong (U := U) F hF
    (e := e.hom) he
  obtain ⟨g, hg, -, -⟩ := hf.2.exists_inverse (isCoCartesianFibration_catElementsProj _)
  have hθ := hg.comp hm.2 hf.1
  obtain ⟨hθp, hθc, -⟩ := CatTransfer.exists_inverse_preserving hf.1 hm.1 hθ
  refine exists_hom_straighten hm.1 (G ⋙ catCarrier) (fun i => ComplementaryLemmas.outPush U F i ≫ g ≫ m)
    (fun i => ?_) (fun {i j} f => ?_) (fun i x v => ?_) fun i => ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (ComplementaryLemmas.outPush U F i ≫ ·) hθp).trans
      (ComplementaryLemmas.outPush_proj F he i))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g ≫ m)
      (ComplementaryLemmas.outPush_natural U F f)).trans (Category.assoc _ _ _))
  · have : Quasicategory ((G ⋙ catCarrier).obj i) := (G.obj i).toQCat.property
    exact hθc _ (ComplementaryLemmas.isCoCartesianEdge_outPush U F hF e.hom i _ v
      ((isInvertibleEdge_iff_edge (Edge.id x)).1 (isInvertibleEdge_id x)))
  · obtain ⟨K, hK, hKτ⟩ := ComplementaryLemmas.exists_isEquivalence_outPush F hF he i
    have := hf.1.1
    have := hm.1.1
    refine ⟨K ≫ InfinityCat.fibreMap (g ≫ m) hθp _, hK.comp (hθ.isEquivalence_fibreMap _), ?_⟩
    refine (Category.assoc _ _ _).trans ((congrArg (K ≫ ·)
      (Straightening.fibreMap_ι (g ≫ m) hθp _)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ g ≫ m) hKτ).trans (Category.assoc _ _ _)

/-- **The lifts of a strict diagram are its values.** -/
theorem exists_hom_liftDiagram {V : SSet.{u}}
    {φ : SSet.uliftFunctor.{u + 1, u}.obj V ⟶ CatInfty.{u}}
    {a : nerve I ⟶ V} {G : I ⥤ CatObj.{u}}
    (h : AreNaturallyEquivalent (SSet.uliftFunctor.{u + 1, u}.map a ≫ φ) (strictDiagram G)) :
    ∃ α : G ⋙ catCarrier ⟶ liftDiagram (catElements.proj φ) a, ∀ i, IsEquivalence (α.app i) := by
  have hc := isCoCartesianFibration_catElementsProj φ
  let j := (isPullback_elementsPull CatObj.forget a φ).isoPullback
  have hj : IsClassifyingEquivalence (SSet.uliftFunctor.{u + 1, u}.map a ≫ φ)
      (pullback.snd (catElements.proj φ) a) j.hom := by
    have hs := isCoCartesianFibration_snd hc a
    have hp := isCoCartesianFibration_catElementsProj (SSet.uliftFunctor.{u + 1, u}.map a ≫ φ)
    have := hp.1
    have : Quasicategory (catElements (SSet.uliftFunctor.{u + 1, u}.map a ≫ φ)) :=
      quasicategory_of_innerFibration (catElements.proj _)
    exact ⟨hs, (@isEquivalence_of_isIso _ _ _ j.isIso_hom this).isEquivalenceOver hp hs
      (IsPullback.isoPullback_hom_snd _)⟩
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  obtain ⟨H, h₀, h₁, hH⟩ := h.symm
  obtain ⟨f, hf, -⟩ := hj.exists_of_transformation H h₀ h₁ hH
  exact exists_hom_straighten_strictDiagram hf

end Supplements

end
