import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Presentation
import Canon.Lemmas.PrTensor.Proofs.Labelling.Diagrams
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.LevelwiseEquivalent

/-!
# Small models of labelled completions

Completions of the fold Segal spaces underlying a labelled diagram of uple Segal spaces are
levelwise equivalent to an injectively fibrant diagram of the universe of the labelled cells, in
which the images of the cells of the globular part exhaust the space over one point.

## Main results

* `PrTensor.Labelling.IsLabelling.exists_completedModel`: the completion is labelled.
* `PrTensor.Labelling.IsLabelling.exists_smallModel`: a fibrant one has a small labelled model.
* `PrTensor.Labelling.IsLabelling.exists_model`: the completion has a small labelled model.
-/

universe u w v

noncomputable section

open CategoryTheory Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open ComparisonTheorems.TCPresentation
open BraidedDualizability.BrTensModel
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace PrTensor.Labelling.IsLabelling

variable {n : ℕ} {I : CellLabels.{u} n} {V : GammaSpace.{w} n} {c : Cells I (V.level 1)}
  {J : Set ((V.level 1).Object × (V.level 1).Object)}

/-- A completion of the fold Segal spaces underlying a labelled diagram is weakly equivalent to an
injectively fibrant one labelled by cells of the globular part over the given ones. -/
theorem exists_completedModel [NeZero n] {T C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    {U : UTrans V (toGammaSpace T)} (hU : IsLabelling c J U)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (hT : ∀ m, HigherCat.IsNUpleSegal (T.obj m))
    (j : T ⋙ underlyingSegal n ⟶ C) (hj : ∀ m, HigherCat.IsCompletion (j.app m))
    (hC : IsSymmetricMonoidalComplete C) {c' : Cells I ((globularGamma V).level 1)}
    (hc : c'.map (ofHom ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) = c) :
    ∃ (Z : GammaSpace.{v} n) (W : UTrans (globularGamma V) Z),
      IsInjectivelyFibrant Z ∧ Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧
        IsLabelling c'
          {p | (p.1.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1)),
            p.2.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) ∈ J} W ∧
          Relation.EqvGen (fun X Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} n ↦
            ∃ f : X ⟶ Y, ∀ m K, HigherCat.IsWeakEquivalence ((f.app m).app K)) C
              (ofGammaSpace Z) := by
  obtain ⟨X, η, hX, hη, t, ht⟩ := exists_fibrantDiagram T kT
  obtain ⟨Z, i, hi, hZ, hsym, hCZ⟩ := exists_fibrantCompletion hT j hj hC t kT
    (fun m K ↦ hX.kanComplex_obj _) ht
  exact ⟨Z, _, hZ, hsym, (hU.comp_ofHom (fun p ↦ kT (fromCanonGamma.obj p.1) p.2) hX hη).completed
    hX hZ i hi hc, hCZ⟩

/-- An injectively fibrant symmetric monoidal complete fold Segal space with a labelling is weakly
equivalent to the lift of one in the universe of the labelled cells, whose images exhaust it. -/
theorem exists_smallModel {Z : GammaSpace.{max w v} n} {U : UTrans V Z} (hU : IsLabelling c J U)
    (hZ : IsInjectivelyFibrant Z) (hsym : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    ∃ (Z₀ : GammaSpace.{w} n) (F : V ⟶ Z₀),
      IsInjectivelyFibrant Z₀ ∧ IsSymmetricMonoidalComplete (ofGammaSpace Z₀) ∧
        (c.map (ofHom ((Functor.curry.map F).app (SegalGamma.mk 1)))).IsExhaustive ∧
        (∀ p ∈ J, SSet.π₀.mk (p.1.map ((Functor.curry.map F).app (SegalGamma.mk 1))) =
          SSet.π₀.mk (p.2.map ((Functor.curry.map F).app (SegalGamma.mk 1)))) ∧
          ∃ r : ofGammaSpace Z ⟶
            ofGammaSpace Z₀ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v},
              ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K) := by
  have hA := isSymmetricMonoidalComplete_ofGammaSpace hsym
  have hs := hU.isExhaustive.hasSmallClasses (hZ.gammaLevel _) (hA.2 (1 : ℕ))
  obtain ⟨Z₀, r, hZ₀, hZ₀', hr⟩ := exists_fibrantCollapse.{w, v} Z hZ.kanComplex_obj fun p ↦
    BraidedDualizability.BrTensModel.Small.isHoSmall_gammaLevel hA hs (fromCanonGamma.obj p.1) p.2
  have hW := hU.comp_ofHom hZ.kanComplex_obj hZ₀' fun p ↦ (isWeakEquivalence_iff _).2 (hr p)
  let r' : ofGammaSpace Z ⟶
      ofGammaSpace Z₀ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map r)
  have hr' : ∀ m K, HigherCat.IsWeakEquivalence ((r'.app m).app K) := fun m K ↦
    hr (toCanonGamma.obj m, K)
  have hb : (levelTrans (toUliftDiagram.{w, v} Z₀) 1).IsBijective := fun _ _ ↦
    Equiv.ulift.symm.bijective
  refine ⟨Z₀, downTrans (compTrans U (ofHom r)), hZ₀,
    BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_of_ulift.{w, v}
      (BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_target r'
        (fun m K ↦ hZ₀'.kanComplex_obj (toCanonGamma.obj m, K)) hr' hA),
    Cells.IsExhaustive.of_isBijective hb ?_,
    fun p hp ↦ (π₀_mk_onObject_iff hb).1 (hW.π₀_mk_eq p hp), r', hr'⟩
  exact Cells.map_comp (ofHom ((Functor.curry.map (downTrans (compTrans U (ofHom r)))).app
    (SegalGamma.mk 1))) (levelTrans (toUliftDiagram Z₀) 1) c ▸ hW.isExhaustive

/-- The completions of the fold Segal spaces underlying a labelled diagram are levelwise equivalent
to an injectively fibrant diagram in the universe of the labelled cells, which the images of the
cells of the globular part exhaust. -/
theorem exists_model [NeZero n] {T B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n}
    {U : UTrans V (toGammaSpace T)} (hU : IsLabelling c J U)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (hT : ∀ m, HigherCat.IsNUpleSegal (T.obj m))
    (j : T ⋙ underlyingSegal n ⟶ B) (hj : ∀ m, HigherCat.IsCompletion (j.app m))
    (hB : IsSymmetricMonoidalComplete B) {c' : Cells I ((globularGamma V).level 1)}
    (hc : c'.map (ofHom ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) = c) :
    ∃ (Z : GammaSpace.{w} n) (F : globularGamma V ⟶ Z),
      IsInjectivelyFibrant Z ∧ IsSymmetricMonoidalComplete (ofGammaSpace Z) ∧
        (c'.map (ofHom ((Functor.curry.map F).app (SegalGamma.mk 1)))).IsExhaustive ∧
        (∀ x y : ((globularGamma V).level 1).Object,
          (x.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1)),
            y.map ((Functor.curry.map (globularInclusion V)).app (SegalGamma.mk 1))) ∈ J →
          SSet.π₀.mk (x.map ((Functor.curry.map F).app (SegalGamma.mk 1))) =
            SSet.π₀.mk (y.map ((Functor.curry.map F).app (SegalGamma.mk 1)))) ∧
          IsLevelwiseEquivalent (ofGammaSpace Z) B := by
  obtain ⟨Y, W, hY, hsym, hW, hBY⟩ := hU.exists_completedModel kT hT j hj hB hc
  obtain ⟨Z, F, hZ, hA, hE, hJ, r, hr⟩ := hW.exists_smallModel.{u, w, v} hY hsym
  refine ⟨Z, F, hZ, hA, hE, fun x y h ↦ hJ (x, y) h, ?_⟩
  exact (isLevelwiseEquivalent_ulift _).trans (isLevelwiseEquivalent_of_eqvGen
    (.symm _ _ (.trans _ _ _ hBY (.rel _ _ ⟨r, hr⟩))))

end PrTensor.Labelling.IsLabelling
