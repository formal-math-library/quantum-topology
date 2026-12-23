import Canon.Lemmas.SatakeTheory.Existence.StrictOnTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourPoint

/-!
# Points of representations over a base colour

Over colours of base kind there is no formal neighbourhood, so a point of the spaces of
representations is its tuple.  Over the identity of a base colour with one cluster of labels the
points are the tuples of points of the curve.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.

## Main results

* `SatakeTheory.exists_points_of_base`, `SatakeTheory.points_ext_of_base`: a point is its tuple.
* `SatakeTheory.isIso_colourPoint`: the points over the identity of a base colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (operationPoints)

noncomputable section

namespace InfinityCat.mappingFibration

variable {S T : SSet.{u}} {b : T ⟶ S} {N : Over S}
  (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌), vertexOf e (0 : Fin 2) = b.app _ t →
    vertexOf e (1 : Fin 2) = N.hom.app _ z → False)

include h

/-- **Maps to a mapping object out of nothing are equal.** -/
theorem hom_ext_of_noSupport {W : Over S} (f g : Over.mk b ⟶ mappingFibration N W) : f = g := by
  have hm (m : SimplexCategoryᵒᵖ) : IsEmpty (((arrowsOut N).obj (Over.mk b)).left.obj m) := by
    refine ⟨fun w => ?_⟩
    let P := pullback (pullback.snd b (arrowSource S) ≫ arrowTarget S) N.hom
    let w₀ : P _⦋0⦌ := P.map (SimplexCategory.const ⦋0⦌ m.unop 0).op w
    obtain ⟨e, h₀, h₁⟩ := exists_edge_of_pair b ((pullback.fst _ N.hom).app _ w₀)
    exact h e _ ((pullback.snd (pullback.snd b (arrowSource S) ≫ arrowTarget S) N.hom).app _ w₀) h₀
      (h₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := pullback.snd b (arrowSource S) ≫ arrowTarget S) (g := N.hom)) (op ⦋0⦌)) w₀))
  rw [← ofAdjunct_adjunct f, ← ofAdjunct_adjunct g]
  exact congrArg ofAdjunct (Over.OverMorphism.ext (NatTrans.ext (funext fun m =>
    ConcreteCategory.hom_ext _ _ fun w => ((hm m).false w).elim)))

end InfinityCat.mappingFibration

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {K : SSet.{u + 1}} {κ : FactorisationOperation.{u + 1}}
  (hκ : (FactorisationOperation.colour κ).isHecke = false)

include hκ

/-- Tuples over an operation with a base colour as output see no incidence. -/
theorem not_incidence_of_const {t : K ⟶ (operationTuples X).left}
    (ht : t ≫ operationTuples.toOperation X = SSet.const (nerveEquiv.symm κ))
    (e : (operationTuples X).left _⦋1⦌) (c : K _⦋0⦌) (z : (operationIncidence X).left _⦋0⦌)
    (h₀ : vertexOf e (0 : Fin 2) = t.app _ c)
    (h₁ : vertexOf e (1 : Fin 2) = (operationIncidence X).hom.app _ z) : False := by
  refine not_incidence_of_base X e z ?_ h₁
  rw [h₀]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op ⦋0⦌)) c
  exact (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (FactorisationOperation.colour (c.obj 0)).isHecke) h).trans hκ

/-- **Tuples over an operation with a base colour as output are points of representations.** -/
theorem exists_points_of_base {t : K ⟶ (operationTuples X).left}
    (ht : t ≫ operationTuples.toOperation X = SSet.const (nerveEquiv.symm κ)) :
    ∃ f : K ⟶ (representationPoints X W).left, f ≫ (representationPoints X W).hom = t :=
  ⟨_, Over.w (mappingFibration.ofNoSupport t (not_incidence_of_const hκ ht) _)⟩

/-- **Points of representations over an operation with a base colour as output** with the same
tuples are equal. -/
theorem points_ext_of_base {f g : K ⟶ (representationPoints X W).left}
    (h : f ≫ (representationPoints X W).hom = g ≫ (representationPoints X W).hom)
    (hf : f ≫ representationPoints.toOperation X W = SSet.const (nerveEquiv.symm κ)) : f = g :=
  congrArg CommaMorphism.left (mappingFibration.hom_ext_of_noSupport
    (not_incidence_of_const hκ ((Category.assoc _ _ _).trans hf))
    (Over.homMk (U := Over.mk (f ≫ (representationPoints X W).hom)) f rfl)
    (Over.homMk (U := Over.mk (f ≫ (representationPoints X W).hom)) g h.symm))

omit hκ

variable (X W) (n : ℕ) (b : Bool)

/-- **Over the identity of a colour with one cluster** the tuple of a point, as a tuple over the
operation. -/
theorem colourTuple_oneColourTuples :
    colourTuple X W (cluster_oneOperation n b) (oneLabels.{u} n b) ≫ oneColourTuples X n b =
      (pullback.snd _ _ ≫ pullback.fst _ _) ≫ (representationPoints X W).hom := by
  have h : ((pullback.snd _ _ ≫ pullback.fst _ _ : operationPoints (colourOperations X W)
      (oneOperation.{u} n b) ⟶ _) ≫ (representationPoints X W).hom) ≫ (operationTuples X).hom =
      (operationPoints.base (colourOperations X W) (colourAlgebras X W) _ ≫ toAnimated k) ≫
        atColourChains n b := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine Eq.trans ?_ ((SSet.comp_const _ _).symm.trans
        ((congrArg (_ ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm))
      exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (Category.assoc _ _ _))).trans (pullback.condition.symm.trans (SSet.comp_const _ _))
    · refine Eq.trans ?_ ((Category.comp_id _).symm.trans
        ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm))
      exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
          (Category.assoc _ _ _).symm)
  have hτ := (isPullback_oneColourTuples X n b).lift_fst _ _ h
  rw [colourTuple_oneOperation hτ, hτ]

/-- **Over the identity of a base colour the points of representations are the tuples** of points of
the curve. -/
instance isIso_colourPoint :
    IsIso (colourPoint X W (cluster_oneOperation n false) (oneLabels.{u} n false)) := by
  let P := tuplesDeRham X (Labels.{u} n)
  let r := colourPoint X W (cluster_oneOperation n false) (oneLabels.{u} n false)
  let A := Prestack.dgPoints.algebra P
  let y : (Prestack.dgPoints P : SSet.{u + 1}) ⟶ P.points := (Prestack.dgPoints P).ι ≫ fst _ _
  have hy : y ≫ P.proj = A ≫ toAnimated k := (Prestack.isPullback_dgPoints P).w
  have hp := isPullback_oneColourTuples X n false
  have hr : r ≫ y = colourTuple X W (cluster_oneOperation n false) (oneLabels n false) :=
    dgPointFamily_points _ _ _
  have ho : oneColourTuples X n false ≫ operationTuples.toOperation X =
      SSet.const (nerveEquiv.symm (oneOperation n false)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) hp.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
        (SSet.comp_const _ _))))
  have ha : oneColourTuples X n false ≫ operationTuples.toAlgebras X = P.proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) hp.w).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (Category.comp_id _))))
  obtain ⟨f, hf⟩ := exists_points_of_base (W := W) (κ := oneOperation.{u} n false) rfl
    (t := y ≫ oneColourTuples X n false)
    ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ho).trans (SSet.comp_const _ _)))
  have hfo : f ≫ representationPoints.toOperation X W =
      SSet.const (nerveEquiv.symm (oneOperation n false)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toOperation X) hf).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ho).trans (SSet.comp_const _ _))))
  have hfa : f ≫ representationPoints.toAlgebras X W = A ≫ toAnimated k :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X) hf).trans
      ((Category.assoc _ _ _).trans ((congrArg (y ≫ ·) ha).trans hy)))
  let s : (Prestack.dgPoints P : SSet.{u + 1}) ⟶
      operationPoints (colourOperations X W) (oneOperation.{u} n false) :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (pullback.lift f A hfa)
      ((SSet.comp_const _ _).trans (hfo.symm.trans (pullback.lift_fst_assoc _ _ _ _).symm))
  have hs : s ≫ pullback.snd _ _ = pullback.lift f A hfa := pullback.lift_snd _ _ _
  have hs₁ : s ≫ pullback.snd _ _ ≫ pullback.fst _ _ = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (pullback.lift_fst _ _ _))
  have hs₂ : s ≫ operationPoints.base (colourOperations X W) (colourAlgebras X W) _ = A :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (pullback.lift_snd _ _ _))
  have hrA : r ≫ A = operationPoints.base (colourOperations X W) (colourAlgebras X W) _ :=
    colourPoint_algebra _ _ _ _
  refine ⟨s, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (pullback.hom_ext (points_ext_of_base (κ := oneOperation.{u} n false) rfl ?_ ?_) ?_),
      dgPoints_hom_ext (hp.hom_ext ?_ ?_) ?_⟩
  · refine (congrArg (fun q => q ≫ (representationPoints X W).hom) ((Category.assoc _ _ _).trans
      ((Category.assoc _ _ _).trans (congrArg (r ≫ ·) hs₁)))).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hf).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr).trans
      ((colourTuple_oneColourTuples X W n false).trans ?_))
    rw [Category.id_comp]
  · refine (congrArg (fun q => q ≫ representationPoints.toOperation X W)
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (r ≫ ·) hs₁)))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hfo).trans (SSet.comp_const _ _))
  · refine ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (r ≫ ·) hs₂))).trans (hrA.trans ?_)
    rw [Category.id_comp]
  · rw [Category.id_comp]
    refine (congrArg (· ≫ oneColourTuples X n false) ((Category.assoc _ _ _).trans
      (congrArg (s ≫ ·) hr))).trans ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
        (colourTuple_oneColourTuples X W n false)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hs₁).trans hf))))
  · rw [Category.id_comp]
    refine (Category.assoc _ _ _).trans ((congrArg ((s ≫ r) ≫ ·) hy).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toAnimated k) ((Category.assoc _ _ _).trans
        ((congrArg (s ≫ ·) hrA).trans hs₂))).trans hy.symm)))
  · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hrA).trans
      (hs₂.trans (Category.id_comp _).symm))

end SatakeTheory

end
