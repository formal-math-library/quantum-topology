import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.LanglandsSpectral.SL.Ran.Enlargements
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanRestriction

/-!
# The spread prestack over a family of enlargements

Let `α ⊆ β` be two families of finite subsets of points of a curve, indexed by a functor of points.
The prestack `W_Ran` pulled back along the larger family has, besides the projection, a restriction
to the smaller family.  Both are compatible with evaluation of local systems, strictly, and trivial
where the two families agree.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main definitions and results

* `SatakeTheory.spreadAlong X W β`: the prestack, with its projection `spreadAlong.base`.
* `SatakeTheory.evaluationAlong X W β`: evaluation, with `SatakeTheory.isPullback_evaluationAlong`.
* `SatakeTheory.spreadAlong.restrict`: restriction, with `SatakeTheory.evaluationAlong_restrict`.
* `SatakeTheory.spreadAlong.ofIndex`: the points at a trivial index.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  {N : CommAlgCat.{u} k ⥤ Type u} (α β : N ⟶ finiteSubsets (Prestack.algebraPoints X))
  (h : ∀ S n, (α.app S n).1 ⊆ (β.app S n).1)

/-- The prestack `W_Ran` pulled back along a family of finite subsets. -/
def spreadAlong : Prestack k :=
  Prestack.strictPullback (ranSpreadProj X W) (familyMap X β)
    (isDiscreteLeftFibration_familyMap X β).leftFibrations

namespace spreadAlong

/-- The point of `W_Ran`. -/
def base : spreadAlong X W β ⟶ ranSpread X W :=
  Prestack.strictPullback.fst _ _ _

/-- The index. -/
def index : spreadAlong X W β ⟶ (functorDeRham k).obj N :=
  Prestack.strictPullback.snd _ _ _

/-- The projection to `W_Ran` is a left fibration. -/
theorem leftFibrations_base : SSet.leftFibrations (Prestack.Hom.points (base X W β)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (Prestack.strictPullback.isPullback_points _ _ _).flip
    (isDiscreteLeftFibration_familyMap X β).leftFibrations

/-- Restriction to the smaller family. -/
def restrict : spreadAlong X W β ⟶ ranSpread X W :=
  ObjectProperty.homMk (Over.homMk (spreadRestrict X W α β h)
    ((spreadRestrict_algebra X W α β h).trans (Prestack.Hom.points_proj (index X W β))))

variable {X W β} {Y : Prestack k}

/-- A map to the prestack from its two parts. -/
def lift (f : Y ⟶ ranSpread X W) (g : Y ⟶ (functorDeRham k).obj N)
    (w : f ≫ ranSpreadProj X W = g ≫ familyMap X β) : Y ⟶ spreadAlong X W β :=
  ObjectProperty.homMk (Over.homMk (pullback.lift (Prestack.Hom.points f) (Prestack.Hom.points g)
    (congrArg Prestack.Hom.points w)) ((pullback.lift_fst_assoc _ _ _ _).trans
      (Prestack.Hom.points_proj f)))

variable (f : Y ⟶ ranSpread X W) (g : Y ⟶ (functorDeRham k).obj N)
  (w : f ≫ ranSpreadProj X W = g ≫ familyMap X β)

theorem lift_base : lift f g w ≫ base X W β = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

theorem lift_index : lift f g w ≫ index X W β = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

theorem hom_ext {a b : Y ⟶ spreadAlong X W β} (h₁ : a ≫ base X W β = b ≫ base X W β)
    (h₂ : a ≫ index X W β = b ≫ index X W β) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext
    (congrArg Prestack.Hom.points h₁) (congrArg Prestack.Hom.points h₂)))

end spreadAlong

/-- Local systems with an index of the family, evaluated at its finite subset. -/
def evaluationAlong :
    Prestack.prod (localSystems X W) ((functorDeRham k).obj N) ⟶ spreadAlong X W β :=
  spreadAlong.lift (Prestack.prod.map (𝟙 _) (familyMap X β) ≫ ranEvaluation X W)
    (Prestack.prod.snd _ _) (by
      rw [Category.assoc, ranEvaluation_proj]
      exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _)))

/-- Evaluation along a family is the strict base change of evaluation over the Ran space. -/
theorem isPullback_evaluationAlong :
    IsPullback (Prestack.Hom.points (evaluationAlong X W β))
      (Prestack.Hom.points (Prestack.prod.map (𝟙 (localSystems X W)) (familyMap X β)))
      (Prestack.Hom.points (spreadAlong.base X W β)) (Prestack.Hom.points (ranEvaluation X W)) := by
  have e : evaluationAlong X W β ≫ spreadAlong.base X W β =
      Prestack.prod.map (𝟙 _) (familyMap X β) ≫ ranEvaluation X W :=
    spreadAlong.lift_base _ _ _
  refine (IsPullback.of_bot ?_ (congrArg (fun m : _ ⟶ ranSpread X W => Prestack.Hom.points m)
    e).symm (Prestack.strictPullback.isPullback_points _ _ _)).flip
  rw [show Prestack.Hom.points (evaluationAlong X W β) ≫ Prestack.Hom.points
      (Prestack.strictPullback.snd _ _ _) = pullback.snd _ _ from
        congrArg (fun m : _ ⟶ (functorDeRham k).obj N => Prestack.Hom.points m)
          (spreadAlong.lift_index _ _ _),
    show Prestack.Hom.points (ranEvaluation X W) ≫ Prestack.Hom.points (ranSpreadProj X W) =
      pullback.snd _ _ from Over.w (mappingFibration.comap _ _ _)]
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [Prestack.Hom.points_proj (familyMap X β), show Prestack.Hom.points (Prestack.prod.map
      (𝟙 (localSystems X W)) (familyMap X β)) ≫ pullback.fst _ _ = pullback.fst _ _ from
        (pullback.lift_fst _ _ _).trans (Category.comp_id _)]
  exact IsPullback.of_hasPullback _ _

/-- **Evaluation is compatible with restriction.** -/
theorem evaluationAlong_restrict :
    evaluationAlong X W β ≫ spreadAlong.restrict X W α β h =
      Prestack.prod.map (𝟙 _) (familyMap X α) ≫ ranEvaluation X W := by
  have e (γ : N ⟶ finiteSubsets (Prestack.algebraPoints X)) :
      Prestack.prod.lift (Prestack.prod.fst (localSystems X W) _)
        (Prestack.prod.snd _ _ ≫ familyMap X γ) = Prestack.prod.map (𝟙 _) (familyMap X γ) :=
    congrArg (Prestack.prod.lift · _) (Category.comp_id _).symm
  have h₀ := ranEvaluation_spreadRestrict X W α β h (Prestack.prod.fst (localSystems X W) _)
    (Prestack.prod.snd _ _)
  simp only [e] at h₀
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₀)

variable {α β} {e : finiteSubsets (Prestack.algebraPoints X) ⟶ N} (hα : e ≫ α = 𝟙 _)
  (hβ : e ≫ β = 𝟙 _)

/-- The points of `W_Ran` at a trivial index. -/
def spreadAlong.ofIndex : ranSpread X W ⟶ spreadAlong X W β :=
  lift (𝟙 _) (ranSpreadProj X W ≫ (functorDeRham k).map e) ((Category.id_comp _).trans
    ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (((functorDeRham k).map_comp e β).symm.trans
      ((congrArg (functorDeRham k).map hβ).trans ((functorDeRham k).map_id _)))).symm.trans
        (Category.assoc _ _ _).symm)))

theorem spreadAlong.ofIndex_base : ofIndex X W hβ ≫ base X W β = 𝟙 _ :=
  lift_base _ _ _

include hα in
/-- **Restriction is trivial at a trivial index.** -/
theorem spreadAlong.ofIndex_restrict : ofIndex X W hβ ≫ restrict X W α β h = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (section_spreadRestrict X W α β h e hα hβ))

/-- Evaluation at a trivial index. -/
theorem spreadAlong.evaluation_ofIndex :
    Prestack.prod.map (𝟙 _) ((functorDeRham k).map e) ≫ evaluationAlong X W β =
      ranEvaluation X W ≫ ofIndex X W hβ := by
  refine hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_base _ _ _))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_base _ _ _))).symm)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ ranEvaluation X W)
      (((timesDeRham (localSystems X W)).map_comp e β).symm.trans
        ((congrArg (timesDeRham (localSystems X W)).map hβ).trans
          ((timesDeRham (localSystems X W)).map_id _)))) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_index _ _ _))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_index _ _ _))).symm)
    refine Eq.trans ?_ ((congrArg (· ≫ _) (ranEvaluation_proj X W)).symm.trans
      (Category.assoc _ _ _))
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

end SatakeTheory

end
