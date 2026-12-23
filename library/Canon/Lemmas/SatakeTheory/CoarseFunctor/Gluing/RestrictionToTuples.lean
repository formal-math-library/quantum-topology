import Canon.LanglandsStatement.RanEvaluation
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.SectionsFibration

/-!
# Restriction of local systems to tuples of points is a left fibration

Maps out of a family, restricted to a part of its base change along a discrete left fibration,
form a left fibration.  So a local system on `X` with a tuple of points may be changed along an
arrow that starts at its restriction to the neighbourhood of the tuple.

## Main results

* `SatakeTheory.CoarseFunctor.leftFibrations_comap`: restriction of maps to a part of the family
  over a new base.
* `SatakeTheory.CoarseFunctor.leftFibrations_restrictToTuple`: restriction of maps out of `X_dR` to
  the neighbourhoods of tuples.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry LanglandsStatement
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration
open LanglandsSpectral.mappingFibration

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Families

variable {S S' : SSet.{u}} {t : S' ⟶ S} (ht : IsDiscreteLeftFibration t) {N W : Over S}
  {N₁ : Over S'} (g : (Over.map t).obj N₁ ⟶ N)

/-- A family over the new base that maps to the old family maps to its pullback. -/
def toPullback : N₁ ⟶ (Over.pullback t).obj N :=
  Over.homMk (pullback.lift g.left N₁.hom (Over.w g)) (pullback.lift_snd _ _ _)

/-- Triples moved to the old base and back. -/
theorem alongTriples_newTriples {K : SSet.{u}} (σ : K ⟶ S') :
    alongTriples t g σ (σ ≫ t) rfl ≫ newTriples ht σ =
      endMap σ (toPullback g).left (Over.w (toPullback g)) := by
  have hp : alongTriples t g σ (σ ≫ t) rfl ≫ triplePoint (σ ≫ t) N.hom = triplePoint σ N₁.hom := by
    simp only [alongTriples, triplesAlong, triplePoint, pullback.lift_fst_assoc, Category.assoc,
      pullback.lift_fst]
  have ha : alongTriples t g σ (σ ≫ t) rfl ≫ changeArrow ht σ = tripleArrow σ N₁.hom := by
    refine ht.arrows_hom_ext ?_ ?_
    · rw [Category.assoc, changeArrow_source, ← Category.assoc, hp]
      exact triplePoint_comp σ N₁.hom
    · rw [Category.assoc, changeArrow_map]
      simp only [alongTriples, triplesAlong, tripleArrow, pullback.lift_fst_assoc, Category.assoc,
        pullback.lift_snd]
  have he : alongTriples t g σ (σ ≫ t) rfl ≫ tripleEnd (σ ≫ t) N.hom =
      tripleEnd σ N₁.hom ≫ g.left := by
    simp only [alongTriples, triplesAlong, tripleEnd, pullback.lift_snd]
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, newTriples_point, hp, endMap_point]
  · rw [Category.assoc, newTriples_arrow, ha, endMap_arrow]
  · rw [Category.assoc, newTriples_end, endMap_end]
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (he.trans ?_))
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ha).trans ?_)))
      exact (tripleArrow_comp σ N₁.hom).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm

variable (W) in
/-- The mapping object over the new base is the pullback of that over the old one. -/
def pullbackMap : mappingFibration ((Over.pullback t).obj N) ((Over.pullback t).obj W) ⟶
    (Over.pullback t).obj (mappingFibration N W) :=
  let w : (Over.map t).obj ((Over.pullback t).obj W) ⟶ W :=
    Over.homMk (pullback.fst _ _) pullback.condition
  Over.homMk (pullback.lift (pushBase (N := N) ht (𝟙 _) w).left (mappingFibration _ _).hom
    (Over.w (pushBase (N := N) ht (𝟙 _) w))) (pullback.lift_snd _ _ _)

theorem isIso_pullbackMap : IsIso (pullbackMap ht (N := N) W).left := by
  let w : (Over.map t).obj ((Over.pullback t).obj W) ⟶ W :=
    Over.homMk (pullback.fst _ _) pullback.condition
  exact (isPullback_pushBase (N := N) ht (𝟙 _) w
    (IsPullback.of_hasPullback W.hom t)).isoPullback.isIso_hom

theorem pullbackMap_comap : pullbackMap ht W ≫ comap t g W = precomp (toPullback g) _ := by
  let M := mappingFibration ((Over.pullback t).obj N) ((Over.pullback t).obj W)
  let w : (Over.map t).obj ((Over.pullback t).obj W) ⟶ W :=
    Over.homMk (pullback.fst _ _) pullback.condition
  refine hom_ext_adjunctMap ((adjunctMap_comap t g _).trans (pullback.hom_ext ?_
    ((pullback.lift_snd _ _ _).trans (adjunctMap_hom _).symm)))
  refine (pullback.lift_fst _ _ _).trans ?_
  have e₁ : overOld t (pullbackMap ht W) = (Over.map t).map (𝟙 M) ≫ pushBase (N := N) ht (𝟙 _) w :=
    (Over.OverMorphism.ext (pullback.lift_fst _ _ _)).trans
      ((congrArg (· ≫ _) ((Over.map t).map_id M)).trans (Category.id_comp _)).symm
  have e₂ : adjunctMap (precomp (toPullback g) ((Over.pullback t).obj W)) =
      endMap M.hom (toPullback g).left (Over.w (toPullback g)) ≫ adjunctMap (𝟙 M) :=
    (congrArg adjunctMap (Category.id_comp _).symm).trans (adjunctMap_precomp (toPullback g) (𝟙 M))
  rw [e₂, ← alongTriples_newTriples ht g]
  have e₃ := congrArg adjunctMap e₁
  rw [SatakeTheory.adjunctMap_pushBase] at e₃
  exact (congrArg (_ ≫ ·) e₃).trans (by simp only [Category.assoc]; rfl)

include ht in
/-- **Restriction of maps to a part of the family over a new base is a left fibration.** -/
theorem leftFibrations_comap [SSet.Quasicategory S'] (hW : SSet.leftFibrations W.hom)
    (hg : Mono (toPullback g).left) : SSet.leftFibrations (comap t g W).left := by
  have := isIso_pullbackMap ht (N := N) (W := W)
  have h₀ : SSet.leftFibrations ((Over.pullback t).obj W).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW
  have e : (comap t g W).left =
      inv (pullbackMap ht (N := N) W).left ≫ (precomp (toPullback g) _).left :=
    (IsIso.eq_inv_comp _).2 (congrArg CommaMorphism.left (pullbackMap_comap ht g))
  rw [e]
  exact MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
    (MorphismProperty.of_isIso SSet.leftHornInclusions.rlp _) (leftFibrations_precomp _ h₀)

end Families

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (ι : Type u)

/-- An incidence is a tuple with a point. -/
theorem incidence_ext {n : SimplexCategory} {z z' : (incidenceDeRham X ι).left.obj (op n)}
    (h : (incidenceDeRham X ι).hom.app _ z = (incidenceDeRham X ι).hom.app _ z')
    (h' : (incidencePoint X ι).left.app _ z = (incidencePoint X ι).left.app _ z') : z = z' := by
  let r := animatedAlgebras.reducedPiZero k
  obtain ⟨σ, a, rfl⟩ := exists_elementsOverMk r (F := incidenceFunctor X ι) z
  obtain ⟨σ', a', rfl⟩ := exists_elementsOverMk r (F := incidenceFunctor X ι) z'
  have hσ : σ = σ' := by
    have h₁ := congrArg ((pullback.fst r _).app (op n)) h
    have h₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (elementsOverMap_fst r (incidenceTuple X ι)) (op n)) z
    exact (fst_elementsOverMk r σ a).symm.trans ((h₂ _).symm.trans (h₁.trans ((h₂ _).trans
      (fst_elementsOverMk r σ' a'))))
  subst hσ
  refine congrArg (elementsOverMk r _ σ) ?_
  have e₁ : ((nerveMap (NatTrans.mapElements (incidenceTuple X ι))).app (op n)
      (liftElements _ (r.app (op n) σ) a) : ComposableArrows _ _) =
        (nerveMap (NatTrans.mapElements (incidenceTuple X ι))).app (op n)
          (liftElements _ (r.app (op n) σ) a') := by
    have h₁ := congrArg ((pullback.snd r _).app (op n)) h
    have h₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
      (elementsOverMap_snd r (incidenceTuple X ι)) (op n)) z
    have h₃ := (h₂ _).symm.trans (h₁.trans (h₂ _))
    exact (congrArg (fun c => (nerveMap (NatTrans.mapElements (incidenceTuple X ι))).app (op n) c)
      (snd_elementsOverMk r σ a)).symm.trans (h₃.trans (congrArg (fun c =>
        (nerveMap (NatTrans.mapElements (incidenceTuple X ι))).app (op n) c)
          (snd_elementsOverMk r σ a')))
  have e₂ : ((nerveMap (incidencePointFunctor X ι)).app (op n)
      (liftElements _ (r.app (op n) σ) a) : ComposableArrows _ _) =
        (nerveMap (incidencePointFunctor X ι)).app (op n)
          (liftElements _ (r.app (op n) σ) a') := by
    have h₁ := congrArg (fun z => z.1.1) h'
    exact (congrArg (fun c => (nerveMap (incidencePointFunctor X ι)).app (op n) c)
      (snd_elementsOverMk r σ a)).symm.trans (h₁.trans (congrArg (fun c =>
        (nerveMap (incidencePointFunctor X ι)).app (op n) c) (snd_elementsOverMk r σ a')))
  have f₁ := congrArg (fun c : ComposableArrows _ _ => c.obj 0) e₁
  have f₂ := congrArg (fun c : ComposableArrows _ _ => c.obj 0) e₂
  have g₁ := (congrArg (fun y => (NatTrans.mapElements (incidenceTuple X ι)).obj y)
    (liftElements_obj_zero _ _ a)).symm.trans (f₁.trans (congrArg (fun y =>
      (NatTrans.mapElements (incidenceTuple X ι)).obj y) (liftElements_obj_zero _ _ a')))
  have g₂ := (congrArg (fun y => (incidencePointFunctor X ι).obj y)
    (liftElements_obj_zero _ _ a)).symm.trans (f₂.trans (congrArg (fun y =>
      (incidencePointFunctor X ι).obj y) (liftElements_obj_zero _ _ a')))
  exact ULift.ext _ _ (Subtype.ext (Prod.ext (congrArg ULift.down (eq_of_heq (Sigma.mk.inj g₁).2))
    (eq_of_heq (Sigma.mk.inj g₂).2)))

/-- The incidences are a part of the pairs of a tuple with a point. -/
theorem mono_toPullback_incidencePoint : Mono (toPullback (incidencePoint X ι)).left := by
  have : ∀ n, Mono ((toPullback (incidencePoint X ι)).left.app n) := fun n => by
    refine (mono_iff_injective _).2 fun z z' h => incidence_ext X ι ?_ ?_
    · have e := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
        (Over.w (toPullback (incidencePoint X ι))) n) z
      exact (e z).symm.trans ((congrArg (((Over.pullback (tuplesDeRham X ι).proj).obj
        (schemeDeRham X).obj).hom.app n) h).trans (e z'))
    · have e := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
        (incidencePoint X ι).left _ (Over.w (incidencePoint X ι))) n) z
      exact (e z).symm.trans ((congrArg ((pullback.fst (schemeDeRham X).obj.hom
        (tuplesDeRham X ι).proj).app n) h).trans (e z'))
  exact NatTrans.mono_of_mono_app _

/-- **Restriction of local systems to the neighbourhoods of tuples is a left fibration.** -/
theorem leftFibrations_restrictToTuple (W : Prestack k) :
    SSet.leftFibrations (Prestack.Hom.points (restrictToTuple X W ι)) :=
  leftFibrations_comap (S' := (tuplesDeRham X ι).points) (isDiscreteLeftFibration_nerveElements _ _)
    (incidencePoint X ι) W.property (mono_toPullback_incidencePoint X ι)

end SatakeTheory.CoarseFunctor

end
