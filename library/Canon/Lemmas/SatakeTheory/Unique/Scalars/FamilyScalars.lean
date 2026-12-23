import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.SatakeTheory.Existence.Scalars.PulledScalars
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily
import Canon.Lemmas.SatakeTheory.Unique.Representations.OutputSpaces
import Canon.Lemmas.SatakeTheory.Unique.Scalars.ScalarUnits

/-!
# Maps that agree on the crystals on tuples keep scalars together

Two maps from the categories of representations to a family over the operators that keep the values
of the operations and agree on the crystals on tuples carry multiplication by a scalar to compatible
endomorphisms: over one label it is given by the structure sheaf of a base colour.

## Main results

* `SatakeTheory.map_scalarMap_comp`
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement FactorisationOperad LanglandsTheory MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- Pullback keeps the sections given by coefficients. -/
theorem sectionFamilyOf_pullback {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)}
    {β' : W' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} (g : W' ⟶ W) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    (U : B ⊗ NFin.{w} ⟶ E) (hU : U ≫ p = 𝟙 _)
    (hUc : ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e)) :
    sectionFamilyOf ω β U hU hUc ≫ correspondenceFamily.pullback p g hω hβ =
      sectionFamilyOf ω' β' U hU hUc := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) (partPoints.map_base g hω hβ σ))

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {M : SSet.{u + 1}} {q : M ⟶ nerve FactorisationOperad.{u + 1}}
  {Φ Φ' : representationFamily X W ⟶ M}

variable (X W) in
/-- Sheaves on tuples as representations. -/
@[reducible] def tuplePullback : tupleFamily X ⟶ representationFamily X W :=
  sheafFamily.pullback (representationPoints X W).hom rfl rfl

variable (X W) in
/-- The trivial representations are the structure sheaves on tuples. -/
theorem unitTuples_tuplePullback : unitTuples X ≫ tuplePullback X W = unitRepresentations X W :=
  sectionFamilyOf_pullback _ _ _ _ _ _

omit [CharZero k] in
/-- Maps that agree on the crystals on tuples agree on the arrows over base colours. -/
theorem arrowMk_tuplePullback (h : representationPullback X W ≫ Φ = representationPullback X W ≫ Φ')
    {a b : (tupleFamily X) _⦋0⦌} (e : Edge a b)
    (he : ∀ i j, ((e.edge.1.obj i).colour j).isHecke = false) :
    Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ)).map
        (HomotopyCategory.homMk (e.map (tuplePullback X W)).toTruncated)) =
      Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ')).map
        (HomotopyCategory.homMk (e.map (tuplePullback X W)).toTruncated)) := by
  have key : Φ.app _ ((tuplePullback X W).app _ e.edge) =
      Φ'.app _ ((tuplePullback X W).app _ e.edge) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      ⟨e.edge, fun v j => he (v.toOrderHom 0) j⟩
  exact HomotopyCategory.congr_arrowMk_homMk ((e.map (tuplePullback X W)).map Φ).toTruncated
    ((e.map (tuplePullback X W)).map Φ').toTruncated key

/-- **Maps that agree on the crystals on tuples keep scalars together.** -/
theorem map_scalarMap_comp (hq : HasTuples (indexFunctor q))
    (hΦ : Φ ≫ q = representationFamily.proj X W) (hΦ' : Φ' ≫ q = representationFamily.proj X W)
    (hk : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x, KeepsAt
      (indexFunctor (representationFamily.proj X W)) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map Φ)) f x)
    (hk' : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x, KeepsAt
      (indexFunctor (representationFamily.proj X W)) (indexFunctor q)
      (mapHomotopyCategory ((truncation 2).map Φ')) f x)
    (h : representationPullback X W ≫ Φ = representationPullback X W ≫ Φ')
    {x y : ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    (hx : (indexFunctor (representationFamily.proj X W)).obj x = steps 1)
    (hy : (indexFunctor (representationFamily.proj X W)).obj y = steps 1) (c : k)
    (f : (mapHomotopyCategory ((truncation 2).map Φ)).obj x ⟶
      (mapHomotopyCategory ((truncation 2).map Φ')).obj y)
    [(indexFunctor q).IsHomLift (𝟙 (steps 1)) f] :
    (mapHomotopyCategory ((truncation 2).map Φ)).map (scalarMap x fun _ => c) ≫ f =
      f ≫ (mapHomotopyCategory ((truncation 2).map Φ')).map (scalarMap y fun _ => c) := by
  have hP := hasTuples_representationFamily X W
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  let t := (nerve.edgeMk BesideStep.add.{u + 1}).map (unitTuples X)
  let e := t.map (tuplePullback X W)
  have he : (unitRepresentations X W).app _ (nerve.edgeMk BesideStep.add).edge = e.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (unitTuples_tuplePullback X W).symm _) _
  have hη := (he ▸ isCoCartesianEdge_unitRepresentations X W (nerve.edgeMk BesideStep.add).edge :
    IsCoCartesianEdge (representationFamily.proj X W) e.edge).isStronglyCocartesian_homMk
      BesideStep.add rfl
  have hs := isUnitScalar_scalarMap hP (HomotopyCategory.homMk e.toTruncated) hη hx c
  have hs' := isUnitScalar_scalarMap hP (HomotopyCategory.homMk e.toTruncated) hη hy c
  refine ((hs.map ((mapHomotopyCategory_comp_indexFunctor q Φ).trans
    (congrArg indexFunctor hΦ)) hk).of_arrow_eq ?_ ?_).comp_eq hq (hs'.map
      ((mapHomotopyCategory_comp_indexFunctor q Φ').trans (congrArg indexFunctor hΦ')) hk') f
  · refine arrowMk_tuplePullback h t fun i j => ?_
    fin_cases i
    · exact Fin.elim0 j
    · rfl
  · let b : (tupleFamily X) _⦋0⦌ := (unitTuples X).app (op ⦋0⦌)
      (nerveEquiv.symm (single (BesideStep.colours.{u + 1}.colour (0 : Fin 2))))
    let s := (familyScaling _ _).scaleEdge (Edge.id b) (extendScalars fun _ : Fin 1 => c)
    have key : ∀ r, s.map (tuplePullback X W) = r →
        Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ)).map
            (HomotopyCategory.homMk r.toTruncated)) =
          Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ')).map
            (HomotopyCategory.homMk r.toTruncated)) := by
      rintro _ rfl
      exact arrowMk_tuplePullback h s fun _ _ => rfl
    exact key _ ((map_scaleEdge _ _ _ _ _).trans
      (congrArg ((familyScaling _ _).scaleEdge · _) (Edge.map_id b _)))

end SatakeTheory
