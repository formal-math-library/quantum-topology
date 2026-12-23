import Canon.Lemmas.SatakeTheory.Unique.Scalars.FamilyScalars

/-!
# Maps that are the identity on the crystals on tuples keep scalars

A map from the categories of representations to a family of sheaves that keeps the values of the
operations and is pullback on the crystals on tuples carries multiplication by a scalar to
multiplication by the same scalar: over one label it is given by the structure sheaf of a base
colour.

## Main results

* `SatakeTheory.map_scalarMap`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement FactorisationOperad LanglandsTheory MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} (g : V ⟶ (operationTuples X).left)
  (hω : g ≫ operationTuples.toOperation X = ω) (ha : g ≫ operationTuples.toAlgebras X = a)
  {Φ : representationFamily X W ⟶ sheafFamily ω a}

omit [CharZero k] in
/-- A map that is pullback on the crystals on tuples is so on the arrows over base colours. -/
theorem arrowMk_tuplePullback_eq (h : representationPullback X W ≫ Φ =
      (tupleSheaves X).ι ≫ sheafFamily.pullback g hω ha) {b b' : (tupleFamily X) _⦋0⦌}
    (e : Edge b b') (he : ∀ i j, ((e.edge.1.obj i).colour j).isHecke = false) :
    Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ)).map
        (HomotopyCategory.homMk (e.map (tuplePullback X W)).toTruncated)) =
      Arrow.mk (HomotopyCategory.homMk (e.map (sheafFamily.pullback g hω ha)).toTruncated) := by
  have key : Φ.app _ ((tuplePullback X W).app _ e.edge) =
      (sheafFamily.pullback g hω ha).app _ e.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌))
      ⟨e.edge, fun v j => he (v.toOrderHom 0) j⟩
  exact HomotopyCategory.congr_arrowMk_homMk ((e.map (tuplePullback X W)).map Φ).toTruncated
    (e.map (sheafFamily.pullback g hω ha)).toTruncated key

/-- **Maps that are pullback on the crystals on tuples keep scalars.** -/
theorem map_scalarMap (hq : HasTuples (indexFunctor (sheafFamily.proj ω a)))
    (hΦ : Φ ≫ sheafFamily.proj ω a = representationFamily.proj X W)
    (hk : ∀ ⦃R S : FactorisationOperad.{u + 1}⦄ (f : R ⟶ S) x, KeepsAt
      (indexFunctor (representationFamily.proj X W)) (indexFunctor (sheafFamily.proj ω a))
      (mapHomotopyCategory ((truncation 2).map Φ)) f x)
    (h : representationPullback X W ≫ Φ =
      (tupleSheaves X).ι ≫ sheafFamily.pullback g hω ha)
    {x : ((truncation 2).obj (representationFamily X W)).HomotopyCategory}
    (hx : (indexFunctor (representationFamily.proj X W)).obj x = steps 1) (c : k) :
    (mapHomotopyCategory ((truncation 2).map Φ)).map (scalarMap x fun _ => c) =
      scalarMap _ fun _ => c := by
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
  have hT : mapHomotopyCategory ((truncation 2).map Φ) ⋙ indexFunctor (sheafFamily.proj ω a) =
      indexFunctor (representationFamily.proj X W) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hΦ)
  have h₁ := arrowMk_tuplePullback_eq g hω ha h t fun i j => by
    fin_cases i
    · exact Fin.elim0 j
    · rfl
  have hη' : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian BesideStep.add
      (HomotopyCategory.homMk (t.map (sheafFamily.pullback g hω ha)).toTruncated) := by
    have key : ∀ {x y x' y' : ((truncation 2).obj (sheafFamily ω a)).HomotopyCategory} {φ : x ⟶ y}
        {ψ : x' ⟶ y'}, Arrow.mk φ = Arrow.mk ψ →
          (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian BesideStep.add φ →
            (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian BesideStep.add ψ := by
      rintro _ _ _ _ _ _ ⟨⟩ hφ
      exact hφ
    exact key h₁ (hk _ _ _ hη)
  have hx' : (indexFunctor (sheafFamily.proj ω a)).obj
      ((mapHomotopyCategory ((truncation 2).map Φ)).obj x) = steps 1 :=
    (congrArg (fun T => T.obj x) hT).trans hx
  have hs' := isUnitScalar_scalarMap hq _ hη' hx' c
  have := IsHomLift.id hx'
  refine (Category.comp_id _).symm.trans ((((hs.map hT hk).of_arrow_eq h₁ ?_).comp_eq hq hs'
    (𝟙 _)).trans (Category.id_comp _))
  let b : (tupleFamily X) _⦋0⦌ := (unitTuples X).app (op ⦋0⦌)
    (nerveEquiv.symm (single (BesideStep.colours.{u + 1}.colour (0 : Fin 2))))
  let s := (familyScaling _ _).scaleEdge (Edge.id b) (extendScalars fun _ : Fin 1 => c)
  have key : ∀ r r', s.map (tuplePullback X W) = r → s.map (sheafFamily.pullback g hω ha) = r' →
      Arrow.mk ((mapHomotopyCategory ((truncation 2).map Φ)).map
          (HomotopyCategory.homMk r.toTruncated)) =
        Arrow.mk (HomotopyCategory.homMk r'.toTruncated) := by
    rintro _ _ rfl rfl
    exact arrowMk_tuplePullback_eq g hω ha h s fun _ _ => rfl
  exact key _ _ ((map_scaleEdge _ _ _ _ _).trans
    (congrArg ((familyScaling _ _).scaleEdge · _) (Edge.map_id b _)))
      ((map_scaleEdge _ _ _ _ _).trans
        (congrArg ((familyScaling _ _).scaleEdge · _) (Edge.map_id b _)))

end SatakeTheory
