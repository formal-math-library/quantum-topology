import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartCrystals
import Canon.Lemmas.LanglandsTheory.Tori.TransformationPullback
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiscreteObjects

/-!
# The centre acts on charts

Pullback along an automorphism of a point that comes from the centre of the prestack is isomorphic
to the identity, on the crystals on the chart of the point. On restrictions of crystals from the
prestack the isomorphism is the action of the centre. So it is minus one for half-twisted crystals
and the automorphism `-1` of the gerbe of square roots.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_chartPull_iso`
* `SatakeTheory.CoarseFunctor.Joint.exists_chartPull_gerbeNeg`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite Simplicial SSet
open LanglandsStatement LanglandsTheory
open InfinityCat (edgeHoClass)
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (β : X.baseCenter)

/-- An automorphism of the centre, on the chart of a point. -/
def chartCentre (b : X.obj) :
    (BasedFunctor.id (elementsPrestack X (coyoneda.obj (op b))).toBasedCategory).toFunctor ⟶
      (chartMap (β.1.app b)).toFunctor where
  app z := CategoryOfElements.homMk _ _ (β.1.app z.1) (β.1.naturality z.2)
  naturality _ _ f := CategoryOfElements.ext _ _ _ (β.1.naturality f.1)

/-- It is constant on algebras. -/
theorem transformationFunctor_chartCentre_comp_p (b : X.obj) :
    transformationFunctor (chartCentre β b) ⋙
        (elementsPrestack X (coyoneda.obj (op b))).p =
      CategoryTheory.Prod.snd _ _ ⋙ (elementsPrestack X (coyoneda.obj (op b))).p := by
  refine CategoryTheory.Functor.hext (fun z => ?_) fun z w m => ?_
  · obtain ⟨i, x⟩ := z
    fin_cases i <;> rfl
  · obtain ⟨i, x⟩ := z
    obtain ⟨j, y⟩ := w
    obtain ⟨v, n⟩ := m
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
      | exact heq_of_eq ((X.p.map_comp _ _).trans
          ((congrArg (· ≫ X.p.map n.1) (X.p.map_id x.1)).trans (Category.id_comp _)))
      | exact heq_of_eq ((X.p.map_comp _ _).trans
          ((congrArg (· ≫ X.p.map n.1) (β.2 x.1)).trans (Category.id_comp _)))

/-- Over the prestack it is the element of the centre. -/
theorem transformationFunctor_chartCentre (b : X.obj) :
    transformationFunctor (chartCentre β b) ⋙ (elementsProj X (coyoneda.obj (op b))).toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj X.baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) β).prod (elementsProj X (coyoneda.obj (op b))).toFunctor ⋙
          X.centreFunctor := by
  refine CategoryTheory.Functor.hext (fun z => ?_) fun z w m => ?_
  · obtain ⟨i, x⟩ := z
    fin_cases i <;> rfl
  · obtain ⟨i, x⟩ := z
    obtain ⟨j, y⟩ := w
    obtain ⟨v, n⟩ := m
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
      | exact heq_of_eq rfl

variable [CharZero k]

/-- **The centre acts on charts**: pullback along an automorphism of a point that comes from the
centre is isomorphic to the identity, on restrictions of crystals by the action of the centre. -/
theorem exists_chartPull_iso (b : X.obj) :
    ∃ ν : 𝟭 (ChartCrystal b) ≅ chartPull (β.1.app b),
      ∀ F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌,
        ν.hom.app ((toChart b).obj (StableHomotopy.mk _ F)) =
          (toChart b).map (edgeHoClass (InfinityCat.MonoidAction.actEdge X.centreAction
            X.lift_basePoint_centreAction β F) : StableHomotopy.mk _ F ⟶ StableHomotopy.mk _ F) ≫
              eqToHom (Functor.congr_obj (toChart_chartPull (β.1.app b)).symm _) := by
  obtain ⟨ν, hν⟩ := exists_iso_hoPullback_of_transformation (chartCentre β b)
    (transformationFunctor_chartCentre_comp_p β b) (transformationFunctor_chartCentre β b)
  exact ⟨ν, fun F => (hν F).choose_spec⟩

/-- **Minus one acts by minus one on half-twisted crystals**: after a change of sign pullback along
minus one is the identity, on restrictions of half-twisted crystals and on maps out of them. -/
theorem exists_chartPull_gerbeNeg (L : StackLine X) (b : (squareRootGerbe L).obj)
    (N : StableHomotopy (isStableCategory_halfTwisted L)) :
    ∃ θ : chartPull ((gerbeNeg L).hom.app b) ⟶ 𝟭 (ChartCrystal b),
      θ.app ((toChart b).obj ((StableHomotopy.map _ _ (halfTwisted L).ι).obj N)) =
        eqToHom (Functor.congr_obj (toChart_chartPull ((gerbeNeg L).hom.app b)) _) := by
  obtain ⟨⟨F, hF⟩, rfl⟩ := StableHomotopy.mk_surjective N
  obtain ⟨ν, hν⟩ := exists_chartPull_iso (gerbeCentre L) b
  let x : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) := StableHomotopy.mk _ F
  let c : x ⟶ x := edgeHoClass (InfinityCat.MonoidAction.actEdge (squareRootGerbe L).centreAction
    (squareRootGerbe L).lift_basePoint_centreAction (gerbeCentre L) F)
  have h₀ : c = -𝟙 x :=
    let := InfinityCat.hoPreadditive (isStableCategory_qcoh (squareRootGerbe L).deRham)
    (mem_halfTwisted_iff_involution L F).1 hF
  have h : ν.hom.app ((toChart b).obj x) = (toChart b).map c ≫ eqToHom (Functor.congr_obj
      (toChart_chartPull ((gerbeNeg L).hom.app b)).symm _) := hν F
  have hp : ∀ {y z : ChartCrystal b} (p : y = z) {d : y ⟶ y} (_ : d = -𝟙 y) (g : z ⟶ y),
      (d ≫ eqToHom p) ≫ g = 𝟙 y → -g = eqToHom p.symm := by
    rintro y _ rfl _ rfl g h
    simpa using h
  refine ⟨-ν.inv, hp _ ?_ _ ((congrArg (· ≫ _) h.symm).trans
    (ν.hom_inv_id_app ((toChart b).obj x)))⟩
  rw [h₀, Functor.map_neg, CategoryTheory.Functor.map_id]
  rfl

end SatakeTheory.CoarseFunctor.Joint
