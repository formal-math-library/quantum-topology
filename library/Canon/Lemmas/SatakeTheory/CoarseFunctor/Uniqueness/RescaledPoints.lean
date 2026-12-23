import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RescaledChains

/-!
# Points for two identifications of the ratios of a line

Multiplication of the roots of maps to discs by natural square roots takes the points of the
automorphic spaces for one identification `χ` of the ratios to those for another one, over all
operations by which at most one colour acts.

## Main definitions

* `SatakeTheory.CoarseFunctor.RatioRoots.rescalePoints`: the map of points.
* `SatakeTheory.CoarseFunctor.RatioRoots.rescaleParts`: the map of the points over the parts of a
  chain of operators.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement

namespace SatakeTheory.CoarseFunctor

section Nerve

variable {C : Type (u + 1)} [Category.{u} C] (P : ObjectProperty C) {T T' : SSet.{u + 1}}

/-- A map to a nerve whose objects have a property, as one to the nerve of the objects with it. -/
def liftNerve (c : T ⟶ nerve C)
    (h : ∀ d (x : T.obj d) i, P ((c.app d x : ComposableArrows C _).obj i)) :
    T ⟶ nerve P.FullSubcategory where
  app d := ↾fun x => P.lift (c.app d x : ComposableArrows C _) (h d x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ {n : ℕ} {a a' : ComposableArrows C n} (_ : a = a') (h : ∀ i, P (a.obj i))
        (h' : ∀ i, P (a'.obj i)), P.lift a h = P.lift a' h' := by
      rintro n a _ rfl h h'
      rfl
    exact (key (NatTrans.naturality_apply c θ x) (h d' _)
      (fun i => h d x (θ.unop.toOrderHom i))).trans rfl

/-- The lift of a map along a functor whose values have the property. -/
theorem liftNerve_eq {D : Type (u + 1)} [Category.{u} D] {a : T ⟶ nerve D} {F : D ⥤ C}
    (hF : ∀ d, P (F.obj d)) {c : T ⟶ nerve C} (hc : c = a ≫ nerveMap F)
    (h : ∀ d (x : T.obj d) i, P ((c.app d x : ComposableArrows C _).obj i)) :
    liftNerve P c h = a ≫ nerveMap (P.lift F hF) := by
  subst hc
  rfl

/-- A functor on the objects with the property, after the lift of a map along a functor. -/
theorem liftNerve_comp_nerveMap {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E]
    {a : T ⟶ nerve D} {F : D ⥤ C} {F' : D ⥤ E} {R : P.FullSubcategory ⥤ E} {c : T ⟶ nerve C}
    (hc : c = a ≫ nerveMap F)
    (h : ∀ d (x : T.obj d) i, P ((c.app d x : ComposableArrows C _).obj i))
    (hR : ∀ {n : ℕ} (b : ComposableArrows D n) (hb : ∀ i, P ((b ⋙ F).obj i)),
      P.lift (b ⋙ F) hb ⋙ R = b ⋙ F') :
    liftNerve P c h ≫ nerveMap R = a ≫ nerveMap F' := by
  subst hc
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact hR (a.app d x) (h d x)

end Nerve

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  (W : RatioRoots χ χ') (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') {T : SSet.{u + 1}}

/-- At most one colour acts in the operations of a family of points. -/
def ActsByOneColour (z : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) : Prop :=
  ∀ d (x : T.obj d) i, ((((z ≫ globalOperations χ hχ).app d x :
    ComposableArrows HeckeOperation.{u} _)).obj i).src.points.index.card ≤ 1

variable {hχ} in
/-- The chains of such points have at most one colour and reduced algebras. -/
theorem ActsByOneColour.isOneColoured
    {z : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hz : ActsByOneColour hχ z) (d) (x : T.obj d) (i) :
    IsOneColoured hχ (((z ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ).app d x :
      ComposableArrows (HeckeChain χ hχ) _).obj i) := by
  have h₂ := congrArg (fun c : ComposableArrows (HeckeOperationWithAlgebra k) _ => c.obj i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
      ((z ≫ pullback.fst _ _).app d x))
  refine ⟨?_, ?_⟩
  · refine le_of_eq_of_le (congrArg (fun c => c.1.src.points.index.card) h₂).symm ?_
    exact hz d x i
  · have e := congrArg (fun c => c.2) h₂
    refine (congrArg (fun B : CommAlgCat.{u} k => IsReduced B) e).mp ?_
    exact (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

variable {hχ} in
theorem ActsByOneColour.comp {z : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hz : ActsByOneColour hχ z) {T' : SSet.{u + 1}} (a : T' ⟶ T) : ActsByOneColour hχ (a ≫ z) :=
  fun d x => hz d (a.app d x)

namespace RatioRoots

variable {hχ} {z : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
  (hz : ActsByOneColour hχ z)

theorem rescaledChains_base : (z ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom) ≫
    reducedHeckeChains = (liftNerve _ _ hz.isOneColoured ≫
      nerveMap (W.rescaleFunctor hχ hχ')) ≫ nerveMap (HeckeChain.toBase χ' hχ') := by
  have e : nerveMap (W.rescaleFunctor hχ hχ') ≫ nerveMap (HeckeChain.toBase χ' hχ') =
      nerveMap (IsOneColoured hχ).ι ≫ nerveMap (HeckeChain.toBase χ hχ) :=
    congrArg nerveMap (W.rescaleFunctor_toBase hχ hχ')
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (liftNerve _ _ _ ≫ ·) e)).symm
  simp only [Category.assoc]
  exact congrArg (fun t => z ≫ pullback.fst _ _ ≫ t) pullback.condition

/-- Points by which at most one colour acts for `χ` as points for `χ'`. -/
def rescalePoints : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ' hχ') :=
  pullback.lift
    (pullback.lift (z ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom)
      (liftNerve _ _ hz.isOneColoured ≫ nerveMap (W.rescaleFunctor hχ hχ'))
      (W.rescaledChains_base hχ' hz))
    (z ≫ pullback.snd _ _) (by
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      simp only [Category.assoc]
      exact congrArg (z ≫ ·) pullback.condition)

theorem rescalePoints_hom : W.rescalePoints hχ' hz ≫ pullback.fst _ _ ≫
    (globalAutomorphicPoints χ' hχ').hom = z ≫ pullback.fst _ _ ≫
      (globalAutomorphicPoints χ hχ).hom :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)

theorem rescalePoints_toChains : W.rescalePoints hχ' hz ≫ pullback.fst _ _ ≫
    globalAutomorphicPoints.toChains χ' hχ' =
      liftNerve _ _ hz.isOneColoured ≫ nerveMap (W.rescaleFunctor hχ hχ') :=
  (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)

theorem rescalePoints_snd : W.rescalePoints hχ' hz ≫ pullback.snd _ _ = z ≫ pullback.snd _ _ :=
  pullback.lift_snd _ _ _

theorem rescalePoints_operations :
    W.rescalePoints hχ' hz ≫ globalOperations χ' hχ' = z ≫ globalOperations χ hχ := by
  have h := congrArg (· ≫ CartesianMonoidalCategory.fst _ _) (W.rescalePoints_hom hχ' hz)
  simpa only [Category.assoc] using h

theorem actsByOneColour_rescalePoints : ActsByOneColour hχ' (W.rescalePoints hχ' hz) := by
  intro d x i
  refine le_of_eq_of_le ?_ (hz d x i)
  exact congrArg (fun c : T ⟶ nerve HeckeOperation.{u} =>
    ((c.app d x : ComposableArrows HeckeOperation.{u} _).obj i).src.points.index.card)
    (W.rescalePoints_operations hχ' hz)

/-- Points for `χ'` are determined by their algebras, operations and chains. -/
theorem points_ext {z z' : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (h₁ : z ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom =
      z' ≫ pullback.fst _ _ ≫ (globalAutomorphicPoints χ hχ).hom)
    (h₂ : z ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
      z' ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ)
    (h₃ : z ≫ pullback.snd _ _ = z' ≫ pullback.snd _ _) : z = z' :=
  pullback.hom_ext (pullback.hom_ext ((Category.assoc _ _ _).trans (h₁.trans
    (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans (h₂.trans
      (Category.assoc _ _ _).symm))) h₃

/-- Going to `χ'` and back changes nothing. -/
theorem symm_rescalePoints :
    W.symm.rescalePoints hχ (W.actsByOneColour_rescalePoints hχ' hz) = z := by
  refine points_ext ?_ ?_ ?_
  · rw [rescalePoints_hom, rescalePoints_hom]
  · rw [rescalePoints_toChains, liftNerve_eq _ (W.isOneColoured_rescaleFunctor hχ hχ')
      (W.rescalePoints_toChains hχ' hz), Category.assoc]
    exact congrArg (liftNerve _ _ hz.isOneColoured ≫ ·)
      (congrArg nerveMap (W.lift_rescaleFunctor hχ hχ'))
  · rw [rescalePoints_snd, rescalePoints_snd]

theorem rescalePoints_congr {z' : T ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (e : z = z') (hz : ActsByOneColour hχ z) (hz' : ActsByOneColour hχ z') :
    W.rescalePoints hχ' hz = W.rescalePoints hχ' hz' := by
  subst e
  rfl

/-- It commutes with changing the family of points. -/
theorem comp_rescalePoints {T' : SSet.{u + 1}} (a : T' ⟶ T) :
    a ≫ W.rescalePoints hχ' hz = W.rescalePoints hχ' (hz.comp a) := by
  refine points_ext ?_ ?_ ?_
  · rw [Category.assoc, rescalePoints_hom, rescalePoints_hom, Category.assoc]
  · rw [Category.assoc, rescalePoints_toChains, rescalePoints_toChains]
    rfl
  · rw [Category.assoc, rescalePoints_snd, rescalePoints_snd, Category.assoc]

variable {n m : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
  (hσ : ∀ i, (σ.obj i).points.index.card ≤ 1)

variable (hχ) in
include hσ in
/-- At most one colour acts in the parts of a chain of operators with at most one colour. -/
theorem actsByOneColour_parts : ActsByOneColour hχ
    (pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)) := by
  intro d x i
  refine le_of_eq_of_le ?_ (hσ ((((pullback.fst (nerveMap (SubOperation.toOperation σ))
    (globalOperations χ hχ)).app d x : ComposableArrows (SubOperation _ σ) _).obj i).first))
  exact (congrArg (fun c : _ ⟶ nerve HeckeOperation.{u} =>
    ((c.app d x : ComposableArrows HeckeOperation.{u} _).obj i).src.points.index.card)
    (pullback.condition (f := nerveMap (SubOperation.toOperation σ))
      (g := globalOperations χ hχ))).symm

variable (hχ) in
/-- The points over the parts of a chain of operators with at most one colour, for `χ` and for
`χ'`. -/
def rescaleParts : partPoints (globalOperations χ hχ) σ ⟶ partPoints (globalOperations χ' hχ') σ :=
  pullback.lift (pullback.fst _ _) (W.rescalePoints hχ' (actsByOneColour_parts hχ hσ)) (by
    rw [rescalePoints_operations]
    exact pullback.condition)

theorem rescaleParts_fst :
    W.rescaleParts hχ hχ' hσ ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem rescaleParts_snd : W.rescaleParts hχ hχ' hσ ≫ pullback.snd _ _ =
    W.rescalePoints hχ' (actsByOneColour_parts hχ hσ) :=
  pullback.lift_snd _ _ _

theorem rescaleParts_symm :
    W.rescaleParts hχ hχ' hσ ≫ W.symm.rescaleParts hχ' hχ hσ = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, rescaleParts_fst, rescaleParts_fst, Category.id_comp]
  · rw [Category.assoc, rescaleParts_snd, comp_rescalePoints, Category.id_comp]
    exact (W.symm.rescalePoints_congr hχ (W.rescaleParts_snd hχ' hσ) _ _).trans
      (W.symm_rescalePoints hχ' _)

theorem restrict_rescaleParts (τ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict (globalOperations χ hχ) σ τ ≫ W.rescaleParts hχ hχ' hσ =
      W.rescaleParts hχ hχ' (σ := σ.whiskerLeft τ.monotone.functor) (fun i => hσ (τ i)) ≫
        partPoints.restrict (globalOperations χ' hχ') σ τ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (W.rescaleParts_fst hχ' hσ)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (W.rescaleParts_fst hχ' _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (W.rescaleParts_snd hχ' hσ)).trans
      ((W.comp_rescalePoints hχ' _ _).trans (Eq.symm ?_)))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact (W.rescaleParts_snd hχ' _).trans
      (W.rescalePoints_congr hχ' (pullback.lift_snd _ _ _).symm _ _)

theorem rescaleParts_base : W.rescaleParts hχ hχ' hσ ≫ partPoints.base (globalOperations χ' hχ')
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ' hχ') (toAnimated k)) σ =
    partPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) σ := by
  refine (comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)
  · refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (W.rescaleParts_snd hχ' hσ)).trans ?_)
    exact W.rescalePoints_snd hχ' _
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (W.rescaleParts_fst hχ' hσ))

end RatioRoots

end SatakeTheory.CoarseFunctor
