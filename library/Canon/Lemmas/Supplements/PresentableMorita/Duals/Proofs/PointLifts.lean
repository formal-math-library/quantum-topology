import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RestrictedPoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RigidDiagrams

/-!
# The points of an algebra are the lifts of its diagram

## Main definitions and results

* `Supplements.IsMonoidalFibration.toLiftDiagram`: points as lifts.
* `Supplements.IsMonoidalFibration.isEquivalence_toLiftDiagram`
* `Supplements.IsMonoidalFibration.isRigid_restrictedPoints_iff`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat InfinityCat.Rectification

noncomputable section

namespace Supplements

/-- Maps to the fibres over equal vertices. -/
theorem isEquivalence_of_comp_fibre_ι {X Y S : SSet.{u}} {p : Y ⟶ S} {v v' : S _⦋0⦌} (e : v = v')
    {a : X ⟶ (fibre p v : SSet.{u})} {b : X ⟶ (fibre p v' : SSet.{u})}
    (h : a ≫ (fibre p v).ι = b ≫ (fibre p v').ι) (hb : IsEquivalence b) : IsEquivalence a := by
  subst e
  obtain rfl := (cancel_mono _).1 h
  exact hb

/-- Restriction of a family of lifts. -/
theorem comp_curryValue {C : SSet.{u}} {J : Type u} [Category.{0} J] {p : C ⟶ nerve J} {i j : J}
    (g : i ⟶ j) {A A' : SSet.{u}} (f : A ⟶ A') {s : A ⊗ nerve (Under i) ⟶ C}
    {s' : A' ⊗ nerve (Under j) ⟶ C} (hs : IsUnderSection p i s) (hs' : IsUnderSection p j s')
    (e : f ▷ _ ≫ s' = A ◁ nerveMap (Under.map g) ≫ s) :
    f ≫ curryValue s' hs' = curryValue s hs ≫ (straighten p).map g := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
  have e₁ : SSet.yonedaEquiv.symm (f.app m x) = SSet.yonedaEquiv.symm x ≫ f :=
    (SSet.yonedaEquiv_symm_comp x f).symm
  refine (congrArg (· ▷ _ ≫ s') e₁).trans ?_
  refine Eq.trans ?_ (whisker_exchange_assoc (SSet.yonedaEquiv.symm x) (nerveMap (Under.map g))
    s).symm
  rw [comp_whiskerRight, Category.assoc, e]

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {I : Fin n → SimplexCategory}

namespace IsMonoidalFibration

variable (h : IsMonoidalFibration q w) (hn : 1 ≤ n) (s : (composite q (1 : ℕ) I) _⦋0⦌)

/-- Structure maps keep the points. -/
theorem isCoCartesianEdge_valuesAlong {I' : Fin n → SimplexCategory} {L O : SSet.{u}}
    (i : L ⟶ h.lifted (1 : ℕ) I') (κ : O ⟶ NDelta.over.{u} I') (v : L _⦋0⦌) (e : O _⦋1⦌) :
    IsCoCartesianEdge w ((h.valuesAlong i κ).app _ (L.σ 0 v, e)) := by
  have := h.isCoCartesianEdge_algFamily (1 : ℕ) I' (𝟙 _)
    ((SSet.const (nerveEquiv.symm (Under.mk (𝟙 _)))).app _ e, κ.app _ e) (i.app _ v)
  refine (congrArg (fun t => IsCoCartesianEdge w
    ((algFamily (𝟙 (h.lifted (1 : ℕ) I'))).app _ (_, t))) ?_).mp this
  exact (SSet.σ_naturality_apply i 0 v).symm

/-- The values of the points are lifts of the diagram of the algebra. -/
theorem isUnderSection_pointFamily (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    IsUnderSection (pullback.snd w (algDiagram s)) A
      (pullback.lift (h.pointFamily hn s A) (snd _ _ ≫ nerveMap (Under.forget A))
        (h.pointFamily_comp hn s A)) := by
  refine ⟨pullback.lift_snd _ _ _, fun v e => ?_⟩
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback h.fibration
    (IsPullback.of_hasPullback w (algDiagram s)) _).1 ?_
  refine (congrArg (IsCoCartesianEdge w) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := w) (g := algDiagram s) (h.pointFamily hn s A)
      (snd _ _ ≫ nerveMap (Under.forget A)) (h.pointFamily_comp hn s A)) (op ⦋1⦌))
    ((((h.restrictedPoints hn s).obj A).σ 0 v, e) :
      ((h.restrictedPoints hn s).obj A ⊗ nerve (Under A) : SSet.{u}) _⦋1⦌))).mpr ?_
  exact h.isCoCartesianEdge_valuesAlong _ _ v e

/-- The values of points restrict to other shapes. -/
theorem pointFamily_naturality {A B : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : A ⟶ B) :
    (h.restrictedPoints hn s).map f ▷ _ ≫ h.pointFamily hn s B =
      _ ◁ nerveMap (Under.map f) ≫ h.pointFamily hn s A := by
  have e₁ : (h.restrictedPoints hn s).map f ≫ (h.restrictedPointsIncl hn s).app B =
      (h.restrictedPointsIncl hn s).app A ≫
        restrAlg (h.predStable_isLifted hn (1 : ℕ)) ((shapeDown n).map f.unop.left) :=
    (h.restrictedPointsIncl hn s).naturality f
  have e₂ : nerveMap (underShapes B) ≫ shapeMap ((shapeDown n).map f.unop.left) =
      nerveMap (Under.map f) ≫ nerveMap (underShapes A) := rfl
  have l {L L' O : SSet.{u}} {I' : Fin n → SimplexCategory} (a : L ⟶ L')
      (i : L' ⟶ h.lifted (1 : ℕ) I') (κ : O ⟶ NDelta.over.{u} I') :
      a ▷ O ≫ h.valuesAlong i κ = h.valuesAlong (a ≫ i) κ := by
    rw [valuesAlong, valuesAlong, comp_lift_assoc, comp_lift, SSet.comp_const,
      whiskerRight_snd_assoc, whiskerRight_fst_assoc]
  have r {L O O' : SSet.{u}} {I' : Fin n → SimplexCategory} (b : O ⟶ O')
      (i : L ⟶ h.lifted (1 : ℕ) I') (κ : O' ⟶ NDelta.over.{u} I') :
      L ◁ b ≫ h.valuesAlong i κ = h.valuesAlong i (b ≫ κ) := by
    rw [valuesAlong, valuesAlong, comp_lift_assoc, comp_lift, SSet.comp_const,
      whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]
  refine (l _ _ _).trans (Eq.trans ?_ (r _ _ _).symm)
  refine (congrArg (fun t => h.valuesAlong t (nerveMap (underShapes B))) e₁).trans ?_
  exact (h.valuesAlong_restrAlg hn _ _ _).trans (congrArg (h.valuesAlong _) e₂)

/-- The lifts restrict to other shapes. -/
theorem lift_pointFamily_naturality {A B : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : A ⟶ B) :
    (h.restrictedPoints hn s).map f ▷ _ ≫ pullback.lift (h.pointFamily hn s B)
        (snd _ _ ≫ nerveMap (Under.forget B)) (h.pointFamily_comp hn s B) =
      _ ◁ nerveMap (Under.map f) ≫ pullback.lift (h.pointFamily hn s A)
        (snd _ _ ≫ nerveMap (Under.forget A)) (h.pointFamily_comp hn s A) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact h.pointFamily_naturality hn s f
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      whiskerRight_snd_assoc, whiskerLeft_snd_assoc]
    rfl

/-- **Points of an algebra as lifts of its diagram.** -/
def toLiftDiagram : h.restrictedPoints hn s ⟶ liftDiagram w (algDiagram s) where
  app A := curryValue _ (h.isUnderSection_pointFamily hn s A)
  naturality A B f := comp_curryValue f ((h.restrictedPoints hn s).map f)
    (h.isUnderSection_pointFamily hn s A) (h.isUnderSection_pointFamily hn s B)
    (h.lift_pointFamily_naturality hn s f)

/-- A shape over another one, as a vertex. -/
def shapeVertex {I' : Fin n → SimplexCategory} (g : I' ⟶ I) : (NDelta.over.{u} I) _⦋0⦌ :=
  nerveEquiv.symm (op (Over.mk ((DeltaN.lift.{u} n).map g)))

omit h hn in
/-- The value of a map of two variables at a vertex. -/
theorem app_lift_const {K L : SSet.{u}} (v : K _⦋0⦌) (F : K ⊗ L ⟶ V) (x : L _⦋0⦌) :
    (lift (SSet.const v) (𝟙 L) ≫ F).app (op ⦋0⦌) x = F.app (op ⦋0⦌) (v, x) :=
  congrArg (fun t => F.app (op ⦋0⦌) (t, x)) (const_app_zero v x)

omit h hn in
/-- The value of a map of three variables at vertices. -/
theorem app_lift_lift_const {K L M : SSet.{u}} (v : K _⦋0⦌) (F : (K ⊗ L) ⊗ M ⟶ V) (x : L _⦋0⦌)
    (y : M _⦋0⦌) : (lift (lift (SSet.const v) (𝟙 L)) (SSet.const y) ≫ F).app (op ⦋0⦌) x =
      F.app (op ⦋0⦌) ((v, x), y) :=
  congrArg₂ (fun t t' => F.app (op ⦋0⦌) ((t, x), t')) (const_app_zero v x) (const_app_zero y x)

omit h hn in
/-- The value of the diagram of an algebra at a shape over its own. -/
theorem app_algDiagram_place {I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    (algDiagram s).app _ (shapeVertex g) =
      (pointAt (place (k := (1 : ℕ)) (𝟙 _) g) : composite q (1 : ℕ) I ⟶ V).app _ s := by
  have e₄ : place.{u} (k := (1 : ℕ)) (𝟙 _) g = (unitVertex, shapeVertex g) :=
    Prod.ext (congrArg (fun t => nerveEquiv.symm (Under.mk t)) (FinPtd.ofGamma.{u}.map_id _)) rfl
  rw [algDiagram, pointAt, app_lift_lift_const, app_lift_const, e₄]

omit h hn in
/-- The value of a restriction at the identities. -/
theorem pointAt_restrAlg {I' : Fin n → SimplexCategory} (g : I' ⟶ I)
    (st : PredStable (deltaPower.proj q n (1 : ℕ))
      (DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)))) :
    (pointAt (identityPlace (1 : ℕ) I') : composite q (1 : ℕ) I' ⟶ V).app _
      ((restrAlg st g).app _ s) =
        (pointAt (place (k := (1 : ℕ)) (𝟙 _) g) : composite q (1 : ℕ) I ⟶ V).app _ s := by
  rw [← restrAlg_comp_pointAt st g]
  exact (NatTrans.comp_app_apply _ _ _ _).symm

/-- The value of the diagram of an algebra is that of its restriction. -/
theorem app_algDiagram (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    (algDiagram s).app _ (nervePoint A) =
      (pointAt (identityPlace (1 : ℕ) ((shapeDown n).obj A.unop.left)) :
        composite q (1 : ℕ) ((shapeDown n).obj A.unop.left) ⟶ V).app _ (h.restrictions hn s A) :=
  (app_algDiagram_place s (shapeHom A)).trans (pointAt_restrAlg s (shapeHom A)
    ((exists_predStable_deltaPower h.base hn h.good).1 (1 : ℕ))).symm

/-- Evaluation of a family of lifts at the identity. -/
theorem toLiftDiagram_liftFibre (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    (h.toLiftDiagram hn s).app A ≫ liftFibre w (algDiagram s) A ≫ (fibre w _).ι =
      (h.restrictedPointsIncl hn s).app A ≫
        pointAt (identityPlace (1 : ℕ) ((shapeDown n).obj A.unop.left)) := by
  have e : liftFibre w (algDiagram s) A ≫ (fibre w _).ι = evalId _ A ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans (congrArg (evalPoint (pullback.snd w (algDiagram s)) A ≫ ·)
      (fibreIsoOfIsPullback_hom_ι (IsPullback.of_hasPullback w (algDiagram s)) (nervePoint A)))
  rw [e]
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_fst (f := w) (g := algDiagram s) (h.pointFamily hn s A)
      (snd _ _ ≫ nerveMap (Under.forget A)) (h.pointFamily_comp hn s A)) Δ)
    (((SSet.yonedaEquiv.symm x).app Δ (Rectification.genericSimplex Δ), idChain A Δ) :
      ((h.restrictedPoints hn s).obj A ⊗ nerve (Under A) : SSet.{u}).obj Δ)).trans ?_
  have hx : (SSet.yonedaEquiv.symm x).app Δ (Rectification.genericSimplex Δ) = x :=
    ((h.restrictedPoints hn s).obj A).map_id_apply Δ x
  rw [hx]
  rfl

/-- **These are all lifts.** -/
theorem isEquivalence_toLiftDiagram (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    IsEquivalence ((h.toLiftDiagram hn s).app A) := by
  let I' := (shapeDown n).obj A.unop.left
  let t : (composite q (1 : ℕ) I') _⦋0⦌ := h.restrictions hn s A
  let v := identityPlace.{u} (1 : ℕ) I'
  have := (h.isCoCartesianFibration_forgetAlg (1 : ℕ) I').1
  have := h.quasicategory_composite (1 : ℕ) I'
  have := quasicategory_fibre (h.forgetAlg (1 : ℕ) I') t
  have := h.fibration.1
  have := h.quasicategory_base
  have := quasicategory_fibre w ((pointAt v).app _ t)
  have hb : IsEquivalence (fibreMapOver (pointAt v) (pointAt v)
      (h.forgetAlg_comp_pointAt (1 : ℕ) I' v).symm t) :=
    isEquivalence_of_trivialFibration _ fun k => h.rlp_fibrePointAt
      (isStronglyInitial_identityPlace _ _) t _ (MorphismProperty.monomorphisms.infer_property _)
  refine (isEquivalence_liftFibre h.fibration (algDiagram s) A).of_comp_right
    (isEquivalence_of_comp_fibre_ι (h.app_algDiagram hn s A) ?_ hb)
  rw [Category.assoc, h.toLiftDiagram_liftFibre hn s A]
  rfl

/-- The points of the restrictions form infinity-categories. -/
theorem quasicategory_restrictedPoints (A : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    SSet.Quasicategory ((h.restrictedPoints hn s).obj A) :=
  (h.isEquivalence_toLiftDiagram hn s A).1

/-- The points of a line of restrictions have duals if the lifts of the diagram have. -/
theorem isRigid_restrictedPoints_iff (R : SimplexCategoryᵒᵖ ⥤ (Over (DeltaN.of.{u} I))ᵒᵖ) :
    IsRigid (R ⋙ h.restrictedPoints hn s) ↔ IsRigid (R ⋙ liftDiagram w (algDiagram s)) :=
  isRigid_iff (Functor.whiskerLeft R (h.toLiftDiagram hn s))
    (fun a => h.quasicategory_restrictedPoints hn s (R.obj a))
    (fun a => quasicategory_liftDiagram h.fibration _ (R.obj a))
    fun a => h.isEquivalence_toLiftDiagram hn s (R.obj a)

end IsMonoidalFibration

end Supplements

end
