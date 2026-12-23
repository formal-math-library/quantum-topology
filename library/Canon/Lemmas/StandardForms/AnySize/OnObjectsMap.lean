import Canon.HigherCat.LoopGamma
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.VertexPower
import Canon.StandardForms.AnySize.OnObjects

/-!
# Maps of full sub-(∞,2)-categories on families of objects

A map `f : Y ⟶ Y'` of 2-uple simplicial spaces and a map `σ` of the indices of two families of
objects that agree under `f` and `σ` induce a map of the full sub-(∞,2)-categories on the two
families.  It takes a labelled arrow to the image of the arrow with the images of the labels, and
it is a levelwise weak equivalence if `f` is one and `σ` is a bijection.

## Main definitions

* `StandardForms.AnySize.onObjects.map f σ h`: the induced map.

## Main results

* `StandardForms.AnySize.onObjects.map_labelledArrow`: labelled arrows.
* `StandardForms.AnySize.onObjects.isWeakEquivalence_map`: levelwise weak equivalences.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpaceMapOfEq)
open CobordismProgram (levelRelabel)

noncomputable section

namespace StandardForms.AnySize

variable {Y Y' : NUpleSimplicialSpace.{w} 2} (f : Y ⟶ Y') {ι κ : Type w} (σ : ι → κ)
  {a : ι → Y.Obj} {b : κ → Y'.Obj} (h : ∀ i, objMap f (a i) = b (σ i))

/-- A map of index types as a map of the discrete diagrams on them. -/
abbrev labelMap : NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type w)).obj ι) ⟶
    NUpleSimplicialSpace.const 1 ((SimplicialObject.const (Type w)).obj κ) :=
  (Functor.const _).map ((SimplicialObject.const (Type w)).map (↾σ))

include h in
/-- A map takes the points of a family to the points of the family of the images. -/
theorem labelPoints_comp :
    labelPoints Y a ≫ ((splitFirst 1).map f).app (op ⦋0⦌) = labelMap σ ≫ labelPoints Y' b := by
  refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun i => ?_))
  refine (NatTrans.naturality_apply (f.app _) _ _).trans (congrArg _ ?_)
  refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (a i))
    (f.naturality (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op)).trans ?_
  exact congrArg ((Y'.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)) (h i)

/-- A map commutes with the maps to the vertices. -/
theorem uncurry_vertexMaps_comp :
    Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj Y)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))) =
      Functor.uncurry.map ((splitFirst 1).map f) ≫
        Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj Y')) :=
  (Functor.uncurry.map_comp _ _).symm.trans ((congrArg Functor.uncurry.map
    ((vertexMaps 1).naturality ((splitFirst 1).map f)).symm).trans
      (Functor.uncurry.map_comp _ _))

include h in
/-- A map commutes with the powers of the points of the families. -/
theorem uncurry_labelPowers_comp :
    Functor.uncurry.map ((vertexPowers 1).map (labelPoints Y a)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))) =
      Functor.uncurry.map ((vertexPowers 1).map (labelMap σ)) ≫
        Functor.uncurry.map ((vertexPowers 1).map (labelPoints Y' b)) := by
  rw [← Functor.uncurry.map_comp, ← Functor.uncurry.map_comp, ← (vertexPowers 1).map_comp,
    ← (vertexPowers 1).map_comp, labelPoints_comp f σ h]

/-- The map of full sub-(∞,2)-categories induced by a map of 2-uple simplicial spaces and a map of
the indices of two families of objects. -/
def onObjects.map : onObjects Y a ⟶ onObjects Y' b :=
  Functor.whiskerRight (Functor.curry.map (hoPullbackFunctor.map
    (Functor.uncurry.map ((splitFirst 1).map f))
    (Functor.uncurry.map ((vertexPowers 1).map (labelMap σ)))
    (Functor.uncurry.map ((vertexPowers 1).map (((splitFirst 1).map f).app (op ⦋0⦌))))
    (uncurry_vertexMaps_comp f) (uncurry_labelPowers_comp f σ h))) _

/-- At every bidegree the induced map is one of homotopy fibre products. -/
theorem onObjects.map_app_app (i j : SimplexCategoryᵒᵖ) :
    ((onObjects.map f σ h).app i).app j =
      hoPullback.map
        (f := (((vertexMaps 1).app ((splitFirst 1).obj Y)).app i).app
          (op fun _ : Fin 1 => j.unop))
        (g := (((vertexPowers 1).map (labelPoints Y a)).app i).app (op fun _ : Fin 1 => j.unop))
        (f' := (((vertexMaps 1).app ((splitFirst 1).obj Y')).app i).app
          (op fun _ : Fin 1 => j.unop))
        (g' := (((vertexPowers 1).map (labelPoints Y' b)).app i).app (op fun _ : Fin 1 => j.unop))
        ((((splitFirst 1).map f).app i).app (op fun _ : Fin 1 => j.unop))
        ((vertexPower.obj i).map ((SimplicialObject.const (Type w)).map (↾σ)))
        ((vertexPower.obj i).map
          ((((splitFirst 1).map f).app (op ⦋0⦌)).app (op fun _ : Fin 1 => j.unop)))
        (NatTrans.congr_app (uncurry_vertexMaps_comp f) (i, op fun _ : Fin 1 => j.unop))
        (NatTrans.congr_app (uncurry_labelPowers_comp f σ h) (i, op fun _ : Fin 1 => j.unop)) :=
  rfl

/-! ### Labelled arrows -/

/-- Two ways around a square of maps of homotopy fibre products agree on points. -/
theorem hoPullback_map_map_apply {A B C A₁ B₁ C₁ A₂ B₂ C₂ A' B' C' : SSet.{w}}
    {f : A ⟶ C} {g : B ⟶ C} {f₁ : A₁ ⟶ C₁} {g₁ : B₁ ⟶ C₁} {f₂ : A₂ ⟶ C₂} {g₂ : B₂ ⟶ C₂}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    {α : A ⟶ A₁} {β : B ⟶ B₁} {γ : C ⟶ C₁} {hf : f ≫ γ = α ≫ f₁} {hg : g ≫ γ = β ≫ g₁}
    {α₁ : A₁ ⟶ A'} {β₁ : B₁ ⟶ B'} {γ₁ : C₁ ⟶ C'} {hf₁ : f₁ ≫ γ₁ = α₁ ≫ f'}
    {hg₁ : g₁ ≫ γ₁ = β₁ ≫ g'}
    {δ : A ⟶ A₂} {ε : B ⟶ B₂} {ζ : C ⟶ C₂} {hδ : f ≫ ζ = δ ≫ f₂} {hε : g ≫ ζ = ε ≫ g₂}
    {δ₁ : A₂ ⟶ A'} {ε₁ : B₂ ⟶ B'} {ζ₁ : C₂ ⟶ C'} {hδ₁ : f₂ ≫ ζ₁ = δ₁ ≫ f'}
    {hε₁ : g₂ ≫ ζ₁ = ε₁ ≫ g'} (hα : α ≫ α₁ = δ ≫ δ₁) (hβ : β ≫ β₁ = ε ≫ ε₁)
    (hγ : γ ≫ γ₁ = ζ ≫ ζ₁) (z : (hoPullback f g) _⦋0⦌) :
    (hoPullback.map α₁ β₁ γ₁ hf₁ hg₁).app (op ⦋0⦌) ((hoPullback.map α β γ hf hg).app (op ⦋0⦌) z) =
      (hoPullback.map δ₁ ε₁ ζ₁ hδ₁ hε₁).app (op ⦋0⦌)
        ((hoPullback.map δ ε ζ hδ hε).app (op ⦋0⦌) z) := by
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.map_comp,
    hoPullback.map_comp, hoPullback.map_congr _ _ hα hβ hγ]

/-- The image of an object of the truncation, as an object. -/
theorem objMap_ofTruncObj (z : ((truncation 1 1).obj Y).Obj) :
    objMap f (ofTruncObj Y z) = ofTruncObj Y' (objMap ((truncation 1 1).map f) z) :=
  congrArg (fun t => t.app (op ⦋0⦌) z) (f.naturality (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1))))

/-- The induced map takes a labelled arrow to its image, with the images of the labels. -/
theorem onObjects.map_labelledArrow {x : ι → ((truncation 1 1).obj Y).Obj}
    {y : κ → ((truncation 1 1).obj Y').Obj}
    (h : ∀ i, objMap ((truncation 1 1).map f) (x i) = y (σ i)) (i j : ι)
    (u : (((truncation 1 1).obj Y).homSpace (x i) (x j)).Obj) :
    (((onObjects.map f σ (a := fun i => ofTruncObj Y (x i)) (b := fun i => ofTruncObj Y' (y i))
        fun i => (objMap_ofTruncObj f (x i)).trans (congrArg _ (h i))).app (op ⦋1⦌)).app
          (op ⦋0⦌)).app (op ⦋0⦌) (labelledArrow Y x i j u) =
      labelledArrow Y' y (σ i) (σ j)
        (objMap (homSpaceMapOfEq ((truncation 1 1).map f) (h i) (h j)) u) := by
  unfold labelledArrow
  rw [onObjects.map_app_app]
  refine hoPullback_map_map_apply
    (hδ := NatTrans.congr_app (show _ ≫ (_ ⊗ₘ _) = (NUpleSimplicialSpace.curryMap
      ((truncation 1 1).map f)).app (op ⦋1⦌) ≫ _ by ext : 1 <;> simp) (op (zeroIndex 0)))
    (hε := NatTrans.congr_app (show _ ≫ (_ ⊗ₘ _) = 𝟙 _ ≫ _ by
      rw [← h i, ← h j]; ext : 1 <;> simp [NUpleSimplicialSpace.objPoint_comp_curryMap])
        (op (zeroIndex 0))) ?_ ?_ ?_ u
  · exact f.naturality (levelRelabel ⦋1⦌).op
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_)
    revert v
    exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_)
    have h := fun z => congrArg (fun t => (ConcreteCategory.hom (t.app d)) z)
      (f.naturality (levelRelabel ⦋0⦌).op)
    revert v
    exact Fin.forall_fin_two.2 ⟨h q.1, h q.2⟩

/-- An adjoint pair of labelled arrows goes to an adjoint pair of labelled arrows. -/
theorem isAdjointPair_labelledArrow_map {x : ι → ((truncation 1 1).obj Y).Obj}
    {y : κ → ((truncation 1 1).obj Y').Obj}
    (h : ∀ i, objMap ((truncation 1 1).map f) (x i) = y (σ i)) {i j : ι}
    {l : (((truncation 1 1).obj Y).homSpace (x i) (x j)).Obj}
    {r : (((truncation 1 1).obj Y).homSpace (x j) (x i)).Obj}
    (H : AdmitsAdjoints.IsAdjointPair (onObjects Y fun i => ofTruncObj Y (x i))
      (labelledArrow Y x i j l) (labelledArrow Y x j i r)) :
    AdmitsAdjoints.IsAdjointPair (onObjects Y' fun i => ofTruncObj Y' (y i))
      (labelledArrow Y' y (σ i) (σ j)
        (objMap (homSpaceMapOfEq ((truncation 1 1).map f) (h i) (h j)) l))
      (labelledArrow Y' y (σ j) (σ i)
        (objMap (homSpaceMapOfEq ((truncation 1 1).map f) (h j) (h i)) r)) :=
  (congrArg₂ (AdmitsAdjoints.IsAdjointPair _) (onObjects.map_labelledArrow f σ h i j l)
    (onObjects.map_labelledArrow f σ h j i r)).mp (CobordismLow.DualLink.isAdjointPair_map _ H)

/-! ### Weak equivalences -/

variable (kY : ∀ M, SSet.KanComplex (Y.obj M))

include kY

/-- The levels of the full sub-(∞,2)-category on a family of objects are Kan complexes if those of
the 2-uple simplicial space are. -/
theorem kanComplex_onObjects (a : ι → Y.Obj) (i j : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((onObjects Y a).obj i).obj j) :=
  have := discrete_kanComplex ι
  have := kY (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  @kanComplex_hoPullback _ _ _ _ _ (kY (op ((consFunctor 1).obj (i.unop, fun _ => j.unop))))
    (kanComplex_vertexPower i ((SimplicialObject.const (Type w)).obj ι))
    (kanComplex_vertexPower i (Y.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))

/-- A levelwise weak equivalence and a bijection of the indices induce a levelwise weak equivalence
of full sub-(∞,2)-categories. -/
theorem onObjects.isWeakEquivalence_map (kY' : ∀ M, SSet.KanComplex (Y'.obj M))
    (hf : ∀ M, IsWeakEquivalence (f.app M)) (hσ : Function.Bijective σ) (i j : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((onObjects.map f σ h).app i).app j) := by
  have := discrete_kanComplex ι
  have := discrete_kanComplex κ
  have := kY (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  have := kY' (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))
  have : IsIso (↾σ : ι ⟶ κ) := (isIso_iff_bijective _).2 hσ
  exact @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    (hf (op ((consFunctor 1).obj (i.unop, fun _ => j.unop))))
    (isWeakEquivalence_of_isIso
      ((vertexPower.obj i).map ((SimplicialObject.const (Type w)).map (↾σ))))
    ((hf (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))).vertexPower_map i)
    (NatTrans.congr_app (uncurry_vertexMaps_comp f) (i, op fun _ : Fin 1 => j.unop))
    (NatTrans.congr_app (uncurry_labelPowers_comp f σ h) (i, op fun _ : Fin 1 => j.unop))
    (kY (op ((consFunctor 1).obj (i.unop, fun _ => j.unop))))
    (kanComplex_vertexPower i ((SimplicialObject.const (Type w)).obj ι))
    (kanComplex_vertexPower i (Y.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))
    (kY' (op ((consFunctor 1).obj (i.unop, fun _ => j.unop))))
    (kanComplex_vertexPower i ((SimplicialObject.const (Type w)).obj κ))
    (kanComplex_vertexPower i (Y'.obj (op ((consFunctor 1).obj (⦋0⦌, fun _ => j.unop)))))

end StandardForms.AnySize
