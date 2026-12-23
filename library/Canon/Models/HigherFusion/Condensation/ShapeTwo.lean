import Canon.Lemmas.HigherFusion.Condensation.EdgeData
import Canon.Lemmas.HigherFusion.Condensation.LoopRule
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve

/-!
# A map out of the presentation of the walking 2-condensation

The presentation of the walking 2-condensation maps to the functions on edges in which loops
through the big object are big, `X` going to the big object and `Y` to the small one.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- The function on edges with the value `big` on the long edge and at the middle vertex and
`small` elsewhere. -/
def longEdgeBig : ((edgeData (nerve WalkingRetract.{u})).obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ :=
  fun g : ⦋1⦌ ⟶ ⦋2⦌ => show ComposableArrows WalkingRetract.{u} 0 from
    ComposableArrows.mk₀
      (if g = SimplexCategory.δ (1 : Fin 3) ∨ g = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 then .big
        else .small)

/-- The function on edges with the value `small`. -/
def smallPoint : (edgeData (nerve WalkingRetract.{u})).Obj :=
  fun _ => show ComposableArrows WalkingRetract.{u} 0 from ComposableArrows.mk₀ .small

/-- The function on edges with the value `big`. -/
def bigPoint : (edgeData (nerve WalkingRetract.{u})).Obj :=
  fun _ => show ComposableArrows WalkingRetract.{u} 0 from ComposableArrows.mk₀ .big

/-- The arrows of a suspension, sent to the walking retract. -/
noncomputable def shapeArrows : (suspension.obj (condensationPresentationData.{u} 1).1).curry _⦋1⦌ ⟶
    discreteSpace.obj (nerve WalkingRetract.{u}) :=
  suspensionRetract _ (condensationPresentationY 1) ≫ toWalkingRetract

/-- The value at an edge of the map given on arrows, at a suspended point. -/
theorem toEdgeData_suspendedPoint (p : (condensationPresentationData.{u} 1).1.Obj) (g : ⦋1⦌ ⟶ ⦋1⦌) :
    ((toEdgeData shapeArrows.{u}).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) g =
      if g = 𝟙 ⦋1⦌ then objMap toWalkingRetract p else nerveEquiv.symm WalkingRetract.small := by
  by_cases h : g = 𝟙 ⦋1⦌
  · subst h
    refine Eq.trans ?_ (if_pos rfl).symm
    refine congrArg ((toWalkingRetract.app _).app (op ⦋0⦌)) ?_
    change Option.getD (if IsConstantMap (𝟙 ⦋1⦌ ≫ 𝟙 ⦋1⦌) then none
      else some (((condensationPresentationData.{u} 1).1.map (𝟙 (zeroIndex 1)).op).app (op ⦋0⦌) p))
      (((condensationPresentationData.{u} 1).1.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (((condensationPresentationData.{u} 1).1.map (toZero (zeroIndex 1)).op).app (op ⦋0⦌)
          (condensationPresentationY 1))) = p
    rw [if_neg (by rw [Category.id_comp]; exact not_isConstantMap_id), op_id,
      (condensationPresentationData.{u} 1).1.map_id]
    rfl
  · refine Eq.trans ?_ (if_neg h).symm
    have hc : IsConstantMap g := by
      by_contra hc
      exact h (eq_id_of_not_isConstantMap hc)
    have e : ((suspension.obj _).map (edgeHom (K := firstIndex 1 ⦋1⦌) g).op).app (op ⦋0⦌)
        (suspendedPoint p) = ⟨(⟨g⟩, none), iff_of_true rfl hc⟩ :=
      (SuspensionSimplex.ext_of_isConstantMap (q := _) (Category.comp_id g).symm hc).symm
    refine (congrArg (fun t => (shapeArrows.app _).app (op ⦋0⦌) t) e).trans ?_
    refine Eq.trans (congrArg ((toWalkingRetract.app _).app (op ⦋0⦌)) ?_) objMap_toWalkingRetract_Y
    change ((condensationPresentationData.{u} 1).1.obj _).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (((condensationPresentationData.{u} 1).1.map (toZero (zeroIndex 1)).op).app (op ⦋0⦌)
        (condensationPresentationY 1)) = condensationPresentationY 1
    rw [hom_zeroIndex_ext (toZero (zeroIndex 1)) (𝟙 _), op_id,
      (condensationPresentationData.{u} 1).1.map_id, SimplexCategory.const_eq_id, op_id,
      ((condensationPresentationData.{u} 1).1.obj _).map_id]
    rfl

/-- The arrows of a suspension have small values at degenerate edges. -/
theorem obj_shapeArrows_const {K : Fin 2 → SimplexCategory} {L : SimplexCategoryᵒᵖ}
    (x : ((suspension.obj (condensationPresentationData.{u} 1).1).obj (op K)).obj L)
    (v : Fin ((K 0).len + 1)) (t : Fin ((K 1).len + 1)) :
    (show ComposableArrows WalkingRetract.{u} _ from
      ((toEdgeData shapeArrows.{u}).app (op K)).app L x
        (SimplexCategory.const ⦋1⦌ (K 0) v)).obj t = .small := by
  let P := (condensationPresentationData.{u} 1).1
  let y : SuspensionSimplex P ((consFunctor 1).obj (⦋1⦌, restIndex K)) L :=
    ((suspension.obj P).map (edgeHom (SimplexCategory.const ⦋1⦌ (K 0) v)).op).app L x
  have hy : y.1.2 = none := y.2.2 rfl
  change (show ComposableArrows WalkingRetract.{u} _ from
    (toWalkingRetract.app (op (restIndex K))).app L (Option.getD y.1.2
      ((SSet.const (X := ((suspension.obj P).curry _⦋1⦌).obj (op (restIndex K)))
        ((P.map (toZero (restIndex K)).op).app (op ⦋0⦌) (condensationPresentationY 1))).app L
            y))).obj t =
      _
  rw [hy]
  have h₁ := NatTrans.naturality_apply (toWalkingRetract.{u}.app (op (restIndex K)))
    (SimplexCategory.const L.unop ⦋0⦌ 0).op
    ((P.map (toZero (restIndex K)).op).app (op ⦋0⦌) (condensationPresentationY.{u} 1))
  have h₂ := congrArg (fun m => m.app (op ⦋0⦌) (condensationPresentationY.{u} 1))
    (toWalkingRetract.{u}.naturality (toZero (restIndex K)).op)
  have h₃ := congrArg (fun s : ComposableArrows WalkingRetract.{u} 0 => s.obj 0)
    objMap_toWalkingRetract_Y.{u}
  exact (congrArg (fun s : ComposableArrows WalkingRetract.{u} _ => s.obj t) (h₁.trans h₂)).trans h₃

/-- The presentation of the walking 2-condensation maps to the functions on edges with loops
through the big object big, `X` going to `big` and `Y` to `small`. -/
theorem exists_shape_two_map :
    ∃ φ : condensationPresentation.{u} 2 ⟶ loopRule.{u},
      objMap (φ ≫ loopRuleι) (condensationPresentationX 2) =
        (fun _ => ComposableArrows.mk₀ WalkingRetract.big) ∧
      objMap (φ ≫ loopRuleι) (condensationPresentationY 2) =
        fun _ => ComposableArrows.mk₀ WalkingRetract.small := by
  have hv : ∀ v : Fin 3,
      ((edgeData (nerve WalkingRetract.{u})).map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌)
        longEdgeBig = if v = 1 then bigPoint else smallPoint := by
    intro v
    funext g
    have key : (g : ⦋1⦌ ⟶ ⦋0⦌) ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v =
        SimplexCategory.const ⦋1⦌ ⦋2⦌ v :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    split_ifs with h
    · subst h
      refine ComposableArrows.ext₀ ?_
      change (if g ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.δ (1 : Fin 3) ∨
        g ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1
        then WalkingRetract.big else WalkingRetract.small) = WalkingRetract.big
      exact if_pos (Or.inr key)
    · refine ComposableArrows.ext₀ ?_
      change (if g ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v = SimplexCategory.δ (1 : Fin 3) ∨
        g ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ v = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1
        then WalkingRetract.big else WalkingRetract.small) = WalkingRetract.small
      refine if_neg ?_
      rintro (h' | h')
      · have h₀ := congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 0) h'
        have h₁ := congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 1) h'
        exact absurd (h₀.symm.trans h₁) (by decide)
      · exact h (congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 0) (key.symm.trans h'))
  have mem₂ : longEdgeBig.{u} ∈ loopRulePresheaf.{u}.obj (op (firstIndex 1 ⦋2⦌)) := by
    intro T t h₀ h₁ h₂
    change ⦋2⦌ ⟶ ⦋2⦌ at T
    have val : ∀ w : Fin 3,
        ((if T.toOrderHom w = 1 then WalkingRetract.big else WalkingRetract.small) :
          WalkingRetract.{u}) =
          (show ComposableArrows WalkingRetract.{u} _ from
            longEdgeBig (SimplexCategory.const ⦋1⦌ ⦋2⦌ w ≫ T)).obj t := by
      intro w
      change _ = if SimplexCategory.const ⦋1⦌ ⦋2⦌ w ≫ T = SimplexCategory.δ (1 : Fin 3) ∨
        SimplexCategory.const ⦋1⦌ ⦋2⦌ w ≫ T = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1 then _ else _
      by_cases hw : T.toOrderHom w = 1
      · rw [if_pos hw, if_pos (Or.inr ((SimplexCategory.const_comp _ _ _).trans
          (congrArg (SimplexCategory.const ⦋1⦌ ⦋2⦌) hw)))]
      · rw [if_neg hw, if_neg]
        rintro (h' | h')
        · have e₀ := congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 0) h'
          have e₁ := congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 1) h'
          exact absurd (e₀.symm.trans e₁) (by decide)
        · exact hw (congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 0) h')
    have k₀ : T.toOrderHom 0 ≠ 1 := fun h => by
      have := (val 0).trans h₀
      rw [if_pos h] at this
      exact WalkingRetract.noConfusion this
    have k₁ : T.toOrderHom 1 = 1 := by
      by_contra h
      have := (val 1).trans h₁
      rw [if_neg h] at this
      exact WalkingRetract.noConfusion this
    have k₂ : T.toOrderHom 2 ≠ 1 := fun h => by
      have := (val 2).trans h₂
      rw [if_pos h] at this
      exact WalkingRetract.noConfusion this
    have m₀ := T.toOrderHom.monotone (show (0 : Fin 3) ≤ 1 by decide)
    have m₂ := T.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
    rw [k₁] at m₀ m₂
    have key : ∀ a c : Fin 3, a ≤ 1 → a ≠ 1 → 1 ≤ c → c ≠ 1 → a = 0 ∧ c = 2 := by decide
    obtain ⟨e₀, e₂⟩ := key _ _ m₀ k₀ m₂ k₂
    change (if SimplexCategory.δ (1 : Fin 3) ≫ T = SimplexCategory.δ (1 : Fin 3) ∨
      SimplexCategory.δ (1 : Fin 3) ≫ T = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1
      then WalkingRetract.big else WalkingRetract.small) = WalkingRetract.big
    refine if_pos (Or.inl ?_)
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext w
    fin_cases w
    · exact e₀
    · exact e₂
  let σ₂ : (loopRule.{u}.obj (op (firstIndex 1 ⦋2⦌))) _⦋0⦌ := ⟨longEdgeBig, mem₂⟩
  let small₀ : loopRule.{u}.Obj := ⟨smallPoint, fun T t _ h₁ _ => WalkingRetract.noConfusion h₁⟩
  let L : loopTriangle.{u} 1 ⟶ loopRule.{u} :=
    pushout.desc (representable.desc σ₂) (representable.desc small₀) (by
      refine coprod.hom_ext ?_ ?_ <;>
        simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
        rw [representableMap_desc] <;>
        refine congrArg representable.desc (Subtype.ext ((hv _).trans (if_neg ?_))) <;> decide)
  let Rr : suspension.obj (condensationPresentationData.{u} 1).1 ⟶ loopRule.{u} :=
    { app := fun K =>
        { app := fun L => ↾fun x => ⟨((toEdgeData shapeArrows.{u}).app K).app L x,
            fun T t _ h₁ _ => by
              have h := obj_shapeArrows_const (K := K.unop) x (T.toOrderHom 1) t
              exact absurd (h₁.symm.trans (Eq.trans (by
                rw [SimplexCategory.const_comp]) h)) (fun e => WalkingRetract.noConfusion e)⟩
          naturality := fun L L' θ => by
            refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
            exact NatTrans.naturality_apply ((toEdgeData shapeArrows.{u}).app K) θ x }
      naturality := fun K K' f => by
        ext L x
        exact Subtype.ext (congrArg (fun m => m.app L x)
          ((toEdgeData shapeArrows.{u}).naturality f)) }
  have hx : ∀ q : representable.{u} (zeroIndex 1) ⟶ (condensationPresentationData.{u} 1).1,
      (generatorValue (suspendedArrow q ≫ Rr)).1 = fun g : ⦋1⦌ ⟶ ⦋1⦌ =>
        if g = 𝟙 ⦋1⦌ then objMap toWalkingRetract (generatorValue q)
          else nerveEquiv.symm WalkingRetract.small := by
    intro q
    refine (congrArg (fun z => ((Rr.app _).app (op ⦋0⦌) z).1) (generatorValue_desc _)).trans ?_
    exact funext fun g => toEdgeData_suspendedPoint _ g
  have e₁ : generatorValue (representableMap (firstHom 1 (SimplexCategory.δ (1 : Fin 3))) ≫
      pushout.inl _ _ ≫ L) =
      generatorValue (suspendedArrow (condensationPresentationData.{u} 1).2.1 ≫ Rr) := by
    refine Subtype.ext (Eq.trans ?_ (hx _).symm)
    rw [pushout.inl_desc, generatorValue_representableMap_comp, generatorValue_desc]
    funext g
    by_cases h : (g : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 ⦋1⦌
    · subst h
      refine Eq.trans ?_ (if_pos rfl).symm
      refine Eq.trans ?_ objMap_toWalkingRetract_X.symm
      refine ComposableArrows.ext₀ ?_
      change (if 𝟙 ⦋1⦌ ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.δ (1 : Fin 3) ∨
        𝟙 ⦋1⦌ ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1
        then WalkingRetract.big else WalkingRetract.small) = WalkingRetract.big
      exact if_pos (Or.inl (Category.id_comp _))
    · refine Eq.trans ?_ (if_neg h).symm
      refine ComposableArrows.ext₀ ?_
      change (if g ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.δ (1 : Fin 3) ∨
        g ≫ SimplexCategory.δ (1 : Fin 3) = SimplexCategory.const ⦋1⦌ ⦋2⦌ 1
        then WalkingRetract.big else WalkingRetract.small) = WalkingRetract.small
      refine if_neg ?_
      rintro (h' | h')
      · exact h ((cancel_mono (SimplexCategory.δ (1 : Fin 3))).1
          (h'.trans (Category.id_comp _).symm))
      · have e := congrArg (fun s : ⦋1⦌ ⟶ ⦋2⦌ => s.toOrderHom 0) h'
        exact Fin.succAbove_ne (1 : Fin 3) _ e
  have e₂ : generatorValue (representableMap (toZero (firstIndex 1 ⦋1⦌)) ≫ loopTriangleY 1 ≫ L) =
      generatorValue (suspendedArrow (condensationPresentationData.{u} 1).2.2 ≫ Rr) := by
    refine Subtype.ext (Eq.trans ?_ (hx _).symm)
    rw [loopTriangleY, pushout.inr_desc, generatorValue_representableMap_comp,
      generatorValue_desc]
    funext g
    by_cases h : (g : ⦋1⦌ ⟶ ⦋1⦌) = 𝟙 ⦋1⦌
    · exact Eq.trans (Eq.trans (ComposableArrows.ext₀ rfl) objMap_toWalkingRetract_Y.symm)
        (if_pos h).symm
    · exact Eq.trans (ComposableArrows.ext₀ rfl) (if_neg h).symm
  refine ⟨pushout.desc L Rr ?_, ?_, ?_⟩
  · refine pushout.hom_ext ?_ ?_ <;>
      simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
        Category.assoc]
    exacts [representable_hom_ext e₁, representable_hom_ext e₂]
  · change (generatorValue ((loopTriangleX 1 ≫ pushout.inl _ _) ≫ pushout.desc L Rr _)).1 = bigPoint
    erw [Category.assoc, pushout.inl_desc, loopTriangleX, Category.assoc, pushout.inl_desc,
      representableMap_desc, generatorValue_desc]
    exact (hv 1).trans (if_pos rfl)
  · change (generatorValue ((loopTriangleY 1 ≫ pushout.inl _ _) ≫ pushout.desc L Rr _)).1 =
      smallPoint
    erw [Category.assoc, pushout.inl_desc, loopTriangleY, pushout.inr_desc, generatorValue_desc]

end HigherFusion
