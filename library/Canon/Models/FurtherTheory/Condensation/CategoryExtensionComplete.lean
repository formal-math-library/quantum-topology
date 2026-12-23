import Canon.Lemmas.FurtherTheory.Condensation.ExtensionModulo
import Canon.Lemmas.HigherCat.EdgeClass
import Canon.Lemmas.HigherFusion.Condensation.MonadExtension
import Canon.Models.FurtherTheory.Condensation.FirstDirectionRows

/-!
# Categories with identity 2-arrows in which idempotents split

A category in which every isomorphism is an identity, seen as a 2-category with identity 2-arrows,
is condensation complete as soon as idempotents split in it.  Over a model of the walking
2-condensation, a map on the monad part gives a functor on the arrows between copies of `X` that
does not see the 2-arrows, and every object is a retract of `X` up to a 2-arrow.

## Main results

* `FurtherTheory.Condensation.isCondensationComplete_extension_nerve`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

namespace FurtherTheory.Condensation

section Values

variable {C : Type u} [Category.{u} C] {X Y : NUpleSimplicialSpace.{u} 1}
  {F : hoCat Y ⥤ C} {β : Y ⟶ discreteSpace.obj (nerve C)}

/-- The end `k` of an arrow is the degenerate image of its vertex `k`. -/
theorem map_firstHom_const_eq (e : (X.obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌) (k : Fin 2) :
    (X.map (firstHom 0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)).op).app (op ⦋0⦌) e =
      X.objZero ((X.map (firstVertex 0 (a := ⦋1⦌) k).op).app (op ⦋0⦌) e) := by
  rw [firstHom_const_eq, op_comp, X.map_comp]
  rfl

/-- Maps into a nerve with the same values at the arrows are equal. -/
theorem natTrans_eq_of_arrow_values {γ γ' : X ⟶ discreteSpace.obj (nerve C)}
    (h : ∀ e : (X.obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌,
      (γ.app _).app (op ⦋0⦌) e = (γ'.app _).app (op ⦋0⦌) e) : γ = γ' := by
  refine natTrans_eq_of_edges (fun x => ?_) h
  have e : ∀ δ : X ⟶ discreteSpace.obj (nerve C), objMap δ x =
      ((discreteSpace.obj (nerve C)).map (firstVertex 0 (a := ⦋1⦌) 0).op).app (op ⦋0⦌)
        ((δ.app _).app (op ⦋0⦌) ((X.map (toZero (firstIndex 0 ⦋1⦌)).op).app (op ⦋0⦌) x)) := by
    intro δ
    refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌)
      ((X.map (toZero (firstIndex 0 ⦋1⦌)).op).app (op ⦋0⦌) x))
      (δ.naturality (firstVertex 0 (a := ⦋1⦌) 0).op))
    change objMap δ x = (δ.app _).app (op ⦋0⦌) ((X.map _).app _ ((X.map _).app _ x))
    rw [← NatTrans.comp_app_apply (X.map (toZero (firstIndex 0 ⦋1⦌)).op)
      (X.map (firstVertex 0 (a := ⦋1⦌) 0).op), ← X.map_comp, ← op_comp,
      firstVertex_comp_toZero, op_id, X.map_id]
    rfl
  rw [e, e, h]

variable (hβ : ∀ (x y : Y.Obj) (e : (Y.zeroSlice _⦋1⦌) _⦋0⦌)
  (hs : edgeSource Y.zeroSlice e = Y.objZero x) (ht : edgeTarget Y.zeroSlice e = Y.objZero y),
  (β.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) e =
    ComposableArrows.mk₁ (F.map (hoCat.homOfEdge e hs ht)))

include hβ

/-- The value at an arrow of a composite with a map given by a functor. -/
theorem app_comp_eq_mk₁ (f : X ⟶ Y) (e : (X.obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌) :
    ((f ≫ β).app _).app (op ⦋0⦌) e = (ComposableArrows.mk₁ ((hoCat.map f ⋙ F).map
      (hoCat.homOfEdge e (map_firstHom_const_eq e 0) (map_firstHom_const_eq e 1))) :
        ComposableArrows C 1) := by
  obtain ⟨hs', ht', hm⟩ := exists_map_homOfEdge_eq f (x := (X.map _).app _ e)
    (y := (X.map _).app _ e) e (map_firstHom_const_eq e 0) (map_firstHom_const_eq e 1)
  exact (hβ _ _ _ hs' ht').trans (congrArg (fun w => ComposableArrows.mk₁ (F.map w)) hm.symm)

/-- A composite with the map given by a functor is the map with the composite functor. -/
theorem comp_eq_of_functor_eq (f : X ⟶ Y) {γ : X ⟶ discreteSpace.obj (nerve C)}
    (h : hoCat.map f ⋙ F = hoCat.map γ ⋙ hoCat.ofNerve C) : f ≫ β = γ :=
  natTrans_eq_of_arrow_values fun e => by
    rw [app_comp_eq_mk₁ hβ f e,
      app_eq_mk₁_map_homOfEdge γ e (map_firstHom_const_eq e 0) (map_firstHom_const_eq e 1)]
    exact congrArg (fun G : hoCat X ⥤ C => ComposableArrows.mk₁ (G.map
      (hoCat.homOfEdge e (map_firstHom_const_eq e 0) (map_firstHom_const_eq e 1)))) h

/-- Two composites with the map given by a functor are equal when the composite functors are. -/
theorem comp_eq_comp_of_functor_eq (f f' : X ⟶ Y)
    (h : hoCat.map f ⋙ F = hoCat.map f' ⋙ F) : f ≫ β = f' ≫ β :=
  natTrans_eq_of_arrow_values fun e => by
    rw [app_comp_eq_mk₁ hβ f e, app_comp_eq_mk₁ hβ f' e]
    exact congrArg (fun G : hoCat X ⥤ C => ComposableArrows.mk₁ (G.map
      (hoCat.homOfEdge e (map_firstHom_const_eq e 0) (map_firstHom_const_eq e 1)))) h

end Values

variable {R : NUpleSimplicialSpace.{u} 2}

/-- A composite of structure maps through the objects is the degenerate image. -/
theorem map_map_obj {K L : Fin 2 → SimplexCategory} (f : K ⟶ L) (g : L ⟶ zeroIndex 2)
    (x : R.Obj) : (R.map f.op).app (op ⦋0⦌) ((R.map g.op).app (op ⦋0⦌) x) =
      (R.map (toZero K).op).app (op ⦋0⦌) x := by
  rw [← NatTrans.comp_app_apply, ← R.map_comp, ← op_comp, hom_zeroIndex_ext (f ≫ g) (toZero K)]

/-- The degenerate image of an object in the row at `b`. -/
noncomputable def rowPoint (b : Fin 1 → SimplexCategory) (x : R.Obj) : (row R b).Obj :=
  (R.map (toZero ((consFunctor 1).obj (⦋0⦌, b))).op).app (op ⦋0⦌) x

/-- The maps of rows preserve the degenerate images. -/
theorem objMap_rowMap_rowPoint {b b' : Fin 1 → SimplexCategory} (f : b ⟶ b') (x : R.Obj) :
    objMap (rowMap R f) (rowPoint b' x) = rowPoint b x :=
  map_map_obj _ _ x

/-- The object of a point of the row at `0`. -/
noncomputable def rowVertex (w : (row R (zeroIndex 1)).Obj) : R.Obj :=
  (R.map (Quiver.Hom.op (X := zeroIndex 2) (Y := (consFunctor 1).obj (⦋0⦌, zeroIndex 1))
    fun _ => SimplexCategory.const ⦋0⦌ _ 0)).app (op ⦋0⦌) w

/-- Every point of the row at `0` is the image of its object. -/
theorem rowPoint_rowVertex (w : (row R (zeroIndex 1)).Obj) :
    rowPoint (zeroIndex 1) (rowVertex w) = w := by
  have e : toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫
      (show zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) from
        fun _ => SimplexCategory.const ⦋0⦌ _ 0) = 𝟙 _ := by
    funext l
    induction l using Fin.cases <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  refine Eq.trans (congrArg (fun t => t.app (op ⦋0⦌) w) ((R.map_comp
    (Quiver.Hom.op (X := zeroIndex 2) (Y := (consFunctor 1).obj (⦋0⦌, zeroIndex 1))
      fun _ => SimplexCategory.const ⦋0⦌ _ 0)
    (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).symm.trans
    (congrArg (fun m => R.map (Quiver.Hom.op m)) e))) ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) w) (R.map_id _)

variable {S : Set (SSet.π₀ (R.obj (op (zeroIndex 2))))}

/-- A point of the row at `0` lies in the components when its object does. -/
theorem mem_rowComponents_zero {w : (row R (zeroIndex 1)).Obj}
    (h : SSet.π₀.mk (rowVertex w) ∈ S) : SSet.π₀.mk w ∈ rowComponents S (zeroIndex 1) := by
  refine (mem_rowComponents_iff S w).2 fun v => ?_
  have e : v = fun l => SimplexCategory.const ⦋0⦌ _ 0 := by
    funext l
    induction l using Fin.cases <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  rw [e]
  exact h

/-- Conjugating twice by identifications of objects is conjugating by the composites. -/
theorem conj_trans {A : Type*} [Category A] {a b c a' b' c' : A} (h₁ : a = b) (h₂ : b = c)
    (m : c ⟶ c') (h₃ : c' = b') (h₄ : b' = a') :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ m ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ m ≫ eqToHom (h₃.trans h₄) := by
  subst h₁ h₂ h₃ h₄
  simp

variable (i : condensationPresentation.{u} 2 ⟶ R)

/-- The object `Y` is a retract of `X` up to a 2-arrow. -/
theorem exists_retraction_two_arrow :
    ∃ (f : hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2))) ⟶
        hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationX 2))))
      (g : hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationX 2))) ⟶
        hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2))))
      (ξ : (hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌)))).obj
          (hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2)))) ⟶
        (hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌)))).obj
          (hoCat.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2))))),
      ∀ (hd : hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌))) ⋙
          hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) 1)) = 𝟭 _)
        (hd' : hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌))) ⋙
          hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) 0)) = 𝟭 _),
        face _ _ hd ξ = f ≫ g ∧ face _ _ hd' ξ = 𝟙 _ := by
  let y := rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2))
  let T : ((row R (zeroIndex 1)).zeroSlice _⦋2⦌) _⦋0⦌ :=
    (i.app (op (firstIndex 1 ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle 1)
  have hv : ∀ (v : Fin 3) (x : (condensationPresentation.{u} 2).Obj),
      ((condensationPresentation.{u} 2).map (firstVertex 1 (a := ⦋2⦌) v).op).app (op ⦋0⦌)
        (Condensation.shapeTriangle 1) = x →
      triangleVertex (row R (zeroIndex 1)).zeroSlice T v =
        (row R (zeroIndex 1)).objZero (rowPoint (zeroIndex 1) (objMap i x)) := by
    rintro v x rfl
    refine Eq.trans ?_ (map_map_obj _ _ _).symm
    change (R.map (firstHom 1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)).op).app (op ⦋0⦌) T = _
    have e : firstHom 1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) =
        toZero (firstIndex 1 ⦋0⦌) ≫ firstVertex 1 v := by
      funext l
      induction l using Fin.cases with
      | zero =>
        apply SimplexCategory.Hom.ext
        ext z
        fin_cases z
        rfl
      | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
    rw [e, op_comp, R.map_comp]
    exact congrArg ((R.map (toZero (firstIndex 1 ⦋0⦌)).op).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle 1))
        (i.naturality (firstVertex 1 (a := ⦋2⦌) v).op)).symm
  have h0 := hv 0 _ (Condensation.map_firstVertex_zero_shapeTriangle 1)
  have h1 := hv 1 _ (Condensation.map_firstVertex_one_shapeTriangle 1)
  have h2 := hv 2 _ (Condensation.map_firstVertex_two_shapeTriangle 1)
  let g₀ : suspension.obj (condensationPresentation.{u} 1) ⟶ R :=
    Condensation.shapeInner 1 ≫ i
  let z : ((condensationPresentation.{u} 1).obj (op (firstIndex 0 ⦋1⦌))) _⦋0⦌ :=
    ((condensationPresentation.{u} 1).map (firstHom 0 (SimplexCategory.δ (2 : Fin 3))).op).app
      (op ⦋0⦌) (Condensation.shapeTriangle 0)
  let e : ((row R (firstIndex 0 ⦋1⦌)).zeroSlice _⦋1⦌) _⦋0⦌ :=
    (g₀.app (op ((consFunctor 1).obj (⦋1⦌, firstIndex 0 ⦋1⦌)))).app (op ⦋0⦌)
      (((suspensionEdge _).app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z)
  have hends : ∀ k : Fin 2,
      (R.map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ k, 𝟙 _) :
          (⦋0⦌, firstIndex 0 ⦋1⦌) ⟶ (⦋1⦌, firstIndex 0 ⦋1⦌))).op).app (op ⦋0⦌) e =
        (row R (firstIndex 0 ⦋1⦌)).objZero
          (objMap (rowMap R (toZero (firstIndex 0 ⦋1⦌))) y) := by
    intro k
    rw [objMap_rowMap_rowPoint]
    refine Eq.trans ?_ (map_map_obj _ _ _).symm
    let f : (consFunctor 1).obj (⦋0⦌, firstIndex 0 ⦋1⦌) ⟶
        (consFunctor 1).obj (⦋1⦌, firstIndex 0 ⦋1⦌) :=
      (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ k, 𝟙 _) :
        (⦋0⦌, firstIndex 0 ⦋1⦌) ⟶ (⦋1⦌, firstIndex 0 ⦋1⦌))
    let p := ((suspensionEdge (condensationPresentation.{u} 1)).app
      (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z
    have n := congrArg (fun t => t.app (op ⦋0⦌) p) (g₀.naturality f.op)
    refine n.symm.trans ?_
    rw [← Condensation.objMap_shapeInner_suspensionPt 1 k]
    have n' := congrArg (fun t => t.app (op ⦋0⦌)
      (suspensionPt (condensationPresentation.{u} 1) k))
      (g₀.naturality (toZero ((consFunctor 1).obj (⦋0⦌, firstIndex 0 ⦋1⦌))).op)
    refine Eq.trans (congrArg ((g₀.app _).app (op ⦋0⦌)) ?_) n'
    exact SuspensionSimplex.ext_of_isConstantMap (Category.comp_id _) rfl
  let d (v : Fin 2) := hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) v))
  have hface : ∀ v : Fin 2, ((rowMap R (firstVertex 0 (a := ⦋1⦌) v)).app
      (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e = (i.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌)
        (((Condensation.shapeInner 1).app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌)
          (suspendedPoint (((condensationPresentation.{u} 1).map
            (firstVertex 0 (a := ⦋1⦌) v).op).app (op ⦋0⦌) z))) := by
    intro v
    let f : firstIndex 1 ⦋1⦌ ⟶ (consFunctor 1).obj (⦋1⦌, firstIndex 0 ⦋1⦌) :=
      (consFunctor 1).map ((𝟙 ⦋1⦌, firstVertex 0 (a := ⦋1⦌) v) :
        (⦋1⦌, zeroIndex 1) ⟶ (⦋1⦌, firstIndex 0 ⦋1⦌))
    let p := ((suspensionEdge (condensationPresentation.{u} 1)).app
      (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) z
    have n := congrArg (fun t => t.app (op ⦋0⦌) p) (g₀.naturality f.op)
    refine n.symm.trans ?_
    exact congrArg ((g₀.app (op (firstIndex 1 ⦋1⦌))).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) z)
        ((suspensionEdge (condensationPresentation.{u} 1)).naturality
          (firstVertex 0 (a := ⦋1⦌) v).op)).symm
  have hz : ∀ (v : Fin 2) (w : Fin 3), SimplexCategory.const ⦋0⦌ ⦋1⦌ v ≫
      SimplexCategory.δ (2 : Fin 3) = SimplexCategory.const ⦋0⦌ ⦋2⦌ w →
      ((condensationPresentation.{u} 1).map (firstVertex 0 (a := ⦋1⦌) v).op).app (op ⦋0⦌) z =
        ((condensationPresentation.{u} 1).map (firstVertex 0 (a := ⦋2⦌) w).op).app (op ⦋0⦌)
          (Condensation.shapeTriangle 0) := by
    intro v w h
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, firstVertex_comp_firstHom]
    congr 4
    exact congrArg (fun t => (firstVertex 0 (a := ⦋2⦌) t).op)
      (congrArg (fun t => t.toOrderHom 0) h)
  refine ⟨hoCat.homOfEdge _ ((edgeSource_δ _ T 2).trans h0) ((edgeTarget_δ _ T 2).trans h1),
    hoCat.homOfEdge _ ((edgeSource_δ _ T 0).trans h1) ((edgeTarget_δ _ T 0).trans h2),
    hoCat.homOfEdge e (hends 0) (hends 1), fun hd hd' => ?_⟩
  have hyv : ∀ v : Fin 2, objMap (rowMap R (firstVertex 0 (a := ⦋1⦌) v))
      (objMap (rowMap R (toZero (firstIndex 0 ⦋1⦌))) y) = y := fun v => by
    rw [objMap_rowMap_rowPoint, objMap_rowMap_rowPoint]
  have key : ∀ (v : Fin 2) (hv' : hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌))) ⋙ d v = 𝟭 _)
      (a : ((row R (zeroIndex 1)).zeroSlice _⦋1⦌) _⦋0⦌)
      (hs : edgeSource _ a = (row R (zeroIndex 1)).objZero y)
      (ht : edgeTarget _ a = (row R (zeroIndex 1)).objZero y),
      ((rowMap R (firstVertex 0 (a := ⦋1⦌) v)).app (op (firstIndex 0 ⦋1⦌))).app (op ⦋0⦌) e = a →
      face _ (d v) hv' (hoCat.homOfEdge e (hends 0) (hends 1)) = hoCat.homOfEdge a hs ht := by
    intro v hv' a hs ht ha
    subst ha
    obtain ⟨hs', ht', hm⟩ := exists_map_homOfEdge_eq (rowMap R (firstVertex 0 (a := ⦋1⦌) v))
      e (hends 0) (hends 1)
    simp only [face, d]
    erw [hm, hoCat.homOfEdge_eq_eqToHom_comp _ (hyv v) (hyv v) _ hs' ht' hs ht]
    exact (conj_trans _ _ _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨?_, ?_⟩
  · refine (key 1 hd _ ((edgeSource_δ _ T 1).trans h0) ((edgeTarget_δ _ T 1).trans h2) ?_).trans
      (hoCat.homOfEdge_comp_of_triangle _ T h0 h1 h2).symm
    refine (hface 1).trans ?_
    rw [hz 1 1 (by decide), Condensation.map_firstVertex_one_shapeTriangle,
      Condensation.shapeInner_suspendedPoint_X]
    exact congrArg (fun t => t.app (op ⦋0⦌) (Condensation.shapeTriangle 1))
      (i.naturality (firstHom 1 (SimplexCategory.δ (1 : Fin 3))).op)
  · refine (key 0 hd' (((row R (zeroIndex 1)).zeroSlice.σ 0).app (op ⦋0⦌)
      ((row R (zeroIndex 1)).objZero y)) (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
        ?_).trans (hoCat.homOfEdge_σ _ _ _ _ _)
    refine (hface 0).trans ?_
    rw [hz 0 0 (by decide), Condensation.map_firstVertex_zero_shapeTriangle,
      Condensation.shapeInner_suspendedPoint_Y]
    refine (congrArg (fun t => t.app (op ⦋0⦌) (condensationPresentationY 2))
      (i.naturality (toZero (firstIndex 1 ⦋1⦌)).op)).trans (Eq.symm ?_)
    exact ((congrArg ((R.map _).app (op ⦋0⦌)) (map_map_obj _ _ _)).trans (map_map_obj _ _ _))

/-- Where a map induces an isomorphism of spaces of arrows, its functor hits every arrow. -/
theorem exists_map_eq_of_isIso {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y)
    (hY : IsSegalSpace Y.zeroSlice) {x y : X.Obj} [IsIso (homSpaceMap f x y)]
    (g : hoCat.mk (objMap f x) ⟶ hoCat.mk (objMap f y)) :
    ∃ a : hoCat.mk x ⟶ hoCat.mk y, (hoCat.map f).map a = g := by
  obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq hY g
  exact ⟨hoCat.homMk (objMap (inv (homSpaceMap f x y)) c), (hoCat.map_map_homMk f _).trans
    (congrArg (fun ψ : Y.homSpace _ _ ⟶ Y.homSpace _ _ => hoCat.homMk (objMap ψ c))
      (IsIso.inv_hom_id (homSpaceMap f x y)))⟩

/-- An arrow of the row at `1` between points in the components gives two arrows of the monad
part at which a map into a category seen as a 2-category with identity 2-arrows agrees. -/
theorem exists_faces_eq {D : Type u} [Category.{u} D] (hR : IsNFoldSegal R)
    (φ : fullSub R S ⟶ (discreteSpace.obj (nerve D)).extension)
    (hd : ∀ v : Fin 2, hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌))) ⋙
      hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) v)) = 𝟭 _)
    (x y : (fullSub (row R (zeroIndex 1)) (rowComponents S (zeroIndex 1))).Obj)
    (η : hoCat.mk (objMap (rowMap R (toZero (firstIndex 0 ⦋1⦌))) x.1) ⟶
      hoCat.mk (objMap (rowMap R (toZero (firstIndex 0 ⦋1⦌))) y.1)) :
    ∃ q : Fin 2 → (hoCat.mk x ⟶ hoCat.mk y),
      (∀ v, (hoCat.map (fullSubι _ _)).map (q v) =
        face (z := hoCat.mk x.1) (z' := hoCat.mk y.1) _ _ (hd v) η) ∧
        (hoCat.map (rowRestriction S φ (zeroIndex 1)) ⋙ hoCat.ofNerve D).map (q 1) =
          (hoCat.map (rowRestriction S φ (zeroIndex 1)) ⋙ hoCat.ofNerve D).map (q 0) := by
  let b₁ := firstIndex 0 ⦋1⦌
  let ι₁ := fullSubι (row R b₁) (rowComponents S b₁)
  let x₁ := objMap (rowSubMap S (toZero b₁)) x
  let y₁ := objMap (rowSubMap S (toZero b₁)) y
  have hseg : IsSegalSpace (row R b₁).zeroSlice :=
    (isNFoldSegal_row hR b₁).1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have := Condensation.isIso_homSpaceMap_fullSubι (row R b₁) (rowComponents S b₁) x₁ y₁
  obtain ⟨η₁, hη₁⟩ : ∃ a : hoCat.mk x₁ ⟶ hoCat.mk y₁, (hoCat.map ι₁).map a = η :=
    exists_map_eq_of_isIso (x := x₁) (y := y₁) ι₁ hseg η
  let r (v : Fin 2) := hoCat.map (rowSubMap S (firstVertex 0 (a := ⦋1⦌) v))
  let A (b : Fin 1 → SimplexCategory) := hoCat.map (rowRestriction S φ b) ⋙ hoCat.ofNerve D
  have hr : ∀ v, r v ⋙ A (zeroIndex 1) = A b₁ := fun v => by
    simp only [r, A]
    rw [← Functor.assoc, ← hoCat.map_comp, rowSubMap_comp_rowRestriction]
  have hx : ∀ (v : Fin 2) (x : (fullSub (row R (zeroIndex 1)) (rowComponents S _)).Obj),
      (r v).obj (hoCat.mk (objMap (rowSubMap S (toZero b₁)) x)) = hoCat.mk x :=
    fun v x => congrArg hoCat.mk (Subtype.ext (show objMap (rowMap R (firstVertex 0 v))
      (objMap (rowMap R (toZero b₁)) x.1) = x.1 from
        congrArg (fun t => objMap t x.1) ((rowMap_comp R _ _).trans
          ((congrArg (rowMap R) (firstVertex_comp_toZero 0 v)).trans (rowMap_id R _)))))
  have hrK : ∀ v, hoCat.map ι₁ ⋙ hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) v)) =
      r v ⋙ hoCat.map (fullSubι _ _) := fun v => by
    rw [← hoCat.map_comp, ← hoCat.map_comp, rowSubMap, fullSubMap_comp_fullSubι]
  refine ⟨fun v => eqToHom (hx v x).symm ≫ (r v).map η₁ ≫ eqToHom (hx v y), fun v => ?_, ?_⟩
  · have e := Functor.congr_hom (hrK v) η₁
    simp only [Functor.comp_map] at e
    rw [hη₁] at e
    simp only [face, Functor.map_comp, eqToHom_map]
    erw [e]
    exact (conj_trans _ _ _ _ _).symm
  · refine eq_of_heq ?_
    have val : ∀ v, HEq ((A (zeroIndex 1)).map
        (eqToHom (hx v x).symm ≫ (r v).map η₁ ≫ eqToHom (hx v y))) ((A b₁).map η₁) := fun v => by
      refine HEq.trans (b := (r v ⋙ A (zeroIndex 1)).map η₁) ?_ (by rw [hr v])
      simp only [Functor.map_comp, eqToHom_map, Functor.comp_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).1 rfl
    exact (val 1).trans (val 0).symm

variable {D : Type u} [Category.{u} D] [IsIdempotentComplete D]
  (hD : ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)

include hD

/-- A map of the monad part of a model of the walking 2-condensation into such a category extends
to the model. -/
theorem exists_extension_of_monadPart (hi : IsFreeOn i)
    (φ : modelMonad i ⟶ (discreteSpace.obj (nerve D)).extension) :
    ∃ G : R ⟶ (discreteSpace.obj (nerve D)).extension, modelMonadι i ≫ G = φ := by
  have hR := hi.1
  let S₀ := monadComponent i
  let T := rowComponents S₀ (zeroIndex 1)
  let R₀ := row R (zeroIndex 1)
  let K := hoCat.map (fullSubι R₀ T)
  let A := hoCat.map (rowRestriction S₀ φ (zeroIndex 1)) ⋙ hoCat.ofNerve D
  let σ := hoCat.map (rowMap R (toZero (firstIndex 0 ⦋1⦌)))
  let d (v : Fin 2) := hoCat.map (rowMap R (firstVertex 0 (a := ⦋1⦌) v))
  have hd : ∀ v : Fin 2, σ ⋙ d v = 𝟭 _ := fun v => by
    rw [← hoCat.map_comp, rowMap_comp, firstVertex_comp_toZero, rowMap_id, hoCat.map_id]
  have hseg : ∀ b, IsSegalSpace (row R b).zeroSlice := fun b =>
    (isNFoldSegal_row hR.1 b).1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)
  have hM : IsCompleteNFoldSegal (fullSub R₀ T) :=
    Condensation.isCompleteNFoldSegal_fullSub (isCompleteNFoldSegal_row_zero hR) T
  have : ∀ x y, IsIso (homSpaceMap (fullSubι R₀ T) x y) := fun x y =>
    Condensation.isIso_homSpaceMap_fullSubι R₀ T x y
  obtain ⟨hfull, hfaithful⟩ : K.Full ∧ K.Faithful := hoCat_map_full_faithful_of_isIso _
    (hM.1.1.isSegalSpace_curry_comp_evaluation (zeroIndex 0)) (hseg _)
  have id_app : ∀ (v : zeroIndex 1 ⟶ zeroIndex 1) (x : R₀.Obj),
      (R₀.map v.op).app (op ⦋0⦌) x = x := fun v x => by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R₀.map_id]
    rfl
  let P : ObjectProperty (hoCat R₀) := fun z =>
    ∃ x : R₀.Obj, hoCat.mk x = z ∧ SSet.π₀.mk x ∈ T
  have hK : ∀ z, P (K.obj z) := by
    intro z
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 z
    refine ⟨x.1, rfl, ?_⟩
    have h := mem_componentsSubcomplex_zero.1 (x.2 (𝟙 _))
    rw [id_app] at h
    exact h
  let K' := P.lift K hK
  have onto : ∀ a : P.FullSubcategory, ∃ x : (fullSub R₀ T).Obj, K'.obj (hoCat.mk x) = a := by
    rintro ⟨_, x, rfl, hx⟩
    exact ⟨⟨x, fun v => mem_componentsSubcomplex_zero.2
      ((congrArg SSet.π₀.mk (id_app v x)).symm ▸ hx)⟩, rfl⟩
  have : K'.EssSurj := ⟨fun a => by
    obtain ⟨x, rfl⟩ := onto a
    exact ⟨_, ⟨Iso.refl _⟩⟩⟩
  have : K'.IsEquivalence := {}
  let G := K'.inv ⋙ A
  let η : K' ⋙ G ≅ A := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight K'.asEquivalence.unitIso.symm A ≪≫ A.leftUnitor
  have hKG : K' ⋙ G = A := by
    choose h e using fun z => hD _ _ (η.hom.app z) inferInstance
    refine CategoryTheory.Functor.ext h fun z z' f => ?_
    have n := η.hom.naturality f
    rw [e z, e z'] at n
    rw [← reassoc_of% n]
    simp
  have hG : ∀ (a b : P.FullSubcategory) (η : σ.obj a.obj ⟶ σ.obj b.obj),
      G.map (ObjectProperty.homMk (face σ (d 1) (hd 1) η) : a ⟶ b) =
        G.map (ObjectProperty.homMk (face σ (d 0) (hd 0) η) : a ⟶ b) := by
    intro a b
    obtain ⟨x, rfl⟩ := onto a
    obtain ⟨y, rfl⟩ := onto b
    intro η
    obtain ⟨q, hq, hA⟩ := exists_faces_eq hR.1 φ hd x y η
    have val : ∀ v, HEq (G.map (ObjectProperty.homMk (face σ (d v) (hd v) η) :
        K'.obj (hoCat.mk x) ⟶ K'.obj (hoCat.mk y))) (A.map (q v)) := by
      intro v
      have e : (ObjectProperty.homMk (face σ (d v) (hd v) η) :
          K'.obj (hoCat.mk x) ⟶ K'.obj (hoCat.mk y)) = K'.map (q v) :=
        ObjectProperty.hom_ext _ (hq v).symm
      rw [e, ← Functor.comp_map, Functor.congr_hom hKG (q v)]
      exact (conj_eqToHom_iff_heq' _ _ _ _).1 rfl
    exact eq_of_heq ((val 1).trans ((heq_of_eq hA).trans (val 0).symm))
  have : ∀ k, SSet.KanComplex (R.obj k) := fun k => hR.2.1 k.unop
  have : ∀ b k, SSet.KanComplex ((row R b).obj k) := fun b k => hR.2.1 _
  have : σ.EssSurj := ⟨fun w => by
    obtain ⟨w, rfl⟩ := hoCat.mk_bijective.2 w
    obtain ⟨c, hc⟩ := (IsNFoldSegal.isEssentiallyConstant_curry_zero hR.1
      (firstIndex 0 ⦋1⦌)).bijective_mapπ₀.2 (SSet.π₀.mk w)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq
      ((row R (firstIndex 0 ⦋1⦌)).obj (op (zeroIndex 1)))
      (x := objMap (rowMap R (toZero (firstIndex 0 ⦋1⦌))) x) (y := w)
      ((SSet.mapπ₀_mk _ _).symm.trans hc)
    exact ⟨hoCat.mk x, hoCat.nonempty_iso_of_edge e⟩⟩
  have hP : ∀ z : hoCat R₀, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj)
      (ξ : σ.obj z ⟶ σ.obj z), face σ (d 1) (hd 1) ξ = s ≫ r ∧
        face σ (d 0) (hd 0) ξ = 𝟙 z := by
    intro z
    obtain ⟨w, rfl⟩ := hoCat.mk_bijective.2 z
    rcases Condensation.π₀_mk_obj_eq_X_or_Y hi (rowVertex w) with h | h
    · exact ⟨⟨hoCat.mk w, w, rfl, mem_rowComponents_zero h⟩, 𝟙 _, 𝟙 _, σ.map (𝟙 _),
        (face_map σ (d 1) (hd 1) _).trans (Category.id_comp _).symm, face_map σ (d 0) (hd 0) _⟩
    · obtain ⟨f, g, ξ, hξ⟩ := exists_retraction_two_arrow i
      obtain ⟨hξ₁, hξ₀⟩ := hξ (hd 1) (hd 0)
      obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq (R.obj (op (zeroIndex 2))) h
      have p' := p.map (R.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)
      obtain ⟨u⟩ := hoCat.nonempty_iso_of_edge (X := R₀)
        (x := rowPoint (zeroIndex 1) (rowVertex w))
        (y := rowPoint (zeroIndex 1) (objMap i (condensationPresentationY 2))) p'
      let u' := eqToIso (congrArg hoCat.mk (rowPoint_rowVertex w).symm) ≪≫ u
      have hx : SSet.π₀.mk (rowPoint (zeroIndex 1) (objMap i (condensationPresentationX 2))) ∈
          T := mem_rowComponents_zero (by
        rw [rowVertex, rowPoint, map_map_obj]
        refine Set.mem_singleton_iff.2 (congrArg SSet.π₀.mk ?_)
        rw [hom_zeroIndex_ext (toZero _) (𝟙 _), op_id, R.map_id]
        rfl)
      have conj : ∀ v, face σ (d v) (hd v) (σ.map u'.hom ≫ ξ ≫ σ.map u'.inv) =
          u'.hom ≫ face σ (d v) (hd v) ξ ≫ u'.inv := fun v =>
        (face_comp σ (d v) (hd v) _ _).trans (congrArg₂ (· ≫ ·) (face_map σ (d v) (hd v) _)
          ((face_comp σ (d v) (hd v) _ _).trans
            (congrArg (face σ (d v) (hd v) ξ ≫ ·) (face_map σ (d v) (hd v) _))))
      refine ⟨⟨_, _, rfl, hx⟩, g ≫ u'.inv, u'.hom ≫ f, σ.map u'.hom ≫ ξ ≫ σ.map u'.inv, ?_, ?_⟩
      · refine (conj 1).trans ((congrArg (fun t => u'.hom ≫ t ≫ u'.inv) hξ₁).trans ?_)
        simp only [Category.assoc]
      · refine (conj 0).trans ((congrArg (fun t => u'.hom ≫ t ≫ u'.inv) hξ₀).trans ?_)
        rw [Category.id_comp, Iso.hom_inv_id]
  obtain ⟨F, hF, hdF⟩ := exists_extension_modulo σ (d 1) (d 0) (hd 1) (hd 0) hD P G hG hP
  obtain ⟨β, hβ⟩ := exists_natTrans_of_hoCat_functor hD (isNFoldSegal_row hR.1 (zeroIndex 1)) F
  have hι : fullSubι R₀ T ≫ β = rowRestriction S₀ φ (zeroIndex 1) :=
    comp_eq_of_functor_eq hβ _ (by
      change K ⋙ F = A
      rw [← hKG, ← hF]
      rfl)
  obtain ⟨Φ, hΦ⟩ := exists_natTrans_extension_of_row β
    (comp_eq_comp_of_functor_eq hβ _ _ hdF.symm)
  refine ⟨Φ, ?_⟩
  ext1
  funext k
  refine discrete_hom_ext fun w => ?_
  let u : zeroIndex 1 ⟶ restIndex k.unop := fun j =>
    SimplexCategory.const ⦋0⦌ (restIndex k.unop j) 0
  let w' : (R₀.obj (op fun _ => k.unop 0)) _⦋0⦌ := (R.map (vertexHom u).op).app (op ⦋0⦌) w.1
  have hw : ∀ v : zeroIndex 1 ⟶ (fun _ => k.unop 0),
      (R₀.map v.op).app (op ⦋0⦌) w' ∈
        (componentsSubcomplex (R₀.obj (op (zeroIndex 1))) T).obj (op ⦋0⦌) := fun v =>
    mem_componentsSubcomplex_zero.2 ((mem_rowComponents_iff S₀ _).2 fun v' => by
      have h := mem_componentsSubcomplex_zero.1
        (w.2 (v' ≫ (consFunctor 1).map ((v 0, 𝟙 _) : (⦋0⦌, zeroIndex 1) ⟶ (k.unop 0, zeroIndex 1))
          ≫ vertexHom u))
      simp only [op_comp, R.map_comp, Category.assoc] at h
      exact h)
  refine (hΦ k u w.1).trans ((congrArg (fun t => (t.app (op fun _ => k.unop 0)).app (op ⦋0⦌)
    (⟨w', hw⟩ : ((fullSub R₀ T).obj (op fun _ => k.unop 0)) _⦋0⦌)) hι).trans ?_)
  refine (discreteHomEquiv_symm_app _ _).trans ?_
  refine (congrArg (fun t => t.app (op ⦋0⦌) w) (φ.naturality (vertexHom u).op)).trans ?_
  change (nerve D).map (𝟙 (op (k.unop 0))) _ = _
  exact Functor.map_id_apply (nerve D) _ _

/-- **A category in which idempotents split and every isomorphism is an identity, seen as a
2-category with identity 2-arrows, is condensation complete.** -/
theorem isCondensationComplete_extension_nerve :
    IsCondensationComplete (discreteSpace.obj (nerve D)).extension := by
  refine isCondensationComplete_succ_of_models
    (Condensation.isLocallyCondensationComplete_extension_discreteSpace (nerve D))
    fun R i hi φ => ?_
  obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
    (V := (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve D) φ
  obtain ⟨G, hG⟩ := exists_extension_of_monadPart i hD hi α
  exact ⟨coherentNat.ofNatTrans G, congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans hG))⟩

end FurtherTheory.Condensation
