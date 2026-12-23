import Canon.Lemmas.CobordismSingularities.LoopingLink
import Canon.Lemmas.HigherCat.Proofs.LoopingPullback
import Canon.Lemmas.HigherFusion.GappedBoundary.UnitTransport
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SegalFamilies

/-!
# Double loopings of looped parts

The transformations out of cells that are constant in one of the first two directions form a 3-uple
simplicial space in which the arrows of this direction are the pairs of objects.  So its double
loopings are weakly contractible.  The transformations out of looped parts are a homotopy pullback
of such spaces.  Hence their double loopings are weakly contractible, too.

## Main results

* `Supplements.isWeakEquivalence_toUnit_loops_loopedPairCells`
* `Supplements.isWeakEquivalence_toUnit_loops_looped`: the same for families over a point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Checks.FunctorSpace
open CobordismSingularities.LoopingLink
open HigherFusion.UnitTransport (isWeakEquivalence_toUnit_loops)

noncomputable section

namespace Supplements

/-- Coherent maps out of a diagram of sets that is a disjoint union are pairs of maps. -/
theorem isIso_lift_res_of_bijective {D : Type} [SmallCategory D] {P Q R : D ⥤ Type u} (a : P ⟶ R)
    (b : Q ⟶ R) (h : ∀ X, Function.Bijective (Sum.elim (a.app X) (b.app X))) (G : D ⥤ SSet.{u}) :
    IsIso (lift (coherentNat.res a G) (coherentNat.res b G)) := by
  have h' X : IsIso ((sumDesc a b).app X) := (isIso_iff_bijective _).2 (h X)
  have : IsIso (sumDesc a b) := NatIso.isIso_of_isIso_app _
  have : IsIso (coherentNat.res (sumDesc a b) G) :=
    inferInstanceAs (IsIso (coherentNat.precomp (Functor.whiskerRight (sumDesc a b) discrete) G))
  have := isIso_lift_res_sum P Q G
  rw [← res_comp (sumInl_desc a b), ← res_comp (sumInr_desc a b), ← comp_lift]
  infer_instance

section Entries

/-- The transformations out of cells whose entries are changed by the functors `r`. -/
abbrev entryTransformations (r : Fin 3 → SimplexCategory ⥤ SimplexCategory)
    (G : PairIndex ⥤ SSet.{u}) : NUpleSimplicialSpace.{u} 3 :=
  (entryCells r).op ⋙ transformations G

variable {r : Fin 3 → SimplexCategory ⥤ SimplexCategory} {G : PairIndex ⥤ SSet.{u}}

/-- Let cells be constant in the direction `i`, and let `g` be the inclusions of the ends of an edge
in this direction.  The transformations out of the edge are the pairs of those out of its ends. -/
theorem isIso_lift_entryTransformations {i : Fin 3} (hr : r i = trivialEntry)
    {c' c : Fin 3 → SimplexCategory} (g : Fin 2 → (c' ⟶ c))
    (h₀ : Subsingleton (Fin ((c' i).len + 1)))
    (hi : Function.Bijective fun v => (g v i).toOrderHom 0) (hg : ∀ v j, j ≠ i → IsIso (g v j)) :
    IsIso (lift ((entryTransformations r G).map (g 0).op)
      ((entryTransformations r G).map (g 1).op)) := by
  refine isIso_lift_res_of_bijective
    (Functor.whiskerLeft (alongEntries r _) (corepresented.map ((Prod.sectR _ _).map (g 0).op)))
    (Functor.whiskerLeft (alongEntries r _) (corepresented.map ((Prod.sectR _ _).map (g 1).op)))
    (fun d => ?_) G
  have hs (k : SimplexCategory) (f f' : (r i).obj k ⟶ c' i) : f = f' :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => h₀.elim _ _))
  have key (v w : Fin 2) (f f' : (Functor.pi r).obj d.2.unop ⟶ c') (h : f ≫ g v = f' ≫ g w) :
      v = w ∧ f = f' := by
    have hvw : v = w := hi.1 (by
      have := congrArg (fun t => (t i).toOrderHom 0) h
      change (g v i).toOrderHom ((f i).toOrderHom 0) =
        (g w i).toOrderHom ((f' i).toOrderHom 0) at this
      rwa [h₀.elim ((f i).toOrderHom 0) 0, h₀.elim ((f' i).toOrderHom 0) 0] at this)
    subst hvw
    refine ⟨rfl, funext fun j => ?_⟩
    obtain rfl | hj := eq_or_ne j i
    · exact hs _ _ _
    · have := hg v j hj
      exact (cancel_mono (g v j)).1 (congrFun h j)
  have hsurj (f : (Functor.pi r).obj d.2.unop ⟶ c) : ∃ v f', f' ≫ g v = f := by
    obtain ⟨v, hv⟩ := hi.2 ((f i).toOrderHom 0)
    refine ⟨v, fun j => if h : j = i then SimplexCategory.const _ _ 0 else
      have := hg v j h; f j ≫ inv (g v j), funext fun j => ?_⟩
    change dite _ _ _ ≫ g v j = f j
    split_ifs with h
    · subst h
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      have : Subsingleton (Fin (((r j).obj (d.2.unop j)).len + 1)) := by
        rw [hr]
        exact inferInstanceAs (Subsingleton (Fin 1))
      exact hv.trans (congrArg (f j).toOrderHom (this.elim _ _))
    · have := hg v j h
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  constructor
  · rintro (x | x) (y | y) h
    all_goals
      have h' := congrArg (fun t => t.down.2.unop) h
      have h'' := key _ _ x.down.2.unop y.down.2.unop h'
    · exact congrArg Sum.inl (ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _)
        (Quiver.Hom.unop_inj h''.2)))
    · exact absurd h''.1 (by decide)
    · exact absurd h''.1 (by decide)
    · exact congrArg Sum.inr (ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _)
        (Quiver.Hom.unop_inj h''.2)))
  · intro x
    obtain ⟨v, f', hf⟩ := hsurj x.down.2.unop
    fin_cases v
    · exact ⟨Sum.inl (ULift.up (x.down.1, f'.op)), ULift.ext _ _ (Prod.ext
        (Subsingleton.elim _ _) (congrArg Quiver.Hom.op hf))⟩
    · exact ⟨Sum.inr (ULift.up (x.down.1, f'.op)), ULift.ext _ _ (Prod.ext
        (Subsingleton.elim _ _) (congrArg Quiver.Hom.op hf))⟩

/-- For cells that are constant in the first direction, the arrows of this direction are the pairs
of objects. -/
theorem isWeakEquivalence_pi_lift_first (hr : r 0 = trivialEntry)
    (K : (Fin 2 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (Pi.lift fun v : Fin 2 =>
      ((NUpleSimplicialSpace.curry (n := 2) (entryTransformations r G)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K) := by
  have := isIso_lift_entryTransformations (G := G) hr
    (fun v => (consFunctor 2).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 K.unop)))
    (inferInstanceAs (Subsingleton (Fin 1))) Function.bijective_id
    (fun v j => Fin.cases (fun h => absurd rfl h) (fun j _ => inferInstanceAs (IsIso (𝟙 _))) j)
  exact isWeakEquivalence_pi_lift_iff.2 (@isWeakEquivalence_of_isIso _ _ _ this)

/-- For cells that are constant in the second direction, the arrows of this direction are the pairs
of objects. -/
theorem isWeakEquivalence_pi_lift_second (hr : r 1 = trivialEntry) (a : SimplexCategory)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (Pi.lift fun v : Fin 2 =>
      ((NUpleSimplicialSpace.curry (n := 1) ((NUpleSimplicialSpace.curry (n := 2)
        (entryTransformations r G)).obj (op a))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K) := by
  have := isIso_lift_entryTransformations (G := G) hr
    (fun v => (consFunctor 2).map (Prod.mkHom (𝟙 a) ((consFunctor 1).map
      (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 K.unop)))))
    (inferInstanceAs (Subsingleton (Fin 1))) Function.bijective_id
    (fun v j => Fin.cases (fun _ => inferInstanceAs (IsIso (𝟙 _)))
      (Fin.cases (fun h => absurd rfl h) fun j _ => inferInstanceAs (IsIso (𝟙 _))) j)
  exact isWeakEquivalence_pi_lift_iff.2 (@isWeakEquivalence_of_isIso _ _ _ this)

end Entries

section Loops

variable {X : NUpleSimplicialSpace.{u} 3} (kX : ∀ M, SSet.KanComplex (X.obj M)) (b : X.Obj)

include kX

/-- If the arrows of the first direction are the pairs of objects, then double loopings are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_loops_of_first
    (h : ∀ K, IsWeakEquivalence (Pi.lift fun v : Fin 2 => ((NUpleSimplicialSpace.curry (n := 2)
      X).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K)) (K) :
    IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 X b).obj K)) :=
  isWeakEquivalence_toUnit_loops 1 (kanComplex_homSpace_obj (n := 2) kX b b)
    (isWeakEquivalence_toUnit_homSpace_of_ends (n := 2) kX b b h) _ K

/-- If the arrows of the second direction are the pairs of objects, then double loopings are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_loops_of_second (h : ∀ (a : SimplexCategory)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ), IsWeakEquivalence (Pi.lift fun v : Fin 2 =>
      ((NUpleSimplicialSpace.curry (n := 1)
        ((NUpleSimplicialSpace.curry (n := 2) X).obj (op a))).map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K)) (K) :
    IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 X b).obj K)) := by
  have e : iteratedLooping (n := 1) 2 X b =
      NUpleSimplicialSpace.homSpace (n := 1) (NUpleSimplicialSpace.homSpace (n := 2) X b b)
        (NUpleSimplicialSpace.idHom (n := 2) X b) (NUpleSimplicialSpace.idHom (n := 2) X b) := rfl
  rw [e]
  exact isWeakEquivalence_toUnit_homSpace_of_ends (n := 1)
    (kanComplex_homSpace_obj (n := 2) kX b b) _ _
    (isWeakEquivalence_pi_lift_ends_homSpace (n := 1) kX b b h) K

end Loops

/-- A homotopy pullback of weakly contractible spaces is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_isHomotopyPullback {X Y Z W : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsHomotopyPullback a b f g) (hX : IsWeakEquivalence (toUnit X))
    (hY : IsWeakEquivalence (toUnit Y)) (hZ : IsWeakEquivalence (toUnit Z)) :
    IsWeakEquivalence (toUnit W) :=
  h.isWeakEquivalence_of_map (isHomotopyPullback_id_id (𝟙 _)) hX hY hZ (toUnit_unique _ _)
    (toUnit_unique _ _) (toUnit_unique _ _) (toUnit_unique _ _)

section Looped

variable {G : PairIndex ⥤ SSet.{u}} (hG : ∀ d, SSet.KanComplex (G.obj d))
include hG

/-- The transformations out of the looped parts of cells are a homotopy pullback. -/
theorem isHomotopyPullback_loopedPairCells (K) :
    IsHomotopyPullback
      ((Functor.whiskerRight (NatTrans.op (entryCells.toLooped toFirstFrozen 0 (by decide) rfl))
        (transformations G)).app K)
      ((Functor.whiskerRight (NatTrans.op (entryCells.toLooped toSecondFrozen 1 (by decide) rfl))
        (transformations G)).app K)
      ((Functor.whiskerRight (NatTrans.op (entryCells.map firstToBothFrozen))
        (transformations G)).app K)
      ((Functor.whiskerRight (NatTrans.op (entryCells.map secondToBothFrozen))
        (transformations G)).app K) :=
  have k (F) : SSet.KanComplex (coherentNat F G) := coherentNat.kanComplex_of_kanComplex hG
  have _k' (r) : SSet.KanComplex ((entryTransformations r G).obj K) := k _
  .of_isWeakEquivalence_lift (NatTrans.congr_app (restrictions_comp isPushout_loopedPairCells) K)
    (isWeakEquivalence_lift_restrictions hG isPushout_loopedPairCells
      (fun _ _ => mono_firstToBothFrozen _ _) K)

/-- **The double loopings of the transformations out of the looped parts of cells** are weakly
contractible. -/
theorem isWeakEquivalence_toUnit_loops_loopedPairCells
    (b : NUpleSimplicialSpace.Obj (n := 3) (loopedPairCells.op ⋙ transformations G)) (K) :
    IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2
      (loopedPairCells.op ⋙ transformations G) b).obj K)) := by
  have k (F : (Fin 3 → SimplexCategory) ⥤ PairIndex ⥤ SSet.{u}) (M) :
      SSet.KanComplex ((F.op ⋙ transformations G).obj M) := coherentNat.kanComplex_of_kanComplex hG
  have w := NatTrans.congr_app (restrictions_comp (G := G) isPushout_loopedPairCells)
    (op (zeroIndex 3))
  have h := isHomotopyPullback_iteratedLoopingMap_app (n := 1) 2
    (isHomotopyPullback_loopedPairCells hG) (k _) (k _) (k _) (k _) (x := b) rfl rfl rfl
    (congrArg (fun t => t.app (op ⦋0⦌) b) w).symm K
  exact isWeakEquivalence_toUnit_of_isHomotopyPullback h
    (isWeakEquivalence_toUnit_loops_of_first (k _) _ (isWeakEquivalence_pi_lift_first rfl) K)
    (isWeakEquivalence_toUnit_loops_of_second (k _) _ (isWeakEquivalence_pi_lift_second rfl) K)
    (isWeakEquivalence_toUnit_loops_of_first (k _) _ (isWeakEquivalence_pi_lift_first rfl) K)

end Looped

section Point

/-- The indices of the families over a point. -/
abbrev pointFamilyIndex :
    (Fin 3 → SimplexCategory)ᵒᵖ ⥤ ((Fin 3 → SimplexCategory) × SimplexCategory)ᵒᵖ :=
  (Prod.sectL (Fin 3 → SimplexCategory) ⦋0⦌).op

/-- The families over a point are constant. -/
theorem isIso_constantFamilies (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type)
    (G : NUpleSimplicialSpace.{u} 3) : IsIso (constantFamilies F ⦋0⦌ G) := by
  let Y := Prod.sectL (Fin 3 → SimplexCategory) ⦋0⦌ ⋙ familyParam.{u}
  have h₁ (c k) : IsIso (((toUnit Y).app c).app k) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have h₂ (c) : IsIso ((toUnit Y).app c) := NatIso.isIso_of_isIso_app _
  have : IsIso (toUnit Y) := NatIso.isIso_of_isIso_app _
  have : IsIso (fst (F ⋙ discreteCells.{u}) Y) := by
    rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
    infer_instance
  exact inferInstanceAs (IsIso (Functor.whiskerRight (NatTrans.op (fst (F ⋙ discreteCells) Y))
    (transformations G)))

/-- The families over a point of transformations out of looped parts. -/
def pointLoopedIso (G : NUpleSimplicialSpace.{u} 3) :
    pointFamilyIndex ⋙ loopedFamilyShape.op ⋙ transformations G ≅
      loopedPairCells.op ⋙ transformations (CategoryTheory.Prod.snd _ _ ⋙ G) :=
  have := isIso_constantFamilies loopedCell G
  (asIso (constantFamilies loopedCell ⦋0⦌ G)).symm ≪≫ (loopedTransformationsIso G).symm

/-- The double loopings of isomorphic spaces are weakly contractible together. -/
theorem isWeakEquivalence_toUnit_loops_of_iso {X Y : NUpleSimplicialSpace.{u} 3} (j : X ≅ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hY : ∀ y K, IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 Y y).obj K))) (x K) :
    IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2 X x).obj K)) :=
  (isWeakEquivalence_toUnit_iff (isWeakEquivalence_iteratedLoopingMap_app (n := 1) 2 j.hom rfl kX kY
    (fun _ => isWeakEquivalence_of_isIso _) K)).2 (hY _ K)

/-- The transformations into a diagram of Kan complexes form Kan complexes. -/
theorem kanComplex_transformations {J K : Type} [SmallCategory J] [SmallCategory K]
    {G : K ⥤ SSet.{u}} (hG : ∀ k, SSet.KanComplex (G.obj k)) (F : J ⥤ (K ⥤ SSet.{u})ᵒᵖ) (j : J) :
    SSet.KanComplex ((F ⋙ transformations G).obj j) :=
  coherentNat.kanComplex_of_kanComplex hG

/-- The double loopings of the families over a point of transformations out of looped parts are
weakly contractible. -/
theorem isWeakEquivalence_toUnit_loops_looped {G : NUpleSimplicialSpace.{u} 3}
    (hG : ∀ k, SSet.KanComplex (G.obj k)) : ∀ (b : NUpleSimplicialSpace.Obj (n := 1 + 2)
      (pointFamilyIndex ⋙ loopedFamilyShape.op ⋙ transformations G)) (K),
        IsWeakEquivalence (toUnit ((iteratedLooping (n := 1) 2
          (pointFamilyIndex ⋙ loopedFamilyShape.op ⋙ transformations G) b).obj K)) :=
  isWeakEquivalence_toUnit_loops_of_iso (pointLoopedIso G)
    (kanComplex_transformations hG (pointFamilyIndex ⋙ loopedFamilyShape.op))
    (kanComplex_transformations (G := CategoryTheory.Prod.snd _ _ ⋙ G) (fun _ => hG _)
      loopedPairCells.op)
    (isWeakEquivalence_toUnit_loops_loopedPairCells fun _ => hG _)

end Point

end Supplements

end
