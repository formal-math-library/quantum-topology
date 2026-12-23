import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.Checks.FunctorSpace.Segal
import Canon.Lemmas.Supplements.CobordismAction.BoxShapes

/-!
# Coherent transformations out of the looped parts of cells

The looped part of a cell is the union of the cells that are constant in the first direction and of
those that are constant in the second one.  Homotopy coherent transformations out of it into a
3-fold Segal space therefore are a homotopy pullback of transformations out of cells in which some
directions are trivial, and these form Segal spaces in every direction.

## Main definitions

* `Supplements.representedAlong p e`: the diagrams that the objects over `e` corepresent,
  precomposed with `p`.
* `Supplements.loopedPairCells`: the looped parts of the cells.

## Main results

* `Supplements.isPushout_loopedPairCells`: the looped part of a cell as a union.
* `Supplements.isSegalSpace_slice_loopedPairCells`,
  `Supplements.isCompleteSegalSpace_slice_loopedPairCells`: the transformations out of the looped
  parts form a Segal space in every direction, and a complete one in the last direction if the
  target does.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherCat HigherFusion Checks.FunctorSpace

noncomputable section

namespace Supplements

universe u

section General
variable {D E : Type} [SmallCategory D] [SmallCategory E] {n : ℕ}
  (p : D ⥤ E × (Fin n → SimplexCategory)ᵒᵖ) (i : Fin n) (e : E) (k : Fin n → SimplexCategory)

/-- The diagrams that the objects over `e` corepresent, precomposed with `p`, as diagrams of
discrete spaces. -/
def representedAlong (e : E) : (Fin n → SimplexCategory) ⥤ D ⥤ SSet.{u} where
  obj c := p ⋙ corepresented.{u} ((Prod.sectR e _).obj (op c)) ⋙ discrete
  map f := Functor.whiskerLeft p (Functor.whiskerRight
    (corepresented.map ((Prod.sectR e _).map f.op)) discrete)
  map_id c := by
    rw [op_id, CategoryTheory.Functor.map_id, corepresented.map_id, Functor.whiskerRight_id',
      Functor.whiskerLeft_id']
  map_comp f g := by
    rw [op_comp, Functor.map_comp, corepresented.map_comp, Functor.whiskerRight_comp,
      Functor.whiskerLeft_comp]

/-- If only the index in the direction `i` varies, a map out of it consists of its part in this
direction and of its parts in the others. -/
def splitAlong (c : SimplexCategory) : (representedAlong.{u} p e).obj ((sliceFunctor i k).obj c) ⟶
    (p ⋙ otherDirections i e k ⋙ discrete) ⊗ (simplexMaps (p ⋙ direction _ i)).obj c :=
  Functor.whiskerLeft p (splitArrow.{u} i e k (op c))

instance isIso_splitAlong (c : SimplexCategory) : IsIso (splitAlong.{u} p i e k c) :=
  inferInstanceAs (IsIso (Functor.whiskerLeft p (splitArrow.{u} i e k (op c))))

/-- In one direction the corepresented diagrams are products of simplices with a fixed diagram. -/
def sliceRepresentedIso : sliceFunctor i k ⋙ representedAlong.{u} p e ≅
    simplexMaps (p ⋙ direction _ i) ⋙ tensorLeft (p ⋙ otherDirections i e k ⋙ discrete) :=
  NatIso.ofComponents (fun c => asIso (splitAlong p i e k c)) fun f =>
    congrArg (Functor.whiskerLeft p) (map_comp_splitArrow.{u} f.op)

variable (G : D ⥤ SSet.{u})

/-- In one direction the transformations out of the corepresented diagrams are the transformations
out of the products of a fixed diagram with simplices. -/
def sliceTransformationsIso :
    directionSpace (p ⋙ direction _ i) (p ⋙ otherDirections i e k ⋙ discrete) G ≅
      NUpleSimplicialSpace.slice ((representedAlong.{u} p e).op ⋙ transformations G) i k :=
  Functor.isoWhiskerRight (NatIso.op (sliceRepresentedIso p i e k)) (transformations G)

end General

section Entries

variable {E : Type} [SmallCategory E] {n : ℕ} (r : Fin n → SimplexCategory ⥤ SimplexCategory)
  {G : E × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} (i : Fin n) (e : E)
  (k : Fin n → SimplexCategory)

/-- The functor that applies `r j` to the index in every direction `j`. -/
def alongEntries (E : Type) [SmallCategory E] :
    E × (Fin n → SimplexCategory)ᵒᵖ ⥤ E × (Fin n → SimplexCategory)ᵒᵖ :=
  (𝟭 E).prod (Functor.pi r).op

/-- If `r i` is constant at a point, the transformations out of the diagrams precomposed with `r`
are constant in the direction `i`, and so form a Segal space. -/
theorem isSegalSpace_slice_alongEntries (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hr : r i = (Functor.const _).obj ⦋0⦌) : IsSegalSpace (NUpleSimplicialSpace.slice
      ((representedAlong.{u} (alongEntries r E) e).op ⋙ transformations G) i k) := by
  refine IsSegalSpace.of_iso (sliceTransformationsIso _ i e k G) ?_
  have h : alongEntries r E ⋙ direction E i = (Functor.const _).obj (op ⦋0⦌) := by
    change direction E i ⋙ (r i).op = _
    rw [hr]
    rfl
  rw [h]
  exact isSegalSpace_directionSpace_const _ hG

/-- If `r i` is the identity, the transformations out of the diagrams precomposed with `r` into a
Segal space in the direction `i` are one in this direction. -/
theorem isSegalSpace_slice_alongEntries_id (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ e l, IsSegalSpace (sliceInclusion i e l ⋙ G)) (hr : r i = 𝟭 _) :
    IsSegalSpace (NUpleSimplicialSpace.slice
      ((representedAlong.{u} (alongEntries r E) e).op ⋙ transformations G) i k) := by
  refine IsSegalSpace.of_iso (sliceTransformationsIso _ i e k G) ?_
  have h' : alongEntries r E ⋙ direction E i = direction E i := by
    change direction E i ⋙ (r i).op = _
    rw [hr]
    rfl
  rw [h']
  exact isSegalSpace_directionSpace hG h _

/-- If `r i` is the identity, the transformations out of the diagrams precomposed with `r` into a
complete Segal space in the direction `i` are one in this direction. -/
theorem isCompleteSegalSpace_slice_alongEntries (hG : ∀ d, SSet.KanComplex (G.obj d))
    (h : ∀ e l, IsCompleteSegalSpace (sliceInclusion i e l ⋙ G))
    (hr : r i = 𝟭 _) : IsCompleteSegalSpace (NUpleSimplicialSpace.slice
      ((representedAlong.{u} (alongEntries r E) e).op ⋙ transformations G) i k) := by
  refine IsCompleteSegalSpace.of_iso (sliceTransformationsIso _ i e k G) ?_
  have h' : alongEntries r E ⋙ direction E i = direction E i := by
    change direction E i ⋙ (r i).op = _
    rw [hr]
    rfl
  rw [h']
  exact isCompleteSegalSpace_directionSpace hG i h _

end Entries

section Looped

/-- The functor that makes a direction trivial. -/
abbrev trivialEntry : SimplexCategory ⥤ SimplexCategory :=
  (Functor.const _).obj ⦋0⦌

/-- The map of a direction to the trivial one. -/
def toTrivialEntry : 𝟭 SimplexCategory ⟶ trivialEntry where
  app _ := SimplexCategory.isTerminalZero.from _
  naturality _ _ _ := SimplexCategory.isTerminalZero.hom_ext _ _

/-- The multi-indices, as objects over the one object of a trivial category. -/
abbrev PairIndex : Type := Discrete PUnit.{1} × (Fin 3 → SimplexCategory)ᵒᵖ

variable {r r' : Fin 3 → SimplexCategory ⥤ SimplexCategory}

/-- The cells of the multi-indices, with `r j` applied to the simplices in every direction `j`. -/
def entryCells (r : Fin 3 → SimplexCategory ⥤ SimplexCategory) :
    (Fin 3 → SimplexCategory) ⥤ PairIndex ⥤ SSet.{u} :=
  representedAlong (alongEntries r _) ⟨⟨⟩⟩

/-- Transformations between the functors `r j` restrict the cells. -/
def entryCells.map (τ : ∀ j, r' j ⟶ r j) : entryCells r ⟶ entryCells r' where
  app c := Functor.whiskerRight (NatTrans.prod (𝟙 _) (NatTrans.op (NatTrans.pi τ)))
    (corepresented _ ⋙ discrete)
  naturality c c' f := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x⟩
    exact ULift.ext _ _ (Category.assoc (obj := PairIndex) ((Prod.sectR _ _).map f.op) x _)

/-- The looped parts of the cells, as diagrams of discrete spaces. -/
def loopedPairCells : (Fin 3 → SimplexCategory) ⥤ PairIndex ⥤ SSet.{u} :=
  loopedCell ⋙ (Functor.whiskeringRight _ _ _).obj
      (uliftFunctor.{u, 0} ⋙ SimplicialObject.const (Type u)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.snd _ _)

/-- The cells that are trivial in one of the first two directions lie in the looped part. -/
def entryCells.toLooped (τ : ∀ j, 𝟭 _ ⟶ r j) (i : Fin 3) (hi : i.val < 2)
    (hr : r i = (Functor.const _).obj ⦋0⦌) : entryCells r ⟶ loopedPairCells where
  app c :=
    { app := fun d =>
      { app := fun q => ↾fun f => ⟨(fun j => (τ j).app (d.2.unop j) ≫ f.down.2.unop j),
            i, hi, (f.down.2.unop i).toOrderHom (((τ i).app (d.2.unop i)).toOrderHom 0), fun x => by
              have : Subsingleton (Fin (((r i).obj (d.2.unop i)).len + 1)) := by
                rw [hr]
                exact inferInstanceAs (Subsingleton (Fin 1))
              exact congrArg (f.down.2.unop i).toOrderHom (this.elim _ _)⟩
        naturality := fun _ _ _ => rfl }
      naturality := fun d d' g => by
        refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_
        rintro ⟨x⟩
        refine ULift.ext _ _ (Subtype.ext (funext fun j => ?_))
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.unop j)
          ((τ j).naturality (g.2.unop j)).symm)).trans (Category.assoc _ _ _) }
  naturality c c' f := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x⟩
    exact ULift.ext _ _ (Subtype.ext (funext fun j => (Category.assoc _ _ _).symm))

/-- The first direction made trivial. -/
def firstFrozen : Fin 3 → SimplexCategory ⥤ SimplexCategory :=
  Fin.cons trivialEntry fun _ => 𝟭 _

/-- The second direction made trivial. -/
def secondFrozen : Fin 3 → SimplexCategory ⥤ SimplexCategory :=
  Fin.cons (𝟭 _) (Fin.cons trivialEntry fun _ => 𝟭 _)

/-- The first two directions made trivial. -/
def bothFrozen : Fin 3 → SimplexCategory ⥤ SimplexCategory :=
  Fin.cons trivialEntry (Fin.cons trivialEntry fun _ => 𝟭 _)

/-- The map that makes the first direction trivial. -/
def toFirstFrozen : ∀ j, 𝟭 _ ⟶ firstFrozen j :=
  Fin.cons toTrivialEntry fun _ => 𝟙 (𝟭 SimplexCategory)

/-- The map that makes the second direction trivial. -/
def toSecondFrozen : ∀ j, 𝟭 _ ⟶ secondFrozen j :=
  Fin.cons (𝟙 (𝟭 SimplexCategory)) (Fin.cons toTrivialEntry fun _ => 𝟙 (𝟭 SimplexCategory))

/-- The map that makes the second direction trivial after the first. -/
def firstToBothFrozen : ∀ j, firstFrozen j ⟶ bothFrozen j :=
  Fin.cons (𝟙 trivialEntry) (Fin.cons toTrivialEntry fun _ => 𝟙 (𝟭 SimplexCategory))

/-- The map that makes the first direction trivial after the second. -/
def secondToBothFrozen : ∀ j, secondFrozen j ⟶ bothFrozen j :=
  Fin.cons toTrivialEntry (Fin.cons (𝟙 trivialEntry) fun _ => 𝟙 (𝟭 SimplexCategory))

/-- The map of a simplex to a point is an epimorphism. -/
instance epi_toTrivialEntry_app (a : SimplexCategory) : Epi (toTrivialEntry.app a) :=
  have : IsSplitEpi (toTrivialEntry.app a) :=
    ⟨⟨⟨SimplexCategory.const ⦋0⦌ a 0, SimplexCategory.isTerminalZero.hom_ext _ _⟩⟩⟩
  inferInstance

/-- A cell that is trivial in a direction is determined by the cell of the looped part. -/
theorem entryCells.toLooped_injective {r : Fin 3 → SimplexCategory ⥤ SimplexCategory}
    {τ : ∀ j, 𝟭 _ ⟶ r j} (hτ : ∀ j a, Epi ((τ j).app a)) {i : Fin 3} (hi : i.val < 2)
    (hr : r i = trivialEntry) (c : Fin 3 → SimplexCategory) (d : PairIndex)
    (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((((entryCells.toLooped τ i hi hr).app c).app d).app q) := fun _ _ h =>
  ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext fun j =>
    (cancel_epi ((τ j).app (d.2.unop j))).1 (congrFun (congrArg (fun z => z.down.1) h) j))))

/-- A cell from its parts in the three directions. -/
def entryCells.mk {r : Fin 3 → SimplexCategory ⥤ SimplexCategory} {c : Fin 3 → SimplexCategory}
    {d : PairIndex} (q : SimplexCategoryᵒᵖ) (f : ∀ j, (r j).obj (d.2.unop j) ⟶ c j) :
    (((entryCells r).obj c).obj d).obj q :=
  ⟨(eqToHom (Subsingleton.elim _ _), Quiver.Hom.op f)⟩

/-- **The looped part of a cell.**  It is the union of the cells that are constant in the first
direction and of those that are constant in the second one, over the cells constant in both. -/
theorem isPushout_loopedPairCells (c : Fin 3 → SimplexCategory) :
    IsPushout ((entryCells.map firstToBothFrozen).app c) ((entryCells.map secondToBothFrozen).app c)
      ((entryCells.toLooped toFirstFrozen 0 (by decide) rfl).app c)
      ((entryCells.toLooped toSecondFrozen 1 (by decide) rfl).app c) := by
  refine .of_forall_isPushout_app fun d => .of_forall_isPushout_app fun q => ?_
  have h₁ := entryCells.toLooped_injective (τ := toFirstFrozen) (i := 0) (by
    refine Fin.cases (fun a => epi_toTrivialEntry_app a) fun j a => inferInstanceAs (Epi (𝟙 a)))
    (by decide) rfl c d q
  have h₂ := entryCells.toLooped_injective (τ := toSecondFrozen) (i := 1) (by
    refine Fin.cases (fun a => inferInstanceAs (Epi (𝟙 a))) (Fin.cases
      (fun a => epi_toTrivialEntry_app a) fun j a => inferInstanceAs (Epi (𝟙 a))))
    (by decide) rfl c d q
  have := (mono_iff_injective
    ((((entryCells.toLooped toFirstFrozen 0 (by decide) rfl).app c).app d).app q)).2 h₁
  refine Types.isPushout_of_isPullback_of_mono' ((Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩) ?_
    fun x y _ _ h => h₂ h
  · refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine ULift.ext _ _ (Subtype.ext (funext ?_))
    exact Fin.cases rfl (Fin.cases rfl fun j => rfl)
  · rintro x y ⟨h, h'⟩
    have e := congrFun (congrArg (fun z => z.down.2.unop) h)
    refine ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext ?_)))
    refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · exact (Category.id_comp (x.down.2.unop 0)).symm.trans
        ((e 0).trans (Category.id_comp (y.down.2.unop 0)))
    · exact (cancel_epi (toTrivialEntry.app (d.2.unop 1))).1 (e 1)
    · exact (Category.id_comp (x.down.2.unop j.succ.succ)).symm.trans
        ((e j.succ.succ).trans (Category.id_comp (y.down.2.unop j.succ.succ)))
  · intro x y h
    have h' := congrFun (congrArg (fun z => z.down.1) h)
    refine ⟨entryCells.mk q (Fin.cons (x.down.2.unop 0) (Fin.cons (y.down.2.unop 1)
      fun j => x.down.2.unop j.succ.succ)), ?_, ?_⟩
    · refine ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext ?_)))
      refine Fin.cases (Category.id_comp (x.down.2.unop 0)) (Fin.cases ?_ fun j => ?_)
      · exact (h' 1).symm.trans (Category.id_comp _)
      · exact Category.id_comp (x.down.2.unop j.succ.succ)
    · refine ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext ?_)))
      refine Fin.cases ((h' 0).trans (Category.id_comp _)) (Fin.cases
        (Category.id_comp (y.down.2.unop 1)) fun j => ?_)
      exact (h' j.succ.succ).trans (Category.id_comp _)
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨φ, i, hi, a, ha⟩
    have hc : toTrivialEntry.app (d.2.unop i) ≫ SimplexCategory.const ⦋0⦌ (c i) a = φ i :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => (ha x).symm))
    obtain rfl | rfl : i = 0 ∨ i = 1 :=
      (by decide : ∀ i : Fin 3, i.val < 2 → i = 0 ∨ i = 1) i hi
    · refine Or.inl ⟨entryCells.mk q (Fin.cons (SimplexCategory.const ⦋0⦌ (c 0) a)
        fun j => φ j.succ), ULift.ext _ _ (Subtype.ext (funext (Fin.cases hc fun j => ?_)))⟩
      exact Category.id_comp (φ j.succ)
    · refine Or.inr ⟨entryCells.mk q (Fin.cons (φ 0) (Fin.cons (SimplexCategory.const ⦋0⦌ (c 1) a)
        fun j => φ j.succ.succ)), ULift.ext _ _ (Subtype.ext (funext
          (Fin.cases (Category.id_comp (φ 0)) (Fin.cases hc fun j => ?_))))⟩
      exact Category.id_comp (φ j.succ.succ)

variable {G : PairIndex ⥤ SSet.{u}} (hG : ∀ d, SSet.KanComplex (G.obj d))
  (h : ∀ i e l, IsSegalSpace (sliceInclusion i e l ⋙ G)) (i : Fin 3) (k : Fin 3 → SimplexCategory)

/-- Restriction of cells along epimorphisms is injective. -/
theorem entryCells.mono_map {r r' : Fin 3 → SimplexCategory ⥤ SimplexCategory}
    {τ : ∀ j, r' j ⟶ r j} (hτ : ∀ j a, Epi ((τ j).app a)) (c : Fin 3 → SimplexCategory)
    (d : PairIndex) : Mono (((entryCells.map τ).app c).app d) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ e =>
    ULift.ext _ _ (Prod.ext (Subsingleton.elim _ _) (Quiver.Hom.unop_inj (funext fun j =>
      (cancel_epi ((τ j).app (d.2.unop j))).1 (congrFun (congrArg (fun z => z.down.2.unop) e) j))))

include hG h in
/-- The transformations out of cells some of whose directions are trivial form a Segal space in
every direction. -/
theorem isSegalSpace_slice_entryCells {r : Fin 3 → SimplexCategory ⥤ SimplexCategory}
    (hr : r i = trivialEntry ∨ r i = 𝟭 _) :
    IsSegalSpace ((sliceFunctor i k ⋙ entryCells r).op ⋙ transformations G) :=
  hr.elim (isSegalSpace_slice_alongEntries r i _ k hG)
    (isSegalSpace_slice_alongEntries_id r i _ k hG (h i))

include hG in
/-- Transformations out of a pushout along monomorphisms form a complete Segal space if those out of
its three other corners do. -/
theorem isCompleteSegalSpace_of_isPushout {S T Q P : SimplexCategory ⥤ PairIndex ⥤ SSet.{u}}
    {α : S ⟶ T} {π : S ⟶ Q} {β : T ⟶ P} {γ : Q ⟶ P}
    (h : ∀ k, IsPushout (α.app k) (π.app k) (β.app k) (γ.app k))
    (hα : ∀ k d, Mono ((α.app k).app d)) (hT : IsCompleteSegalSpace (T.op ⋙ transformations G))
    (hS : IsCompleteSegalSpace (S.op ⋙ transformations G))
    (hQ : IsCompleteSegalSpace (Q.op ⋙ transformations G)) :
    IsCompleteSegalSpace (P.op ⋙ transformations G) := by
  have hH := isCompleteSegalSpace_hoPullbackFunctor
    (Functor.whiskerRight (NatTrans.op α) (transformations G))
    (Functor.whiskerRight (NatTrans.op π) (transformations G)) hT hS hQ
  exact (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (hoPullbackFunctor.lift (restrictions_comp h))
    (fun _ => isWeakEquivalence_lift_restrictions hG h hα _)
    (fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex hG) hH.1.1).2 hH

/-- Cells constant in the first two directions are among those constant in the first. -/
theorem mono_firstToBothFrozen (c : Fin 3 → SimplexCategory) (d : PairIndex) :
    Mono (((entryCells.map firstToBothFrozen).app c).app d) :=
  entryCells.mono_map (Fin.cases (fun _ => inferInstanceAs (Epi (𝟙 _))) (Fin.cases
    (fun a => epi_toTrivialEntry_app a) fun _ a => inferInstanceAs (Epi (𝟙 a)))) _ _

include hG h in
/-- **Segal condition.**  The transformations out of the looped parts of cells form a Segal space in
every direction. -/
theorem isSegalSpace_slice_loopedPairCells :
    IsSegalSpace ((sliceFunctor i k ⋙ loopedPairCells).op ⋙ transformations G) := by
  have h₁ : ∀ i, firstFrozen i = trivialEntry ∨ firstFrozen i = 𝟭 _ :=
    Fin.cases (.inl rfl) fun j => .inr rfl
  have h₂ : ∀ i, secondFrozen i = trivialEntry ∨ secondFrozen i = 𝟭 _ :=
    Fin.cases (.inr rfl) (Fin.cases (.inl rfl) fun j => .inr rfl)
  have h₃ : ∀ i, bothFrozen i = trivialEntry ∨ bothFrozen i = 𝟭 _ :=
    Fin.cases (.inl rfl) (Fin.cases (.inl rfl) fun j => .inr rfl)
  exact isSegalSpace_of_isPushout hG
    (α := (sliceFunctor i k).whiskerLeft (entryCells.map firstToBothFrozen))
    (π := (sliceFunctor i k).whiskerLeft (entryCells.map secondToBothFrozen))
    (β := (sliceFunctor i k).whiskerLeft (entryCells.toLooped toFirstFrozen 0 (by decide) rfl))
    (γ := (sliceFunctor i k).whiskerLeft (entryCells.toLooped toSecondFrozen 1 (by decide) rfl))
    (fun c => isPushout_loopedPairCells _) (fun c d => mono_firstToBothFrozen _ _)
    (isSegalSpace_slice_entryCells hG h i k (h₁ i)) (isSegalSpace_slice_entryCells hG h i k (h₃ i))
    (isSegalSpace_slice_entryCells hG h i k (h₂ i))

include hG in
/-- **Completeness.**  In the last direction the transformations out of the looped parts of cells
form a complete Segal space if the target is complete in this direction. -/
theorem isCompleteSegalSpace_slice_loopedPairCells
    (h : ∀ e l, IsCompleteSegalSpace (sliceInclusion 2 e l ⋙ G)) :
    IsCompleteSegalSpace ((sliceFunctor 2 k ⋙ loopedPairCells).op ⋙ transformations G) :=
  isCompleteSegalSpace_of_isPushout hG
    (α := (sliceFunctor 2 k).whiskerLeft (entryCells.map firstToBothFrozen))
    (π := (sliceFunctor 2 k).whiskerLeft (entryCells.map secondToBothFrozen))
    (β := (sliceFunctor 2 k).whiskerLeft (entryCells.toLooped toFirstFrozen 0 (by decide) rfl))
    (γ := (sliceFunctor 2 k).whiskerLeft (entryCells.toLooped toSecondFrozen 1 (by decide) rfl))
    (fun c => isPushout_loopedPairCells _) (fun c d => mono_firstToBothFrozen _ _)
    (isCompleteSegalSpace_slice_alongEntries firstFrozen 2 _ k hG h rfl)
    (isCompleteSegalSpace_slice_alongEntries bothFrozen 2 _ k hG h rfl)
    (isCompleteSegalSpace_slice_alongEntries secondFrozen 2 _ k hG h rfl)

end Looped

end Supplements

end
