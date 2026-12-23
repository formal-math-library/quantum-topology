import Canon.Lemmas.CobordismLurie.FullyDualizableAction.Indiscrete
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LoopedComparison
import Canon.Lemmas.SimplicialPresheaf.HomotopyFunctionComplex.Left

/-!
# The 2-endomorphisms of the object of a double delooping

A double delooping is a 3-uple simplicial space `E` that is trivial where one of the first two
directions is.  Up to equivalence it has one object, and the 2-endomorphisms of this object over a
trivial target are `E` itself: the transformations out of the looped part of a cell into `E` form a
contractible space, so there is nothing to prescribe there.

## Main results

* `Supplements.isWeakEquivalence_toUnit_looped`: the transformations out of the looped part of a
  cell into a double delooping.
* `Supplements.exists_equivalence_twoEndomorphismFamilies`: the 2-endomorphisms of the objects of
  a double delooping.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherBord HigherCat HigherFusion Checks.FunctorSpace

noncomputable section

namespace Supplements

section Transformations

variable {K : Type} [SmallCategory K] {F G : K ⥤ SSet.{u}}

/-- The coherent transformations into `G` form a weakly contractible space if they are equivalent to
those into the trivial diagram. -/
theorem isWeakEquivalence_toUnit_of_postcomp
    (h : IsWeakEquivalence (coherentNat.postcomp F (toUnit G))) :
    IsWeakEquivalence (toUnit (coherentNat F G)) :=
  (isWeakEquivalence_toUnit_iff h).2 (coherentNat.isWeakEquivalence_toUnit_of_contraction F
    (toUnit _) PUnit.unit (toUnit_unique _ _) (toUnit_unique _ _))

/-- The coherent transformations into a diagram of weakly contractible Kan complexes form a weakly
contractible space. -/
theorem isWeakEquivalence_toUnit_transformations (hG : ∀ k, SSet.KanComplex (G.obj k))
    (h : ∀ k, IsWeakEquivalence (toUnit (G.obj k))) :
    IsWeakEquivalence (toUnit (coherentNat F G)) :=
  isWeakEquivalence_toUnit_of_postcomp (coherentNat.isWeakEquivalence_postcomp F (toUnit G) h hG
    fun _ => kanComplex_of_isTerminal isTerminalTensorUnit)

/-- The transformations out of the looped part of a cell into a double delooping form a weakly
contractible space. -/
theorem isWeakEquivalence_toUnit_looped {E : NUpleSimplicialSpace.{u} 3}
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (h : ∀ k : Fin 3 → SimplexCategory,
      k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ → IsWeakEquivalence (toUnit (E.obj (op k))))
    (c : Fin 3 → SimplexCategory) :
    IsWeakEquivalence (toUnit (coherentNat ((loopedCell ⋙ discreteCells).obj c) E)) :=
  isWeakEquivalence_toUnit_of_postcomp (isWeakEquivalence_postcomp_looped hE
    (fun _ => kanComplex_of_isTerminal isTerminalTensorUnit) (toUnit E) h c)

end Transformations

section Lifts

variable {K : Type} [SmallCategory K] {E D : K ⥤ SSet.{u}} (p : E ⟶ D)

/-- A lift is a transformation. -/
def liftSpace.forget {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B) (z : (coherentNat B E) _⦋0⦌) :
    liftSpace p i r z ⟶ coherentNat A E :=
  hoPullback.fst _ _

/-- Restriction of lifts is restriction of transformations. -/
theorem liftSpace.restrict_forget {S A B S' A' B' : K ⥤ SSet.{u}} {i : S ⟶ A} {r : A ⟶ B}
    {i' : S' ⟶ A'} {r' : A' ⟶ B'} (s : S' ⟶ S) (a : A' ⟶ A) (b : B' ⟶ B) (h : i' ≫ a = s ≫ i)
    (h' : r' ≫ b = a ≫ r) {z : (coherentNat B E) _⦋0⦌} {z' : (coherentNat B' E) _⦋0⦌}
    (hz : (coherentNat.precomp b E).app _ z = z') :
    liftSpace.restrict p s a b h h' hz ≫ liftSpace.forget p i' r' z' =
      liftSpace.forget p i r z ≫ coherentNat.precomp a E :=
  hoPullback.map_fst _ _ _ _ _

/-- Spaces of lifts map to the spaces of all transformations. -/
def lifts.forget {J : Type} [SmallCategory J] {S A B : J ⥤ K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B) :
    lifts p i r ⟶ CategoryOfElements.π _ ⋙ A.op ⋙ transformations E where
  app x := liftSpace.forget p (i.app x.1.unop) (r.app x.1.unop) x.2
  naturality _ _ f := liftSpace.restrict_forget p _ _ (B.map f.1.unop) _ (r.naturality _).symm f.2

/-- If the target `D` is trivial and the transformations out of `S` form a contractible space, then
the lifts are all transformations. -/
theorem isWeakEquivalence_liftSpace_forget {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B)
    (z : (coherentNat B E) _⦋0⦌) (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hS : IsWeakEquivalence (toUnit (coherentNat S E)))
    (h : ∀ k, IsWeakEquivalence (toUnit (D.obj k))) :
    IsWeakEquivalence (liftSpace.forget p i r z) := by
  have kE (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F E) :=
    coherentNat.kanComplex_of_kanComplex hE
  have kD (F : K ⥤ SSet.{u}) : SSet.KanComplex (coherentNat F D) :=
    coherentNat.kanComplex_of_kanComplex hD
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have hF (F : K ⥤ SSet.{u}) : IsWeakEquivalence (toUnit (coherentNat F D)) :=
    isWeakEquivalence_toUnit_transformations hD h
  have h₁ : IsWeakEquivalence (coherentNat.precomp i D) :=
    (hF S).of_comp_right (by rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]; exact hF A)
  have h₂ := (isWeakEquivalence_toUnit_iff (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
    (coherentNat.postcomp S p) h₁)).2 hS
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  refine isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ (h₂.of_comp_right ?_)
  rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  exact isWeakEquivalence_of_isIso _

end Lifts

/-- The cells of `E` as coherent transformations out of represented diagrams. -/
def toLiftedCells (E : NUpleSimplicialSpace.{u} 3) :
    E ⟶ (yoneda ⋙ discreteCells).op ⋙ transformations E :=
  cobar.unit E ≫
    { app := fun k => coherentNat.precomp (Functor.whiskerRight (Functor.whiskerRight
        (Coyoneda.objOpOp k.unop).inv uliftFunctor.{u}) discrete) E
      naturality := fun _ _ _ => (coherentNat.precomp_comp _ _ E).symm.trans
        (coherentNat.precomp_comp _ _ E) }

/-- The cells of `E` are the coherent transformations out of represented diagrams. -/
theorem isWeakEquivalence_toLiftedCells (E : NUpleSimplicialSpace.{u} 3) (k) :
    IsWeakEquivalence ((toLiftedCells E).app k) :=
  (cobar.isWeakEquivalence_unit_app E k).comp (isWeakEquivalence_of_isIso (coherentNat.precomp
    (Functor.whiskerRight (Functor.whiskerRight (Coyoneda.objOpOp k.unop).inv uliftFunctor.{u})
      discrete) E))

/-- **The 2-endomorphisms of the object of a double delooping.**  Let `E` be trivial where one of
the first two directions is, and `D` trivial.  Then the 2-endomorphisms of the objects of `E` are
`E` itself, naturally in the simplices of the space of objects. -/
theorem exists_equivalence_twoEndomorphismFamilies {E D : NUpleSimplicialSpace.{u} 3}
    (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))
    (h : ∀ k : Fin 3 → SimplexCategory, k 0 = ⦋0⦌ ∨ k 1 = ⦋0⦌ →
      IsWeakEquivalence (toUnit (E.obj (op k))))
    (h' : ∀ k, IsWeakEquivalence (toUnit (D.obj k))) (p : E ⟶ D) :
    ∃ (M : E.core.Elements ⥤ NUpleSimplicialSpace.{u} 3) (a : (Functor.const _).obj E ⟶ M)
      (b : twoEndomorphismFamilies p ⟶ M), (∀ x k, IsWeakEquivalence ((a.app x).app k)) ∧
        ∀ x k, IsWeakEquivalence ((b.app x).app k) := by
  let N := familyCells E ⋙ CategoryOfElements.π _ ⋙ familyShape.op ⋙ transformations E
  let c : CategoryTheory.Prod.snd _ _ ⋙ E ⟶ N :=
    Functor.whiskerLeft (CategoryTheory.Prod.snd _ _) (toLiftedCells E) ≫
      Functor.whiskerLeft (familyCells E ⋙ CategoryOfElements.π _) (Functor.whiskerRight
        (NatTrans.op (fst (CategoryTheory.Prod.fst _ _ ⋙ yoneda ⋙ discreteCells) familyParam))
          (transformations E))
  let e : (Functor.const _).obj E ⟶
      Functor.curry.obj (CategoryTheory.Prod.snd E.core.Elements _ ⋙ E) :=
    { app := fun _ => 𝟙 E
      naturality := fun _ _ _ => NatTrans.ext (funext fun k => (Category.id_comp _).trans
        ((E.map_id k).symm.trans (Category.id_comp _).symm)) }
  have hfst {F : NUpleSimplicialSpace.{u} 3} (L : SimplexCategory) : IsWeakEquivalence
      (coherentNat.precomp (fst F ((SSet.stdSimplex ⋙ Functor.const _).obj L)) E) :=
    HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun _ =>
      FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex _ _) hE
  refine ⟨Functor.curry.obj N, e ≫ Functor.curry.map c,
    Functor.curry.map (Functor.whiskerLeft (familyCells E) (lifts.forget p _ _)),
    fun x k => (isWeakEquivalence_toLiftedCells E k).comp (hfst x.1.unop), fun x k => ?_⟩
  exact isWeakEquivalence_liftSpace_forget p (loopedFamilyShape.ι.app _) (familyShape.param.app _)
    ((familyCells E).obj (x, k)).2 hE hD ((isWeakEquivalence_toUnit_iff (hfst x.1.unop)).1
      (isWeakEquivalence_toUnit_looped hE h k.unop)) h'

end Supplements

end
