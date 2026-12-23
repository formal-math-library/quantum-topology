import Canon.Lemmas.Supplements.CobordismAction.DoubleDeloopings
import Canon.Lemmas.Supplements.CobordismAction.LiftComparison
import Canon.Lemmas.Supplements.CobordismAction.LiftFibres
import Canon.Lemmas.Supplements.CobordismAction.Proofs.DeloopedEndomorphisms

/-!
# The 2-endomorphisms of a space of objects form Segal spaces

Let `p` be a map of 3-uple Segal spaces from `E` to `D`.  The 2-endomorphisms of a family of objects
of `E` are lifts of families of grids of cells relative to their looped parts.  The families of
grids and of looped parts form Segal spaces in every direction, so the 2-endomorphisms do.  They are
trivial where one of the first two directions is.  In the last direction they are complete when `E`
and `D` are complete 3-fold Segal spaces.

## Main results

* `Supplements.isNUpleSegal_twoEndomorphismFamilies`
* `Supplements.isCompleteSegalSpace_slice_twoEndomorphismFamilies`
* `Supplements.isWeakEquivalence_toUnit_twoEndomorphismFamilies`
* `Supplements.isWeakEquivalence_twoEndomorphismFamilies_map`: the functor is locally constant.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat Checks.FunctorSpace

noncomputable section

namespace Supplements

section Families

variable (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) (L : SimplexCategory)
  {G : NUpleSimplicialSpace.{u} 3} (kG : ∀ c, SSet.KanComplex (G.obj c))

/-- The families over the simplex `L` of transformations out of the values of `F`. -/
abbrev families (G : NUpleSimplicialSpace.{u} 3) : NUpleSimplicialSpace.{u} 3 :=
  (Prod.sectL _ L ⋙ ((CategoryTheory.Prod.fst _ _ ⋙ F ⋙ discreteCells) ⊗ familyParam)).op ⋙
    transformations G

/-- The constant families. -/
def constantFamilies (G : NUpleSimplicialSpace.{u} 3) :
    (F ⋙ discreteCells).op ⋙ transformations G ⟶ families F L G :=
  Functor.whiskerRight (NatTrans.op (fst (F ⋙ discreteCells) (Prod.sectL _ L ⋙ familyParam)))
    (transformations G)

include kG

/-- All families over a simplex are constant up to equivalence. -/
theorem isWeakEquivalence_constantFamilies (c) :
    IsWeakEquivalence ((constantFamilies F L G).app c) :=
  HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun _ =>
    FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex _ _) kG

variable {F} {i : Fin 3} {k : Fin 3 → SimplexCategory}

/-- The families form a Segal space in a direction where the transformations do. -/
theorem isSegalSpace_slice_families
    (h : IsSegalSpace ((sliceFunctor i k).op ⋙ (F ⋙ discreteCells).op ⋙ transformations G)) :
    IsSegalSpace ((families F L G).slice i k) :=
  (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op (constantFamilies F L G))
    (fun _ => isWeakEquivalence_constantFamilies F L kG _)
    (fun _ => coherentNat.kanComplex_of_kanComplex kG)
    (fun _ => coherentNat.kanComplex_of_kanComplex kG)).1 h

/-- The families form a complete Segal space in a direction where the transformations do. -/
theorem isCompleteSegalSpace_slice_families
    (h : IsCompleteSegalSpace ((sliceFunctor i k).op ⋙ (F ⋙ discreteCells).op ⋙
      transformations G)) : IsCompleteSegalSpace ((families F L G).slice i k) :=
  (isCompleteSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op (constantFamilies F L G))
    (fun _ => isWeakEquivalence_constantFamilies F L kG _)
    (fun _ => coherentNat.kanComplex_of_kanComplex kG)
    (fun _ => coherentNat.kanComplex_of_kanComplex kG)).1 h

end Families

section Cells

/-- A trivial factor of the index category changes no transformations out of looped parts. -/
def loopedTransformationsIso (G : NUpleSimplicialSpace.{u} 3) :
    loopedPairCells.op ⋙ transformations (CategoryTheory.Prod.snd _ _ ⋙ G) ≅
      (loopedCell ⋙ discreteCells).op ⋙ transformations G :=
  NatIso.ofComponents (fun c =>
    { hom := coherentNat.reindex (Prod.sectR ⟨⟨⟩⟩ _) (loopedPairCells.obj c.unop)
        (CategoryTheory.Prod.snd _ _ ⋙ G)
      inv := coherentNat.reindex (CategoryTheory.Prod.snd _ _)
        ((loopedCell ⋙ discreteCells).obj c.unop) G
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The cells of `G` as constant families of cells. -/
def toCellFamilies (L : SimplexCategory) (G : NUpleSimplicialSpace.{u} 3) :
    G ⟶ families yoneda L G :=
  toLiftedCells G ≫ constantFamilies yoneda L G

variable {G : NUpleSimplicialSpace.{u} 3} (L : SimplexCategory) (i : Fin 3)
  (k : Fin 3 → SimplexCategory)

/-- All families of cells over a simplex are constant up to equivalence. -/
theorem isWeakEquivalence_toCellFamilies (kG : ∀ c, SSet.KanComplex (G.obj c)) (c) :
    IsWeakEquivalence ((toCellFamilies L G).app c) :=
  (isWeakEquivalence_toLiftedCells G c).comp (isWeakEquivalence_constantFamilies yoneda L kG c)

/-- The families of cells form a Segal space in every direction. -/
theorem isSegalSpace_slice_cellFamilies (hG : IsNUpleSegal G) :
    IsSegalSpace ((families yoneda L G).slice i k) :=
  have kG (c) : SSet.KanComplex (G.obj c) := IsNUpleSegal.kanComplex_obj hG 0 c.unop
  (isSegalSpace_iff_of_isWeakEquivalence
    (Functor.whiskerLeft (sliceFunctor i k).op (toCellFamilies L G))
    (fun _ => isWeakEquivalence_toCellFamilies L kG _) (fun _ => kG _)
    (fun _ => coherentNat.kanComplex_of_kanComplex kG)).1 (hG i k)

/-- The families of looped parts of cells form a Segal space in every direction. -/
theorem isSegalSpace_slice_loopedFamilies (hG : IsNUpleSegal G) :
    IsSegalSpace ((families loopedCell L G).slice i k) :=
  have kG (c) : SSet.KanComplex (G.obj c) := IsNUpleSegal.kanComplex_obj hG 0 c.unop
  isSegalSpace_slice_families L kG
    ((isSegalSpace_slice_loopedPairCells (G := CategoryTheory.Prod.snd _ _ ⋙ G) (fun _ => kG _)
      (fun i _ l => hG i l) i k).of_iso
        (Functor.isoWhiskerLeft (sliceFunctor i k).op (loopedTransformationsIso G)))

/-- The families of cells form a complete 3-fold Segal space. -/
theorem isCompleteNFoldSegal_cellFamilies (hG : IsCompleteNFoldSegal G) :
    IsCompleteNFoldSegal (families yoneda L G) :=
  have kG (c) : SSet.KanComplex (G.obj c) := hG.2.1 c.unop
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence (toCellFamilies L G)
    (isWeakEquivalence_toCellFamilies L kG) kG
    fun _ => coherentNat.kanComplex_of_kanComplex kG).1 hG

/-- The families of looped parts of cells form a complete Segal space in the last direction. -/
theorem isCompleteSegalSpace_slice_loopedFamilies (hG : IsCompleteNFoldSegal G) :
    IsCompleteSegalSpace ((families loopedCell L G).slice 2 k) :=
  have kG (c) : SSet.KanComplex (G.obj c) := hG.2.1 c.unop
  isCompleteSegalSpace_slice_families L kG
    ((isCompleteSegalSpace_slice_loopedPairCells (G := CategoryTheory.Prod.snd _ _ ⋙ G)
      (fun _ => kG _) k fun _ l => isCompleteSegalSpace_slice hG 2 l).of_iso
        (Functor.isoWhiskerLeft (sliceFunctor 2 k).op (loopedTransformationsIso G)))

end Cells

/-- A cell with a trivial index in one of the first two directions is its own looped part. -/
theorem isIso_loopedCell_ι {c : Fin 3 → SimplexCategory} (hc : c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌) :
    IsIso (loopedCell.ι.app c) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun _ =>
    (isIso_iff_bijective _).2 ⟨fun _ _ h => Subtype.ext h, fun φ => by
      have key (i : Fin 3) (hi : i.val < 2) (h : c i = ⦋0⦌) :
          ∃ f, (loopedCell.ι.app c |>.app _) f = φ := by
        have : Subsingleton (Fin ((c i).len + 1)) := by
          rw [h]
          exact inferInstanceAs (Subsingleton (Fin 1))
        exact ⟨⟨φ, i, hi, 0, fun _ => this.elim _ _⟩, rfl⟩
      exact hc.elim (key 0 (by decide)) (key 1 (by decide))⟩

section Endomorphisms

variable {E D : NUpleSimplicialSpace.{u} 3} (p : E ⟶ D)

/-- What families of cells over the simplex `L` restrict to: their looped parts and their images
under `p`, with a homotopy where both are defined. -/
abbrev familyData (L : SimplexCategory) : NUpleSimplicialSpace.{u} 3 :=
  (Prod.sectL _ L).op ⋙ liftsData p loopedFamilyShape.ι

/-- These data form a Segal space in every direction. -/
theorem isNUpleSegal_familyData (L) (hE : IsNUpleSegal E) (hD : IsNUpleSegal D) :
    IsNUpleSegal (familyData p L) := fun i k =>
  isSegalSpace_comp_hoPullbackFunctor ((sliceFunctor i k).op ⋙ (Prod.sectL _ L).op) _ _
    (isSegalSpace_slice_loopedFamilies L i k hE) (isSegalSpace_slice_loopedFamilies L i k hD)
    (isSegalSpace_slice_cellFamilies L i k hD)

/-- These data form a complete Segal space in the last direction. -/
theorem isCompleteSegalSpace_slice_familyData (L) (hE : IsCompleteNFoldSegal E)
    (hD : IsCompleteNFoldSegal D) (k) : IsCompleteSegalSpace ((familyData p L).slice 2 k) :=
  isCompleteSegalSpace_comp_hoPullbackFunctor ((sliceFunctor 2 k).op ⋙ (Prod.sectL _ L).op) _ _
    (isCompleteSegalSpace_slice_loopedFamilies L k hE)
    (isCompleteSegalSpace_slice_loopedFamilies L k hD)
    (isCompleteSegalSpace_slice (isCompleteNFoldSegal_cellFamilies L hD) 2 k)

/-- **The 2-endomorphisms form a Segal space** in every direction. -/
theorem isNUpleSegal_twoEndomorphismFamilies (hE : IsNUpleSegal E) (hD : IsNUpleSegal D) (x) :
    IsNUpleSegal ((twoEndomorphismFamilies p).obj x) := fun i k =>
  isSegalSpace_comp_lifts p loopedFamilyShape.ι familyShape.param
    ((sliceFunctor i k).op ⋙ Prod.sectR x _ ⋙ familyCells E)
    (isSegalSpace_slice_cellFamilies x.1.unop i k hE)
    (isNUpleSegal_familyData p x.1.unop hE hD i k)

/-- The 2-endomorphisms form a complete Segal space in the last direction. -/
theorem isCompleteSegalSpace_slice_twoEndomorphismFamilies (hE : IsCompleteNFoldSegal E)
    (hD : IsCompleteNFoldSegal D) (x) (k : Fin 3 → SimplexCategory) :
    IsCompleteSegalSpace (((twoEndomorphismFamilies p).obj x).slice 2 k) :=
  isCompleteSegalSpace_comp_lifts p loopedFamilyShape.ι familyShape.param
    ((sliceFunctor 2 k).op ⋙ Prod.sectR x _ ⋙ familyCells E)
    (isCompleteSegalSpace_slice (isCompleteNFoldSegal_cellFamilies x.1.unop hE) 2 k)
    (isCompleteSegalSpace_slice_familyData p x.1.unop hE hD k)

/-- The 2-endomorphisms are trivial where one of the first two directions is. -/
theorem isWeakEquivalence_toUnit_twoEndomorphismFamilies (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (x) {c : Fin 3 → SimplexCategory}
    (hc : c 0 = ⦋0⦌ ∨ c 1 = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((twoEndomorphismFamilies p).obj x).obj (op c))) :=
  have := isIso_loopedCell_ι hc
  have : IsIso (loopedFamilyShape.ι.{u}.app (c, x.1.unop)) := inferInstanceAs (IsIso
    (discreteCells.{u}.map (loopedCell.ι.app c) ▷ familyParam.obj (c, x.1.unop)))
  isWeakEquivalence_toUnit_liftSpace p (i := loopedFamilyShape.ι.app (c, x.1.unop))
    (r := familyShape.param.app (c, x.1.unop)) hE hD ((familyCells E).obj (x, op c)).2

/-- **The 2-endomorphisms form a braided monoidal (∞,1)-category.** -/
theorem isKMonoidal_twoEndomorphismFamilies (hE : IsCompleteNFoldSegal E)
    (hD : IsCompleteNFoldSegal D) (x) : IsKMonoidal 2 0 ((twoEndomorphismFamilies p).obj x) :=
  isKMonoidal_two (isNUpleSegal_twoEndomorphismFamilies p hE.1.1 hD.1.1 x)
    (fun _ => isWeakEquivalence_toUnit_twoEndomorphismFamilies p (fun k => hE.2.1 k.unop)
      (fun k => hD.2.1 k.unop) x)
    (isCompleteSegalSpace_slice_twoEndomorphismFamilies p hE hD x)

/-- **The 2-endomorphisms of a family of objects are those of each object of the family.** -/
theorem isWeakEquivalence_twoEndomorphismFamilies_map (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) {x y : E.core.Elements} (f : x ⟶ y) (k) :
    IsWeakEquivalence (((twoEndomorphismFamilies p).map f).app k) :=
  let g := (familyCells E).map (Prod.mkHom f (𝟙 k))
  have h (F : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type) (c) :
      IsWeakEquivalence ((((CategoryTheory.Prod.fst _ _ ⋙ F ⋙ discreteCells.{u}) ⊗
        familyParam).map g.1.unop).app c) :=
    have hk := FurtherNotions.HomotopyFunctionComplex.isWeakEquivalence_fst_stdSimplex
      (((F ⋙ discreteCells.{u}).obj k.unop).obj c)
    have : IsIso (((F ⋙ discreteCells.{u}).map (𝟙 k.unop)).app c) := inferInstance
    (hk _).of_comp_right ((congrArg IsWeakEquivalence (tensorHom_fst _ _)).mpr
      ((hk _).comp (isWeakEquivalence_of_isIso (((F ⋙ discreteCells.{u}).map (𝟙 k.unop)).app c))))
  isWeakEquivalence_liftSpace_restrict p _ _ (familyParam.map g.1.unop) hE hD
    (h loopedCell) (h yoneda) (loopedFamilyShape.ι.naturality _).symm
    (familyShape.param.naturality _).symm g.2

end Endomorphisms

end Supplements

end
