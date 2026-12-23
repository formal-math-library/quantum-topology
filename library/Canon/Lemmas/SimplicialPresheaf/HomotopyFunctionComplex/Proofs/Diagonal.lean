import Canon.CobordismGeneral.ClassifyingSpace.Proofs.BisimplicialDiagonal

/-!
# Homotopically constant bisimplicial sets

When the rows and the columns of a bisimplicial set are constant up to weak equivalence, its first
row and its first column are both weakly equivalent to its diagonal.

## Main result

* `isWeakEquivalence_zero_iff_flip`: a map of such bisimplicial sets is a weak
  equivalence on the first rows exactly if it is one on the first columns.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

universe u

namespace FurtherNotions.HomotopyFunctionComplex

variable {V W : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- The map from the first row of a bisimplicial set to the others. -/
def fromZero (V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (V.obj (op ⦋0⦌)) ⟶ V where
  app n := V.map (SimplexCategory.isTerminalZero.from n.unop).op
  naturality m n f := (Category.id_comp (V.map _)).trans <| by
    rw [← V.map_comp]
    exact congrArg V.map (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The rows are weakly equivalent to the first if all restrictions to the first vertex are weak
equivalences. -/
theorem isWeakEquivalence_fromZero
    (hV : ∀ q : SimplexCategory, IsWeakEquivalence (V.map (SimplexCategory.const ⦋0⦌ q 0).op))
    (n : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((fromZero V).app n) := by
  refine (hV n.unop).of_comp_right ?_
  have h : (fromZero V).app n ≫ V.map (SimplexCategory.const ⦋0⦌ n.unop 0).op = 𝟙 _ := by
    refine (V.map_comp _ _).symm.trans (Eq.trans (congrArg V.map ?_) (V.map_id _))
    exact Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [h]
  exact isWeakEquivalence_id _

/-- The diagonal of a bisimplicial set with constant rows. -/
def diagonalConstIso (K : SSet.{u}) :
    BisSet.diagonal.obj (Functor.uncurry.obj ((Functor.const SimplexCategoryᵒᵖ).obj K)) ≅ K :=
  NatIso.ofComponents (fun n ↦ Iso.refl _) fun f ↦ by
    ext x
    rfl

/-- The diagonal does not see the order of the two directions. -/
def diagonalFlipIso (V : SimplexCategoryᵒᵖ ⥤ SSet.{u}) :
    BisSet.diagonal.obj (Functor.uncurry.obj V.flip) ≅
      BisSet.diagonal.obj (Functor.uncurry.obj V) :=
  NatIso.ofComponents (fun n ↦ Iso.refl _) fun {m n} f ↦ by
    have := (V.map f).naturality f
    ext x
    exact (ConcreteCategory.congr_hom this x)

/-- A map of bisimplicial sets with homotopically constant rows is a weak equivalence on the first
rows exactly if it is one on the diagonals. -/
theorem isWeakEquivalence_zero_iff_diagonal (hV : ∀ n, IsWeakEquivalence ((fromZero V).app n))
    (hW : ∀ n, IsWeakEquivalence ((fromZero W).app n)) (f : V ⟶ W) :
    IsWeakEquivalence (f.app (op ⦋0⦌)) ↔
      IsWeakEquivalence (BisSet.diagonal.map (Functor.uncurry.map f)) := by
  have h : ∀ U : SimplexCategoryᵒᵖ ⥤ SSet.{u}, (∀ n, IsWeakEquivalence ((fromZero U).app n)) →
      IsWeakEquivalence ((diagonalConstIso _).inv ≫
        BisSet.diagonal.map (Functor.uncurry.map (fromZero U))) := fun U hU ↦
    (isWeakEquivalence_of_isIso _).comp (CobordismGeneral.isWeakEquivalence_diagonal_map _ hU)
  have e : ((diagonalConstIso _).inv ≫ BisSet.diagonal.map (Functor.uncurry.map (fromZero V))) ≫
      BisSet.diagonal.map (Functor.uncurry.map f) =
      f.app (op ⦋0⦌) ≫ (diagonalConstIso _).inv ≫
        BisSet.diagonal.map (Functor.uncurry.map (fromZero W)) := by
    ext n x
    exact congrArg (fun g : V.obj (op ⦋0⦌) ⟶ W.obj n ↦ g.app n x)
      (f.naturality (SimplexCategory.isTerminalZero.from n.unop).op)
  exact ⟨fun hf ↦ (h V hV).of_comp_left (e ▸ hf.comp (h W hW)),
    fun hf ↦ (h W hW).of_comp_right (e ▸ (h V hV).comp hf)⟩

/-- A map of bisimplicial sets with homotopically constant rows and columns is a weak equivalence on
the first rows exactly if it is one on the first columns. -/
theorem isWeakEquivalence_zero_iff_flip (hV : ∀ n, IsWeakEquivalence ((fromZero V).app n))
    (hW : ∀ n, IsWeakEquivalence ((fromZero W).app n))
    (hV' : ∀ n, IsWeakEquivalence ((fromZero V.flip).app n))
    (hW' : ∀ n, IsWeakEquivalence ((fromZero W.flip).app n)) (f : V ⟶ W) :
    IsWeakEquivalence (f.app (op ⦋0⦌)) ↔
      IsWeakEquivalence (((flipFunctor _ _ _).map f).app (op ⦋0⦌)) := by
  rw [isWeakEquivalence_zero_iff_diagonal hV hW,
    isWeakEquivalence_zero_iff_diagonal hV' hW' ((flipFunctor _ _ _).map f)]
  have e : BisSet.diagonal.map (Functor.uncurry.map ((flipFunctor _ _ _).map f)) ≫
      (diagonalFlipIso W).hom =
      (diagonalFlipIso V).hom ≫ BisSet.diagonal.map (Functor.uncurry.map f) := by
    ext n x
    rfl
  exact ⟨fun hf ↦ (isWeakEquivalence_of_isIso (diagonalFlipIso W).hom).of_comp_right
      (e ▸ (isWeakEquivalence_of_isIso (diagonalFlipIso V).hom).comp hf),
    fun hf ↦ (isWeakEquivalence_of_isIso (diagonalFlipIso V).hom).of_comp_left
      (e ▸ hf.comp (isWeakEquivalence_of_isIso (diagonalFlipIso W).hom))⟩

end FurtherNotions.HomotopyFunctionComplex
