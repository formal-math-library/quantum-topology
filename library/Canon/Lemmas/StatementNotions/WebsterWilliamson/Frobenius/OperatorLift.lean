import Canon.Lemmas.StatementNotions.WebsterWilliamson.Frobenius.Hypercohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FunctorLift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PieceComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Recollement

/-!
# Weight pieces without Frobenius maps

Without the Frobenius maps, the complex of the graded pieces of an extension is the complex of the
graded pieces for sheaves. The operators on its hypercohomology come from the maps of the inverse
images.

## Main results

* `WebsterWilliamson.FrobeniusSheaf.nonempty_localComplexLift`: for the graded pieces.
* `WebsterWilliamson.FrobeniusSheaf.nonempty_operatorLift`: for their hypercohomology.
-/

universe w w'

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {R : Type} [Ring R] {X : TopCat.{0}}
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} R)]

/-- The inverse image along a map for which a closed subset is its own preimage commutes with the
sections supported in the subset. -/
theorem exists_supportPlus_comp {Z : Closeds X} {Φ : DPlus R X ⥤ DPlus R X}
    (h : RespectsClosed Φ Z Z) : ∃ l : supportPlus R Z ⋙ Φ ⟶ Φ ⋙ supportPlus R Z, ∀ E,
      l.app E ≫ (supportPlusMap R Z).app (Φ.obj E) = Φ.map ((supportPlusMap R Z).app E) := by
  have h₁ (E : DPlus R X) := bijective_comp_supportPlusMap Z
    (h.hasStalksIn (hasStalksIn_supportPlus Z E))
  choose l hl using fun E => (h₁ E (Φ.obj E)).2 (Φ.map ((supportPlusMap R Z).app E))
  refine ⟨{ app := l, naturality := fun E F f => (h₁ E _).1 ?_ }, hl⟩
  have h₂ := (supportPlusMap R Z).naturality (Φ.map f)
  have h₃ := (supportPlusMap R Z).naturality f
  dsimp at hl h₂ h₃ ⊢
  rw [Category.assoc, Category.assoc, hl, h₂, reassoc_of% hl, ← Φ.map_comp, ← Φ.map_comp, h₃]

/-- The inverse image along a map for which a closed subset is its own preimage commutes with the
restriction to the subset. -/
theorem exists_comp_cutClosedPlus {Z : Closeds X} {Φ : DPlus R X ⥤ DPlus R X}
    (h : RespectsClosed Φ Z Z) : ∃ l : cutClosedPlus R Z ⋙ Φ ⟶ Φ ⋙ cutClosedPlus R Z, ∀ E,
      Φ.map ((cutClosedPlusMap R Z).app E) ≫ l.app E = (cutClosedPlusMap R Z).app (Φ.obj E) :=
  ⟨h.cutIso.inv, fun E => by
    rw [← h.cutClosedPlusMap_cutIso, Category.assoc, Iso.hom_inv_id_app]
    exact Category.comp_id _⟩

end StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.FrobeniusSheaf

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard
  preservesInjectiveObjects_forget

variable {X : TopCat.{0}} {φ : X ⟶ X}

/-- The derived functor of the identity lies over the identity. -/
def idLift : FunctorLift (inversePlus φ) (inversePlus φ)
    (𝟭 (FrobeniusSheaf φ)).rightDerivedFunctorPlus (𝟭 (DPlus ℂ X)) where
  iso := Functor.isoWhiskerRight (rightDerivedIdIso _) (forgetPlus φ)
  trans := 𝟙 _
  comm E := ((inversePlus φ).naturality ((rightDerivedIdIso _).hom.app E)).symm.trans
    (congrArg (_ ≫ ·) (Category.id_comp _).symm)

variable (Z : InvariantClosed φ)

theorem respectsClosed : RespectsClosed (inverseImagePlus ℂ φ) Z.1 Z.1 := by
  convert respectsClosed_inverseImagePlus φ Z.1
  exact Closeds.ext Z.2.symm

/-- The derived functor of the kernel of the restriction to the complement lies over the functor of
sections supported in the closed subset. -/
theorem exists_supportLift : ∃ x : FunctorLift (inversePlus φ) (inversePlus φ)
    (kernel (restriction Z.compl)).rightDerivedFunctorPlus (supportPlus ℂ Z.1),
      x.IsOver idLift (derivedMap (kernel.ι (restriction Z.compl))) (supportPlusMap ℂ Z.1) := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  obtain ⟨l, hl⟩ := exists_supportPlus_comp (respectsClosed Z)
  obtain ⟨i, hi⟩ := exists_kernel_restriction_iso Z.compl
  have h := derivedSquareIso_naturality U U i (U.leftUnitor ≪≫ U.rightUnitor.symm) _ _
    (Eq.trans (NatTrans.ext (funext fun V ↦ (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Category.comp_id _))) hi.symm)
  refine FunctorLift.exists_isOver_to idLift (derivedSquareIso U U i ≪≫
    Functor.isoWhiskerLeft (forgetPlus φ) (derivedMapIso (kernelRestrictionIso Z.1))) l _ _
      (fun E ↦ ?_) (fun E ↦ (Category.comp_id _).trans (hl E).symm) fun E f f' ↦
        @(bijective_comp_supportPlusMap Z.1 ((respectsClosed Z).hasStalksIn
          (hasStalksIn_supportPlus Z.1 E)) E).1 f f'
  refine (congrArg (_ ≫ ·) (derivedSquareIso_id U E).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (congr_app h E)).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (congr_app (derivedMap_kernelι Z.1) ((forgetPlus φ).obj E))).trans
        (Category.assoc _ _ _).symm))))

/-- Maps to an object supported in a closed subset are determined by their composites with a map
that is invertible on the stalks there. -/
theorem hom_ext_of_hasStalksIn {Z : Closeds X} {A B E : DPlus ℂ X} {u : A ⟶ B}
    (hu : ∀ x ∈ Z, IsIso ((stalkPlus ℂ x).map u)) (hE : HasStalksInPlus (Z : Set X) E)
    {f f' : B ⟶ E} (h : u ≫ f = u ≫ f') : f = f' := by
  have := isIso_cutClosedPlusMap Z hE
  have := isIso_cutClosedPlus_map Z u hu
  have h₁ : (cutClosedPlus ℂ Z).map f = (cutClosedPlus ℂ Z).map f' := by
    rw [← cancel_epi ((cutClosedPlus ℂ Z).map u), ← Functor.map_comp, h, Functor.map_comp]
  exact (cancel_mono ((cutClosedPlusMap ℂ Z).app E)).1 (((cutClosedPlusMap ℂ Z).naturality f).trans
    ((congrArg (_ ≫ ·) h₁).trans ((cutClosedPlusMap ℂ Z).naturality f').symm))

/-- The derived functor of the restriction lies over the restriction to the closed subset. -/
theorem exists_restrictLift : ∃ x : FunctorLift (inversePlus φ) (inversePlus φ)
    (restrict Z.toSet).rightDerivedFunctorPlus (cutClosedPlus ℂ Z.1),
      idLift.IsOver x (derivedMap (restriction Z.toSet)) (cutClosedPlusMap ℂ Z.1) := by
  let U := Endofunctor.Coalgebra.forget (TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) φ)
  obtain ⟨l, hl⟩ := exists_comp_cutClosedPlus (respectsClosed Z)
  let i : restrict Z.toSet ⋙ U ≅ U ⋙ cutClosed ℂ Z.1 := Iso.refl _
  have h := derivedSquareIso_naturality U U (U.leftUnitor ≪≫ U.rightUnitor.symm) i
    (restriction Z.toSet) (cutClosedMap ℂ Z.1) (NatTrans.ext (funext fun V ↦
      (Category.comp_id _).trans ((congrArg (· ≫ _) (Category.comp_id _)).trans
        (Category.id_comp _)).symm))
  refine FunctorLift.exists_isOver_from idLift (derivedSquareIso U U i ≪≫
    Functor.isoWhiskerLeft (forgetPlus φ) (cutClosed ℂ Z.1).rightDerivedPlusIsoOfExact) l _ _
      (fun E ↦ ?_) (fun E ↦ (hl E).trans (Category.id_comp _).symm) fun E f f' ↦
        hom_ext_of_hasStalksIn ((respectsClosed Z).isIso _ fun x hx ↦
          isIso_stalk_cutClosedPlusMap Z.1 hx E) (hasStalksIn_cutClosedPlus Z.1 E)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (congr_app h E)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (congr_app (derivedMap_cutClosedMap Z.1)
      ((forgetPlus φ).obj E))).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (derivedSquareIso_id U E))))))

/-- The complex of the graded pieces lies over that for sheaves. -/
theorem nonempty_localComplexLift : ∀ L : List (InvariantClosed φ × Bool),
    Nonempty (FunctorLift (inversePlus φ) (FunctorLift.complexMap (inversePlus φ))
      (localComplex L) (pieceComplex (L.map fun Z ↦ (Z.1.1, Z.2))))
  | [] => ⟨FunctorLift.single _⟩
  | (Z, true) :: L => by
    obtain ⟨x⟩ := nonempty_localComplexLift L
    obtain ⟨y, hy⟩ := exists_supportLift Z
    exact ⟨FunctorLift.cone (hy.comp x)⟩
  | (Z, false) :: L => by
    obtain ⟨x⟩ := nonempty_localComplexLift L
    obtain ⟨y, hy⟩ := exists_restrictLift Z
    exact ⟨(FunctorLift.cone (hy.comp x)).comp (FunctorLift.shift _ (-1))⟩

variable (φ) in
/-- The hypercohomology groups of the graded pieces, with their operators, come from those of the
graded pieces for sheaves. -/
theorem nonempty_operatorLift (L : List (InvariantClosed φ × Bool)) (r : ℤ) :
    Nonempty (OperatorLift φ (localComplex L ⋙ (hypercohomology φ r).mapHomologicalComplex _)
      (pieceComplex (L.map fun Z ↦ (Z.1.1, Z.2)) ⋙
        (hypercohomologyPlus X r).mapHomologicalComplex _)) := by
  obtain ⟨i, θ, h⟩ := exists_hypercohomology_trans φ r
  obtain ⟨x⟩ := nonempty_localComplexLift L
  let τ : Endofunctor.Coalgebra.forget (𝟭 (ModuleCat.{0} ℂ)) ⋙ 𝟭 _ ⟶
      Endofunctor.Coalgebra.forget _ := StatementNotions.EndofunctorCoalgebra.structureMap _
  let y : FunctorLift (inversePlus φ) τ (hypercohomology φ r) (hypercohomologyPlus X r) := ⟨i, θ, h⟩
  let z := x.comp y.mapComplex
  exact ⟨⟨z.iso, z.trans, fun E p ↦ HomologicalComplex.congr_hom (z.comm E) p⟩⟩

end WebsterWilliamson.FrobeniusSheaf
