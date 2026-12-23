import Canon.Lemmas.CobordismProgram.CalabiYau.CounitIdentification
import Canon.Lemmas.StandardForms.AnySize.OnObjectsLevels
import Canon.Lemmas.StandardForms.AnySize.PairValues
import Canon.Lemmas.StandardForms.AnySize.PathArrows

/-!
# Paths between the values of a pair at a cut circle, in any universe

Let `Z₀` be a theory on 1-manifolds and `η` a family of 2-morphisms out of its values on circles,
with values in a symmetric monoidal complete 2-fold Segal space of any universe.  A composable pair
of 1-manifolds with the boundary circle of a disc as composite gives a path from the composite of
the values of `Z₀` to the value on the circle, where the source of the value of `η` on the disc is
joined to it by another path.

## Main definitions

* `StandardForms.AnySize.cutTriangle E C T Z₀`, `StandardForms.AnySize.cutArrow E C T Z₀`: the
  values of `Z₀` on a composable pair, and the identification of their composite with the value on
  the composite.
* `StandardForms.AnySize.discCell E C k η`, `StandardForms.AnySize.sourceArrow E C k η`: the value
  of `η` on a disc, and the identification of its source with the value on the boundary circle.

## Main results

* `StandardForms.AnySize.discEdge_source`: the value on a disc starts where the path of its source
  does.
* `StandardForms.AnySize.cutPath_source`: the path of a composable pair starts at the composite of
  the values on it.
* `StandardForms.AnySize.tgt_sourceArrow_eq_iff`: the two paths end at one point exactly when
  the value on the disc starts at the value on the circle.
* `StandardForms.AnySize.exists_isComposite_paths`, `StandardForms.AnySize.eq_of_isComposite_paths`:
  so the value on the disc can be read as a 2-morphism from the composite, in one way.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Bundle CobordismProgram
open CobordismLurie (liftGamma liftSSet)
open HigherCat.NUpleSimplicialSpace (truncation)

noncomputable section

namespace StandardForms.AnySize

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1))
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
  (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The map of indices from a composable pair to its composite. -/
abbrev longEdge :
    (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ) ⟶
      ((1 : ℕ), op fun _ => ⦋1⦌) :=
  Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
    (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))

/-- The paths from the sources of the values of a family on a disc. -/
abbrev discPath : cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0})) ⟶
    pathSpace ((unitalCellIndex ⋙ Functor.uncurry.obj C).obj (discEnd 0)) :=
  evalEdge (F := (Functor.const (Ends × UnitalArrowShape)).obj
      (liftSSet.{w} (roundDiscs E : SSet.{0})))
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topToSource (ULift.up k)

/-- The paths of the values of a theory on a composable pair. -/
abbrev cutPath :
    (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core ⟶
      pathSpace ((Functor.uncurry.obj (C ⋙ truncation 1 1)).obj ((1 : ℕ), op fun _ => ⦋1⦌)) :=
  evalEdge (F := objectsDiagram (liftGamma.{w} (oneDimensional E)))
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) longEdge
    (withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋2⦌))
      (ULift.up T))

section Arrows

variable (Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌)
  (η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌)

/-- The values of a theory on the two factors of a composable pair `T` of 1-manifolds, with their
composite: a triangle of 1-morphisms. -/
def cutTriangle : ((pairLevels (C.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌ :=
  ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
    ((symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
      (op fun _ => ⦋2⦌) (ULift.up T)).app _ Z₀)

/-- The invertible 2-morphism that a theory gives from the composite of its values on the two
factors of `T` to its value on their composite. -/
def cutArrow : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  pathHoArrow _ (pathMap ((cutPath E C T).app _ Z₀) ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

/-- The 2-morphism that a family `η` over the round discs has on the disc `k`. -/
def discCell : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  HoArrow.ofEdge (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
    ((discValue E C k discTop).app _ η))

/-- The invertible 2-morphism from the source of the 2-morphism of `η` on the disc `k` to the member
over `k` of the family of the sources. -/
def sourceArrow : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) :=
  pathHoArrow _ (pathMap ((discPath E C k).app _ η) ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)

end Arrows

/-- The paths from the source of a disc start at the sources of the values on it. -/
theorem discPath_start :
    discPath E C k ≫ pathSpace.ev _ 0 ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      discValue E C k discTop ≫ (C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op ≫
          (pairLevels (C.obj (1 : ℕ)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op := by
  have hΓ : (C.map (unitalCellIndex.map topToSource).1).app
      (unitalCellIndex.obj discTop).2 = 𝟙 _ := by
    have h1 : (unitalCellIndex.map topToSource).1 = 𝟙 _ :=
      (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))).map_id 1
    rw [h1]
    exact congrArg
      (fun η : C.obj (unitalCellIndex.obj discTop).1 ⟶ C.obj (unitalCellIndex.obj discTop).1 =>
      η.app (unitalCellIndex.obj discTop).2) (C.map_id (unitalCellIndex.obj discTop).1)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (evalEdge_ev_zero _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans (congrArg (· ≫ _)
      (?_ : _ = (C.obj (1 : ℕ)).map (unitalCellIndex.map topToSource).2))
    ?_
  · exact (congrArg (· ≫ _) hΓ).trans (Category.id_comp _)
  show _ = _ ≫ (C.obj (1 : ℕ)).map (Quiver.Hom.op ((consFunctor 1).map
    (Prod.mkHom (𝟙 ⦋1⦌) (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((⦋1⦌, fun _ => ⦋0⦌) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋1⦌, fun _ => ⦋1⦌))))
  refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
    ((C.obj (1 : ℕ)).map_comp _ _))
  exact Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The source of the value on a disc is the start of its path to the value on the circle. -/
theorem discEdge_source (η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌) :
    edgeSource (pairLevels (C.obj (1 : ℕ)) _⦋1⦌) (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        ((discValue E C k discTop).app _ η)) =
      SSet.yonedaEquiv (intervalVertex 0 ≫ pathMap ((discPath E C k).app _ η) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  refine Eq.trans ?_ (yonedaEquiv_pathMap_comp _ _ _).symm
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) η) (discPath_start E C k)).symm

/-- The paths of a composable pair start at the composites of the values on it. -/
theorem cutPath_start :
    cutPath E C T ≫ pathSpace.ev _ 0 ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
          (op fun _ => ⦋2⦌) (ULift.up T) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op ≫
          ((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌) := by
  have hΓ : (Functor.uncurry.obj (C ⋙ truncation 1 1)).map longEdge =
      (C.obj (1 : ℕ)).map ((appendZeroFunctor 1 1).map (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)).op := by
    show ((C ⋙ truncation 1 1).map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [(C ⋙ truncation 1 1).map_id]
    exact Category.id_comp _
  have h : (C.obj (1 : ℕ)).map ((appendZeroFunctor 1 1).map (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)).op ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op =
      (C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op ≫
        ((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌) := by
    show _ = _ ≫ (C.obj (1 : ℕ)).map (Quiver.Hom.op ((consFunctor 1).map
      (Prod.mkHom (SimplexCategory.δ 1) (fun _ => 𝟙 ⦋0⦌) :
        ((⦋1⦌, fun _ => ⦋0⦌) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋2⦌, fun _ => ⦋0⦌))))
    refine ((C.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans (congrArg _ ?_)
      ((C.obj (1 : ℕ)).map_comp _ _))
    exact Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (evalEdge_ev_zero _ _))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  rw [hΓ]
  exact congrArg (coherentNat.evalAt (F := objectsDiagram (liftGamma.{w} (oneDimensional E)))
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _)
    (withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋2⦌))
      (ULift.up T)) ≫ ·) h

/-- The path of a composable pair starts at the composite of the values on it. -/
theorem cutPath_source
    (Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌) :
    (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (cutTriangle E C T Z₀) =
      SSet.yonedaEquiv (intervalVertex 0 ≫ pathMap ((cutPath E C T).app _ Z₀) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  refine Eq.trans ?_ (yonedaEquiv_pathMap_comp _ _ _).symm
  exact (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z₀) (cutPath_start E C T)).symm

/-- At a composable pair with the circle of a disc as composite the paths of theories end at the
values on the circle. -/
theorem cutPath_end
    (h : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    cutPath E C T ≫ pathSpace.ev _ 1 = boundaryValues E C 0 ≫ coherentNat.evalAt
      (F := (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
      (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) arrowTop
        (ULift.up k) := by
  have hcell : ((objectsDiagram (liftGamma.{w} (oneDimensional E))).map longEdge).app
        (op ⦋0⦌) (withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋2⦌))
          (ULift.up T)) =
      withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋1⦌))
        (ULift.up (((discFace E 0).app arrowTop).app _ k)) := by
    refine Prod.ext ?_ (congrArg (fun t => ULift.up (Quot.mk _ t)) (hom_zeroIndex_ext _ _))
    refine Eq.trans ?_ (congrArg ULift.up h)
    exact congrArg (fun η : (oneDimensional E).obj (1 : ℕ) ⟶ (oneDimensional E).obj (1 : ℕ) =>
      ULift.up ((ConcreteCategory.hom
        ((η.app _ ≫ ((oneDimensional E).obj (1 : ℕ)).map _).app (op ⦋0⦌))) T))
      ((oneDimensional E).map_id (1 : ℕ))
  refine (evalEdge_ev_one (F := objectsDiagram (liftGamma.{w} (oneDimensional E)))
    (G := Functor.uncurry.obj (C ⋙ truncation 1 1)) longEdge
    (withCell (A := liftGamma.{w} (oneDimensional E)) (d := ((1 : ℕ), op fun _ => ⦋2⦌))
      (ULift.up T))).trans ?_
  rw [hcell]
  exact (boundaryValues_evalAt E C k 0 arrowTop).symm

/-- The paths of families on a disc end at their sources. -/
theorem discPath_end :
    discPath E C k ≫ pathSpace.ev _ 1 = cellEnds C _ 0 ≫ coherentNat.evalAt
      (F := (Functor.const UnitalArrowShape).obj (liftSSet.{w} (roundDiscs E : SSet.{0})))
      (G := unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1)) arrowTop
        (ULift.up k) :=
  (evalEdge_ev_one (F := (Functor.const (Ends × UnitalArrowShape)).obj
      (liftSSet.{w} (roundDiscs E : SSet.{0})))
    (G := unitalCellIndex ⋙ Functor.uncurry.obj C) topToSource (ULift.up k)).trans
      (cellEnds_evalAt E C k 0 arrowTop).symm

section Composites

variable {E C k T}

/-- The columns of a complete 2-fold Segal space are Segal spaces. -/
theorem isSegalSpace_pairLevels_obj {Y : NUpleSimplicialSpace.{w} 2} (hY : IsCompleteNFoldSegal Y)
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace ((pairLevels Y).obj a) :=
  isSegalSpace_splitFirst_obj hY.1.1 a

variable {Z₀ : (symmMonoidalFun (liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)).core _⦋0⦌}
  {η : (cellFamilies C (liftSSet.{w} (roundDiscs E : SSet.{0}))) _⦋0⦌}

omit [TopologicalSpace X] [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- Relabelling the levels of 1-morphisms is injective. -/
theorem relabelLow_injective (a : SimplexCategory) :
    Function.Injective (((C.obj (1 : ℕ)).map (relabelLow a).op).app (op ⦋0⦌)) := by
  let g : (appendZeroFunctor 1 1).obj (fun _ => a) ⟶ (consFunctor 1).obj (a, fun _ => ⦋0⦌) :=
    Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i => i.elim0)
  have h : (C.obj (1 : ℕ)).map (relabelLow a).op ≫ (C.obj (1 : ℕ)).map g.op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) :
      g ≫ relabelLow a = 𝟙 _), op_id, CategoryTheory.Functor.map_id]
  exact Function.LeftInverse.injective
    fun x => congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x) h

/-- At a composable pair with the circle of a disc as composite the two paths end at one point
exactly when the 2-morphism on the disc starts at the value of the theory on the circle. -/
theorem tgt_sourceArrow_eq_iff
    (h : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    (sourceArrow E C k η).tgt = (cutArrow E C T Z₀).tgt ↔
      (discValue E C k (discEnd 0)).app _ η =
        (symmMonoidalFun.evalAt (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1)
          (op fun _ => ⦋1⦌) (ULift.up (discArrow E 0 k))).app _ Z₀ := by
  let R := (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op
  have h₁ : (sourceArrow E C k η).tgt = R.app _ ((discValue E C k (discEnd 0)).app _ η) :=
    (yonedaEquiv_pathMap_comp ((discPath E C k).app _ η) 1 R).trans (congrArg (R.app (op ⦋0⦌))
      ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) η) (discPath_end E C k)).trans
        (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) η)
          (cellEnds_evalAt E C k 0 arrowTop))))
  have h₂ : (cutArrow E C T Z₀).tgt = R.app _ ((symmMonoidalFun.evalAt
      (A := liftGamma.{w} (oneDimensional E)) (C ⋙ truncation 1 1) (op fun _ => ⦋1⦌)
        (ULift.up (discArrow E 0 k))).app _ Z₀) :=
    (yonedaEquiv_pathMap_comp ((cutPath E C T).app _ Z₀) 1 R).trans (congrArg (R.app (op ⦋0⦌))
      ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z₀)
        (cutPath_end E C k T h)).trans
          (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) Z₀)
            (boundaryValues_evalAt E C k 0 arrowTop))))
  rw [h₁, h₂]
  exact (relabelLow_injective ⦋1⦌).eq_iff

/-- Then the 2-morphism on the disc can be preceded by the identification of the composite of the
values on the pair with the value on the circle. -/
theorem exists_isComposite_paths (hC : IsSymmetricMonoidalComplete C)
    (h : (sourceArrow E C k η).tgt = (cutArrow E C T Z₀).tgt) :
    ∃ u v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
      HoArrow.IsComposite u (sourceArrow E C k η) (cutArrow E C T Z₀) ∧
        HoArrow.IsComposite u (discCell E C k η) v := by
  have hS := isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)
  obtain ⟨u, hu, -⟩ := existsUnique_isComposite_left hS (pathHoArrow_isIso _ _) h
  obtain ⟨v, hv⟩ := exists_isComposite_of_segal hS (u := u) (v := discCell E C k η)
    (hu.endpoints.1.trans (discEdge_source E C k η).symm)
  exact ⟨u, v, hu, hv⟩

/-- There is at most one such 2-morphism. -/
theorem eq_of_isComposite_paths (hC : IsSymmetricMonoidalComplete C)
    {u u' v v' : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)}
    (hu : HoArrow.IsComposite u (sourceArrow E C k η) (cutArrow E C T Z₀))
    (hv : HoArrow.IsComposite u (discCell E C k η) v)
    (hu' : HoArrow.IsComposite u' (sourceArrow E C k η) (cutArrow E C T Z₀))
    (hv' : HoArrow.IsComposite u' (discCell E C k η) v') : v = v' := by
  have hS := isSegalSpace_pairLevels_obj (hC.2 (1 : ℕ)) (op ⦋1⦌)
  obtain rfl := isComposite_left_unique hS (pathHoArrow_isIso _ _) hu hu'
  exact isComposite_unique_of_segal hS hv hv'

end Composites

end StandardForms.AnySize
