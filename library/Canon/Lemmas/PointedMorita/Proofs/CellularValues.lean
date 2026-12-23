import Canon.InfinityCat.CutPullback
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra
import Canon.Lemmas.PointedMorita.GridsAndFamilies
import Canon.Lemmas.PointedMorita.Proofs.AlignedLocalization
import Canon.Lemmas.PointedMorita.Proofs.GridCells

/-!
# Values of algebras on cellular grids

An algebra `M` on the objects over the shape of a stratification has the values of an algebra on the
families of cells.  If `M` has the same values on grids as an algebra `F` on the open subsets of
`ℝⁿ`, then this is the algebra on families of cells that belongs to `F`.  So on cellular grids `M`
only depends on the values of `F` on aligned families of basic boxes.

## Main results

* `FactorizationHomology.exists_isAlgebra_of_isDeltaAlg`
* `FactorizationHomology.Stratification.areNaturallyEquivalentOver_gridFamily`
* `FactorizationHomology.Stratification.areNaturallyEquivalentOver_cellular`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The functor that sends a grid over `K` to the family of its cells. -/
abbrev gridFamily (K : Fin n → SimplexCategory) : (Over (DeltaN.of.{u} K))ᵒᵖ ⥤ CellFamily.{u} K :=
  OccupiedGrid.full K ⋙ OccupiedGrid.toFamily K

section

variable {K : Fin n → SimplexCategory} {V D : SSet.{u}} {q : V ⟶ NFin.{u}} {p : D ⟶ NDelta.{u} n}
  {t : D ⟶ V} {M : NDelta.over.{u} K ⟶ D}

/-- The values of an algebra over the objects over `K` lie over the pointed finite sets of cells. -/
theorem comp_proj_of_isDeltaAlg (ht : IsCutPullback q p t)
    (hM : IsDeltaAlg (NDelta.overProj K) p M) :
    (M ≫ t) ≫ q = nerveMap ((Over.forget _).op ⋙ DeltaN.cut n) := by
  rw [Category.assoc]
  refine (congrArg (M ≫ ·) ht.w).trans ?_
  rw [← Category.assoc, hM.1]
  rfl

/-- **Algebras over the objects over `K` are algebras on families of cells**, if the unit is
initial. -/
theorem exists_isAlgebra_of_isDeltaAlg (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)
    (ht : IsCutPullback q p t) (hM : IsDeltaAlg (NDelta.overProj K) p M) :
    ∃ N : nerve (CellFamily.{u} K) ⟶ V, (∀ T : ObjectProperty (CellFamily.{u} K),
      CellFamily.IsAlgebra q (nerveMap T.ι ≫ N)) ∧
        AreNaturallyEquivalentOver q (nerveMap (gridFamily K) ≫ N) (M ≫ t) := by
  obtain ⟨N, hN, hNM⟩ := fitTogether_top.exists_isAlgebra hq hu
    (M := nerveMap (ObjectProperty.ι ⊤).op ≫ M ≫ t) ((Category.assoc _ _ _).trans
      (congrArg (nerveMap (ObjectProperty.ι ⊤).op ≫ ·) (comp_proj_of_isDeltaAlg ht hM)))
    fun {x y} f hf => by
      have e : (nerveMap (ObjectProperty.ι ⊤).op).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₁ ((ObjectProperty.ι ⊤).op.map f) := InfinityCat.nerveMap_app_mk₁ _ f
      have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
      have : Quasicategory (NDelta.{u} n) := inferInstanceAs (Quasicategory (nerve _))
      exact hq.isCoCartesianFibration.isCoCartesianEdge_app_of_isPullback ht (hM.2 _
        ((congrArg (IsCoCartesianEdge (NDelta.overProj.{u} K)) e).mpr
          (isCoCartesianEdge_nerveMap_over_forget_op _ _))
        ((congrArg (fun e => NDelta.IsInertEdge ((NDelta.overProj.{u} K).app _ e)) e).mpr hf))
  refine ⟨nerveMap (ObjectProperty.topEquivalence _).inverse ≫ N, fun T =>
    ⟨congrArg (nerveMap T.ι ≫ nerveMap (ObjectProperty.topEquivalence _).inverse ≫ ·) hN.comp_eq,
      fun x k i hx => ?_⟩, CatTransfer.areNaturallyEquivalentOver_comp_left
        (nerveMap (ObjectProperty.topEquivalence _).inverse.op) hNM⟩
  exact cast (congrArg (fun e => IsCoCartesianEdge q
    ((nerveMap (ObjectProperty.topEquivalence _).inverse ≫ N).app _ e))
      (InfinityCat.nerveMap_app_mk₁ T.ι _).symm) (cast (congrArg (fun e =>
        IsCoCartesianEdge q (N.app _ e)) (InfinityCat.nerveMap_app_mk₁ _ _).symm)
          (hN.isCoCartesianEdge_proj ⟨x.obj, trivial⟩ i trivial))

end

namespace Stratification

variable {m : ℕ} {X : Stratification n m} {C : SymmetricMonoidalInfinityCategory.{u}}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
  {M : NDelta.over.{u} X.shape ⟶ C.total} {N : nerve (CellFamily.{u} X.shape) ⟶ C.total}

/-- If a map on families of cells has the values of `F` on aligned families, it has the values of
`M` on grids. -/
theorem areNaturallyEquivalentOver_gridFamily
    (hM : M ≫ C.proj = nerveMap ((Over.forget _).op ⋙ DeltaN.cut n))
    (hN : N ≫ C.proj = nerveMap (CellFamily.index _))
    (hMF : AreNaturallyEquivalentOver C.proj (nerveMap Grid.toOver ≫ M) (nerveMap (gridsFam X) ≫ F))
    (hNF : AreNaturallyEquivalentOver C.proj (nerveMap (cellsOfOpens X.cut) ≫ N)
      (nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F)) :
    AreNaturallyEquivalentOver C.proj (nerveMap (gridFamily X.shape) ≫ N) M := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hq.1
  have h₁ : AreNaturallyEquivalentOver C.proj (nerveMap (gridsAligned X ⋙ cellsOfOpens X.cut) ≫ N)
      (nerveMap (Grid.toOver ⋙ gridFamily X.shape) ≫ N) :=
    areNaturallyEquivalentOver_of_natTrans (q := C.proj) (gridsAlignedIso X).hom
      (P := CellFamily.index _) rfl rfl hN fun x => (isInvertibleEdge_edgeMk_of_isIso _).map N
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (gridsAligned X)) hNF
  have h₃ := CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hq h₂
      (CatTransfer.areNaturallyEquivalentOver_symm hq hMF))
  have : Quasicategory C.total := quasicategory_of_innerFibration (Y := nerve FinPtd.{u}) C.proj
  exact areNaturallyEquivalentOver_of_isLocalizationAt (Grid.isLocalizationAt_toOver
    X.leftEnd_lt_rightEnd X.monotone_leftEnd X.monotone_rightEnd)
    ((congrArg (nerveMap (gridFamily X.shape) ≫ ·) hN).trans hM.symm) h₃

variable {M' : NDelta.over.{u} X.shape ⟶ C.total} {N' : nerve (CellFamily.{u} X.shape) ⟶ C.total}

/-- **Algebras on grids that have the same values as algebras on open subsets agree on cellular
grids**, if the latter agree on aligned families of basic boxes. -/
theorem areNaturallyEquivalentOver_cellular (hN : N ≫ C.proj = nerveMap (CellFamily.index _))
    (hN' : N' ≫ C.proj = nerveMap (CellFamily.index _))
    (hM : AreNaturallyEquivalentOver C.proj (nerveMap (gridFamily X.shape) ≫ N) M)
    (hM' : AreNaturallyEquivalentOver C.proj (nerveMap (gridFamily X.shape) ≫ N') M')
    (h : AreNaturallyEquivalentOver C.proj (nerveMap (basicCellsOfOpens X.cut) ≫
      nerveMap (CellFamily.IsBasic (K := X.shape)).ι ≫ N) (nerveMap (basicCellsOfOpens X.cut) ≫
        nerveMap (CellFamily.IsBasic (K := X.shape)).ι ≫ N')) :
    AreNaturallyEquivalentOver C.proj (nerveMap (DeltaN.cellular.{u} X.shape).ι.op ≫ M)
      (nerveMap (DeltaN.cellular.{u} X.shape).ι.op ≫ M') := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hq.1
  have : Quasicategory C.total := quasicategory_of_innerFibration (Y := nerve FinPtd.{u}) C.proj
  have h₁ := areNaturallyEquivalentOver_of_isLocalizationAt (q := C.proj)
    (f := nerveMap (CellFamily.IsBasic (K := X.shape)).ι ≫ N)
    (g := nerveMap (CellFamily.IsBasic (K := X.shape)).ι ≫ N')
    (isLocalizationAt_basicCellsOfOpens X.strictMono_cut)
    (congrArg (nerveMap (CellFamily.IsBasic (K := X.shape)).ι ≫ ·) (hN.trans hN'.symm)) h
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap fitTogether_cellular.fullToFamily) h₁
  have i := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (DeltaN.cellular.{u} X.shape).ι.op) hM
  have i' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (DeltaN.cellular.{u} X.shape).ι.op) hM'
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq i)
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₂ i')

end Stratification

end FactorizationHomology
