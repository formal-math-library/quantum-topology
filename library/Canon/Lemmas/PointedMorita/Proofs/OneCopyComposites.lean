import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelComposites
import Canon.Lemmas.PointedMorita.Proofs.CopiesComparison
import Canon.Lemmas.PointedMorita.Proofs.OneCopyAlgebras
import Canon.Lemmas.PointedMorita.Proofs.StratifiedComposites

/-!
# Composite algebras and factorization algebras on one copy of `ℝⁿ`

On one copy of `ℝⁿ`, composite algebras and constructible factorization algebras are determined by
their values at the identity of `⟨1⟩`, which are composite algebras and constructible factorization
algebras without copies.  So they have the same restrictions to grids if these do.

## Main results

* `HigherCat.PointedPresentation.onGrids_mem_gridAlgebras`: composite algebras come from
  factorization algebras.
* `HigherCat.PointedPresentation.exists_onGrids_of_mem`: factorization algebras come from composite
  algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  HigherCat
open Checks.PointedMorita (evalOne)

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ}

/-- Restriction to grids, on a single map. -/
theorem homVertexEquiv_symm_toGrids (x : SegalGamma × Stratification n m) (V : SSet.{u})
    (v : ((ihom (NDelta.over.{u} x.2.shape)).obj
      ((ihom (gammaUnder.{u}.obj (op x.1))).obj V ⊗ NDelta.{u} n)) _⦋0⦌) :
    (homVertexEquiv ((grids n m).obj (op x)) V).symm ((toGrids x V).app (op ⦋0⦌) v) =
      gammaUnder.{u}.obj (op x.1) ◁ nerveMap Grid.toOver ≫
        MonoidalClosed.uncurry ((homVertexEquiv _ _).symm v ≫ fst _ _) :=
  rfl

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {X : Stratification n m}

/-- The values on grids, at the identity of `⟨1⟩`, of an algebra of a row that is the image of a
composite algebra `c` of the row at `(0, …, 0)`. -/
theorem atObject_comp_onGrids
    {M : (rowAlg π n ((1 : ℕ) : SegalGamma) X.shape
      ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop : SSet.{u}) _⦋0⦌}
    {c : NDelta.over.{u} X.shape ⟶ (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ) : SSet.{u})}
    (h : (Bridge.rowIncl π n (1 : ℕ) X.shape _).app _ M.1 =
      ((ihom (NDelta.over.{u} X.shape)).map (Bridge.rowDegeneracy 𝒱 n (1 : ℕ) _)).app _
        ((Bridge.rowIncl π n (1 : ℕ) X.shape (zeroIndex m)).app _ (homVertexEquiv _ _ c))) :
    atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X)) ≫
        onGrids (x := (((1 : ℕ) : SegalGamma), X)) M =
      nerveMap Grid.toOver ≫ c ≫ evalOne (π.app (op (zeroIndex m))) n ≫
        𝒱.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op := by
  let Γ := gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma))
  let d : (deltaPower (π.app (op (zeroIndex m))) n (1 : ℕ) : SSet.{u}) ⟶
    (ihom Γ).obj (𝒱.obj (op (zeroIndex m))) := (deltaPower _ n (1 : ℕ)).ι ≫ fst _ _
  let g := 𝒱.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op
  have e₁ : (homVertexEquiv _ _).symm ((Bridge.rowIncl π n (1 : ℕ) X.shape _).app _ M.1) ≫
      fst _ _ = (c ≫ d) ≫ (ihom Γ).map g := by
    rw [h]
    rfl
  have e : onGrids (x := (((1 : ℕ) : SegalGamma), X)) M =
      Γ ◁ nerveMap Grid.toOver ≫ MonoidalClosed.uncurry (c ≫ d) ≫ g :=
    (homVertexEquiv_symm_toGrids (((1 : ℕ) : SegalGamma), X) _ _).trans (congrArg (_ ≫ ·)
      ((congrArg MonoidalClosed.uncurry e₁).trans (MonoidalClosed.uncurry_natural_right _ _)))
  rw [e, MonoidalClosed.uncurry_natural_left, Category.assoc]
  refine (comp_lift_const_assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)
  exact (comp_lift_const_assoc _ _ _).symm.trans (congrArg (c ≫ ·) (Category.assoc _ _ _).symm)

section Pullback

variable {D : SSet.{u}} {p : D ⟶ NDelta.{u} n} {t : D ⟶ 𝒱.obj (op (zeroIndex m))}
  (hq : IsCoCartesianFibration (π.app (op (zeroIndex m))))
  (ht : IsCutPullback (π.app (op (zeroIndex m))) p t)

include hq ht

variable (X) in
/-- The values on grids, at the identity of `⟨1⟩`, of an algebra of a row are those of a composite
algebra. -/
theorem exists_isComposite_of_onGrids (M) :
    ∃ c : NDelta.over.{u} X.shape ⟶ D, DeltaAlg.IsComposite p X.shape c ∧
      atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X)) ≫
          onGrids (π := π) (x := (((1 : ℕ) : SegalGamma), X)) M =
        nerveMap Grid.toOver ≫ (c ≫ t) ≫
          𝒱.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op := by
  obtain ⟨c, hc⟩ := Bridge.exists_compositeAlg_of_rowAlg M
  obtain ⟨e, he, het, hr⟩ :=
    ComparisonTheorems.TCPresentation.exists_evaluation_deltaPower_one (n := n) hq ht
  let c' := (homVertexEquiv _ _).symm c.1
  have hc' : DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) X.shape
      c' :=
    (homVertexEquiv_mem_compositeAlg_iff _ _ _).1 ((Equiv.apply_symm_apply _ _).symm ▸ c.2)
  refine ⟨c' ≫ e, (DeltaAlg.isComposite_comp_iff_of_rlp hr p _ c').1 (he ▸ hc'), ?_⟩
  have e' : c' ≫ evalOne (π.app (op (zeroIndex m))) n = (c' ≫ e) ≫ t := by
    rw [Category.assoc, het]
    rfl
  rw [← e']
  exact atObject_comp_onGrids (c := c') (hc.trans (by rw [Equiv.apply_symm_apply]))

/-- The values on grids of a composite algebra are those of an algebra of a row, at the identity of
`⟨1⟩`. -/
theorem exists_onGrids_of_isComposite {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hY : IsAlgRows π n Y) {c : NDelta.over.{u} X.shape ⟶ D}
    (hc : DeltaAlg.IsComposite p X.shape c) :
    ∃ M, atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X)) ≫
          onGrids (π := π) (x := (((1 : ℕ) : SegalGamma), X)) M =
        nerveMap Grid.toOver ≫ (c ≫ t) ≫
          𝒱.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op := by
  obtain ⟨c', hc', e⟩ := Checks.PointedMorita.exists_isComposite_evalOne hq ht hc
  obtain ⟨M, hM⟩ := Bridge.exists_rowAlg_degenerate hY
    (l := ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop)
    ⟨homVertexEquiv _ _ c', (homVertexEquiv_mem_compositeAlg_iff _ _ _).2 hc'⟩
  refine ⟨M, (atObject_comp_onGrids hM).trans ?_⟩
  rw [← e, Category.assoc]

end Pullback

end FactorizationHomology.Stratification

namespace HigherCat.PointedPresentation

open FactorizationHomology FactorizationHomology.Stratification

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m}

section Euclidean

variable {l : (Fin m → SimplexCategory)ᵒᵖ}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}

/-- In the row at `(0, …, 0)`, the constructible factorization algebras with values in pointed
objects are those that are constructible without the pointings. -/
theorem mem_euclideanAlgebras_zero_iff : F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)) ↔
    X.IsEuclideanConstructible 𝒯 P.values (F ≫ P.forget.app (op (zeroIndex m))) := by
  have e : P.rows.map (toZero (op (zeroIndex m)).unop).op = 𝟙 _ :=
    (congrArg (fun f => P.rows.map (Quiver.Hom.op f)) (hom_zeroIndex_ext _ (𝟙 _))).trans
      (P.rows.map_id _)
  constructor
  · rintro ⟨A, hA, h⟩
    rw [e, Category.comp_id] at h
    exact h ▸ hA
  · exact fun h => ⟨_, h, by rw [e, Category.comp_id]⟩

/-- A constructible factorization algebra in the row at `(0, …, 0)` is one in every row. -/
theorem comp_map_mem_euclideanAlgebras (hF : F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m))) :
    F ≫ P.pointedRows.map (toZero l.unop).op ∈ P.euclideanAlgebras 𝒯 X l :=
  ⟨_, P.mem_euclideanAlgebras_zero_iff.1 hF, by
    rw [Category.assoc, Category.assoc, P.forget.naturality]⟩

/-- The constructible factorization algebras in a row come from the row at `(0, …, 0)`, also if they
have values in pointed objects. -/
theorem exists_mem_euclideanAlgebras_zero
    {A : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj l}
    (hA : A ∈ P.euclideanAlgebras 𝒯 X l) :
    ∃ F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)), AreNaturallyEquivalentOver
      (P.pointedProj.app l) (F ≫ P.pointedRows.map (toZero l.unop).op) A := by
  obtain ⟨A₀, hA₀, e⟩ := hA
  obtain ⟨F, hF, rfl, -⟩ :=
    (P.isPointedObjects _).exists_isOperadMap_lift P.values.isSymmetricMonoidal hA₀.1.1
  refine ⟨F, P.mem_euclideanAlgebras_zero_iff.2 hA₀,
    (P.isPointedObjects l).areNaturallyEquivalentOver_of_forget (P.isRowPresentation.1 l)
      (openFamInitial _) ?_ ?_⟩
  · have h : (F ≫ P.pointedRows.map (toZero l.unop).op) ≫ P.pointedProj.app l = OpenFam.proj _ := by
      rw [← hF.1, Category.assoc, P.pointedProj.naturality]
      exact congrArg (F ≫ ·) (Category.comp_id _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) _
  · rw [Category.assoc, P.forget.naturality, ← Category.assoc, e]
    have := (P.isRowPresentation.1 l).isCoCartesianFibration.1
    have := Operators.quasicategory_total ⟨_, _, P.isRowPresentation.1 l⟩
    exact .refl_of_quasicategory _ _

end Euclidean

/-- A composite algebra and a constructible factorization algebra on one copy of `ℝⁿ` have
equivalent restrictions to grids if the algebras on `ℝⁿ` from which they come do. -/
theorem areNaturallyEquivalentOver_onGrids {M}
    {A} (hA : A ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X))
    {c : NDelta.over.{u} X.shape ⟶ P.pointedRows.obj (op (zeroIndex m))}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (hM : atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X)) ≫
      onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M =
        nerveMap Grid.toOver ≫ c ≫
          P.pointedRows.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op)
    (hc : AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
      (nerveMap Grid.toOver ≫ c) (nerveMap (gridsFam X) ≫ F))
    (hF : AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
      (F ≫ P.pointedRows.map (toZero ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop).op)
        (nerveMap (oneCopy n) ≫ A)) :
    AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
        (onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M)
          ((gridsToOpens n m).app _ ≫ A) := by
  let l := (rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)
  have hq := (P.isPointedObjects l).1.isCoCartesianFibration
  have := hq.1
  have := P.quasicategory_pointedRows (op (zeroIndex m))
  have := P.quasicategory_pointedRows l
  have h₁ := onGrids_mem_deltaPowerMaps (π := P.pointedProj) (M := M)
  have h₂ := P.gridsToOpens_comp_mem_deltaPowerMaps hA
  have h₃ := AreNaturallyEquivalentOver.trans_of_nerve (C := FinPtd.{u})
    (hc.postcomp_of_quasicategory (q' := P.pointedProj.app l) (P.pointedRows.map (toZero l.unop).op)
      ((P.pointedProj.naturality _).trans (Category.comp_id _)))
    (hF.precomp_of_quasicategory (nerveMap (gridsFam X)))
  refine areNaturallyEquivalentOver_of_initial hq Under.mkIdInitial h₁.2 h₂.2
    (h₁.1.trans h₂.1.symm) ?_
  exact (congrArg₂ (AreNaturallyEquivalentOver _) hM
    (congrArg (· ≫ A) (atObject_comp_gridsToOpens X))).mpr h₃

/-- **Constructible factorization algebras on one copy of `ℝⁿ` come from composite algebras**, by
their restrictions to grids. -/
theorem exists_onGrids_of_mem {A} (hA : A ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X)) :
    ∃ M, AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
        (onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M)
          ((gridsToOpens n m).app _ ≫ A) := by
  obtain ⟨F, hF, eF⟩ := P.exists_mem_euclideanAlgebras_zero (P.mem_pointedRowAlgebras_iff.1 hA)
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) (Limits.pullback.snd _ _)
    (Limits.pullback.fst _ (NDelta.cut.{u} n)) := .of_hasPullback _ _
  obtain ⟨c, hc, ec⟩ := P.exists_isComposite hF ht
  obtain ⟨M, hM⟩ := exists_onGrids_of_isComposite (P.isPointedObjects _).1.isCoCartesianFibration ht
    P.isAlgRows hc
  exact ⟨M, P.areNaturallyEquivalentOver_onGrids hA hM ec eF⟩

/-- **Composite algebras on one copy of `ℝⁿ` are restrictions of constructible factorization
algebras** to grids if this holds on `ℝⁿ`. -/
theorem onGrids_mem_gridAlgebras {D : SSet.{u}} {p : D ⟶ NDelta.{u} n}
    {t : D ⟶ P.pointedRows.obj (op (zeroIndex m))}
    (ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) p t)
    (h : ∀ c : NDelta.over.{u} X.shape ⟶ D, DeltaAlg.IsComposite p X.shape c →
      ∃ F ∈ P.euclideanAlgebras 𝒯 X (op (zeroIndex m)), AreNaturallyEquivalentOver
        (P.pointedProj.app (op (zeroIndex m))) (nerveMap Grid.toOver ≫ c ≫ t)
          (nerveMap (gridsFam X) ≫ F)) (M) :
    onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M ∈ P.gridAlgebras 𝒯 _ := by
  let l := (rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)
  have := (P.isPointedObjects l).1.isCoCartesianFibration.1
  have := P.quasicategory_pointedRows l
  obtain ⟨c, hc, hM⟩ := exists_isComposite_of_onGrids X
    (P.isPointedObjects _).1.isCoCartesianFibration ht M
  obtain ⟨F, hF, ec⟩ := h c hc
  have e := nerveMap_oneCopy_comp_assoc n (F ≫ P.pointedRows.map (toZero l.unop).op)
  have hA := P.mem_pointedRowAlgebras_iff.2
    (e.symm ▸ P.comp_map_mem_euclideanAlgebras (l := l) hF)
  exact ⟨_, hA, AreNaturallyEquivalentOver.symm_of_nerve (C := FinPtd.{u})
    (P.areNaturallyEquivalentOver_onGrids hA hM ec (e.symm ▸ .refl_of_quasicategory _ _))⟩

end HigherCat.PointedPresentation
