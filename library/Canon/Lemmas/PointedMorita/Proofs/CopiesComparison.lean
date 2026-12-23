import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Degeneracy
import Canon.Lemmas.Checks.Proofs.PointedMorita.SheetFamilies
import Canon.Lemmas.PointedMorita.Proofs.GridComparison
import Canon.Lemmas.PointedMorita.Proofs.GridCopies

/-!
# From one copy to several copies

Composite algebras in the `r`-th powers of the rows are `r`-tuples of composite algebras, and
constructible factorization algebras on `r` copies of `ℝⁿ` are `r`-tuples of such algebras on single
copies.  So the comparison between composite algebras and constructible factorization algebras is
reduced to single copies of `ℝⁿ`.

## Main definitions

* `HigherCat.PointedPresentation.algebrasToGrids`: restriction of composite algebras to grids.

## Main results

* `HigherCat.PointedPresentation.isEquivalence_algebrasToGrids`: it is an equivalence if the
  composite algebras are, up to equivalence, the restrictions of constructible factorization
  algebras.
* `HigherCat.PointedPresentation.areWeaklyEquivalent_factorizationSpaces_of_copies`: the levels of
  the `Γ`-object of composite algebras are the spaces of chains of maps between constructible
  factorization algebras, if this comparison holds for single copies.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory Limits
open HigherCat.SegalGamma (segalMorphism)
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (P : PointedPresentation S n B)

theorem isAlgRows : IsAlgRows P.pointedProj n P.algebras :=
  ⟨P.embedding, P.isAlgRowsEmbedding⟩

section Lifts

variable {k : SegalGamma} {l : (Fin m → SimplexCategory)ᵒᵖ}
  {H : nerve (OpenFam (Copies.{u} n k)) ⟶ P.rows.obj (op (zeroIndex m))}
  {A : nerve (OpenFam (Copies.{u} n k)) ⟶ P.pointedRows.obj l}
  (hH : IsFactorizationAlgebra P.values H)
  (hA : H ≫ P.rows.map (toZero l.unop).op = A ≫ P.forget.app l)

include hH hA

/-- A factorization algebra with values in pointed objects of a row lies over pointed finite
sets. -/
theorem comp_pointedProj : A ≫ P.pointedProj.app l = OpenFam.proj _ := by
  have e₂ := P.proj.naturality (toZero l.unop).op
  have e₃ : H ≫ P.proj.app (op (zeroIndex m)) = OpenFam.proj _ := hH.1.1
  rw [← (P.isPointedObjects l).2.1.1, ← Category.assoc, ← hA, Category.assoc, ← e₃]
  exact congrArg (H ≫ ·) (e₂.trans (Category.comp_id _))

/-- A factorization algebra on `k` copies of `ℝⁿ` sends the maps that join copies of boxes to
coCartesian edges. -/
theorem nerveProd_copiesFam_comp_mem (X : Stratification n m) :
    (nerveProd _ _ ≫ nerveMap (copiesFam k X)) ≫ A ∈
      deltaPowerMaps (P.pointedProj.app l) k (gridsBase X) := by
  have hU := P.isPointedObjects l
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := P.isRowPresentation
  refine ⟨?_, fun e o => ?_⟩
  · exact (Category.assoc _ _ _).trans (congrArg
      ((nerveProd _ _ ≫ nerveMap (copiesFam k X)) ≫ ·) (P.comp_pointedProj hH hA))
  · obtain ⟨φ, φ', f, rfl⟩ :=
      ComposableArrows.mk₁_surjective (C := Under (FinPtd.ofGamma.{u}.obj k)) e
    obtain ⟨g, rfl⟩ := nerveEquiv.symm.surjective o
    let d := ComposableArrows.mk₁ ((copiesFam k X).map (X := (φ, g)) (Y := (φ', g)) (f, 𝟙 g))
    have h₁ := Checks.FactorizationUnions.isCoCartesianEdge_app_of_unions hH
      ((copiesFam k X).map (X := (φ, g)) (Y := (φ', g)) (f, 𝟙 g)) (exists_mem_sheets _
        fun b _ hp => ⟨b, congrFun (congrArg Subtype.val ((gridsFam X).map_id g)) b, hp⟩)
    have h₂ := (hU.2.2.2.1 (A.app _ d)).comp_of_app (q := P.proj.app l) ((congrArg
      (fun φ : nerve (OpenFam (Copies.{u} n k)) ⟶ P.rows.obj l =>
        IsCoCartesianEdge (P.proj.app l) (φ.app (op ⦋1⦌) d)) hA).mp
          (Bridge.isCoCartesianEdge_map_toZero hπ hY₀ l.unop _ h₁))
    rw [hU.2.1.1] at h₂
    refine (congrArg (fun d => IsCoCartesianEdge (P.pointedProj.app l)
      (((nerveProd _ _ ≫ nerveMap (copiesFam k X)) ≫ A).app _ (ComposableArrows.mk₁ f, d)))
        (nerve.σ₀_mk₀_eq g)).mpr ?_
    exact (congrArg (fun d => IsCoCartesianEdge _ (A.app _ d))
      (nerveMap_app_nerveProd (copiesFam k X) f (𝟙 g))).mpr h₂

end Lifts

variable {𝒯 : Set (Set (Fin n))}

section Grids

variable {x : SegalGamma × Stratification n m}

theorem comp_pointedProj_of_mem {A : (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x}
    (hA : A ∈ P.pointedRowAlgebras 𝒯 x) :
    A ≫ P.pointedProj.app ((rowIndex n m).obj x) = OpenFam.proj _ := by
  obtain ⟨H, hH, hHA⟩ := hA
  exact P.comp_pointedProj hH.1 hHA

theorem gridsToOpens_comp_mem_deltaPowerMaps
    {A : (opens n m).obj (op x) ⟶ (rowIndex n m ⋙ P.pointedRows).obj x}
    (hA : A ∈ P.pointedRowAlgebras 𝒯 x) :
    (gridsToOpens n m).app (op x) ≫ A ∈
      deltaPowerMaps (P.pointedProj.app ((rowIndex n m).obj x)) x.1 (gridsBase x.2) := by
  obtain ⟨H, hH, hHA⟩ := hA
  exact P.nerveProd_copiesFam_comp_mem hH.1 hHA x.2

theorem range_rowAlgToGrids_le (h : ∀ M, onGrids (π := P.pointedProj) M ∈ P.gridAlgebras 𝒯 x) :
    Subcomplex.range (rowAlgToGrids P.pointedProj x) ≤
      mapsOver ((gridsToOpens n m).app (op x) ≫ OpenFam.proj _)
        (P.pointedProj.app ((rowIndex n m).obj x)) (P.gridAlgebras 𝒯 x) := by
  refine le_inf ?_ (range_le_fullSubcomplex _ h)
  rw [← rowAlgToMaps_ι]
  rintro Δ _ ⟨M, rfl⟩
  exact ((rowAlgToMaps P.pointedProj x).app _ M).2.1

/-- Restriction to grids, from composite algebras to the restrictions of constructible factorization
algebras, if every composite algebra gives such a restriction. -/
def algebrasToGrids (h : ∀ M, onGrids (π := P.pointedProj) M ∈ P.gridAlgebras 𝒯 x) :
    (rowAlg P.pointedProj n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) ⟶
      (P.gridCategories 𝒯).obj x :=
  Subcomplex.lift _ (P.range_rowAlgToGrids_le h)

/-- **Restriction of composite algebras to grids is an equivalence** if the composite algebras are,
up to equivalence, the restrictions of constructible factorization algebras. -/
theorem isEquivalence_algebrasToGrids
    (h : ∀ M, onGrids (π := P.pointedProj) M ∈ P.gridAlgebras 𝒯 x)
    (h' : ∀ A ∈ P.pointedRowAlgebras 𝒯 x, ∃ M, AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj x)) (onGrids (π := P.pointedProj) M)
        ((gridsToOpens n m).app (op x) ≫ A)) :
    InfinityCat.IsEquivalence (P.algebrasToGrids h) := by
  have hq := (P.isPointedObjects ((rowIndex n m).obj x)).1
  have := hq.isCoCartesianFibration.1
  have := P.quasicategory_pointedRows ((rowIndex n m).obj x)
  refine isEquivalence_of_rowAlg_grids (π := P.pointedProj) (k := x.1) (X := x.2)
    (l := ((rowIndex n m).obj x).unop) hq (A := P.gridAlgebras 𝒯 x) (κ := P.algebrasToGrids h) rfl
      fun a ⟨A, hA, e⟩ _ => ?_
  obtain ⟨M, hM⟩ := h' A hA
  exact ⟨M, AreNaturallyEquivalentOver.trans_of_nerve (C := FinPtd.{u}) hM e⟩

end Grids

variable {X : Stratification n m} {r : ℕ}

section Tuples

variable (h : ∀ r : ℕ, InfinityCat.IsEquivalence (Pi.lift fun β : Fin r =>
    (factorizationCategories P.proj 𝒯 (P.isRowPresentation.1 _)).map
      (Prod.mkHom (segalMorphism r β) (𝟙 X))))

include h

/-- If the constructible factorization algebras on `r` copies are tuples of such algebras on single
copies, then so are those with values in pointed objects. -/
theorem isEquivalence_piLift_pointedFactorizationCategories :
    InfinityCat.IsEquivalence (Pi.lift fun β : Fin r =>
      (P.pointedFactorizationCategories 𝒯).map (Prod.mkHom (segalMorphism r β) (𝟙 X))) :=
  (isEquivalence_piLift_map_iff (P.forgetPointings 𝒯) (P.isEquivalence_forgetPointings 𝒯 _)
    fun _ => P.isEquivalence_forgetPointings 𝒯 _).2 (h r)

theorem exists_mem_pointedRowAlgebras_of_copies
    {A : Fin r → ((opens n m).obj (op (((1 : ℕ) : SegalGamma), X)) ⟶
      (rowIndex n m ⋙ P.pointedRows).obj (((1 : ℕ) : SegalGamma), X))}
    (hA : ∀ β, A β ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X)) :
    ∃ A' ∈ P.pointedRowAlgebras 𝒯 ((r : SegalGamma), X), ∀ β, AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
      ((opens n m).map (Prod.mkHom (segalMorphism r β) (𝟙 X)).op ≫ A' ≫
        (rowIndex n m ⋙ P.pointedRows).map (Prod.mkHom (segalMorphism r β) (𝟙 X))) (A β) := by
  have := (P.isPointedObjects ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X))).1.1.1
  have := fun x => (P.isEquivalence_forgetPointings 𝒯 x).1
  obtain ⟨y, hy⟩ := exists_of_isEquivalence_piLift
    (P.isEquivalence_piLift_pointedFactorizationCategories h (r := r))
      fun β => ⟨homVertexEquiv _ _ (A β), homVertexEquiv_mem_mapsOver (hA β)
        (P.comp_pointedProj_of_mem (hA β))⟩
  refine ⟨(homVertexEquiv _ _).symm y.1, (vertex_mem_fullSubcomplex_iff _).1 y.2.2, fun β => ?_⟩
  obtain ⟨e, he⟩ := hy β
  exact areNaturallyEquivalentOver_of_edge (q := P.pointedProj.app _) he

/-- If composite algebras on single copies give constructible factorization algebras, then so do
those on `r` copies. -/
theorem onGrids_mem_gridAlgebras_of_copies
    (h₁ : ∀ M, onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M ∈
      P.gridAlgebras 𝒯 _) (M) :
    onGrids (π := P.pointedProj) (x := ((r : SegalGamma), X)) M ∈ P.gridAlgebras 𝒯 _ := by
  have hq := (P.isPointedObjects ((rowIndex n m).obj ((r : SegalGamma), X))).1
  have := P.quasicategory_pointedRows ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X))
  choose A hA e using fun β : Fin r => h₁ ((Bridge.rowAlgMap P.isAlgRows
    ((rowIndex n m).obj ((r : SegalGamma), X)).unop X.shape (segalMorphism r β)).app _ M)
  obtain ⟨A', hA', e'⟩ := P.exists_mem_pointedRowAlgebras_of_copies h hA
  refine ⟨A', hA', areNaturallyEquivalentOver_of_copies hq
    (P.gridsToOpens_comp_mem_deltaPowerMaps hA') onGrids_mem_deltaPowerMaps fun β => ?_⟩
  have h₂ := AreNaturallyEquivalentOver.trans_of_nerve (C := FinPtd.{u}) ((e' β
    ).precomp_of_quasicategory ((gridsToOpens n m).app (op (((1 : ℕ) : SegalGamma), X)))) (e β)
  rw [onGrids_rowAlgMap] at h₂
  rw [Category.assoc, (gridsToOpens n m).naturality_assoc]
  exact h₂

end Tuples

/-- If constructible factorization algebras on single copies give composite algebras, then so do
those on `r` copies. -/
theorem exists_onGrids_of_copies (hn : 1 ≤ n)
    (h : ∀ A ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X), ∃ M, AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
        (onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M)
          ((gridsToOpens n m).app _ ≫ A))
    {A} (hA : A ∈ P.pointedRowAlgebras 𝒯 ((r : SegalGamma), X)) : ∃ M, AreNaturallyEquivalentOver
      (P.pointedProj.app ((rowIndex n m).obj ((r : SegalGamma), X)))
        (onGrids (π := P.pointedProj) (x := ((r : SegalGamma), X)) M)
          ((gridsToOpens n m).app _ ≫ A) := by
  have hπ := fun l => (P.isPointedObjects l).1
  let l := ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)).unop
  have := fun k => Bridge.quasicategory_rowAlg hπ (n := n) k X.shape l
  have := quasicategory_pi fun _ : Fin r =>
    (rowAlg P.pointedProj n ((1 : ℕ) : SegalGamma) X.shape l : SSet.{u})
  have := P.quasicategory_pointedRows ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X))
  choose M hM using fun β : Fin r => h _ (map_comp_mem_pointedRowAlgebras
    (Prod.mkHom (segalMorphism r β) (𝟙 X)) hA)
  have hS := Bridge.isCategoricalEquivalence_lift_rowAlgMap hπ P.isAlgRows hn
    P.isPointedMoritaRows.2.1 X.shape l r
  obtain ⟨M', hM'⟩ :=
    exists_of_isEquivalence_piLift ((isEquivalence_iff_isCategoricalEquivalence _).2 hS) M
  refine ⟨M', areNaturallyEquivalentOver_of_copies (hπ _) onGrids_mem_deltaPowerMaps
    (P.gridsToOpens_comp_mem_deltaPowerMaps hA) fun β => ?_⟩
  obtain ⟨e, he⟩ := hM' β
  have h₁ := AreNaturallyEquivalentOver.trans_of_nerve (C := FinPtd.{u})
    (areNaturallyEquivalentOver_onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X))
      (hπ _) he) (hM β)
  rw [Category.assoc, (gridsToOpens n m).naturality_assoc,
    ← onGrids_rowAlgMap X (segalMorphism r β) P.isAlgRows M']
  exact h₁

/-- If restriction of composite algebras to grids is an equivalence for all numbers of copies, then
the maps out of `r` copies of grids are tuples of maps out of single copies. -/
theorem isEquivalence_piLift_gridCategories (hn : 1 ≤ n)
    (h : ∀ (r : ℕ) M, onGrids (π := P.pointedProj) (x := ((r : SegalGamma), X)) M ∈
      P.gridAlgebras 𝒯 _)
    (hE : ∀ r : ℕ, InfinityCat.IsEquivalence (P.algebrasToGrids (h r))) :
    InfinityCat.IsEquivalence (Pi.lift fun β : Fin r =>
      (P.gridCategories 𝒯).map (Prod.mkHom (segalMorphism r β) (𝟙 X))) := by
  let x₁ : SegalGamma × Stratification n m := (((1 : ℕ) : SegalGamma), X)
  have := fun r : ℕ => (hE r).1
  have := fun r : ℕ => (hE r).2.1
  have := quasicategory_pi fun _ : Fin r => (P.gridCategories 𝒯).obj x₁
  have e (r : ℕ) := (isEquivalence_iff_isCategoricalEquivalence _).1 (hE r)
  refine (isEquivalence_iff_isCategoricalEquivalence _).2 ((isCategoricalEquivalence_piLift_iff
    (e r) (fun _ : Fin r => e 1) (fun β => Bridge.rowAlgMap P.isAlgRows ((rowIndex n m).obj x₁).unop
      X.shape (segalMorphism r β)) _ fun β => ?_).1 (Bridge.isCategoricalEquivalence_lift_rowAlgMap
        (fun l => (P.isPointedObjects l).1) P.isAlgRows hn P.isPointedMoritaRows.2.1 X.shape _ r))
  exact (cancel_mono (mapsOver ((gridsToOpens n m).app (op x₁) ≫ OpenFam.proj _)
    (P.pointedProj.app ((rowIndex n m).obj x₁)) (P.gridAlgebras 𝒯 x₁)).ι).1
      (rowAlgMap_comp_rowAlgToGrids X (segalMorphism r β) P.isAlgRows)

/-- **The comparison of composite algebras with constructible factorization algebras is reduced to
single copies of `ℝⁿ`**: suppose that the constructible factorization algebras on `r` copies are
tuples of such algebras on single copies, that on single copies the composite algebras and the
constructible factorization algebras have the same restrictions to grids, up to equivalence, and
that restriction to grids is an equivalence on the latter.  Then the levels of the `Γ`-object of
composite algebras are the spaces of chains of maps between constructible factorization algebras. -/
theorem areWeaklyEquivalent_factorizationSpaces_of_copies (hn : 1 ≤ n)
    (h : ∀ (X : Stratification n m) (r : ℕ), InfinityCat.IsEquivalence (Pi.lift fun β : Fin r =>
      (factorizationCategories P.proj 𝒯 (P.isRowPresentation.1 _)).map
        (Prod.mkHom (segalMorphism r β) (𝟙 X))))
    (h₁ : ∀ (X : Stratification n m) M, onGrids (π := P.pointedProj)
      (x := (((1 : ℕ) : SegalGamma), X)) M ∈ P.gridAlgebras 𝒯 _)
    (h₂ : ∀ (X : Stratification n m), ∀ A ∈ P.pointedRowAlgebras 𝒯 (((1 : ℕ) : SegalGamma), X),
      ∃ M, AreNaturallyEquivalentOver
        (P.pointedProj.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
          (onGrids (π := P.pointedProj) (x := (((1 : ℕ) : SegalGamma), X)) M)
            ((gridsToOpens n m).app _ ≫ A))
    (h₃ : ∀ X : Stratification n m, InfinityCat.IsEquivalence
      ((P.restrictToGrids 𝒯).app (((1 : ℕ) : SegalGamma), X))) :
    CobordismProgram.AreWeaklyEquivalent
      ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj P.algebras)
      (factorizationSpaces P.proj 𝒯 (P.isRowPresentation.1 _)) := by
  have h₄ (X : Stratification n m) (r : ℕ) (M) :=
    P.onGrids_mem_gridAlgebras_of_copies (h X) (h₁ X) (r := r) M
  have hE (X : Stratification n m) (r : ℕ) := P.isEquivalence_algebrasToGrids (h₄ X r)
    fun A hA => P.exists_onGrids_of_copies hn (h₂ X) hA
  exact P.areWeaklyEquivalent_factorizationSpaces 𝒯 (fun x => P.algebrasToGrids (h₄ x.2 x.1))
    (fun _ => rfl) (fun x => hE x.2 x.1) fun x => isEquivalence_app_of_piLift (P.restrictToGrids 𝒯)
      (P.isEquivalence_piLift_pointedFactorizationCategories (h x.2) (r := x.1))
      (P.isEquivalence_piLift_gridCategories hn (h₄ x.2) (hE x.2) (r := x.1)) fun _ => h₃ x.2

end HigherCat.PointedPresentation
