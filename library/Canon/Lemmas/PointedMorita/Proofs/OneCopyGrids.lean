import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.Proofs.MapsOverSquares
import Canon.Lemmas.PointedMorita.Proofs.CopiesComparison
import Canon.Lemmas.PointedMorita.Proofs.EuclideanGrids
import Canon.Lemmas.PointedMorita.Proofs.OneCopyAlgebras

/-!
# Restriction to grids on one copy of `ℝⁿ`

Constructible factorization algebras on `ℝⁿ` are determined by their restrictions to grids.  So the
same holds for one copy of `ℝⁿ`, where a grid comes with a map out of a one-element set.

## Main results

* `HigherCat.PointedPresentation.isEquivalence_restrictToGrids_one`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} (P : PointedPresentation S n B)

/-- **Restriction to grids is an equivalence on constructible factorization algebras on one copy of
`ℝⁿ`.** -/
theorem isEquivalence_restrictToGrids_one (hP : P.HasSiftedColimits) (𝒯 : Set (Set (Fin n)))
    (X : Stratification n m) :
    InfinityCat.IsEquivalence ((P.restrictToGrids 𝒯).app (((1 : ℕ) : SegalGamma), X)) := by
  let x : SegalGamma × Stratification n m := (((1 : ℕ) : SegalGamma), X)
  let l := (rowIndex n m).obj x
  have hq := (P.isPointedObjects l).1
  have := hq.isCoCartesianFibration.1
  have := P.quasicategory_pointedRows l
  let A' : Set (nerve (Grids.{u + 1} X) ⟶ P.pointedRows.obj l) :=
    {a' | ∃ a ∈ P.euclideanAlgebras 𝒯 X l,
      AreNaturallyEquivalentOver (P.pointedProj.app l) (nerveMap (gridsFam X) ≫ a) a'}
  -- restriction to `ℝⁿ`, and from there to grids
  let F := nerveMap (OpenFam.mapOpens (ofOneCopy.{u + 1} n) (isPreimageMap_ofOneCopy n).disjoint)
  have hF : ∀ a ∈ P.euclideanAlgebras 𝒯 X l, F ≫ a ∈ P.pointedRowAlgebras 𝒯 x := fun a ha =>
    P.mem_pointedRowAlgebras_iff.2 ((congrArg (· ∈ P.euclideanAlgebras 𝒯 X l)
      (nerveMap_oneCopy_comp_assoc n a)).mpr ha)
  have e₁ : InfinityCat.IsEquivalence (mapsOverMap (p := OpenFam.proj _) (p' := OpenFam.proj _)
      (q := P.pointedProj.app l) (A := P.pointedRowAlgebras 𝒯 x) (A' := P.euclideanAlgebras 𝒯 X l)
        (nerveMap (oneCopy n)) (𝟙 _) rfl (Category.id_comp _) fun a ha =>
          P.mem_pointedRowAlgebras_iff.1 ha) :=
    isEquivalence_mapsOverMap_of_inverse (nerveMap_oneCopy_comp n) (nerveMap_ofOneCopy_comp n) hF
  have e₂ := P.isEquivalence_mapsOverMap_gridsFam hP (𝒯 := 𝒯) (X := X) (l := l) (A' := A')
    (h := fun a ha => ⟨a, ha, .refl_of_quasicategory _ _⟩) fun a' ha' _ => ha'
  -- restriction to the grids in one copy, and from there to the identity of `⟨1⟩`
  let i := atObject (Under.mk (𝟙 (FinPtd.ofGamma.{u + 1}.obj (1 : ℕ)))) ((gridNerve n m).obj (op X))
  have hi : i ≫ (gridsToOpens n m).app (op x) = nerveMap (gridsFam X) ≫ nerveMap (oneCopy n) :=
    atObject_comp_gridsToOpens X
  have hi' (A : (opens n m).obj (op x) ⟶ P.pointedRows.obj l) :
      i ≫ (gridsToOpens n m).app (op x) ≫ A = nerveMap (gridsFam X) ≫ nerveMap (oneCopy n) ≫ A :=
    congrArg (· ≫ A) hi
  have h₁ : ∀ A ∈ P.pointedRowAlgebras 𝒯 x, (gridsToOpens n m).app (op x) ≫ A ∈
      P.gridAlgebras 𝒯 x := fun A hA => ⟨A, hA, .refl_of_quasicategory _ _⟩
  have h₂ : ∀ a ∈ P.gridAlgebras 𝒯 x, i ≫ a ≫ 𝟙 _ ∈ A' := fun a ⟨A, hA, e⟩ =>
    ⟨_, P.mem_pointedRowAlgebras_iff.1 hA,
      (congrArg₂ (AreNaturallyEquivalentOver (P.pointedProj.app l)) (hi' A)
        (congrArg (i ≫ ·) (Category.comp_id a).symm)).mp (e.precomp_of_quasicategory i)⟩
  have h₃ : ∀ a ∈ P.gridAlgebras 𝒯 x, ∀ e o, IsCoCartesianEdge (P.pointedProj.app l)
      (a.app (op ⦋1⦌) (e, ((gridNerve n m).obj (op X)).σ 0 o)) := fun a ⟨A, hA, e⟩ e' o =>
    (e.isCoCartesianEdge_app_iff hq.isCoCartesianFibration _).1
      ((P.gridsToOpens_comp_mem_deltaPowerMaps hA).2 e' o)
  have e₃ : InfinityCat.IsEquivalence (mapsOverMap
      (p := (gridsToOpens n m).app (op x) ≫ OpenFam.proj _)
      (p' := nerveMap (gridsFam X) ≫ OpenFam.proj _) (q := P.pointedProj.app l)
      (A := P.gridAlgebras 𝒯 x) (A' := A') i (𝟙 _) (congrArg (· ≫ OpenFam.proj _) hi)
        (Category.id_comp _) h₂) := by
    refine isEquivalence_mapsOverMap_initial hq.isCoCartesianFibration Under.mkIdInitial _
      (fun a ha _ => h₃ a ha) fun a' ha' _ => ?_
    obtain ⟨a, ha, e⟩ := ha'
    refine ⟨(gridsToOpens n m).app (op x) ≫ F ≫ a, h₁ _ (hF a ha), ?_, ?_⟩
    · exact (Category.assoc _ _ _).trans (congrArg ((gridsToOpens n m).app (op x) ≫ ·)
        (P.comp_pointedProj_of_mem (hF a ha)))
    · exact (congrArg (AreNaturallyEquivalentOver (P.pointedProj.app l) · a') ((hi' (F ≫ a)).trans
        (congrArg (nerveMap (gridsFam X) ≫ ·) (nerveMap_oneCopy_comp_assoc n a)))).mpr e
  exact isEquivalence_mapsOverMap_of_comm (q := P.pointedProj.app l) (r := OpenFam.proj _)
    (L := (gridsToOpens n m).app (op x)) hi (hL := rfl) (k := h₁) e₃ e₁ e₂

end HigherCat.PointedPresentation
