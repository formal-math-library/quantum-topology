import Canon.Lemmas.PointedMorita.EuclideanAlgebras
import Canon.Lemmas.PointedMorita.Proofs.AlignedGrids
import Canon.Lemmas.PointedMorita.Proofs.AlignedRestriction
import Canon.Lemmas.PointedMorita.Proofs.ExtendedRows
import Canon.Lemmas.PointedMorita.Proofs.GridComparison
import Canon.Lemmas.PointedMorita.Proofs.RowCellValues

/-!
# Constructible factorization algebras are determined on grids

A constructible factorization algebra on `ℝⁿ`, with values in a row of pointed objects, is
determined by its values on the families of boxes of grids.  For it is a left Kan extension from the
aligned families of boxes, and on these it has the values of an algebra on families of cells, which
the grids see.

## Main definitions

* `HigherCat.PointedPresentation.alignedAlgebras`: constructible factorization algebras on aligned
  families of boxes.

## Main results

* `HigherCat.PointedPresentation.isEquivalence_mapsOverMap_gridsFam`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

/-- The empty family of boxes. -/
def FactorizationHomology.Stratification.emptyAligned (n : ℕ) : Aligned.{u} n :=
  ⟨⟨0, Fin.elim0⟩, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- The empty family of boxes is initial. -/
def FactorizationHomology.Stratification.alignedInitial (n : ℕ) :
    Limits.IsInitial (emptyAligned.{u} n) :=
  Limits.IsInitial.isInitialOfObj (ObjectProperty.ι _) _ (openFamInitial _)

namespace HigherCat.PointedPresentation

variable {m n : ℕ}

section

variable {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {P : PointedPresentation S n B}
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m} {l : (Fin m → SimplexCategory)ᵒᵖ}

theorem comp_proj_of_mem_constructibleAlgebras
    {a : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.rows.obj l}
    (ha : a ∈ P.constructibleAlgebras 𝒯 X l) : a ≫ P.proj.app l = OpenFam.proj _ := by
  obtain ⟨A, hA, rfl⟩ := ha
  exact (P.isOperadMap_rows hA.1.1 _).1

theorem comp_proj_of_mem_euclideanAlgebras
    {a : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj l}
    (ha : a ∈ P.euclideanAlgebras 𝒯 X l) : a ≫ P.pointedProj.app l = OpenFam.proj _ := by
  rw [← (P.isPointedObjects l).2.1.1, ← Category.assoc]
  exact comp_proj_of_mem_constructibleAlgebras ha

theorem quasicategory_rows (P : PointedPresentation S n B) (l : (Fin m → SimplexCategory)ᵒᵖ) :
    Quasicategory (P.rows.obj l) := by
  have := (P.isRowPresentation.1 l).1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  exact quasicategory_of_innerFibration (Y := NFin.{u}) (P.proj.app l)

variable (P 𝒯 X l) in
/-- The restrictions of constructible factorization algebras to aligned families of boxes, in the
row `l`, up to equivalence. -/
def alignedAlgebras : Set (nerve (Aligned.{u} n) ⟶ P.rows.obj l) :=
  {a | ∃ F ∈ P.constructibleAlgebras 𝒯 X l,
    AreNaturallyEquivalentOver (P.proj.app l) (nerveMap (ObjectProperty.ι _) ≫ F) a}

theorem comp_proj_of_mem_alignedAlgebras {a : nerve (Aligned.{u} n) ⟶ P.rows.obj l}
    (ha : a ∈ P.alignedAlgebras 𝒯 X l) :
    a ≫ P.proj.app l = nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _ := by
  obtain ⟨F, hF, e⟩ := ha
  exact (CatTransfer.comp_eq_of_areNaturallyEquivalentOver e).trans ((Category.assoc _ _ _).trans
    (congrArg (nerveMap (ObjectProperty.ι _) ≫ ·) (comp_proj_of_mem_constructibleAlgebras hF)))

theorem ι_comp_mem_alignedAlgebras {a : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.rows.obj l}
    (ha : a ∈ P.constructibleAlgebras 𝒯 X l) :
    nerveMap (ObjectProperty.ι _) ≫ a ∈ P.alignedAlgebras 𝒯 X l := by
  have := P.quasicategory_rows l
  have := (P.isRowPresentation.1 l).1.1
  exact ⟨_, ha, .refl_of_quasicategory _ _⟩

/-- The values of a constructible factorization algebra on aligned families of boxes come from an
algebra on families of cells, with every pointing and in every row. -/
theorem exists_isAlgebra_of_mem_alignedAlgebras {a : nerve (Aligned.{u} n) ⟶ P.pointedRows.obj l}
    (ha : a ≫ P.forget.app l ∈ P.alignedAlgebras 𝒯 X l) :
    ∃ N : nerve (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory ⟶
        P.pointedRows.obj l,
      CellFamily.IsAlgebra (P.pointedProj.app l) N ∧ AreNaturallyEquivalentOver
        (P.pointedProj.app l) (nerveMap (cellsOfAligned X) ≫ N) a := by
  obtain ⟨F, hF, e⟩ := ha
  have h := P.isPointedObjects l
  have hF' := comp_proj_of_mem_constructibleAlgebras hF
  obtain ⟨F', rfl, -⟩ := h.exists_lift_of_isInitial (P.isRowPresentation.1 l) (openFamInitial _) F
    (ConcreteCategory.congr_hom (NatTrans.congr_app hF' (op ⦋0⦌)) _)
  obtain ⟨A, hA, hAF⟩ := id hF
  obtain ⟨N, hN, e'⟩ := exists_isAlgebra_cells (X := X) hA.1.1 (fun b c hbc h =>
    hA.2 _ _ hbc b.isOpenBox c.isOpenBox (.of_sameLabels h)) hAF
  have := P.quasicategory_pointedRows l
  exact ⟨N, hN, AreNaturallyEquivalentOver.trans_of_nerve e'
    (h.areNaturallyEquivalentOver_of_forget (P.isRowPresentation.1 l) (alignedInitial n)
      (ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (ObjectProperty.ι _) ≫ ·) (comp_proj_of_mem_euclideanAlgebras hF)))
          (op ⦋0⦌)) (nerveEquiv.symm (emptyAligned n))) e)⟩

end

variable {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} {P : PointedPresentation S n B}
  {𝒯 : Set (Set (Fin n))} {X : Stratification n m} {l : (Fin m → SimplexCategory)ᵒᵖ}
  (hP : P.HasSiftedColimits)

include hP

/-- **Constructible factorization algebras are determined on aligned families of boxes.** -/
theorem isEquivalence_mapsOverMap_aligned
    {h : ∀ a ∈ P.constructibleAlgebras 𝒯 X l,
      nerveMap (ObjectProperty.ι _) ≫ a ≫ 𝟙 _ ∈ P.alignedAlgebras 𝒯 X l} :
    IsEquivalence (mapsOverMap (p := OpenFam.proj _) (nerveMap (ObjectProperty.ι _))
      (𝟙 (P.rows.obj l)) rfl (Category.id_comp (P.proj.app l)) h) := by
  have sq := IsPullback.of_hasPullback (P.proj.app l) (OpenFam.proj (ULift.{u + 1} (Fin n → ℝ)))
  refine FactorizationHomology.isEquivalence_mapsOverMap_aligned X.cut X.strictMono_cut
    ⟨_, _, P.isRowPresentation.1 l⟩ sq (fun a ⟨A, hA, ha⟩ => ha ▸ P.isOperadMap_rows hA.1.1 _)
    (fun a ⟨A, hA, ha⟩ => ?_) (fun t ht htp U _ => isColimitOver_cone_isBasic _ hP sq ht htp U)
    fun a' ⟨a, ha, e⟩ _ => ⟨a, ha, comp_proj_of_mem_constructibleAlgebras ha, e⟩
  have hA' : InvertsSameLabels (K := X.shape) X.cut A := fun b c hbc h =>
    hA.2 _ _ hbc b.isOpenBox c.isOpenBox (.of_sameLabels h)
  exact ha ▸ hA'.comp _

/-- Constructible factorization algebras with pointings are determined on aligned families of
boxes. -/
theorem isEquivalence_mapsOverMap_aligned_pointed
    {h : ∀ a ∈ P.euclideanAlgebras 𝒯 X l, nerveMap (ObjectProperty.ι _) ≫ a ≫ 𝟙 _ ∈
      {a | a ≫ P.forget.app l ∈ P.alignedAlgebras 𝒯 X l}} :
    IsEquivalence (mapsOverMap (p := OpenFam.proj _) (nerveMap (ObjectProperty.ι _))
      (𝟙 (P.pointedRows.obj l)) rfl (Category.id_comp (P.pointedProj.app l)) h) := by
  have hl := P.isPointedObjects l
  have hq := P.isRowPresentation.1 l
  have e₁ := hl.isEquivalence_mapsOverMap_openFam hq _ (P.constructibleAlgebras 𝒯 X l)
  have e₂ := hl.isEquivalence_mapsOverMap hq (p := nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _)
    (o := nerveEquiv.symm (emptyAligned n)) (fun m σ hσ =>
      nerve_boundary_extension_of_isInitial (alignedInitial n) m σ hσ) rfl (P.alignedAlgebras 𝒯 X l)
  exact .of_comp_right e₂ ((congrArg IsEquivalence ((cancel_mono (Subcomplex.ι _)).1 rfl)).mpr
    (e₁.comp (isEquivalence_mapsOverMap_aligned hP
      (h := fun _ ha => ι_comp_mem_alignedAlgebras ha))))

/-- **Constructible factorization algebras are determined on grids**: restriction to the boxes of
grids is an equivalence from the infinity-category of constructible factorization algebras with
values in a row of pointed objects to that of their restrictions. -/
theorem isEquivalence_mapsOverMap_gridsFam
    {A' : Set (nerve (Grids.{u + 1} X) ⟶ P.pointedRows.obj l)}
    {h : ∀ a ∈ P.euclideanAlgebras 𝒯 X l, nerveMap (gridsFam X) ≫ a ≫ 𝟙 _ ∈ A'}
    (hA' : ∀ a' ∈ A', a' ≫ P.pointedProj.app l = nerveMap (gridsFam X) ≫ OpenFam.proj _ →
      ∃ a ∈ P.euclideanAlgebras 𝒯 X l,
        AreNaturallyEquivalentOver (P.pointedProj.app l) (nerveMap (gridsFam X) ≫ a) a') :
    IsEquivalence (mapsOverMap (p := OpenFam.proj _) (nerveMap (gridsFam X))
      (𝟙 (P.pointedRows.obj l)) rfl (Category.id_comp (P.pointedProj.app l)) h) := by
  have := P.quasicategory_pointedRows l
  have hl := P.isPointedObjects l
  have := hl.1.1.1
  let A₁ := {a | a ≫ P.forget.app l ∈ P.alignedAlgebras 𝒯 X l}
  let A₂ := {a' | ∃ a ∈ A₁,
    AreNaturallyEquivalentOver (P.pointedProj.app l) (nerveMap (gridsAligned X) ≫ a) a'}
  have h₁ : ∀ a ∈ P.euclideanAlgebras 𝒯 X l, nerveMap (ObjectProperty.ι _) ≫ a ∈ A₁ := fun a ha =>
    ι_comp_mem_alignedAlgebras (X := X) (𝒯 := 𝒯) ha
  have h₂ : ∀ a ∈ A₁, nerveMap (gridsAligned X) ≫ a ∈ A₂ := fun a ha =>
    ⟨a, ha, .refl_of_quasicategory _ _⟩
  have e₁ := isEquivalence_mapsOverMap_aligned_pointed hP (𝒯 := 𝒯) (X := X) (h := h₁)
  have e₂ := isEquivalence_mapsOverMap_gridsAligned X ⟨_, _, hl.1⟩ hl.2.2.2.2 (A := A₁) (A' := A₂)
    (fun a ha _ => exists_isAlgebra_of_mem_alignedAlgebras ha) h₂ fun a' ⟨a, ha, e⟩ _ => ⟨a, ha, by
      have h := comp_proj_of_mem_alignedAlgebras ha
      rwa [Category.assoc, hl.2.1.1] at h, e⟩
  refine isEquivalence_mapsOverMap_of_subset (A₁ := P.euclideanAlgebras 𝒯 X l) (A₁' := A₂)
    (h₁ := fun a ha => h₂ _ (h₁ a ha)) ?_ (fun _ ha _ => ha) (fun a' ha' h' => ?_)
      fun a' ha' h' => ?_
  · exact (congrArg IsEquivalence ((cancel_mono (Subcomplex.ι _)).1 rfl)).mpr (e₁.comp e₂)
  · obtain ⟨F, hF, e⟩ := hA' a' ha' h'
    exact ⟨_, h₁ F hF, e⟩
  · obtain ⟨F, hF, e⟩ := hA' a' ha' h'
    exact ⟨F, hF, comp_proj_of_mem_euclideanAlgebras hF, e⟩

end HigherCat.PointedPresentation
