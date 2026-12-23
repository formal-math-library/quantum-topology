import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.Proofs.MapsOverSquares
import Canon.Lemmas.PointedMorita.Proofs.AlignedLocalization
import Canon.Lemmas.PointedMorita.Proofs.GridCells
import Canon.Lemmas.PointedMorita.Proofs.GridEquivalence

/-!
# Maps from aligned families of boxes are maps from grids

Let `X` be a stratification of `ℝⁿ` and let the unit of a symmetric monoidal infinity-category be
initial.  A map from the aligned families of boxes that comes from an algebra on families of cells
is determined by its values on the grids over `X`.  More precisely, restriction to grids is an
equivalence from the infinity-category of such maps to that of their restrictions.

## Main definitions

* `FactorizationHomology.Stratification.Aligned n`: the category of aligned families of boxes.

## Main results

* `FactorizationHomology.Stratification.isEquivalence_mapsOverMap_gridsAligned`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ}

/-- The families of open subsets of `ℝⁿ` that consist of aligned boxes. -/
abbrev Aligned (n : ℕ) : Type u :=
  (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory

/-- The cells of aligned families of boxes, among all families of cells. -/
abbrev cellsOfAligned (X : Stratification n m) :
    Aligned.{u} n ⥤ (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory :=
  ObjectProperty.lift ⊤ (cellsOfOpens X.cut) fun _ => trivial

/-- The shapes of grids, among all objects over the shape of a stratification. -/
abbrev gridsToFull (X : Stratification n m) :
    Grids.{u} X ⥤ (⊤ : ObjectProperty (Over (DeltaN.of.{u} X.shape))).FullSubcategoryᵒᵖ :=
  Grid.toOver ⋙ (ObjectProperty.topEquivalence _).inverse.op

/-- The families of cells are a localization of the aligned families of boxes. -/
theorem isLocalizationAt_cellsOfAligned (X : Stratification n m) : IsLocalizationAt
    (nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (cellsOfAligned.{u} X)))
    (nerveMap (cellsOfAligned X)) :=
  isLocalizationAt_cells X.cut X.strictMono_cut
    ((BoxTuple.boxesOf BoxTuple.IsAligned).asEquivalence.trans
      (ObjectProperty.topEquivalence _).symm) (Iso.refl _)

/-- The objects over the shape of a stratification are a localization of the grids. -/
theorem isLocalizationAt_gridsToFull (X : Stratification n m) : IsLocalizationAt
    (fun e : (nerve (Grids.{u} X)) _⦋1⦌ => Grid.Enlarges (ComposableArrows.hom e))
    (nerveMap (gridsToFull X)) :=
  isLocalizationAt_comp_of_isEquivalence
    (Grid.isLocalizationAt_toOver X.leftEnd_lt_rightEnd X.monotone_leftEnd X.monotone_rightEnd)
    (CoherentNerve.isEquivalence_nerveMap (ObjectProperty.topEquivalence _).symm.op)

/-- The cells of the boxes of a grid are the cells of its shape, over pointed finite sets. -/
theorem areNaturallyEquivalentOver_gridsAligned (X : Stratification n m) :
    AreNaturallyEquivalentOver
      (nerveMap ((⊤ : ObjectProperty (CellFamily.{u} X.shape)).ι ⋙ CellFamily.index X.shape))
      (nerveMap (gridsAligned X) ≫ nerveMap (cellsOfAligned X))
      (nerveMap (gridsToFull X) ≫ nerveMap (fitTogether_top.{u} (K := X.shape)).fullToFamily) := by
  let P := (⊤ : ObjectProperty (CellFamily.{u} X.shape)).ι ⋙ CellFamily.index X.shape
  have : InnerFibration (nerveMap P) := InfinityCat.innerFibration_nerveMap P
  let i : gridsAligned.{u} X ⋙ cellsOfAligned X ≅ gridsToFull X ⋙ fitTogether_top.fullToFamily :=
    NatIso.ofComponents (fun g => ObjectProperty.isoMk _ ((gridsAlignedIso X).app g)) fun f =>
      ObjectProperty.hom_ext _ ((gridsAlignedIso X).hom.naturality f)
  exact areNaturallyEquivalentOver_of_natTrans (P := P) (N := 𝟙 _) i.hom rfl rfl
    (Category.id_comp _) fun g => isInvertibleEdge_edgeMk_of_isIso (i.hom.app g)

/-- **Maps from aligned families of boxes are maps from grids**, if they come from algebras on
families of cells: restriction to grids is an equivalence from the infinity-category of the maps in
`A` to that of the maps in `A'`, if the latter are the restrictions of the former, up to
equivalence. -/
theorem isEquivalence_mapsOverMap_gridsAligned (X : Stratification n m)
    (C : SymmetricMonoidalInfinityCategory.{u}) (hu : HasInitialUnit C.proj)
    {A : Set (nerve (Aligned.{u} n) ⟶ C.total)} {A' : Set (nerve (Grids.{u} X) ⟶ C.total)}
    (hA : ∀ a ∈ A, a ≫ C.proj = nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _ →
      ∃ N : nerve (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory ⟶ C.total,
        CellFamily.IsAlgebra C.proj N ∧
          AreNaturallyEquivalentOver C.proj (nerveMap (cellsOfAligned X) ≫ N) a)
    (h : ∀ a ∈ A, nerveMap (gridsAligned X) ≫ a ≫ 𝟙 C.total ∈ A')
    (hA' : ∀ a' ∈ A', a' ≫ C.proj = nerveMap (gridsFam X) ≫ OpenFam.proj _ →
      ∃ a ∈ A, a ≫ C.proj = nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _ ∧
        AreNaturallyEquivalentOver C.proj (nerveMap (gridsAligned X) ≫ a) a') :
    IsEquivalence (mapsOverMap (p := nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _)
      (p' := nerveMap (gridsFam X) ≫ OpenFam.proj _) (nerveMap (gridsAligned X)) (𝟙 C.total) rfl
      (Category.id_comp C.proj) h) := by
  have hq := C.isSymmetricMonoidal
  have hqc := hq.isCoCartesianFibration
  have := hqc.1
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hqc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  let r : nerve (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory ⟶ NFin.{u} :=
    nerveMap (ObjectProperty.ι _ ⋙ CellFamily.index X.shape)
  let φ := nerveMap (fitTogether_top.{u} (K := X.shape)).fullToFamily
  let B : Set (nerve (⊤ : ObjectProperty (CellFamily.{u} X.shape)).FullSubcategory ⟶ C.total) :=
    {N | CellFamily.IsAlgebra C.proj N}
  let B' : Set (nerve (⊤ : ObjectProperty (Over (DeltaN.of.{u} X.shape))).FullSubcategoryᵒᵖ ⟶
    C.total) := {M | M ∈ gridAlgebras _ C.proj ∧ M ≫ C.proj = φ ≫ r}
  let A₁ : Set (nerve (Aligned.{u} n) ⟶ C.total) := {a | ∃ N ∈ B,
    AreNaturallyEquivalentOver C.proj (nerveMap (cellsOfAligned X) ≫ N) a}
  let A₁' : Set (nerve (Grids.{u} X) ⟶ C.total) := {a | ∃ M ∈ B',
    AreNaturallyEquivalentOver C.proj (nerveMap (gridsToFull X) ≫ M) a}
  have k : ∀ N ∈ B, nerveMap (cellsOfAligned X) ≫ N ≫ 𝟙 C.total ∈ A₁ := fun N hN =>
    ⟨N, hN, (Category.comp_id N).symm ▸ .refl_of_quasicategory _ _⟩
  have k' : ∀ M ∈ B', nerveMap (gridsToFull X) ≫ M ≫ 𝟙 C.total ∈ A₁' := fun M hM =>
    ⟨M, hM, (Category.comp_id M).symm ▸ .refl_of_quasicategory _ _⟩
  have l : ∀ N ∈ B, φ ≫ N ≫ 𝟙 C.total ∈ B' := fun N hN => by
    rw [Category.comp_id]
    exact ⟨fun _ _ => fitTogether_top.isCoCartesianEdge_fullToFamily hq hN,
      (Category.assoc _ _ _).trans (congrArg (φ ≫ ·) hN.comp_eq)⟩
  have h₁ := isEquivalence_mapsOverMap_of_isLocalizationAt (h := k) (p := r)
    (isLocalizationAt_cellsOfAligned X) hqc rfl fun a ⟨N, hN, e⟩ _ => ⟨N, hN, hN.comp_eq, e⟩
  have h₂ := isEquivalence_mapsOverMap_of_isLocalizationAt (h := k') (p := φ ≫ r)
    (isLocalizationAt_gridsToFull X) hqc rfl fun a ⟨M, hM, e⟩ _ => ⟨M, hM, hM.2, e⟩
  have h₃ := isEquivalence_mapsOverMap_of_subset (h := l)
    (fitTogether_top.isEquivalence_fullToFamily C hu) (fun _ h _ => h) (fun _ h _ => h.1)
    fun M hM _ => by
      obtain ⟨N, hN, e⟩ := fitTogether_top.exists_isAlgebra hq hu hM.2 (@hM.1)
      exact ⟨N, hN, hN.comp_eq, (Category.comp_id N).symm ▸ e⟩
  have e := areNaturallyEquivalentOver_gridsAligned X
  have hb : ∀ a ∈ A₁, nerveMap (gridsAligned X) ≫ a ≫ 𝟙 C.total ∈ A₁' := fun a ⟨N, hN, ha⟩ => by
    refine ⟨φ ≫ N ≫ 𝟙 _, l N hN, ?_⟩
    rw [Category.comp_id, Category.comp_id]
    exact CatTransfer.areNaturallyEquivalentOver_trans hqc
      (CatTransfer.areNaturallyEquivalentOver_symm hqc (e.postcomp_of_quasicategory N hN.comp_eq))
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ ha)
  refine isEquivalence_mapsOverMap_of_subset
    (isEquivalence_mapsOverMap_of_square (h := hb) (hF := rfl) e h₁ h₃ h₂) hA (fun a' ha' hq' => ?_)
      fun a' ha' hq' => ?_
  · obtain ⟨a, ha, haq, he⟩ := hA' a' ha' hq'
    obtain ⟨M, hM, hMa⟩ := hb a (hA a ha haq)
    rw [Category.comp_id] at hMa
    exact ⟨M, hM, CatTransfer.areNaturallyEquivalentOver_trans hqc hMa he⟩
  · obtain ⟨a, ha, haq, he⟩ := hA' a' ha' hq'
    exact ⟨a, ha, haq, (Category.comp_id a).symm ▸ he⟩

end FactorizationHomology.Stratification
