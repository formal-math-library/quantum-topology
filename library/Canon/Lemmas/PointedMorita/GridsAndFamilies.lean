import Canon.Lemmas.InfinityCat.NatTransOver
import Canon.Lemmas.PointedMorita.BasicFamily
import Canon.Lemmas.PointedMorita.Supports

/-!
# Algebras on full grids are algebras on families of cells

Let the unit of a symmetric monoidal infinity-category be initial.  An algebra on the full grids
over `K` extends to grids with occupied cells, since the unit can be put in the empty ones.  Its
value on a grid depends only on the family of the occupied cells.  So algebras on full grids are the
same as algebras on families of cells.

## Main definitions

* `FactorizationHomology.FitTogether P T`: a property `P` of grids over `K` and a property `T` of
  families of cells belong together; for example cellular grids and basic families.
* `FactorizationHomology.FitTogether.fullToFamily`: the functor from grids to the families of their
  cells.

## Main results

* `FactorizationHomology.FitTogether.exists_isAlgebra`: algebras on full grids come from algebras on
  families of cells.
* `FactorizationHomology.FitTogether.areNaturallyEquivalentOver`: an algebra on families of cells is
  determined by its values on full grids.
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat SectionKan

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

namespace CellFamily

theorem hatStep_le_iff (p : CellFamily.{u} K) (a b : Fin p.card) (d : Fin n) :
    hatStep p a d ≤ hatStep p b d ↔ p.row a d ≤ p.row b d := by
  rw [← Fin.castSucc_le_castSucc_iff, castSucc_hatStep, castSucc_hatStep, OrderIso.le_iff_le,
    Cut.le_start_iff]
  exact not_lt (α := ℝ)

variable (p : WideSubcategory (totalMaps (index.{u} K)))

theorem lo_hatGrid (a : Fin p.obj.card) (d : Fin n) :
    ((hatGrid K).obj p).family.lo a d = p.obj.lo a d := by
  change (cutAt p.obj d (hatStep p.obj a d).castSucc).label = _
  rw [castSucc_hatStep, OrderIso.apply_symm_apply]
  rfl

theorem hi_hatGrid (a : Fin p.obj.card) (d : Fin n) :
    ((hatGrid K).obj p).family.hi a d = p.obj.hi a d := by
  change (cutAt p.obj d (hatStep p.obj a d).succ).label = _
  rw [succ_hatStep, OrderIso.apply_symm_apply]
  rfl

/-- The occupied cells of the grid around a family of cells are the cells of the family. -/
def familyIso : ((hatGrid K).obj p).family ≅ p.obj where
  hom := ⟨some, fun a b h d => by
    obtain rfl := Option.some_injective _ h
    exact ⟨(lo_hatGrid p a d).ge, (hi_hatGrid p a d).le⟩, fun a a' b b' h h' d hd => by
    obtain rfl := Option.some_injective _ h
    obtain rfl := Option.some_injective _ h'
    exact (hatStep_le_iff p.obj a a' d).1 (Nat.cast_le.1 hd)⟩
  inv := ⟨some, fun a b h d => by
    obtain rfl := Option.some_injective _ h
    exact ⟨(lo_hatGrid p a d).le, (hi_hatGrid p a d).ge⟩, fun a a' b b' h h' d hd => by
    obtain rfl := Option.some_injective _ h
    obtain rfl := Option.some_injective _ h'
    exact Nat.cast_le.2 ((hatStep_le_iff p.obj a a' d).2 hd)⟩

variable {p} in
theorem familyIso_naturality {p' : WideSubcategory (totalMaps (index.{u} K))} (f : p ⟶ p') :
    (OccupiedGrid.toFamily K).map ((hatGrid K).map f) ≫ (familyIso p').hom =
      (familyIso p).hom ≫ f.1 :=
  hom_ext (funext fun a => Option.bind_fun_some (f.1.1 a))

end CellFamily

/-- A property `P` of grids over `K` and a property `T` of families of cells *fit together* if the
cells of a grid with `P` form a family with `T`, the grid around a family with `T` has `P`, and both
pass to cells. -/
structure FitTogether (P : ObjectProperty (Over (DeltaN.of.{u} K)))
    (T : ObjectProperty (CellFamily.{u} K)) : Prop where
  hasCells : OccupiedGrid.HasCells P
  hasParts : CellFamily.HasParts T
  family (g : OccupiedGrid.{u} K) : P g.over → T g.family
  hatOver (p : CellFamily.{u} K) : T p → P p.hatOver

namespace FitTogether

variable {P : ObjectProperty (Over (DeltaN.of.{u} K))} {T : ObjectProperty (CellFamily.{u} K)}
  (h : FitTogether P T)

/-- The functor that forgets the empty cells of a grid. -/
def toFamily : (OccupiedGrid.On P).FullSubcategory ⥤ T.FullSubcategory :=
  T.lift ((OccupiedGrid.On P).ι ⋙ OccupiedGrid.toFamily K) fun g => h.family g.obj g.property

/-- The functor that sends a grid to the family of all its cells. -/
def fullToFamily : P.FullSubcategoryᵒᵖ ⥤ T.FullSubcategory :=
  OccupiedGrid.fullOn P ⋙ h.toFamily

/-- The maps of families that forget no cell. -/
abbrev totalFamilies (T : ObjectProperty (CellFamily.{u} K)) : MorphismProperty T.FullSubcategory :=
  totalMaps (T.ι ⋙ CellFamily.index K)

/-- The maps of grids that forget no occupied cell. -/
abbrev totalGrids (P : ObjectProperty (Over (DeltaN.of.{u} K))) :
    MorphismProperty (OccupiedGrid.On P).FullSubcategory :=
  totalMaps ((OccupiedGrid.On P).ι ⋙ OccupiedGrid.index K)

/-- The grid around a family of cells. -/
def hatGrid : WideSubcategory (totalFamilies T) ⥤ (OccupiedGrid.On P).FullSubcategory where
  obj x := ⟨(CellFamily.hatGrid K).obj ⟨x.obj.obj⟩, h.hatOver _ x.obj.property⟩
  map {x y} f := ObjectProperty.homMk
    ((CellFamily.hatGrid K).map (X := ⟨x.obj.obj⟩) (Y := ⟨y.obj.obj⟩) ⟨f.1.hom, f.2⟩)
  map_id x := ObjectProperty.hom_ext _ ((CellFamily.hatGrid K).map_id ⟨x.obj.obj⟩)
  map_comp {x y z} f g := ObjectProperty.hom_ext _ ((CellFamily.hatGrid K).map_comp
    (X := ⟨x.obj.obj⟩) (Y := ⟨y.obj.obj⟩) (Z := ⟨z.obj.obj⟩) ⟨f.1.hom, f.2⟩ ⟨g.1.hom, g.2⟩)

/-- The functor that forgets the empty cells, on the maps that forget no occupied cell. -/
def totalFamily : WideSubcategory (totalGrids P) ⥤ WideSubcategory (totalFamilies T) where
  obj g := ⟨h.toFamily.obj g.obj⟩
  map f := ⟨h.toFamily.map f.1, f.2⟩

/-- The map to a grid from the grid around its occupied cells. -/
def fromHat : h.totalFamily ⋙ h.hatGrid ⟶ wideSubcategoryInclusion (totalGrids P) where
  app g := ObjectProperty.homMk ((OccupiedGrid.fromHat K).app ⟨g.obj.obj⟩)
  naturality {g g'} f := ObjectProperty.hom_ext _ ((OccupiedGrid.fromHat K).naturality
    (X := ⟨g.obj.obj⟩) (Y := ⟨g'.obj.obj⟩) ⟨f.1.hom, f.2⟩)

/-- The map to a family of cells from the cells of the grid around it. -/
def familyHom : h.hatGrid ⋙ h.toFamily ⟶ wideSubcategoryInclusion (totalFamilies T) where
  app x := ObjectProperty.homMk (CellFamily.familyIso (K := K) ⟨x.obj.obj⟩).hom
  naturality {x y} f := ObjectProperty.hom_ext _ (CellFamily.familyIso_naturality
    (p := ⟨x.obj.obj⟩) (p' := ⟨y.obj.obj⟩) ⟨f.1.hom, f.2⟩)

instance (x : WideSubcategory (totalFamilies T)) : IsIso (h.familyHom.app x) :=
  (ObjectProperty.isoMk T (X := (h.hatGrid ⋙ h.toFamily).obj x) (Y := x.obj)
    (CellFamily.familyIso (K := K) ⟨x.obj.obj⟩)).isIso_hom

variable {N N' : nerve T.FullSubcategory ⟶ V} (hq : IsSymmetricMonoidal q) (hu : HasInitialUnit q)

include hq

/-- The cells of the grid around a family have the same value as the family. -/
theorem hatGrid_toFamily (hN : N ≫ q = nerveMap (T.ι ⋙ CellFamily.index K)) :
    AreNaturallyEquivalentOver q (nerveMap h.hatGrid ≫ nerveMap h.toFamily ≫ N)
      (nerveMap (wideSubcategoryInclusion (totalFamilies T)) ≫ N) := by
  have : InnerFibration (Y := nerve FinPtd.{u}) q := hq.isCoCartesianFibration.1
  refine areNaturallyEquivalentOver_of_natTrans (q := q) h.familyHom
    (P := T.ι ⋙ CellFamily.index K) rfl rfl hN fun x => ?_
  exact (isInvertibleEdge_edgeMk_of_isIso _).map N

/-- An algebra on families of cells gives one on full grids. -/
theorem isCoCartesianEdge_fullToFamily (hN : CellFamily.IsAlgebra q N) {X Y : P.FullSubcategoryᵒᵖ}
    (f : X ⟶ Y) (hf : DeltaN.IsInert f.unop.hom.left) :
    IsCoCartesianEdge q ((nerve.edgeMk f).map (nerveMap h.fullToFamily ≫ N)).edge := by
  obtain ⟨s, hs⟩ := (OccupiedGrid.isInert_full_map (P.ι.op.map f) hf).exists_undoes
  exact cast (congrArg (fun e => IsCoCartesianEdge q (N.app _ e))
    (InfinityCat.nerveMap_app_mk₁ h.fullToFamily f).symm) (hN.isCoCartesianEdge hq h.hasParts
      (f := h.fullToFamily.map f) (s := ObjectProperty.homMk s) hs)

include hu

/-- An algebra on families of cells gives one on grids with occupied cells. -/
theorem isAlgebra_toFamily (hN : CellFamily.IsAlgebra q N) :
    OccupiedGrid.IsAlgebra q (nerveMap h.toFamily ≫ N) where
  comp_eq := (Category.assoc _ _ _).trans (congrArg (nerveMap h.toFamily ≫ ·) hN.comp_eq)
  isCartesianEdge g := by
    obtain ⟨r, hr⟩ := (OccupiedGrid.isInclusion_toFull g.obj).exists_undoes
    let f : h.toFamily.obj ((OccupiedGrid.fullOn P).obj ((OccupiedGrid.grid P).obj g)) ⟶
      h.toFamily.obj g := ObjectProperty.homMk r
    exact cast (congrArg (fun e => SSet.IsCartesianEdge q (N.app _ e))
      (InfinityCat.nerveMap_app_mk₁ _ _).symm) (hN.isCartesianEdge hq h.hasParts (f := f)
        (s := h.toFamily.map ((OccupiedGrid.gridAdjunction P).unit.app g)) hr hu)
  isCoCartesianEdge f hf :=
    cast (congrArg (fun e => IsCoCartesianEdge q ((nerveMap h.toFamily ≫ N).app _ e))
      (InfinityCat.nerveMap_app_mk₁ (OccupiedGrid.fullOn P) f))
      (h.isCoCartesianEdge_fullToFamily hq hN f hf)

section Grids

variable {M : nerve (OccupiedGrid.On P).FullSubcategory ⟶ V} (hM : OccupiedGrid.IsAlgebra q M)

include hM

/-- A grid has the same value as the grid around its occupied cells. -/
theorem totalFamily_hatGrid :
    AreNaturallyEquivalentOver q (nerveMap h.totalFamily ≫ nerveMap h.hatGrid ≫ M)
      (nerveMap (wideSubcategoryInclusion (totalGrids P)) ≫ M) := by
  have hi : InnerFibration (Y := nerve FinPtd.{u}) q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  refine areNaturallyEquivalentOver_of_natTrans (q := q) h.fromHat
    (P := (OccupiedGrid.On P).ι ⋙ OccupiedGrid.index K) rfl rfl hM.comp_eq fun x => ?_
  refine (isInvertibleEdge_iff_edge _).2 (IsCoCartesianEdge.isInvertibleEdge_of_base hi _
    (hM.isCoCartesianEdge_of_isInert hq hu h.hasCells
      (OccupiedGrid.isInert_fromHat ⟨x.obj.obj⟩)) ?_)
  exact cast (congrArg (nerve FinPtd.{u}).IsInvertibleEdge (hM.app_map (h.fromHat.app x)).symm)
    ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_edgeMk_of_isIso (𝟙 (FinPtd.of x.obj.obj.card))))

/-- **Algebras on grids with occupied cells come from algebras on families of cells.** -/
theorem exists_isAlgebra_grids : ∃ N : nerve T.FullSubcategory ⟶ V, CellFamily.IsAlgebra q N ∧
    AreNaturallyEquivalentOver q (nerveMap h.toFamily ≫ N) M := by
  have hp := hq.isCoCartesianFibration
  have hi : InnerFibration q := hp.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hs : (nerveMap h.hatGrid ≫ M) ≫ q =
      nerveMap (wideSubcategoryInclusion _ ⋙ T.ι ⋙ CellFamily.index K) :=
    (Category.assoc _ _ _).trans (congrArg (nerveMap h.hatGrid ≫ ·) hM.comp_eq)
  have hW ⦃x y : T.FullSubcategory⦄ (f : x ⟶ y) :
      ∃ (z : T.FullSubcategory) (ι : z ⟶ x), IsSupport (totalFamilies T) ι f := by
    obtain ⟨z, r, ι, hrι, hf⟩ := CellFamily.exists_isSupport h.hasParts f
    exact ⟨z, ι, CellFamily.isSupport hrι hf⟩
  have hsc := CellFamily.supportsBecomeCoCartesian hq hu h.hasParts hs fun x z r ι hrι => by
    let ι' : (⟨z⟩ : WideSubcategory (totalFamilies T)) ⟶ ⟨x⟩ := ⟨ι, hrι.1⟩
    exact cast (congrArg (fun e => SSet.IsCartesianEdge q (M.app _ e))
      (InfinityCat.nerveMap_app_mk₁ h.hatGrid ι').symm)
      (hM.isCartesianEdge_of_isInclusion hq hu h.hasCells (f := h.hatGrid.map ι')
        hrι.isInclusion_hatGrid)
  obtain ⟨N, hNq, hN⟩ := exists_extension_of_isSupport hp hW _ hs hsc
  have hNA : CellFamily.IsAlgebra q N := ⟨hNq, fun x m i hx => by
    have hι := x.obj.undoes_proj i
    let ι : (⟨_, hx⟩ : T.FullSubcategory) ⟶ x := ObjectProperty.homMk (x.obj.incl i)
    let r : x ⟶ ⟨_, hx⟩ := ObjectProperty.homMk (x.obj.proj i)
    have : IsIso (ι ≫ r) := (ObjectProperty.hom_ext _ hι.comp_eq_id : ι ≫ r = 𝟙 _) ▸ inferInstance
    exact (hsc.of_areNaturallyEquivalentOver hp hN).isCoCartesianEdge hp hNq
      (CellFamily.isSupport hι fun _ => Iff.rfl) (isCoCartesianEdge_of_isInvertibleEdge hi
        ((nerve.edgeMk (ι ≫ r)).map N) ((isInvertibleEdge_iff_edge _).1
          ((isInvertibleEdge_edgeMk_of_isIso (ι ≫ r)).map N)))⟩
  have hNM := h.isAlgebra_toFamily hq hu hNA
  refine ⟨N, hNA, areNaturallyEquivalentOver_of_isSupport (W := totalGrids P) hp
    (fun g g' f => ⟨_, _, OccupiedGrid.isSupport f⟩) hNM.comp_eq hM.comp_eq
    (hNM.supportsBecomeCoCartesian hq hu h.hasCells) ?_⟩
  exact CatTransfer.areNaturallyEquivalentOver_trans hp
    (CatTransfer.areNaturallyEquivalentOver_symm hp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap h.totalFamily) hN))
    (h.totalFamily_hatGrid hq hu hM)

end Grids

/-- **Algebras on full grids come from algebras on families of cells.** -/
theorem exists_isAlgebra {M : nerve P.FullSubcategoryᵒᵖ ⟶ V}
    (hM : M ≫ q = nerveMap ((P.ι ⋙ Over.forget _).op ⋙ DeltaN.cut n))
    (hMi : ∀ {X Y : P.FullSubcategoryᵒᵖ} (f : X ⟶ Y), DeltaN.IsInert f.unop.hom.left →
      IsCoCartesianEdge q ((nerve.edgeMk f).map M).edge) :
    ∃ N : nerve T.FullSubcategory ⟶ V, CellFamily.IsAlgebra q N ∧
      AreNaturallyEquivalentOver q (nerveMap h.fullToFamily ≫ N) M := by
  obtain ⟨M', hM', rfl⟩ := OccupiedGrid.exists_isAlgebra hq hu hM hMi
  obtain ⟨N, hN, hNM⟩ := h.exists_isAlgebra_grids hq hu hM'
  exact ⟨N, hN, CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (OccupiedGrid.fullOn P)) hNM⟩

/-- **An algebra on families of cells is determined by its values on full grids.** -/
theorem areNaturallyEquivalentOver (hN : CellFamily.IsAlgebra q N) (hN' : CellFamily.IsAlgebra q N')
    (hNN' : AreNaturallyEquivalentOver q (nerveMap h.fullToFamily ≫ N)
      (nerveMap h.fullToFamily ≫ N')) : AreNaturallyEquivalentOver q N N' := by
  have hp := hq.isCoCartesianFibration
  have hi : InnerFibration q := hp.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hM := h.isAlgebra_toFamily hq hu hN
  have hM' := h.isAlgebra_toFamily hq hu hN'
  have hg := areNaturallyEquivalentOver_of_reflective (OccupiedGrid.gridAdjunction P)
    (OccupiedGrid.fullOn_obj_injective P) (q := q)
    (v := nerveMap ((OccupiedGrid.On P).ι ⋙ OccupiedGrid.index K))
    (OccupiedGrid.exists_isCartesianEdge_unit hq hu) hM.comp_eq hM'.comp_eq hM.isCartesianEdge
    hM'.isCartesianEdge hNN'
  refine areNaturallyEquivalentOver_of_isSupport (W := totalFamilies T) hp (fun x y f => ?_)
    hN.comp_eq hN'.comp_eq (CellFamily.supportsBecomeCoCartesian hq hu h.hasParts
      (congrArg (nerveMap (wideSubcategoryInclusion _) ≫ ·) hN.comp_eq) fun x z r ι hrι => ?_) ?_
  · obtain ⟨z, r, ι, hrι, hf⟩ := CellFamily.exists_isSupport h.hasParts f
    exact ⟨z, ι, CellFamily.isSupport hrι hf⟩
  · let ι' : (⟨z⟩ : WideSubcategory (totalFamilies T)) ⟶ ⟨x⟩ := ⟨ι, hrι.1⟩
    exact cast (congrArg (fun e => SSet.IsCartesianEdge q (N.app _ e))
      (InfinityCat.nerveMap_app_mk₁ (wideSubcategoryInclusion _) ι').symm)
      (hN.isCartesianEdge hq h.hasParts hrι hu)
  · exact CatTransfer.areNaturallyEquivalentOver_trans hp
      (CatTransfer.areNaturallyEquivalentOver_symm hp (h.hatGrid_toFamily hq hN.comp_eq))
      (CatTransfer.areNaturallyEquivalentOver_trans hp
        (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap h.hatGrid) hg)
        (h.hatGrid_toFamily hq hN'.comp_eq))

end FitTogether

/-- All grids and all families of cells fit together. -/
theorem fitTogether_top : FitTogether (⊤ : ObjectProperty (Over (DeltaN.of.{u} K))) ⊤ :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩

/-- Cellular grids and basic families of cells fit together. -/
theorem fitTogether_cellular :
    FitTogether (DeltaN.cellular.{u} K) (CellFamily.IsBasic (K := K)) where
  hasCells X hX c d := fun (i : Fin 1) => by
    obtain rfl := Subsingleton.elim i 0
    exact hX d (c d)
  hasParts _ hp _ i := hp.restrict i
  family _ hg := OccupiedGrid.isBasic_family hg
  hatOver _ hp := CellFamily.cellular_hatOver_iff.2 hp

end FactorizationHomology
