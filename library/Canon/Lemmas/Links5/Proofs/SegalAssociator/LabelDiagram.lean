import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelMonoidal
import Canon.Lemmas.StatementNotions.HomotopyBicategory.MapComposition
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PairImages
import Canon.StatementNotions.Trifunctor

/-!
# The Segal bicategory of a symmetric monoidal complete 2-fold Segal space

The homotopy bicategories of the values of a symmetric monoidal complete 2-fold Segal space, with
the pseudofunctors of the maps of labels, are a functor from Segal's category to bicategories.  Its
values are the powers of the homotopy bicategory over one label.

## Main definitions and results

* `Published5.labelDiagram`: the functor.
* `Published5.isProduct_labelDiagram`: the value over `m` labels is the `m`-th power.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge StatementNotions
open BraidedDualizability.FFT BraidedDualizability.FramedPart BraidedDualizability.Reading
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.ThreeCells (markMap_ext)
open FusionFieldTheory.UnderUnits (initLabels initLabels_comp isWeakEquivalence_lift_initLabels)
open scoped Bicategory

noncomputable section

namespace Published5

section MarkMap

variable {W W' W'' : SimplicialObject (SimplicialObject SSet.{u})} {S S' S'' : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ Bridge.discreteSpace S'}
  {h' : IsMarked σ'} {σ'' : W'' _⦋0⦌ ⟶ Bridge.discreteSpace S''} {h'' : IsMarked σ''}

/-- The pseudofunctor of a composite is the composite. -/
theorem pseudofunctor_markMapComp (F : MarkMap h h') (G : MarkMap h' h'') :
    (markMapComp F G).pseudofunctor = F.pseudofunctor.comp G.pseudofunctor := by
  refine pseudofunctor_ext_mapFunctor rfl (fun a b => heq_of_eq ?_) (fun a => heq_of_eq ?_)
    fun {a b c} f g => heq_of_eq ?_
  · exact Functor.hext (fun _ => rfl) fun _ _ η => heq_of_eq (cell_markMapComp F G η)
  · exact Iso.ext (idCell_markMapComp F G a)
  · exact Iso.ext (compCell_markMapComp F G f g)

/-- The pseudofunctor of the identity is the identity. -/
theorem pseudofunctor_markMapId : (markMapId h).pseudofunctor = Pseudofunctor.id _ := by
  refine pseudofunctor_ext_mapFunctor rfl (fun a b => heq_of_eq ?_) (fun a => heq_of_eq ?_)
    fun {a b c} f g => heq_of_eq ?_
  · exact Functor.hext (fun _ => rfl) fun _ _ η => heq_of_eq (cell_markMapId η)
  · exact Iso.ext (idCell_markMapId a)
  · exact Iso.ext (compCell_markMapId f g)

end MarkMap

/-- A 1-morphism between the values of a pseudofunctor as one between those of an equal one. -/
theorem exists_map_iso_of_eq {A B : Type*} [Bicategory A] [Bicategory B] {F G : A ⥤ᵖ B}
    (e : F = G) {a b : A} (h : F.obj a ⟶ F.obj b) : ∃ h' : G.obj a ⟶ G.obj b,
      ∀ f : a ⟶ b, Nonempty (G.map f ≅ h') → Nonempty (F.map f ≅ h) := by
  subst e
  exact ⟨h, fun _ => id⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The pseudofunctor of the identity is the identity. -/
theorem labelMap_id (m : SegalGamma) : labelMap hC (𝟙 m) = Pseudofunctor.id _ := by
  have h : labelMarkMap hC (𝟙 m) = markMapId _ := by
    rw [labelMarkMap, C.map_id]
    exact markMap_ext (pinnedMap_id _) rfl
  exact (congrArg MarkMap.pseudofunctor h).trans pseudofunctor_markMapId

/-- The pseudofunctor of a composite is the composite. -/
theorem labelMap_comp {k l m : SegalGamma} (f : k ⟶ l) (g : l ⟶ m) :
    labelMap hC (f ≫ g) = (labelMap hC f).comp (labelMap hC g) := by
  have h : labelMarkMap hC (f ≫ g) = markMapComp (labelMarkMap hC f) (labelMarkMap hC g) :=
    markMap_ext (pinnedMap_cellsMap_comp rfl) (by
      show (mapPoint (cellsMap 1 (C.map (f ≫ g))) : levelPoint _ 0 → _) = _
      rw [C.map_comp]
      rfl)
  exact (congrArg MarkMap.pseudofunctor h).trans (pseudofunctor_markMapComp _ _)

/-- The homotopy bicategories of the values, with the pseudofunctors of the maps of labels. -/
def labelDiagram : SegalGamma ⥤ Bicat.{u, u, u} where
  obj m := .of (LabelBicat hC m)
  map g := labelMap hC g
  map_id := labelMap_id hC
  map_comp := labelMap_comp hC

/-- Every family of 1-morphisms between the labels is that of a 1-morphism, up to isomorphism. -/
theorem exists_labelMap_iso (m : ℕ) (a b : LabelBicat hC m)
    (h : ∀ i : Fin m, (labelMap hC (SegalGamma.segalMorphism m i)).obj a ⟶
      (labelMap hC (SegalGamma.segalMorphism m i)).obj b) :
    ∃ f : a ⟶ b, ∀ i, Nonempty ((labelMap hC (SegalGamma.segalMorphism m i)).map f ≅ h i) := by
  induction m with
  | zero => exact ⟨(exists_invertible_zero hC.1 a b).choose, fun i => i.elim0⟩
  | succ m ih =>
    have e (i : Fin m) : labelMap hC (SegalGamma.segalMorphism (m + 1) i.castSucc) =
        (labelMap hC (initLabels m)).comp (labelMap hC (SegalGamma.segalMorphism m i)) := by
      rw [← initLabels_comp]
      exact labelMap_comp hC (initLabels m) (SegalGamma.segalMorphism m i)
    choose h' hh' using fun i : Fin m => exists_map_iso_of_eq (e i) (h i.castSucc)
    obtain ⟨g, hg⟩ := ih _ _ h'
    have := isEquivalence_mapFunctor_pairing hC _ _ (isWeakEquivalence_lift_initLabels hC m) a b
    obtain ⟨f, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := ((labelMap hC (initLabels m)).pairing
      (labelMap hC (SegalGamma.segalMorphism (m + 1) (Fin.last m)))).mapFunctor a b)
      (g, h (Fin.last m))
    have e₁ : (labelMap hC (initLabels m)).map f ≅ g := (CategoryTheory.Prod.fst _ _).mapIso e
    refine ⟨f, Fin.lastCases ⟨(CategoryTheory.Prod.snd _ _).mapIso e⟩ fun i => hh' i f ?_⟩
    exact ⟨(labelMap hC (SegalGamma.segalMorphism m i)).map₂Iso e₁ ≪≫ (hg i).some⟩

/-- The bicategory over `m` labels is the `m`-th power of the one over one label. -/
theorem isProduct_labelDiagram (m : ℕ) : Trifunctor.IsProduct fun i : Fin m =>
    (labelDiagram hC).map (SegalGamma.segalMorphism m i) := by
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · have hbij (f g : (show LabelBicat hC m from a) ⟶ b) := bijective_cell_pinnedMarkMap_family
      (hY := isSegalSpace_cells_row hC m) (hc := isSegalSpace_cells_column hC m)
      (fun i : Fin m => cellsMap 1 (C.map (SegalGamma.segalMorphism m i)))
      (fun _ => isSegalSpace_cells_row hC oneLabel) (fun _ => isSegalSpace_cells_column hC oneLabel)
      (fun b => hC.1.2 m (op ((cellIndexFunctor 1 2).obj (⦋0⦌, b.unop))))
      (fun b => hC.1.2 m (op ((cellIndexFunctor 1 2).obj (⦋1⦌, b.unop)))) f g
    exact
      { faithful := ⟨fun {f g} _ _ h => (hbij f g).1 h⟩
        full := ⟨fun {f g} u => (hbij f g).2 u⟩
        essSurj := ⟨fun h => let ⟨f, hf⟩ := exists_labelMap_iso hC m a b h
          ⟨f, ⟨Pi.isoMk fun i => (hf i).some⟩⟩⟩ }
  · let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))
    let b' (i : Fin m) : LabelBicat hC oneLabel := b i
    let p : Δ[0] ⟶ ∏ᶜ fun _ : Fin m => (C.obj oneLabel).obj K :=
      Limits.Pi.lift fun i => SSet.const (b' i).mark
    -- an object over `m` labels whose images are in the components of the given objects
    obtain ⟨c, hc⟩ := (hC.1.2 m K).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv p))
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    refine ⟨(⟨t⟩ : LabelBicat hC m), fun i => ?_⟩
    refine exists_invertible_of_π₀_mark_eq (hrows := isSegalSpace_cells_row hC oneLabel)
      (hcols := isSegalSpace_cells_column hC oneLabel)
      (a := (labelMap hC (SegalGamma.segalMorphism m i)).obj ⟨t⟩) (b := b' i) ?_
    have h := congrArg (SSet.mapπ₀ (Limits.Pi.π (fun _ : Fin m => (C.obj oneLabel).obj K) i)) hc
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (h.trans (congrArg SSet.π₀.mk ?_))
    · exact (congrArg (fun f : (C.obj m).obj K ⟶ (C.obj oneLabel).obj K => f.app (op ⦋0⦌) t)
        (Limits.Pi.lift_π (fun i : Fin m => (C.map (SegalGamma.segalMorphism m i)).app K) i)).symm
    · exact (SSet.yonedaEquiv_comp p _).symm.trans ((congrArg SSet.yonedaEquiv
        (Limits.Pi.lift_π (fun i => SSet.const (b' i).mark) i)).trans (SSet.yonedaEquiv_const _))

end Published5
