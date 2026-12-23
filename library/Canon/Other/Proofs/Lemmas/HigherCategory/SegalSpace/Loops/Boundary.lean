import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Peel
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.StrictSegal

/-!
# The boundary of the cells of iterated loops

The restrictions of a cell along the maps collapsing an outer direction form a point of the
mapping space out of these maps. For an injectively fibrant space this boundary is a Kan
fibration, whose fibre over the boundary of a degenerate object is the loops at it.

## Main definitions

* `Canon.MultiSimplicialSpace.boundary`: the boundary of a cell.

## Main results

* `Canon.MultiSimplicialSpace.fibration_boundary`
* `Canon.MultiSimplicialSpace.mem_loopsSubcomplex_iff_boundary`
* `Canon.mapSpace.isWeakEquivalence_terminal_of_contractible`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

namespace mapSpace

variable {J : Type} [SmallCategory J]

/-- A mapping space into an injectively fibrant diagram of contractible spaces is contractible. -/
theorem isWeakEquivalence_terminal_of_contractible (W : J ⥤ SSet.{0}) {X : J ⥤ SSet.{0}}
    (hX : IsInjectivelyFibrant X)
    (h : ∀ i, IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (X.obj i))) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (mapSpace W X)) := by
  let T : J ⥤ SSet.{0} := (Functor.const J).obj Δ[0]
  have hT : IsInjectivelyFibrant T := fun _ _ _ _ _ u ↦
    ⟨{ app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
       naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ },
      NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let g : X ⟶ T :=
    { app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hsub : ∀ l, Subsingleton ((mapSpace W T).obj l) := fun l ↦
    ⟨fun _ _ ↦ NatTrans.ext (funext fun _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  let pt : (mapSpace W T) _⦋0⦌ :=
    { app := fun _ ↦ SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.from (mapSpace W T)) :=
    ⟨SSet.const pt, SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun _ ↦ (hsub l).elim _ _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from (mapSpace W X))
    (postcomp W g ≫ SSet.stdSimplex.isTerminalObj₀.from (mapSpace W T))]
  exact (isWeakEquivalence_postcomp_of_levelwise (g := g) (fun i ↦ h i) hX hT W).comp
    (IsWeakEquivalence.of_isIso _)

end mapSpace

namespace MultiSimplicialSpace

variable {k n : ℕ}

theorem CollapsesOuter.precomp {p p' v : MultiSimplex (k + n)} {f : p ⟶ v}
    (hf : CollapsesOuter f) (h : p' ⟶ p) : CollapsesOuter (h ≫ f) := by
  obtain ⟨i, e, he⟩ := hf
  exact ⟨i, e, by rw [Pi.comp_apply, he]; rfl⟩

theorem CollapsesOuter.comp_innerIncl {p : MultiSimplex (k + n)} {j j' : MultiSimplex n}
    {f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j'} (hf : CollapsesOuter f)
    (g : j' ⟶ j) : CollapsesOuter (f ≫ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g) := by
  obtain ⟨i, e, he⟩ := hf
  exact ⟨i, ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g (Fin.castAdd n i)).toOrderHom e,
    by rw [Pi.comp_apply, he]; rfl⟩

/-- The maps into a cell of iterated loops which collapse an outer direction. -/
def collapsedPart (k : ℕ) (j : MultiSimplex n) :
    Subfunctor (coyoneda.obj (op (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)))) where
  obj _ := {f | CollapsesOuter f.unop}
  map a _ hf := CollapsesOuter.precomp hf a.unop

/-- The maps collapsing an outer direction as a diagram of discrete spaces. -/
abbrev collapsedDiagram (k : ℕ) (j : MultiSimplex n) :
    (MultiSimplex (k + n))ᵒᵖ ⥤ SSet.{0} :=
  (collapsedPart k j).toFunctor ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Their inclusion into all maps into the cell. -/
abbrev collapsedι (k : ℕ) (j : MultiSimplex n) : collapsedDiagram k j ⟶
    mapSpace.corep (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)) :=
  Functor.whiskerRight (collapsedPart k j).ι _

instance mono_collapsedι (j : MultiSimplex n) : Mono (collapsedι k j) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun p ↦ by
    have : ∀ l, Mono (((collapsedι k j).app p).app l) := fun l ↦
      (mono_iff_injective _).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app _

/-- An inner map carries the collapsed maps of one cell to those of the other. -/
def collapsedMap {j j' : MultiSimplex n} (g : j' ⟶ j) :
    collapsedDiagram k j' ⟶ collapsedDiagram k j :=
  Functor.whiskerRight (G := (collapsedPart k j').toFunctor) (H := (collapsedPart k j).toFunctor)
    { app := fun _ ↦ ↾fun f ↦
        ⟨((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op ≫ f.1,
          CollapsesOuter.comp_innerIncl f.2 g⟩
      naturality := fun _ _ a ↦ ConcreteCategory.hom_ext _ _
        fun f ↦ Subtype.ext (Category.assoc _ f.1 a).symm } _

/-- The boundary of a cell: its restrictions along the maps collapsing an outer direction. -/
def boundary (X : MultiSimplicialSpace.{0} (k + n)) (j : MultiSimplex n) :
    X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)) ⟶
      mapSpace (collapsedDiagram k j) X :=
  (mapSpace.evalCorep _ X).inv ≫ mapSpace.precomp (collapsedι k j) X

variable {X Y : MultiSimplicialSpace.{0} (k + n)} {j j' : MultiSimplex n}

theorem fibration_boundary (hX : IsInjectivelyFibrant X) : Fibration (boundary X j) := by
  have := mapSpace.fibration_precomp (collapsedι k j) hX
  rw [boundary]
  infer_instance

/-- Cells have the same boundary when they have the same restrictions along all maps collapsing
an outer direction. -/
theorem boundary_eq_iff {l : SimplexCategoryᵒᵖ}
    {y y' : (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).obj l} :
    (boundary X j).app l y = (boundary X j).app l y' ↔
      ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
        CollapsesOuter f → (X.map f.op).app l y = (X.map f.op).app l y' := by
  have key : ∀ z (p : MultiSimplex (k + n))
      (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j) (hf : CollapsesOuter f),
      (((boundary X j).app l z).app (op p)).app l (⟨f.op, hf⟩, mapSpace.idSimplex l) =
        (X.map f.op).app l z := fun z p f hf ↦ by
    show (X.map f.op).app l ((X.obj _).map (𝟙 l.unop).op z) = _
    simp
  refine ⟨fun h p f hf ↦ by rw [← key y p f hf, h, key y' p f hf], fun h ↦ ?_⟩
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, hf⟩, t⟩
  show (X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op y) =
    (X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op y')
  rw [NatTrans.naturality_apply (X.map f), NatTrans.naturality_apply (X.map f)]
  exact congrArg _ (h p.unop f.unop hf)

/-- The boundary is natural in the space. -/
theorem boundary_postcomp (F : X ⟶ Y) :
    boundary X j ≫ mapSpace.postcomp (collapsedDiagram k j) F = F.app _ ≫ boundary Y j := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, hf⟩, t⟩
  show (F.app p).app m ((X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op y)) =
    (Y.map f).app m ((Y.obj _).map (SSet.stdSimplex.objEquiv t).op ((F.app _).app l y))
  rw [← NatTrans.naturality_apply (F.app _)]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality f) m) _

/-- The boundary is natural in the inner index. -/
theorem map_boundary (g : j' ⟶ j) :
    X.map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op ≫ boundary X j' =
      boundary X j ≫ mapSpace.precomp (collapsedMap g) X := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  refine NatTrans.ext (funext fun p ↦ SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨f, hf⟩, t⟩
  show (X.map f).app m ((X.obj _).map (SSet.stdSimplex.objEquiv t).op
      ((X.map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op).app l y)) =
    (X.map (((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op ≫ f)).app m
      ((X.obj _).map (SSet.stdSimplex.objEquiv t).op y)
  rw [← NatTrans.naturality_apply
    (X.map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op)]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ f) m) _).symm

/-- The loops are the cells with the boundary of the degenerate object. -/
theorem mem_loopsSubcomplex_iff_boundary {c : X.Object} {l : SimplexCategoryᵒᵖ}
    {y : (X.obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).obj l} :
    y ∈ (loopsSubcomplex X c j).obj l ↔
      (boundary X j).app l y = (boundary X j).app l
        ((X.obj _).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (degenerate c ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) := by
  refine mem_loopsSubcomplex_iff_const.trans (Iff.trans ?_ boundary_eq_iff.symm)
  refine forall₂_congr fun p f ↦ imp_congr_right fun _ ↦ ?_
  rw [NatTrans.naturality_apply (X.map f.op), map_degenerate_self]

end MultiSimplicialSpace

end Canon
