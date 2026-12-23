import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.GridMaps
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.PrTensor.Proofs.MoritaPr.Existence
import Canon.Lemmas.PrTensor.Proofs.StrictModel.ClassifiedAlgebras
import Canon.Lemmas.PrTensor.Proofs.StrictModel.ClassifyInvariance
import Canon.Lemmas.PrTensor.Proofs.StrictModel.NormalStrings
import Canon.Lemmas.PrTensor.Proofs.StrictModel.UnderlyingMaps
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ChainPoints

/-!
# Maps out of the replaced Morita grids

A natural family of maps from the constant vertices of the spaces of normal strings of Morita grids
to the algebras in `Pr` extends to the replaced Morita grids.  For it extends to the classification
of the normal strings, and these are equivalent to all strings.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UTrans.exists_extension`: families of maps to injectively
  fibrant diagrams of a larger universe extend.
* `BraidedDualizability.BrTensModel.GridPointClass.inclusion`: the inclusion of the strings between
  the points of a class, a levelwise weak equivalence of spaces of strings for normal forms.
* `BraidedDualizability.BrTensModel.GridDiagram.exists_replacedGrids_extension`: families on the
  classification of the strings extend to the replaced grids of an equivalent diagram.
* `BraidedDualizability.BrTensModel.exists_replacedGrids_trans`: the extension to the replaced
  Morita grids.
-/

universe u w v a b

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace
open HigherCat (NUpleSimplicialSpace IsAlgRows)
open HigherCat.Bridge (toGammaSpace)
open BraidedDualizability.BrTensModel.Small (UTrans)
open ComparisonTheorems.TCPresentation (toUliftDiagram ofHom compTrans)

namespace BraidedDualizability.BrTensModel

section Extension

variable {J : Type} [SmallCategory J] {A B : J ⥤ SSet.{a}} {X : J ⥤ SSet.{max a b}}

/-- A natural family of maps to an injectively fibrant diagram extends along monomorphisms that are
levelwise weak equivalences. -/
theorem Small.UTrans.exists_extension (hX : IsInjectivelyFibrant X) (i : A ⟶ B) [Mono i]
    (hi : IsLevelwiseWeakEquivalence i) (U : UTrans A X) :
    ∃ U' : UTrans B X, ∀ j d x, (U'.app j).app d ((i.app j).app d x) = (U.app j).app d x := by
  let i' := Functor.whiskerRight i SSet.uliftFunctor.{b}
  have : ∀ j, Mono (i'.app j) := fun j ↦ by
    refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2 fun x y h ↦ ?_
    have hm : Mono ((i.app j).app d) := inferInstance
    exact ULift.ext _ _ ((mono_iff_injective _).1 hm (congrArg ULift.down h))
  obtain ⟨v, hv⟩ := hX i' (NatTrans.mono_of_mono_app _)
    (fun j ↦ (HigherCat.Bridge.isWeakEquivalence_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff.{b}
        _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
          ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (hi j))))))
    (Canon.GammaSpace.ofUlift U)
  refine ⟨compTrans (toUliftDiagram B) (ofHom v), fun j d x ↦ ?_⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hv j) d)
    (ULift.up.{b} x : ULift.{b} ((A.obj j).obj d))

end Extension

namespace GridPointClass

variable {G : GridDiagram.{w}} (N : GridPointClass G)

/-- The inclusion of the strings between the points of a class. -/
def inclusion : N.diagram ⟶ G where
  app X := (N.incl X).toCatHom
  naturality _ _ _ := rfl

/-- The strings between the points of a class give a part of the space of strings. -/
theorem mono_stringSpaceMap_inclusion : Mono (GridDiagram.stringSpaceMap N.inclusion) := by
  have h (p) : Mono ((GridDiagram.stringSpaceMap N.inclusion).app p) := by
    let F := ((N.incl (GridDiagram.stringIndex.obj p).1).mapComposableArrows
      (p.2.unop 3).len).core
    have : F.Faithful := ⟨fun {x y u v} h ↦ Core.hom_ext (NatTrans.ext (funext fun i ↦
      congrArg (fun t ↦ NatTrans.app (CoreHom.iso t).hom i) h))⟩
    refine SSet.mono_nerveMap_of_injective F fun x y h ↦ ?_
    have e : x.of ⋙ N.incl _ = y.of ⋙ N.incl _ := congrArg Core.of h
    refine congrArg Core.mk (CategoryTheory.Functor.hext (fun i ↦ Subtype.ext
      (Functor.congr_obj e i)) fun i j f ↦ ?_)
    exact congr_arg_heq (fun K ↦ K.map f) e
  exact NatTrans.mono_of_mono_app _

/-- If every string is isomorphic to one between points of a class, the inclusion of these gives a
levelwise weak equivalence of the spaces of strings. -/
theorem isLevelwiseWeakEquivalence_stringSpaceMap_inclusion (hN : N.IsNormalForm) :
    IsLevelwiseWeakEquivalence (GridDiagram.stringSpaceMap N.inclusion) := by
  intro p
  let X := (GridDiagram.stringIndex.obj p).1
  have : (N.incl X).Full := ⟨fun u ↦ ⟨u, rfl⟩⟩
  have : (N.incl X).Faithful := ⟨fun h ↦ h⟩
  have : (N.incl X).EssSurj := ⟨fun x ↦
    let ⟨y, hy, ⟨e⟩⟩ := hN x
    ⟨⟨y, hy⟩, ⟨e.symm⟩⟩⟩
  have : (N.incl X).IsEquivalence := {}
  let F := (N.incl X).mapComposableArrows (p.2.unop 3).len
  have : F.IsEquivalence :=
    (N.incl X).asEquivalence.congrRight (E := Fin ((p.2.unop 3).len + 1)) |>.isEquivalence_functor
  have : F.core.IsEquivalence := F.asEquivalence.core.isEquivalence_functor
  exact Universe.isWeakEquivalence_nerveMap F.core

end GridPointClass

namespace GridPointClass

variable {k : Type u} [Field k] {C : GridCondition k}

/-- Normal strings over a point have only identities as morphisms. -/
theorem exists_eqToHom_constGrids {γ : Canon.SegalGamma} {a q : SimplexCategoryᵒᵖ}
    {x y : (constGrids C).Str (γ, a, q, op ⦋0⦌)} (u : x ⟶ y) : ∃ e : x = y, u = eqToHom e := by
  have key (z : (constGrids C).Str (γ, a, q, op ⦋0⦌)) :
      ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)) (Fin (q.unop.len + 1)),
        z.1 = GridCondition.constString L := by
    obtain ⟨L, hL⟩ := z.2 (𝟙 _)
    refine ⟨L, Eq.trans ?_ hL⟩
    exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (C.stringDiagram.map_id _)) z.1).symm
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨L, rfl : x = _⟩ := key ⟨x, hx⟩
  obtain ⟨L', rfl : y = _⟩ := key ⟨y, hy⟩
  obtain rfl : L = L' := congrFun (GridCondition.fst_eq (C := C) (R := Fin 1) u) 0
  exact ⟨rfl, (GridCondition.isThin_stringCat (C := C) (R := Fin 1) _ _).elim _ _⟩

/-- The vertices of the space of normal strings are constant along the lengths of strings. -/
theorem isConstantAlong_constGrids {γ : Canon.SegalGamma} {K : MultiSimplex 4}
    (x : (vertexDiagram (constGrids C).diagram.stringSpace).obj (γ, op K)) :
    ∀ i ∈ ({2} : Set (Fin 4)), Canon.GammaSpace.IsConstantAlong
      (vertexDiagram (constGrids C).diagram.stringSpace) i (γ := γ) (k := K) x := by
  let y : ComposableArrows (Core (ComposableArrows
    ((constGrids C).diagram.obj (γ, op (K 0), op (K 1), op (K 2))) (K 3).len)) 0 := x
  have e : x = chainVertex (y.obj (0 : Fin 1)).of := ComposableArrows.ext₀ rfl
  rw [e]
  exact GridDiagram.isConstantAlong_chainVertex _ fun θ _ _ f ↦ exists_eqToHom_constGrids _

end GridPointClass

namespace GridDiagram

open Canon.GammaSpace

variable {G H : GridDiagram.{w}} (α : G ⟶ H)

/-- The classification of the strings of a diagram in the replaced grids of another one. -/
def classifyToReplacedGrids : classify 2 G.stringSpace ⟶ H.replacedGrids :=
  classifyMap 2 (stringSpaceMap α ≫ InjectiveReplacement.unit H.stringSpace) ≫
    InjectiveReplacement.unit H.gridSpace

variable (G) in
/-- Constant vertices as points of the classified strings. -/
def constantLift : G.constantPoints ⟶ classify 2 G.stringSpace :=
  discreteLift (constantInclusion G.stringSpace {2})
    (hasConstantObjects_constantPart _ _ (Set.mem_singleton 2))

/-- The point of a constant vertex is the vertex, read as a simplex along the lengths of strings. -/
theorem val_constantLift (γ : Canon.SegalGamma) (K : MultiSimplex 4)
    (x : (constantPart (vertexDiagram G.stringSpace) {2}).obj (γ, op K)) :
    ((G.constantLift.app (γ, op K)).app (op ⦋0⦌) x).1 =
      ihomVertex (selfSimplex (X := G.stringSpace.levels.obj γ) 2 x.1) :=
  (val_discreteLift _ _ γ K x).trans (congrArg
    (fun y ↦ ihomVertex (selfSimplex (X := G.stringSpace.levels.obj γ) (k := K) 2 y))
      (constantInclusion_app _ _ (γ, op K) x))

/-- The points of constant vertices are natural. -/
theorem constantLift_classifyToReplacedGrids :
    G.constantLift ≫ classifyToReplacedGrids α = G.constantPointMap ≫ replacedGridsMap α := by
  have h : constantInclusion G.stringSpace {2} ≫
      stringSpaceMap α ≫ InjectiveReplacement.unit H.stringSpace =
        constantPointsMap α ≫ constantInclusion H.stringSpace {2} ≫
          InjectiveReplacement.unit H.stringSpace := by
    rw [← Category.assoc, constantInclusion_stringSpaceMap, Category.assoc]
  have e : G.constantLift ≫ classifyMap 2 (stringSpaceMap α ≫
      InjectiveReplacement.unit H.stringSpace) = constantPointsMap α ≫ H.classifiedPointMap :=
    discreteLift_classifyMap _ _ _ _ h
  refine Eq.trans ?_ (constantPointMap_replacedGridsMap α).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- A natural family of maps from the classified strings of a diagram extends to the replaced grids
of an equivalent one that contains it. -/
theorem exists_replacedGrids_extension [Mono (stringSpaceMap α)]
    (hα : IsLevelwiseWeakEquivalence (stringSpaceMap α))
    (hG : ∀ m, IsSegalAlong 2 (G.stringSpace.level m)) {T : Canon.GammaSpace.{max w v} 4}
    (hT : ∀ p, SSet.KanComplex (T.obj p)) (V : UTrans (classify 2 G.stringSpace) T) :
    ∃ (X : Canon.GammaSpace.{max w v} 4) (η : T ⟶ X) (U : UTrans H.replacedGrids X),
      IsInjectivelyFibrant X ∧ IsLevelwiseWeakEquivalence η ∧
        ∀ p x, (U.app p).app (op ⦋0⦌) (((replacedGridsMap α).app p).app (op ⦋0⦌)
          ((G.constantPointMap.app p).app (op ⦋0⦌) x)) =
            (η.app p).app (op ⦋0⦌) ((V.app p).app (op ⦋0⦌) ((G.constantLift.app p).app _ x)) := by
  let F := stringSpaceMap α ≫ InjectiveReplacement.unit H.stringSpace
  have : Mono F := mono_comp _ _
  have hF : IsLevelwiseWeakEquivalence F := fun p ↦
    (hα p).comp (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ p)
  have hc := isLevelwiseWeakEquivalence_classifyMap hF hG
    (InjectiveReplacement.isInjectivelyFibrant H.kanComplex_stringSpace)
  have : Mono (classifyMap 2 F) := mono_classifyMap F
  have : Mono (classifyToReplacedGrids α) :=
    @mono_comp _ _ _ _ _ _ this _ (InjectiveReplacement.mono_unit _)
  obtain ⟨X, η, -, hX, hη⟩ := InjectiveReplacement.exists_replacement hT
  obtain ⟨U, hU⟩ := Small.UTrans.exists_extension.{w, v} hX (classifyToReplacedGrids α)
    (fun p ↦ (hc p).comp (InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ p))
    (compTrans V (ofHom η))
  refine ⟨X, η, U, hX, hη, fun p x ↦ ?_⟩
  exact (congrArg ((U.app p).app (op ⦋0⦌)) (app_app_eq_of_comp_eq
    (constantLift_classifyToReplacedGrids α) p (op ⦋0⦌) x).symm).trans (hU p _ _)

/-- A natural family of maps from the constant vertices of a diagram all of whose vertices are
constant extends to the replaced grids of an equivalent diagram that contains it, if every family on
the vertices extends to the classification. -/
theorem exists_replacedGrids_extension_constantPoints [Mono (stringSpaceMap α)]
    (hα : IsLevelwiseWeakEquivalence (stringSpaceMap α))
    (hG : ∀ m, IsSegalAlong 2 (G.stringSpace.level m)) {T : Canon.GammaSpace.{max w v} 4}
    (hT : ∀ p, SSet.KanComplex (T.obj p))
    (hc : ∀ {γ : Canon.SegalGamma} {K : MultiSimplex 4}
      (x : (vertexDiagram G.stringSpace).obj (γ, op K)), ∀ i ∈ ({2} : Set (Fin 4)),
        IsConstantAlong (vertexDiagram G.stringSpace) i (γ := γ) (k := K) x)
    (hV : ∀ V : UTrans (vertexDiagram G.stringSpace ⋙ Functor.const SimplexCategoryᵒᵖ) T,
      ∃ W : UTrans (classify 2 G.stringSpace) T, ∀ (γ : Canon.SegalGamma) (K : MultiSimplex 4)
        (x : (G.stringSpace.obj (γ, op K)) _⦋0⦌)
        (z : ((classify 2 G.stringSpace).obj (γ, op K)) _⦋0⦌),
          z.1 = ihomVertex (selfSimplex (X := G.stringSpace.levels.obj γ) 2 x) →
            (W.app (γ, op K)).app (op ⦋0⦌) z = (V.app (γ, op K)).app (op ⦋0⦌) x)
    (U : UTrans G.constantPoints T) :
    ∃ (X : Canon.GammaSpace.{max w v} 4) (η : T ⟶ X) (U' : UTrans H.replacedGrids X),
      IsInjectivelyFibrant X ∧ IsLevelwiseWeakEquivalence η ∧
        ∀ p x, (U'.app p).app (op ⦋0⦌) (((replacedGridsMap α).app p).app (op ⦋0⦌)
          ((G.constantPointMap.app p).app (op ⦋0⦌) x)) =
            (η.app p).app (op ⦋0⦌) ((U.app p).app (op ⦋0⦌) x) := by
  let s : vertexDiagram G.stringSpace ⟶ constantPart (vertexDiagram G.stringSpace) {2} :=
    { app p := ↾fun x ↦ ⟨x, hc (K := p.2.unop) x⟩ }
  obtain ⟨W, hW⟩ := hV (compTrans (ofHom (Functor.whiskerRight s (Functor.const _))) U)
  obtain ⟨X, η, U', hX, hη, h⟩ := exists_replacedGrids_extension.{w, v} α hα hG hT W
  refine ⟨X, η, U', hX, hη, fun p x ↦ (h p x).trans (congrArg ((η.app p).app (op ⦋0⦌)) ?_)⟩
  exact hW p.1 p.2.unop x.1 _ (val_constantLift _ _ _)

end GridDiagram

/-- A natural family of maps from the constant vertices of the normal strings of Morita grids to the
algebras in `Pr` extends to the replaced Morita grids, up to a fibrant replacement of the
algebras. -/
theorem exists_replacedGrids_trans {k : Type u} [Field k]
    {Y : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} 4}
    (hY : IsAlgRows (PrTensor.prRows k) 2 Y)
    (U : UTrans (normalGrids k).constantPoints (toGammaSpace Y)) :
    ∃ (X : Canon.GammaSpace.{u + 2} 4) (η : toGammaSpace Y ⟶ X)
      (U' : UTrans (moritaGridCondition k).stringDiagram.replacedGrids X),
      IsInjectivelyFibrant X ∧ IsLevelwiseWeakEquivalence η ∧
      ∀ p (x : ((normalGrids k).constantPoints.obj p) _⦋0⦌),
        (U'.app p).app (op ⦋0⦌) (((GridDiagram.replacedGridsMap
            (constGrids (moritaGridCondition k)).inclusion).app p).app (op ⦋0⦌)
          (((normalGrids k).constantPointMap.app p).app (op ⦋0⦌) x)) =
        (η.app p).app (op ⦋0⦌) ((U.app p).app (op ⦋0⦌) x) := by
  have := (constGrids (moritaGridCondition k)).mono_stringSpaceMap_inclusion
  have hπ := PrTensor.PrOp2.isSymmetricMonoidal_rowsProj k
  exact GridDiagram.exists_replacedGrids_extension_constantPoints.{u + 1, u + 2}
    (constGrids (moritaGridCondition k)).inclusion
    ((constGrids _).isLevelwiseWeakEquivalence_stringSpaceMap_inclusion (isNormalForm_constGrids _))
    (isSegalAlong_stringSpace k) (fun _ ↦ HigherCat.Bridge.kanComplex_of_isAlgRows hπ hY _ _)
    GridPointClass.isConstantAlong_constGrids (fun V ↦ PrTensor.exists_classified_trans hY hπ V) U

end BraidedDualizability.BrTensModel
