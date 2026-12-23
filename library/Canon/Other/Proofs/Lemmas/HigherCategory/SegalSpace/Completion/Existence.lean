import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.Category.SmallObjectArgument
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Completions of n-fold Segal spaces exist

Completions are obtained by the small object argument. Attaching cells along pushout-products of a
few shapes with horns and boundaries gives a multi-simplicial space whose levels are Kan complexes
and whose Segal, constancy and completeness maps are trivial fibrations. Restriction along such an
attachment is a trivial fibration of mapping spaces into injectively fibrant complete `n`-fold
Segal spaces.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra MonoidalCategory
open SSet.modelCategoryQuillen

universe u

namespace Canon

/-- Discrete simplicial spaces preserve monomorphisms. -/
theorem mono_discreteSpaceMap {K L : SSet.{u}} (c : K ⟶ L) [Mono c] :
    Mono (discreteSpaceMap c) := by
  have : ∀ a, Mono ((discreteSpaceMap c).app a) := fun a ↦ by
    have : ∀ b, Mono (((discreteSpaceMap c).app a).app b) := fun _ ↦
      inferInstanceAs (Mono (c.app a))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

namespace mapSpace

variable {J : Type} [SmallCategory J]

/-- The mapping space out of the initial diagram is a point. -/
noncomputable def isTerminalInitial (Y : J ⥤ SSet.{u}) :
    IsTerminal (mapSpace (⊥_ (J ⥤ SSet.{u})) Y) :=
  have : ∀ K, Unique (K ⟶ mapSpace (⊥_ (J ⥤ SSet.{u})) Y) := fun K ↦
    (cotensorEquiv K).unique
  IsTerminal.ofUnique _

/-- Maps out of the initial diagram are monomorphisms. -/
theorem mono_initialTo (X : J ⥤ SSet.{u}) : Mono (initial.to X) := by
  let E : J ⥤ SSet.{u} :=
    (Functor.const J).obj ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1})
  refine ⟨fun g h _ ↦ NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ?_)⟩
  ext s
  exact (((initial.to E).app j).app l ((g.app j).app l s)).elim

/-- If horns extend to a diagram along the pushout-product with a map, restriction along the map is
a Kan fibration. -/
theorem fibration_precomp_of_box {X X' Y : J ⥤ SSet.{u}} {f : X ⟶ X'}
    (h : ∀ (m : ℕ) (j : Fin (m + 2)) (u : boxObj f Λ[m + 1, j].ι ⟶ Y),
      ∃ v, box f Λ[m + 1, j].ι ≫ v = u) :
    Fibration (precomp f Y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨m, ⟨j⟩⟩ := hi
  exact hasLiftingProperty_of_box f _ (h m j)

/-- If boundaries extend to a diagram along the pushout-product with a map, restriction along the
map is a trivial fibration. -/
theorem rlp_precomp_of_box {X X' Y : J ⥤ SSet.{u}} {f : X ⟶ X'}
    (h : ∀ (m : ℕ) (u : boxObj f ∂Δ[m].ι ⟶ Y), ∃ v, box f ∂Δ[m].ι ≫ v = u) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp f Y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  exact hasLiftingProperty_of_box f _ (h m)

/-- Restriction along the pushout-product with a horn is a trivial fibration if restriction along
the map is a Kan fibration. -/
theorem rlp_precomp_box_horn {X X' Y : J ⥤ SSet.{u}} {f : X ⟶ X'} [Fibration (precomp f Y)]
    (m : ℕ) (j : Fin (m + 2)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp (box f Λ[m + 1, j].ι) Y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  exact hasLiftingProperty_precomp_box f _ _
    (SSet.prodStdSimplex.anodyneExtensions_unionProd_ι j l _
      (HomotopicalAlgebra.mem_fibrations _))

/-- Restriction along the pushout-product with a boundary is a trivial fibration if restriction
along the map is one. -/
theorem rlp_precomp_box_boundary {X X' Y : J ⥤ SSet.{u}} {f : X ⟶ X'}
    (hf : (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp f Y)) (m : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp (box f ∂Δ[m].ι) Y) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  exact hasLiftingProperty_precomp_box f _ _ (hf _ (inferInstanceAs (Mono _)))

/-- If horns extend to a diagram along the pushout-products with the corepresented diagram at an
index, the level at that index is a Kan complex. -/
theorem kanComplex_of_box {Y : J ⥤ SSet.{u}} (j : J)
    (h : ∀ (m : ℕ) (k : Fin (m + 2)) (u : boxObj (initial.to (uliftCorep.{u} j)) Λ[m + 1, k].ι ⟶ Y),
      ∃ v, box (initial.to (uliftCorep.{u} j)) Λ[m + 1, k].ι ≫ v = u) :
    SSet.KanComplex (Y.obj j) := by
  have := fibration_precomp_of_box h
  let e := (isTerminalInitial Y).uniqueUpToIso terminalIsTerminal
  have he : Fibration e.hom := inferInstance
  have : SSet.KanComplex (mapSpace (⊥_ (J ⥤ SSet.{u})) Y) :=
    (isFibrant_iff _).2 (by rwa [terminal.hom_ext e.hom (terminal.from _)] at he)
  have : SSet.KanComplex (mapSpace (uliftCorep.{u} j) Y) :=
    isFibrant_of_fibration (precomp (initial.to (uliftCorep.{u} j)) Y)
  exact isFibrant_of_fibration (evalUliftCorep j Y).inv

end mapSpace

namespace MultiSimplicialSpace

open SimplicialSpace

variable {n : ℕ}

/-- The section of the projection onto the multi-index vanishing above `i` given by first
vertices. -/
def fromZeroAbove (i : Fin n) (k : MultiSimplex n) : zeroAbove i k ⟶ k := fun j ↦
  if h : i < j then eqToHom (if_pos h) ≫ SimplexCategory.const ⦋0⦌ _ 0
  else eqToHom (if_neg h)

@[simp]
theorem fromZeroAbove_toZeroAbove (i : Fin n) (k : MultiSimplex n) :
    fromZeroAbove i k ≫ toZeroAbove i k = 𝟙 _ := by
  funext j
  change fromZeroAbove i k j ≫ toZeroAbove i k j = 𝟙 _
  by_cases h : i < j
  · have e : SimplexCategory.const ⦋0⦌ (k j) 0 ≫ SimplexCategory.const (k j) ⦋0⦌ 0 = 𝟙 _ := by
      ext x
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [fromZeroAbove, toZeroAbove, dif_pos h, dif_pos h, Category.assoc, reassoc_of% e]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  · rw [fromZeroAbove, toZeroAbove, dif_neg h, dif_neg h]
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

variable (n) in
/-- The maps along which restriction into a completion is to be a Kan fibration. -/
inductive FibrationShape : Type
  /-- The empty diagram in a corepresentable one: levels are Kan complexes. -/
  | level (k : MultiSimplex n)
  /-- A boundary inclusion in a direction: the directions are discretely fibrant. -/
  | boundary (i : Fin n) (k : MultiSimplex n) (a : ℕ)

variable (n) in
/-- The maps along which restriction into a completion is to be a trivial fibration. -/
inductive EquivalenceShape : Type
  /-- A union of a front and a back face in a direction: the Segal condition. -/
  | spine (i : Fin n) (k : MultiSimplex n) (m l : ℕ)
  /-- The first vertices above a vanishing index: essential constancy. -/
  | constant (i : Fin n) (k : MultiSimplex n) (h : k i = ⦋0⦌)
  /-- The first vertex of the walking chain of invertible edges: completeness. -/
  | complete (i : Fin n) (k : MultiSimplex n) (h : ∀ j, i < j → k j = ⦋0⦌)

/-- The map given by a shape. -/
noncomputable def FibrationShape.arrow : FibrationShape n → Arrow (MultiSimplicialSpace.{u} n)
  | .level k => Arrow.mk (initial.to (mapSpace.uliftCorep.{u} (op k)))
  | .boundary i k a =>
    Arrow.mk ((alongDirection i k).map (discreteSpaceMap (∂Δ[a] : SSet.Subcomplex Δ[a]).ι))

/-- The map given by a shape. -/
noncomputable def EquivalenceShape.arrow : EquivalenceShape n → Arrow (MultiSimplicialSpace.{u} n)
  | .spine i k m l => Arrow.mk ((alongDirection i k).map
      (discreteSpaceMap (pairShape (frontIncl m l) (backIncl m l)).ι))
  | .constant i k _ => Arrow.mk (mapSpace.uliftCorepMap.{u} (fromZeroAbove i k).op)
  | .complete i k _ => Arrow.mk ((alongDirection i k).map (discreteSpaceMap invertibleChainVertex))

/-- The cells attached to complete a multi-simplicial space. -/
noncomputable def completionCell :
    (FibrationShape n × Σ m : ℕ, Fin (m + 2)) ⊕ EquivalenceShape n × ℕ →
      Arrow (MultiSimplicialSpace.{u} n)
  | .inl (s, ⟨m, j⟩) => Arrow.mk (mapSpace.box s.arrow.hom Λ[m + 1, j].ι)
  | .inr (s, m) => Arrow.mk (mapSpace.box s.arrow.hom ∂Δ[m].ι)

variable (n) in
/-- The class of cells attached to complete a multi-simplicial space. -/
noncomputable def completionCells : MorphismProperty (MultiSimplicialSpace.{u} n) :=
  .ofHoms fun x : ULift.{u} _ ↦ (completionCell (n := n) x.down).hom

/-- The cells belong to their class. -/
theorem completionCell_mem
    (x : (FibrationShape n × Σ m : ℕ, Fin (m + 2)) ⊕ EquivalenceShape n × ℕ) :
    completionCells.{u} n (completionCell x).hom :=
  MorphismProperty.ofHoms.mk (f := fun x : ULift.{u} _ ↦ (completionCell (n := n) x.down).hom) ⟨x⟩

/-- Diagrams over a category in the lowest universe in a locally presentable category form a
locally presentable category. -/
instance isLocallyPresentable_functor {A : Type (u + 1)} [Category.{u} A]
    [IsLocallyPresentable.{u} A] [HasPullbacks A] (C : Type) [SmallCategory C] :
    IsLocallyPresentable.{u} (Cᵒᵖ ⥤ A) :=
  ((ULiftHomULiftCategory.equiv.{u, u} C).op.congrLeft (E := A)).symm.isLocallyPresentable

instance : IsLocallyPresentable.{u} (MultiSimplicialSpace.{u} n) :=
  inferInstanceAs (IsLocallyPresentable.{u}
    ((MultiSimplex n)ᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type u))

instance hasSmallObjectArgument_completionCells :
    MorphismProperty.HasSmallObjectArgument.{u} (completionCells.{u} n) :=
  hasSmallObjectArgument_ofHoms _

/-- Lifting against restriction along a spread map, as a trivial fibration in the direction. -/
theorem rlp_precomp_alongDirection {i : Fin n} {k : MultiSimplex n} {S T : SimplicialSpace.{u}}
    (c : S ⟶ T) (Y : MultiSimplicialSpace.{u} n) (W : MorphismProperty SSet.{u}) :
    W.rlp (mapSpace.precomp ((alongDirection i k).map c) Y) ↔
      W.rlp (mapSpace.precomp c (Y.direction i k)) :=
  forall₄_congr fun _ _ j _ ↦ hasLiftingProperty_precomp_alongDirection c j Y

/-- The levels of the restriction to a direction of a diagram with Kan levels are Kan. -/
theorem kanComplex_direction {Y : MultiSimplicialSpace.{u} n} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (i : Fin n) (k : MultiSimplex n) (a : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((Y.direction i k).obj a) :=
  hY _

/-- Restriction along the first vertices above a vanishing index is the structure map. -/
theorem nonempty_arrowIso_constant (Y : MultiSimplicialSpace.{u} n) (i : Fin n)
    (k : MultiSimplex n) :
    Nonempty (Arrow.mk (mapSpace.precomp (mapSpace.uliftCorepMap.{u} (fromZeroAbove i k).op) Y) ≅
      Arrow.mk (Y.map (fromZeroAbove i k).op)) :=
  ⟨Arrow.isoMk (mapSpace.evalUliftCorep _ Y) (mapSpace.evalUliftCorep _ Y)
    (mapSpace.precomp_uliftCorepMap _ Y).symm⟩

/-- A multi-simplicial space to which all cells extend is a complete `n`-fold Segal space. -/
theorem isCompleteNFoldSegalSpace_of_completionCells {Y : MultiSimplicialSpace.{u} n}
    (h : ∀ ⦃A B : MultiSimplicialSpace.{u} n⦄ (i : A ⟶ B), completionCells n i →
      ∀ u : A ⟶ Y, ∃ v, i ≫ v = u) :
    Y.IsCompleteNFoldSegalSpace := by
  have hfib : ∀ s : FibrationShape n, Fibration (mapSpace.precomp s.arrow.hom Y) := fun s ↦
    mapSpace.fibration_precomp_of_box fun m j ↦ h _ (completionCell_mem (.inl (s, ⟨m, j⟩)))
  have htriv : ∀ s : EquivalenceShape n,
      (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp s.arrow.hom Y) := fun s ↦
    mapSpace.rlp_precomp_of_box fun m ↦ h _ (completionCell_mem (.inr (s, m)))
  have hK : ∀ k, SSet.KanComplex (Y.obj k) := fun k ↦
    mapSpace.kanComplex_of_box (op k.unop) fun m j ↦
      h _ (completionCell_mem (.inl (FibrationShape.level k.unop, ⟨m, j⟩)))
  have hF : ∀ i k, (Y.direction i k).IsDiscretelyFibrant := fun i k ↦
    isDiscretelyFibrant_of_boundary fun a ↦
      (SSet.modelCategoryQuillen.fibration_iff _).2 ((rlp_precomp_alongDirection _ Y _).1
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (hfib (.boundary i k a))))
  have hS : ∀ i k, (Y.direction i k).IsSegalSpace := fun i k ↦
    ⟨kanComplex_direction hK i k, fun m l ↦ by
      obtain ⟨e⟩ := nonempty_arrowIso_spineMap (Y.direction i k) m l
      exact ((hF i k).isHomotopyPullback_iff (kanComplex_direction hK i k) m l).2
        ((MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1
          ((rlp_precomp_alongDirection _ Y _).1 (htriv (.spine i k m l))))⟩
  refine { isKan := hK, isSegal := hS, essentiallyConstant := ?_, isComplete := ?_ }
  · intro i k hk
    obtain ⟨e⟩ := nonempty_arrowIso_constant Y i k
    have hw : IsWeakEquivalence (Y.map (fromZeroAbove i k).op) := .of_rlp
      ((MorphismProperty.rlp _).arrow_mk_iso_iff e |>.1 (htriv (.constant i k hk)))
    refine (IsWeakEquivalence.comp_iff_left hw).1 ?_
    rw [← Y.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, Y.map_id]
    exact IsWeakEquivalence.id _
  · intro i k hk
    refine ⟨hS i k, ((hF i k).isWeakEquivalence_toInvertibleEdges_iff (hS i k)).2 (.of_rlp ?_)⟩
    exact (rlp_precomp_alongDirection _ Y _).1 (htriv (.complete i k hk))

/-- Restriction along the cells is a trivial fibration of mapping spaces into an injectively
fibrant complete `n`-fold Segal space. -/
theorem rlp_precomp_completionCells {Z : MultiSimplicialSpace.{u} n}
    (hZ : Z.IsCompleteNFoldSegalSpace) (hZ' : IsInjectivelyFibrant Z)
    {A B : MultiSimplicialSpace.{u} n} {f : A ⟶ B} (hf : completionCells n f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (mapSpace.precomp f Z) := by
  have hF : ∀ i k, (Z.direction i k).IsDiscretelyFibrant := fun i k K L c hc ↦
    have := mono_discreteSpaceMap c
    mapSpace.fibration_precomp _ (isInjectivelyFibrant_direction hZ' i k)
  obtain ⟨⟨s, m, j⟩ | ⟨s, m⟩⟩ := hf
  · have : Mono s.arrow.hom := by
      cases s with
      | level k => exact mapSpace.mono_initialTo _
      | boundary i k a =>
        have := mono_discreteSpaceMap (∂Δ[a] : SSet.Subcomplex Δ[a]).ι
        exact mono_alongDirection_map _
    have := mapSpace.fibration_precomp s.arrow.hom hZ'
    exact mapSpace.rlp_precomp_box_horn m j
  · refine mapSpace.rlp_precomp_box_boundary ?_ m
    cases s with
    | spine i k m l =>
      refine (rlp_precomp_alongDirection _ Z _).2 ?_
      obtain ⟨e⟩ := nonempty_arrowIso_spineMap (Z.direction i k) m l
      exact (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.2
        (((hF i k).isHomotopyPullback_iff (hZ.isSegal i k).isKan m l).1
          ((hZ.isSegal i k).segal m l))
    | constant i k hk =>
      change (MorphismProperty.monomorphisms SSet.{u}).rlp
        (mapSpace.precomp (mapSpace.uliftCorepMap.{u} (fromZeroAbove i k).op) Z)
      have hp : IsWeakEquivalence (Z.map (fromZeroAbove i k).op) := by
        refine (IsWeakEquivalence.comp_iff_right (hZ.essentiallyConstant i k hk)).1 ?_
        rw [← Z.map_comp, ← op_comp, fromZeroAbove_toZeroAbove, op_id, Z.map_id]
        exact IsWeakEquivalence.id _
      have : Mono (mapSpace.uliftCorepMap (J := (MultiSimplex n)ᵒᵖ) (fromZeroAbove i k).op) := by
        have : ∀ a, Mono ((mapSpace.uliftCorepMap (J := (MultiSimplex n)ᵒᵖ)
            (fromZeroAbove i k).op).app a) := fun a ↦ by
          refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun b ↦ (mono_iff_injective _).2 ?_
          rintro ⟨x⟩ ⟨y⟩ hxy
          replace hxy : (fromZeroAbove i k).op ≫ x = (fromZeroAbove i k).op ≫ y :=
            congrArg ULift.down hxy
          refine ULift.ext _ _ (Quiver.Hom.unop_inj ?_)
          have := congrArg (fun g ↦ g.unop ≫ toZeroAbove i k) hxy
          have h₁ : ∀ g : a.unop ⟶ zeroAbove i k,
              (g ≫ fromZeroAbove i k) ≫ toZeroAbove i k = g := fun g ↦ by
            rw [Category.assoc, fromZeroAbove_toZeroAbove, Category.comp_id]
          exact (h₁ x.unop).symm.trans (this.trans (h₁ y.unop))
        exact NatTrans.mono_of_mono_app _
      have := mapSpace.fibration_precomp
        (mapSpace.uliftCorepMap (J := (MultiSimplex n)ᵒᵖ) (fromZeroAbove i k).op) hZ'
      have := mapSpace.kanComplex (X := mapSpace.uliftCorep (op (zeroAbove i k))) hZ'
      refine IsWeakEquivalence.rlp_of_fibration ?_
      refine (IsWeakEquivalence.comp_iff_left
        (IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep _ Z).hom)).1 ?_
      rw [mapSpace.precomp_uliftCorepMap]
      exact (IsWeakEquivalence.comp_iff_right
        (IsWeakEquivalence.of_isIso (mapSpace.evalUliftCorep _ Z).hom)).2 hp
    | complete i k hk =>
      refine (rlp_precomp_alongDirection _ Z _).2 ?_
      have := mapSpace.kanComplex (X := discreteSpace (SSet.stdSimplex.{u}.obj ⦋0⦌))
        (isInjectivelyFibrant_direction hZ' i k)
      have := hF i k invertibleChainVertex inferInstance
      exact IsWeakEquivalence.rlp_of_fibration
        (((hF i k).isWeakEquivalence_toInvertibleEdges_iff (hZ.isSegal i k)).1
          (hZ.isComplete i k hk).complete)

/-- A composite of cells out of an `n`-fold Segal space into a space to which all cells extend is
a completion. -/
theorem isCompletion_of_completionCells {X Y : MultiSimplicialSpace.{u} n} {η : X ⟶ Y}
    (hX : X.IsNFoldSegalSpace) (hη : (completionCells n).rlp.llp η)
    (hY : ∀ ⦃A B : MultiSimplicialSpace.{u} n⦄ (i : A ⟶ B), completionCells n i →
      ∀ u : A ⟶ Y, ∃ v, i ≫ v = u) :
    IsCompletion η where
  isNFold := hX
  isComplete := isCompleteNFoldSegalSpace_of_completionCells hY
  universal _ hZ hZ' := .of_rlp
    (mapSpace.rlp_precomp_of_llp_rlp (fun _ _ _ hf ↦ rlp_precomp_completionCells hZ hZ' hf) hη)

variable (n) in
/-- Completions of `n`-fold Segal spaces exist, functorially and for every multi-simplicial
space: a natural map built from cells into spaces to which all cells extend. -/
theorem exists_completion_functor :
    ∃ (L : MultiSimplicialSpace.{u} n ⥤ MultiSimplicialSpace.{u} n) (η : 𝟭 _ ⟶ L),
      ∀ X, (completionCells n).rlp.llp (η.app X) ∧
        ∀ ⦃A B : MultiSimplicialSpace.{u} n⦄ (i : A ⟶ B), completionCells n i →
          ∀ u : A ⟶ L.obj X, ∃ v, i ≫ v = u := by
  let data := MorphismProperty.functorialFactorizationData
    (completionCells n).rlp.llp (completionCells n).rlp
  let T : MultiSimplicialSpace.{u} n ⥤ Arrow (MultiSimplicialSpace.{u} n) :=
    { obj := fun X ↦ Arrow.mk (terminal.from X)
      map := fun f ↦ Arrow.homMk f (𝟙 _) (terminal.hom_ext _ _) }
  let ι : 𝟭 (MultiSimplicialSpace.{u} n) ⟶ T ⋙ data.Z :=
    { app := fun X ↦ data.i.app (T.obj X)
      naturality := fun _ _ f ↦ data.i.naturality (T.map f) }
  refine ⟨T ⋙ data.Z, ι, fun X ↦ ⟨data.hi _, fun A B i hi u ↦ ?_⟩⟩
  have := data.hp (T.obj X) i hi
  have sq : CommSq u i (data.p.app (T.obj X)) (terminal.from B) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨⟨⟨l, hl, -⟩⟩⟩ := this.sq_hasLift sq
  exact ⟨l, hl⟩

/-- Every `n`-fold Segal space has a completion. -/
theorem exists_isCompletion {X : MultiSimplicialSpace.{u} n} (hX : X.IsNFoldSegalSpace) :
    ∃ (Y : MultiSimplicialSpace.{u} n) (η : X ⟶ Y), IsCompletion η := by
  obtain ⟨L, η, h⟩ := exists_completion_functor n
  exact ⟨L.obj X, η.app X, isCompletion_of_completionCells hX (h X).1 (h X).2⟩

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ}

/-- A diagram of `n`-fold Segal spaces over Segal's category has a completion. -/
theorem exists_isCompletion {A : GammaSpace.{u} n} (hA : ∀ m, (A.level m).IsNFoldSegalSpace) :
    ∃ (B : GammaSpace.{u} n) (η : A ⟶ B), IsCompletion η := by
  obtain ⟨L, η, h⟩ := MultiSimplicialSpace.exists_completion_functor n
  let θ : A ⟶ Functor.uncurry.obj (A.levels ⋙ L) :=
    (Functor.currying.counitIso.inv.app A :) ≫
      Functor.uncurry.map (Functor.whiskerLeft A.levels η)
  refine ⟨Functor.uncurry.obj (A.levels ⋙ L), θ, ⟨fun m ↦ ?_⟩⟩
  let e : L.obj (A.level m) ≅
      Prod.sectR (SegalGamma.mk m) (MultiSimplex n)ᵒᵖ ⋙ Functor.uncurry.obj (A.levels ⋙ L) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun u ↦ by
      change _ = 𝟙 _ ≫ (L.map (A.levels.map (𝟙 _))).app _ ≫ (L.obj _).map u
      simp [GammaSpace.level]
      exact Category.comp_id _)
  have he : Functor.whiskerLeft (Prod.sectR (SegalGamma.mk m) (MultiSimplex n)ᵒᵖ) θ =
      η.app (A.level m) ≫ e.hom := by
    ext k : 2
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  rw [he]
  refine MultiSimplicialSpace.isCompletion_of_completionCells (hA m)
    ((MorphismProperty.cancel_right_of_respectsIso _ _ e.hom).2 (h _).1) fun S T i hi u ↦ ?_
  obtain ⟨v, hv⟩ := (h _).2 i hi (u ≫ e.inv)
  exact ⟨v ≫ e.hom, by rw [reassoc_of% hv, Iso.inv_hom_id, Category.comp_id]⟩

end GammaSpace

end Canon
