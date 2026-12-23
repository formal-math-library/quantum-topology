import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Contraction
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Value
import Canon.Lemmas.StatementNotions.Supercohomology.InvariantSections

/-!
# Complete invariants of even cells

The contexts with even cells and names are joined by natural maps to the words with the even cells
that they have at the vertex `0`.  So an invariant that determines these even cells of words, and
takes all values on words, is a weak equivalence.

## Main definitions

* `StatementNotions.wordsContext n`: the words as a context with several objects.
* `StatementNotions.Named.wordsToVertex X`: the map from words to the context at the vertex `0`.

## Main results

* `StatementNotions.isWeakEquivalence_map_of_words`: the criterion.
-/

open CategoryTheory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs.MultifusionClassification
open ComplementaryLemmas.SuperFusion (smallSuper)
open ShortProofs.HigherFusion (WittInvertible.generates_unit)
open ShortProofs.HigherFusion.WittVertices (positiveContext)

/-- A family generates if a part of it does. -/
theorem generates_of_comp {B : LinearTwoCat.{0, 0} ℂ} {α β : Type*} {p : α → B} {q : β → α}
    (h : B.Generates (p ∘ q)) : B.Generates p := fun y => by
  obtain ⟨n, a, f⟩ := h y
  exact ⟨n, q ∘ a, f⟩

/-- The words as a context with several objects. -/
noncomputable def wordsContext (n : ℕ) : BimoduleContext ℂ n :=
  (BimoduleContext.reindex fun _ => 0).obj
    ((BimoduleContext.ofWitt ℂ 0).obj (positiveContext (smallSuper ℂ)))

namespace Named

variable {n : SimplexCategoryᵒᵖ}

/-- The words with even cells and the letters as names. -/
noncomputable def ofWords (s : WordCells (Fin (n.unop.len + 1))) : Named superLines.line n :=
  of (wordsContext n.unop.len) (fun _ => isEquivalence_superWords ℂ) s fun i => lettersAt i

variable (X : Named superLines.line n)

/-- The even cells of words at the vertex `0`. -/
noncomputable abbrev words : WordCells (Fin (n.unop.len + 1)) :=
  X.even.words (X.names 0) (X.isSuper 0)

/-- The map from words given by the names, as a morphism of contexts. -/
noncomputable def frameHom : wordsContext n.unop.len ⟶ (atVertex 0 X).context :=
  ⟨CentralCat.reindexHom (fun _ => 0) (X.names 0).frame,
    { isEquivalence := fun _ _ x y => (X.names 0).isEquivalence_frame (X.isSuper 0) 0 0 x y
      generates := fun _ _ => generates_of_comp
        (q := fun _ : PUnit.{1} => (superWords ℂ).toGrayCat.unit 0)
          ((congrArg (fun x => (X.context.toCentralCat.toGrayCat.hom 0 0).Generates
            fun _ : PUnit.{1} => x) ((X.names 0).frame.functor.obj_unit 0)).mpr
              (WittInvertible.generates_unit X.context.isInvertible 0)) }⟩

variable {X}

/-- The map from words to the context at the vertex `0`, with even cells and names. -/
noncomputable def wordsToVertex {s : WordCells (Fin (n.unop.len + 1))} (h : X.words = s) :
    ofWords s ⟶ atVertex 0 X :=
  homMk X.frameHom (h ▸ X.even.words_map_frame (X.names 0) (X.isSuper 0)) fun i =>
    congrArg (VertexNames.reindex (fun _ => 0) i) (X.names 0).letters_map_frame

theorem frame_comp {Y : Named superLines.line n} (f : X ⟶ Y) :
    (X.names 0).frame ≫ CentralCat.reindexHom (fun _ => 0) (central f) = (Y.names 0).frame :=
  ((X.names 0).frame_comp (central f)).trans (congrArg VertexNames.frame (names_map f 0))

theorem central_map_ofWords {α : Type*} (s : α → WordCells (Fin (n.unop.len + 1)))
    {x y : Discrete α} (f : x ⟶ y) :
    central ((Discrete.functor fun a => ofWords (s a)).map f) =
      𝟙 (wordsContext n.unop.len).toCentralCat := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain rfl : x = y := Discrete.eq_of_hom f
  rfl

end Named

open HigherCat SimplicialCells

variable {S : SSet.{1}} (v : (evenCells superLines.line).Invariant S)

/-- An invariant of even cells as an invariant of even cells with names. -/
noncomputable def namedInvariant : (namedCells superLines.line).Invariant S where
  app {_ X} _ := v.app X.cells
  push f _ := (congrArg v.app f.2).symm.trans (v.push f.1 _)
  pull φ _ _ := v.pull φ _

/-- Names do not change the space of contexts with even cells. -/
theorem isWeakEquivalence_map_of_named (h : IsWeakEquivalence (namedInvariant v).map) :
    IsWeakEquivalence v.map := by
  have e : spaceMap (namedCells superLines.line).forget ≫ v.map = (namedInvariant v).map := by
    ext n x
    rfl
  have h' := (vertexNames (evenCells superLines.line)).extendFromBoundary
  exact h'.isEquivariantWeakEquivalence.of_comp_left (e ▸ h)

/-- **Invariants of even cells are complete** if they determine the even cells of words at a vertex
and take all values on words. -/
theorem isWeakEquivalence_map_of_words
    (s : ∀ n : SimplexCategoryᵒᵖ, S.obj n → WordCells (Fin (n.unop.len + 1)))
    (hs : ∀ n y, v.app (Named.ofWords (s n y)).base.cells = y)
    (h : ∀ n (X : Named superLines.line n), X.words = s n (v.app X.base.cells)) :
    IsWeakEquivalence v.map := by
  refine isWeakEquivalence_map_of_named v ((namedInvariant v).isWeakEquivalence_map fun n =>
    ⟨fun y => Named.ofWords (s n y), hs n, ?_⟩)
  let τ : ((namedInvariant v).toDiscrete.app n).1 ⋙
      Discrete.functor (fun y => Named.ofWords (s n y)) ⟶ Named.atVertexFunctor 0 :=
    { app := fun X : Named superLines.line n => Named.wordsToVertex (h n X)
      naturality := fun (X Y : Named superLines.line n) f => Named.hom_ext
        ((congrArg (· ≫ CentralCat.reindexHom (fun _ => 0) (Y.names 0).frame)
          (Named.central_map_ofWords (s n)
            (((namedInvariant v).toDiscrete.app n).1.map f))).trans ((Category.id_comp _).trans
              (congrArg (CentralCat.reindexHom fun _ => 0) (Named.frame_comp f).symm))) }
  exact (Zigzag.of_hom τ).trans ((Zigzag.of_inv (Named.squaresToVertex 0)).trans
    (.of_hom (Named.squaresToId 0)))

end StatementNotions
