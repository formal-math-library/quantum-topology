import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Named

/-!
# Contraction of contexts with even cells

The squares between the objects of even cells over a vertex project to the context and to the
constant context at this vertex.  Both projections are natural.

## Main definitions

* `StatementNotions.Named.squaresToId`: the first sides of squares.
* `StatementNotions.Named.squaresToVertex`: the second sides of squares.
-/

open CategoryTheory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs FurtherProofs.MultifusionClassification

variable {ℓ : ZMod 2 → (SuperVec.{0} ℂ).1}

namespace EvenCells

variable {ι : Type} {t : ι} {X Y : CentralCat.{0, 0} ℂ ι (SuperVec ℂ).1} {Φ : X ⟶ Y}
  {c : EvenCells X ℓ} {c' : EvenCells Y ℓ} (h : c.map Φ = c') {N : VertexNames X t ℓ}
  {N' : VertexNames Y t ℓ} (h' : N.map Φ = N')
include h h'

theorem lift_map_of_eq (h₀ : ∀ i, Φ.functor.obj i t (c.obj i t) = c'.obj i t) :
    (c.lift N).map (pathCatMap Φ h₀) = c'.lift N' := by
  subst h h'
  exact c.lift_map N Φ

theorem atVertex_map_of_eq :
    (c.atVertex N).map (CentralCat.reindexHom (fun _ => t) Φ) = c'.atVertex N' := by
  subst h h'
  exact c.atVertex_map N Φ

end EvenCells

namespace Named

variable {n : SimplexCategoryᵒᵖ} (t : Fin (n.unop.len + 1)) {X Y : Named ℓ n}

/-- The names of the lines at a vertex. -/
noncomputable abbrev lines (X : Named ℓ n) : VertexNames X.context.toCentralCat t ℓ :=
  (X.names t).lines ℓ

/-- The contexts of squares. -/
noncomputable def squares (X : Named ℓ n) : Named ℓ n :=
  of (X.even.squareContext t)
    (fun i => (BimoduleContext.isEquivalence_central_iff (.of_hom (X.even.squareFst t)) i).2
      (X.isSuper i))
    (X.even.lift (lines t X)) fun s => (X.names s).square (X.names t) _

/-- The first side of squares. -/
noncomputable def squaresFst (X : Named ℓ n) : squares t X ⟶ X :=
  homMk (X.even.squareFst t) (X.even.lift_map_fst _) fun _ => VertexNames.square_fst _ _ _

/-- The objects over a vertex are preserved. -/
theorem obj_even (g : X ⟶ Y) (i : Fin (n.unop.len + 1)) :
    (central g).functor.obj i t (X.even.obj i t) = Y.even.obj i t :=
  congrArg (fun c : EvenCells Y.context.toCentralCat ℓ => c.obj i t) (even_map g)

/-- The map of squares. -/
noncomputable def squareContextMap (g : X ⟶ Y) :
    X.even.squareContext t ⟶ Y.even.squareContext t :=
  ⟨pathCatMap (central g) (obj_even t g), isWeakEquivalence_of_comp_right
    (Y.even.isWeakEquivalence_fst t) (by
      have h : (pathCatMap (central g) (obj_even t g)).functor ≫ (pathCatFst _ _).functor =
          (pathCatFst _ _).functor ≫ (central g).functor :=
        congrArg (fun Φ : pathCat X.context.toCentralCat (X.even.obj · t) ⟶
          Y.context.toCentralCat => Φ.functor) (pathCatMap_fst (central g) (obj_even t g))
      exact h ▸ (X.even.isWeakEquivalence_fst t).comp g.1.1.1.2)⟩

theorem lines_map (g : X ⟶ Y) : (lines t X).map (central g) = lines t Y :=
  (VertexNames.map_along _ _ _ _).trans (congrArg (VertexNames.lines · ℓ) (names_map g t))

/-- The map of squares with their cells and names. -/
noncomputable def squaresMap (g : X ⟶ Y) : squares t X ⟶ squares t Y :=
  homMk (squareContextMap t g) (EvenCells.lift_map_of_eq (even_map g) (lines_map t g) _)
    fun s => by
      refine (VertexNames.square_map _ _ _ _ _).trans ?_
      rw [names_map, names_map]
      rfl

/-- Squares as a functor. -/
noncomputable def squaresFunctor : Named ℓ n ⥤ Named ℓ n where
  obj := squares t
  map := squaresMap t
  map_id _ := hom_ext pathCatMap_id
  map_comp _ _ := hom_ext (pathCatMap_comp _ _ _ _ _)

/-- The first side of squares as a transformation. -/
noncomputable def squaresToId : squaresFunctor (ℓ := ℓ) t ⟶ 𝟭 _ where
  app := squaresFst t
  naturality _ _ _ := hom_ext (pathCatMap_fst _ _)

/-- The constant context at a vertex. -/
noncomputable def atVertex (X : Named ℓ n) : Named ℓ n :=
  of ((BimoduleContext.reindex fun _ => t).obj X.context) (fun _ => X.isSuper t)
    (X.even.atVertex (lines t X)) fun s => (X.names t).reindex (fun _ => t) s

/-- The map of constant contexts. -/
noncomputable def atVertexMap (g : X ⟶ Y) : atVertex t X ⟶ atVertex t Y :=
  homMk ((BimoduleContext.reindex fun _ => t).map g.1.1.1)
    (EvenCells.atVertex_map_of_eq (even_map g) (lines_map t g))
    fun s => congrArg (VertexNames.reindex (fun _ => t) s) (names_map g t)

/-- Constant contexts as a functor. -/
noncomputable def atVertexFunctor : Named ℓ n ⥤ Named ℓ n where
  obj := atVertex t
  map := atVertexMap t
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- The second side of squares as a transformation. -/
noncomputable def squaresToVertex : squaresFunctor (ℓ := ℓ) t ⟶ atVertexFunctor t where
  app X := homMk (X.even.squareSnd t) rfl fun _ => VertexNames.square_snd _ _ _ _
  naturality _ _ _ := hom_ext (pathCatMap_snd _ _ _ _)

end Named

end StatementNotions
