import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.SquareContext
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Words
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleWittCover
import Canon.Lemmas.StatementNotions.Supercohomology.TupleCells
import Canon.Lemmas.StatementNotions.Supercohomology.UnsignedCells

/-!
# Even cells and names on contexts

The contexts with invertible morphisms have even cells.  Together with even cells we choose names
for the super vector spaces at all vertices.  This choice is contractible.

## Main definitions

* `StatementNotions.evenCells ℓ`: the even cells of contexts with invertible morphisms.
* `StatementNotions.vertexNames C`: the names at the vertices of contexts with cells.
* `StatementNotions.Named ℓ n`: contexts with even cells and names.
-/

open CategoryTheory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs FurtherProofs.MultifusionClassification

variable (ℓ : ZMod 2 → (SuperVec.{0} ℂ).1)

/-- The even cells of contexts with invertible morphisms. -/
noncomputable def evenCells : SimplicialCells (forgetInvolution invertibleContexts) where
  cells {n} X := ULift.{1} (EvenCells (X.1 : BimoduleContext ℂ n.unop.len).toCentralCat ℓ)
  push f c := ⟨c.down.map f.1.1⟩
  push_id c := congrArg ULift.up c.down.map_id
  push_comp f g c := congrArg ULift.up (c.down.map_comp f.1.1 g.1.1)
  push_involution c := congrArg ULift.up c.down.map_id
  pull φ _ c := ⟨c.down.restrict φ.unop.toOrderHom⟩
  pull_push _ _ _ _ _ := rfl
  pull_id _ := HEq.rfl
  pull_comp _ _ _ _ := HEq.rfl

/-- Single vertices. -/
def singles : Tuples where
  obj V := V
  map φ := φ
  last := 0
  ofEntries := Equiv.funUnique (Fin 1) _
  map_ofEntries _ _ := rfl

/-- The names at the vertices of contexts with cells. -/
noncomputable def vertexNames (C : SimplicialCells (forgetInvolution invertibleContexts)) :
    TupleCells singles C.total where
  cells {n} X s := ULift.{1}
    (VertexNames (X.base.1 : BimoduleContext ℂ n.unop.len).toCentralCat s (smallObj ℂ))
  nonempty X s := ⟨⟨⟨_, fun _ => Iso.refl _⟩⟩⟩
  push f _ N := ⟨N.down.map f.1.1.1⟩
  push_id N := congrArg ULift.up N.down.map_id
  push_comp f g _ N := congrArg ULift.up (N.down.map_comp f.1.1.1 g.1.1.1)
  push_involution N := congrArg ULift.up N.down.map_id
  pull φ _ s :=
    { toFun := fun N => ⟨⟨N.down.name, N.down.iso⟩⟩
      invFun := fun N => ⟨⟨N.down.name, N.down.iso⟩⟩ }
  pull_push _ _ _ _ _ _ := rfl
  pull_id _ := HEq.rfl
  pull_comp _ _ _ _ _ _ h := by
    obtain rfl := eq_of_heq h
    exact HEq.rfl

/-- The names at the vertices of contexts with even cells. -/
noncomputable abbrev namedCells : SimplicialCells (evenCells ℓ).total :=
  (vertexNames (evenCells ℓ)).simplicialCells

/-- Contexts with even cells and names. -/
abbrev Named (n : SimplexCategoryᵒᵖ) := (namedCells ℓ).Total n

namespace Named

variable {ℓ} {n : SimplexCategoryᵒᵖ}

/-- The context. -/
abbrev context (X : Named ℓ n) : BimoduleContext ℂ n.unop.len := X.base.base.1

/-- The even cells. -/
abbrev even (X : Named ℓ n) : EvenCells X.context.toCentralCat ℓ := X.base.cells.down

/-- The names. -/
abbrev names (X : Named ℓ n) (s : Fin (n.unop.len + 1)) :
    VertexNames X.context.toCentralCat s (smallObj ℂ) := (X.cells s).down

/-- The objects of the context are copies of super vector spaces. -/
theorem isSuper (X : Named ℓ n) : BimoduleContext.isSuper X.context := X.base.base.2.1

/-- A context with even cells and names. -/
noncomputable def of (T : BimoduleContext ℂ n.unop.len) (hT : BimoduleContext.isSuper T)
    (c : EvenCells T.toCentralCat ℓ) (N : ∀ s, VertexNames T.toCentralCat s (smallObj ℂ)) :
    Named ℓ n :=
  ⟨⟨⟨T, hT, fun i j => ⟨_, c.isInvertible_obj i j⟩⟩, ⟨c⟩⟩, fun s => ⟨N s⟩⟩

variable {X Y : Named ℓ n}

/-- The morphism given by a morphism of contexts. -/
noncomputable def homMk (Φ : X.context ⟶ Y.context) (h : X.even.map Φ.1 = Y.even)
    (h' : ∀ s, (X.names s).map Φ.1 = Y.names s) : X ⟶ Y :=
  ⟨⟨ObjectProperty.homMk Φ, congrArg ULift.up h⟩, funext fun s => congrArg ULift.up (h' s)⟩

/-- The morphism of contexts. -/
abbrev central (f : X ⟶ Y) : X.context.toCentralCat ⟶ Y.context.toCentralCat := f.1.1.1.1

theorem even_map (f : X ⟶ Y) : X.even.map (central f) = Y.even := congrArg ULift.down f.1.2

theorem names_map (f : X ⟶ Y) (s) : (X.names s).map (central f) = Y.names s :=
  congrArg ULift.down (congrFun f.2 s)

theorem hom_ext {f g : X ⟶ Y} (h : central f = central g) : f = g :=
  Subtype.ext (Subtype.ext (ObjectProperty.hom_ext _ (Subtype.ext h)))

end Named

end StatementNotions
