import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Names

/-!
# Even cells at a vertex

The even cells of the linear Gray category of squares between the objects over a vertex `t` project
to even cells at `t`.  Their objects are units and their multiplications are lines.

## Main definitions

* `StatementNotions.EvenCells.atVertex`: the even cells at a vertex.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions.EvenCells

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (pathCat pathCatSnd pathCatMap_snd)
open UniversalMonoid (word word_comp word_eqToHom)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι E}
  {ℓ : ZMod 2 → E} (c : EvenCells X ℓ) {t : ι} (N : VertexNames X t ℓ)

/-- The projection of squares to endomorphisms of a vertex. -/
noncomputable def toVertex (t : ι) :
    pathCat X (fun a => c.obj a t) ⟶ X.reindex (fun _ : ι => t) :=
  pathCatSnd X (fun a => c.obj a t) fun i x y => (c.isEquivalence_left i t t).1 x y

/-- The even cells at a vertex. -/
noncomputable def atVertex : EvenCells (X.reindex fun _ : ι => t) ℓ :=
  (c.lift N).map (c.toVertex t)

/-- The multiplications at a vertex are lines. -/
theorem word_mul_atVertex (a b d : ι) :
    word ((c.atVertex N).mul a b d) = word (N.name (c.parity a b d t)) :=
  ((c.lift N).word_map_mul _ a b d).trans ((word_comp _ _).trans
    ((congrArg (· * _) (word_eqToHom _)).trans (one_mul _)))

/-- The even cells at a vertex are natural. -/
theorem atVertex_map (Φ : X ⟶ Y) :
    (c.atVertex N).map (CentralCat.reindexHom (fun _ : ι => t) Φ) =
      (c.map Φ).atVertex (N.map Φ) := by
  rw [atVertex, ← map_comp, atVertex, ← lift_map, ← map_comp]
  exact congrArg (c.lift N).map (pathCatMap_snd Φ _ _ _).symm

end StatementNotions.EvenCells
