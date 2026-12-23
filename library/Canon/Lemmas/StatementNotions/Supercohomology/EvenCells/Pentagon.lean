import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.AtVertex

/-!
# The associators at a vertex

The associators of the even cells at a vertex `t` satisfy an equation with the associators of the
even cells on the tetrahedra with the vertex `t`, the pentagon.  It determines them.

## Main results

* `StatementNotions.EvenCells.pentagon`: the equation.
* `StatementNotions.EvenCells.atVertex_restrict`: restrictions of the even cells at a vertex.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions.EvenCells

open FurtherProofs Cells GrayWords
open FurtherProofs.MultifusionClassification (PathObj squares pathCat cell_compatIso_snd)

variable {k : Type w} [Field k] {ι κ : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X : CentralCat.{w, u} k ι E}
  {ℓ : ZMod 2 → E} (c : EvenCells X ℓ)

/-- Renaming the first square does not change the isomorphism of a 1-morphism. -/
theorem cell_iso_eqToHom_comp {D : LinearGrayCat.{w, u} k ι} {t i j : ι} {p : ∀ i, D.hom i t}
    {x y z : squares D p i j} (h : x = y) (g : y ⟶ z) :
    cell (PathObj.Hom.iso (eqToHom h ≫ g)).hom = cell (PathObj.Hom.iso g).hom := by
  subst h
  exact congrArg (fun g => cell (PathObj.Hom.iso g).hom) (PathObj.Hom.id_comp g)

/-- The associators at a vertex are the second sides of those of squares. -/
theorem cell_atVertex_assoc {t : ι} (N : VertexNames X t ℓ) (a b d e : ι) :
    cell ((c.atVertex N).assoc a b d e).hom =
      cell (PathObj.Hom.second (fun i x y => (c.isEquivalence_left i t t).1 x y)
        ((c.lift N).assoc a b d e).hom) := by
  rw [atVertex, cell_map_assoc]
  refine (congrArg (fun z => _ * lineCell _ a b d e z) (cell_compatIso_snd _ _ _)).trans ?_
  rw [map_one, mul_one]
  rfl

section

variable {t : ι} (N : VertexNames X t ℓ) (a b d e : ι)

/-- The source of an associator of squares. -/
def sourceHom : PathObj.Hom
    (PathObj.tensor (PathObj.tensor (c.square t a b) (c.square t b d)) (c.square t d e))
    (c.square t a e) :=
  (PathObj.Hom.right (c.squareMul N a b d) (c.square t d e)).comp (c.squareMul N a d e)

/-- The action of a line on the square of an object. -/
def lineHom : PathObj.Hom (c.square t a e) (c.square t a e) :=
  rightValue (pathCat X fun a => c.obj a t) (c.square t a e) (ℓ (c.parity a b d e))

theorem snd_lineHom : (c.lineHom (t := t) a b d e).snd =
    rightValue X (X.toGrayCat.unit t) (ℓ (c.parity a b d e)) :=
  Functor.congr_obj ((c.toVertex t).functor.actLeft_comp_fn (c.square t a e)) _

theorem cell_iso_lineHom : cell (c.lineHom (t := t) a b d e).iso.hom =
    right (c.square t a e).arrow (tensorLeft X.toGrayCat (c.obj a e)
      (cell (X.central.halfBraiding (ℓ (c.parity a b d e)) (c.obj e t)).hom)) *
        crossInv X.toGrayCat (c.square t a e).arrow ((X.central.fn t).obj (ℓ (c.parity a b d e))) :=
  (PathObj.Hom.cell_iso_castEnd _ _).trans (PathObj.Hom.cell_iso_left_central _ _ _)

/-- The target of an associator of squares. -/
def targetHom : PathObj.Hom
    (PathObj.tensor (c.square t a b) (PathObj.tensor (c.square t b d) (c.square t d e)))
    (c.square t a e) :=
  (PathObj.Hom.left (c.square t a b) (c.squareMul N b d e)).comp
    ((c.squareMul N a b e).comp (c.lineHom a b d e))

/-- The isomorphism of the target of an associator of squares. -/
theorem cell_iso_targetHom : cell (c.targetHom N a b d e).iso.hom =
    left (((X.toGrayCat.right (c.obj e t)).map _ _).obj
      (((X.toGrayCat.left (c.obj a b)).map _ _).obj (c.mul b d e)))
      (left (((X.toGrayCat.right (c.obj e t)).map _ _).obj (c.mul a b e))
        (right (c.square t a e).arrow (tensorLeft X.toGrayCat (c.obj a e)
          (cell (X.central.halfBraiding (ℓ (c.parity a b d e)) (c.obj e t)).hom)) *
            crossInv X.toGrayCat (c.square t a e).arrow
              ((X.central.fn t).obj (ℓ (c.parity a b d e)))) *
        right (((X.toGrayCat.left (c.obj a t)).map _ _).obj
          (rightValue X (X.toGrayCat.unit t) (ℓ (c.parity a b d e))))
            (cell (c.squareMul N a b e).iso.hom)) *
      right (((X.toGrayCat.left (c.obj a t)).map _ _).obj ((c.squareMul N a b e).snd ≫
        rightValue X (X.toGrayCat.unit t) (ℓ (c.parity a b d e))))
          (cell (PathObj.Hom.left (c.square t a b) (c.squareMul N b d e)).iso.hom) := by
  rw [targetHom, PathObj.Hom.cell_iso_comp, PathObj.Hom.cell_iso_comp, cell_iso_lineHom,
    PathObj.Hom.comp_snd, snd_lineHom]
  rfl

/-- **The pentagon.** -/
theorem pentagon : Cells.right (c.square t a e).arrow
      (tensorRight X.toGrayCat (c.obj e t) (cell (c.assoc a b d e).hom)) *
        cell (c.targetHom N a b d e).iso.hom =
    cell (c.sourceHom N a b d e).iso.hom *
      Cells.left (PathObj.tensor (PathObj.tensor (c.square t a b) (c.square t b d))
        (c.square t d e)).arrow
        (tensorLeft X.toGrayCat (c.obj a t) (cell ((c.atVertex N).assoc a b d e).hom)) := by
  have h := PathObj.Hom.matches_iff.1 (PathObj.Hom.matches_second
    (fun i x y => (c.isEquivalence_left i t t).1 x y) ((c.lift N).assoc a b d e).hom)
  rw [← c.cell_atVertex_assoc N] at h
  refine Eq.trans (congrArg₂ (· * ·)
    (congrArg (fun z => Cells.right _ (tensorRight _ _ z)) ?_) ?_) h
  · exact (PathObj.cell_eqToIso_trans (B := X.toGrayCat.hom a e) _ _ _).symm
  · exact (cell_iso_eqToHom_comp _ _).symm

end

/-- 2-morphisms are equal if their products with an object are, for which this is an equivalence. -/
theorem eq_of_left_tensorLeft {D : LinearGrayCat.{w, u} k ι} {i j l : ι} {p : D.hom i j}
    (hp : ∀ x y : D.hom j l, ((D.left p).map x y).IsEquivalence) {q : D.hom i l} {x y : D.hom j l}
    {A : q ⟶ D.tensor p x} (hA : Bicategory.IsEquivalence A) {u v : x ⟶ y} {θ θ' : u ⟶ v}
    (h : Cells.left A (tensorLeft D p (cell θ)) = Cells.left A (tensorLeft D p (cell θ'))) :
    θ = θ' := by
  have := hp x y
  have := CoherentSections.isEquivalence_precomp hA (D.tensor p y)
  rw [mapFun_cell, mapFun_cell, left_cell, left_cell] at h
  exact ((D.left p).map x y).map_injective ((precomp _ A).map_injective (cell_injective h))

section Restrict

variable (f : κ → ι) {t : κ} (N : VertexNames X (f t) ℓ) (a b d e : κ)

theorem squareMul_restrict : cell (c.squareMul N (f a) (f b) (f d)).iso.hom =
    cell ((c.restrict f).squareMul (N.reindex f t) a b d).iso.hom :=
  (c.cell_squareMul N _ _ _).trans ((c.restrict f).cell_squareMul (N.reindex f t) _ _ _).symm

theorem sourceHom_restrict : cell (c.sourceHom N (f a) (f b) (f d) (f e)).iso.hom =
    cell ((c.restrict f).sourceHom (N.reindex f t) a b d e).iso.hom := by
  rw [sourceHom, sourceHom, PathObj.Hom.cell_iso_comp, PathObj.Hom.cell_iso_comp,
    PathObj.Hom.cell_iso_right, PathObj.Hom.cell_iso_right, squareMul_restrict, squareMul_restrict]
  rfl

theorem targetHom_restrict : cell (c.targetHom N (f a) (f b) (f d) (f e)).iso.hom =
    cell ((c.restrict f).targetHom (N.reindex f t) a b d e).iso.hom := by
  rw [cell_iso_targetHom, cell_iso_targetHom, PathObj.Hom.cell_iso_left, PathObj.Hom.cell_iso_left,
    squareMul_restrict, squareMul_restrict]
  rfl

/-- Restrictions of the even cells at a vertex. -/
theorem atVertex_restrict :
    (c.atVertex N).restrict f = (c.restrict f).atVertex (N.reindex f t) := by
  refine ext' (fun _ _ => rfl) (fun a b d => (c.word_mul_atVertex N _ _ _).trans
    ((c.restrict f).word_mul_atVertex (N.reindex f t) _ _ _).symm) (fun _ _ _ _ => rfl)
    fun a b d e => ?_
  have h₁ := c.pentagon N (f a) (f b) (f d) (f e)
  rw [targetHom_restrict, sourceHom_restrict] at h₁
  have h := (CoherentSections.isUnit_cell ((c.restrict f).sourceHom (N.reindex f t) a b d
    e).iso).mul_left_cancel (h₁.symm.trans ((c.restrict f).pentagon (N.reindex f t) a b d e))
  exact congrArg cell (eq_of_left_tensorLeft (D := X.toGrayCat) (p := c.obj (f a) (f t))
    (fun x y => (c.isEquivalence_left (f a) (f t) (f t)).1 x y)
    (PathObj.tensor (PathObj.tensor (c.square (f t) (f a) (f b)) (c.square (f t) (f b) (f d)))
      (c.square (f t) (f d) (f e))).isEquivalence h)

end Restrict

end StatementNotions.EvenCells
