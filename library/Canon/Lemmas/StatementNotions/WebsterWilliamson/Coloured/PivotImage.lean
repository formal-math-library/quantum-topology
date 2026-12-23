import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FlagTheory
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Pivot

/-!
# Direct images for pivots

Let an index be a pivot of a web, and let the strands on the left of its vertex have the colour one.
The other entries of its column have a common zero locus. It is contained in the open substack where
the diagonal entry of the index is invertible. Up to an affine bundle, it is the quotient stack of
the web in which the index is split off the vertex. So the cohomology of this web has a direct image
in the cohomology of the first web.

## Main definitions

* `WebsterWilliamson.Web.Pivot.pullback`: the pivot of the source of a map of webs.
* `WebsterWilliamson.QuotientStack.FlagTheory.PivotImage`: direct images for pivots.
-/

open MvPolynomial

noncomputable section

universe w

namespace WebsterWilliamson

variable {N : ℕ}

namespace Web

open QuotientStack

variable {V W : Web N}

namespace Pivot

variable (p : W.Pivot) (f : V.Hom W)

/-- A pivot of the target of a map of webs is a pivot of the source. -/
@[simps]
def pullback : V.Pivot where
  vertex := f.vertex p.vertex
  index := p.index
  eq_of_left i h := p.eq_of_left i (f.edge_eq _ _ _ (f.left_vertex p.vertex ▸ h))
  eq_of_right i h := p.eq_of_right i (f.edge_eq _ _ _ (f.right_vertex p.vertex ▸ h))

variable {f} (hf : Function.Injective f.vertex)

/-- The map of the webs in which the index is split off the vertex. -/
@[simps]
def webMap : (p.pullback f).web.Hom p.web where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq a i j h := by
    obtain rfl | ha := eq_or_ne a p.vertex
    · exact p.blocks_vertex_eq_iff.2 (((p.pullback f).blocks_vertex_eq_iff.1 h).imp_right
        fun h ↦ ⟨h.1, h.2.1, f.vertex_eq _ _ _ h.2.2⟩)
    · change p.blocks a i = p.blocks a j
      rw [p.blocks_of_ne ha]
      exact f.vertex_eq _ _ _ (((p.pullback f).blocks_of_ne fun h ↦ ha (hf h)) ▸ h)
  edge_eq := f.edge_eq

theorem isSmooth_webMap (k : Type) [CommRing k] (hf' : ∀ a i j, W.vertex a i = W.vertex a j →
    V.vertex (f.vertex a) i = V.vertex (f.vertex a) j) : ((p.webMap hf).map k).IsSmooth :=
  (p.webMap hf).isSmooth_map k hf fun a i j h ↦ by
    obtain rfl | ha := eq_or_ne a p.vertex
    · exact (p.pullback f).blocks_vertex_eq_iff.2 ((p.blocks_vertex_eq_iff.1 h).imp_right
        fun h ↦ ⟨h.1, h.2.1, hf' _ _ _ h.2.2⟩)
    · change (p.pullback f).blocks (f.vertex a) i = (p.pullback f).blocks (f.vertex a) j
      rw [(p.pullback f).blocks_of_ne fun h ↦ ha (hf h)]
      exact hf' _ _ _ ((p.blocks_of_ne ha) ▸ h)

theorem injective_edge_pullback {p : W.Pivot} (hp : Function.Injective (W.edge (W.left p.vertex)))
    (f : V.Hom W) : Function.Injective (V.edge (V.left (p.pullback f).vertex)) :=
  fun _ _ h ↦ hp (f.edge_eq _ _ _ (f.left_vertex p.vertex ▸ h))

/-- The characters of the strands on the left of the vertex of a pivot, and of its index on the
right. -/
def coordinate {p : V.Pivot} (hp : Function.Injective (V.edge (V.left p.vertex))) (k : Type)
    [CommRing k] : Option (Fin N) → Character (V.stack k)
  | some i => V.strandCharacter k (V.left p.vertex) i fun _ h ↦ hp h
  | none => V.strandCharacter k (V.right p.vertex) p.index p.eq_of_right

end Pivot

end Web

namespace QuotientStack.FlagTheory

variable {k R : Type} [Field k] [CommRing R] (T : FlagTheory.{w} k R)

/-- Direct images for pivots. They are natural, and linear for the classes of characters. On the
restriction of a class, the direct image is the product with the Chern classes of the normal
bundle. -/
structure PivotImage where
  /-- The direct image. -/
  push {V : Web N} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex))) :
    T.H (p.web.stack k) →ₗ[R] T.H (V.stack k)
  pull_push {V W : Web N} {f : V.Hom W} (hf : Function.Injective f.vertex)
    (hf' : ∀ a i j, W.vertex a i = W.vertex a j →
      V.vertex (f.vertex a) i = V.vertex (f.vertex a) j) (p : W.Pivot)
    (hp : Function.Injective (W.edge (W.left p.vertex))) (y : T.H (p.web.stack k)) :
    T.pull (f.isSmooth_map k hf hf') (push p hp y) =
      push (p.pullback f) (p.injective_edge_pullback hp f) (T.pull (p.isSmooth_webMap hf k hf') y)
  push_mul {V : Web N} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex)))
    {χ : Character (V.stack k)} {χ' : Character (p.web.stack k)}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (g : (p.cell k).Group A),
      χ'.value A ((p.elimination k).onGroup A g) =
        χ.value A ((p.entry k).openPart.inclusion.onGroup A g)) (y : T.H (p.web.stack k)) :
    push p hp (T.mul χ' y) = T.mul χ (push p hp y)
  push_eq {V : Web N} (p : V.Pivot) (hp : Function.Injective (V.edge (V.left p.vertex)))
    {y : T.H (p.web.stack k)} {z : T.H (V.stack k)}
    (h : T.pull (p.isAffineBundle_elimination k).isSmooth y =
      T.pull (p.entry k).openPart.isSmooth_inclusion z) :
    push p hp y = T.eval (Web.Pivot.coordinate hp k) (∏ i : p.Rest, (X (some i.1) - X none)) z

end QuotientStack.FlagTheory

end WebsterWilliamson
