/-
Ribbon tangles are read as expressions without coupons.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Drawn
import Canon.Lemmas.RibbonTangleFunctor.Picture
import Canon.Lemmas.RibbonTangleFunctor.ReadAs
import Canon.Lemmas.RibbonTangleFunctor.RowChart

/-!
# Expressions of ribbon tangles

Every ribbon tangle has a picture, and every ribbon diagram without coupons is drawn by an
expression without coupons.

## Main result

* `exists_isReadAs`: every ribbon tangle is read as an expression without coupons.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : FreeMonoidalCategory (V × Bool)} {K : RibbonTangle V}

/-- **Every ribbon tangle is read as an expression without coupons**, between any two rows with the
words of its ends. -/
theorem exists_isReadAs (hs : K.source = word X) (ht : K.target = word Y) :
    ∃ E : RibbonDiagramB V X Y, E.IsTangle ∧ IsReadAs K E := by
  obtain ⟨u, hu, -⟩ := exists_isChart X Y
  rw [← hs, ← ht] at hu
  obtain ⟨D, hD⟩ := K.exists_isPicture hu
  have h0 : D.graph.coupons = 0 := D.coupons_eq_zero_iff_figure.2 (by
    obtain ⟨_, _, _, _, h⟩ := id hD
    rw [h])
  obtain ⟨E, hE, D', hD', h⟩ := D.exists_isomorphic_drawn h0
  exact ⟨E, hE, D, D', hD, hD', h.isDeformableTo (isCentred_boundary X) (isCentred_boundary Y)⟩

end ComparisonTheorems.RibbonTangleFunctor
