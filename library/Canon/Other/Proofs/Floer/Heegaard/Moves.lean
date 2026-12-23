import Canon.Other.Proofs.Floer.Heegaard.Diagram

/-!
# Isotopies and handleslides of pointed Heegaard diagrams

The two moves of pointed Heegaard diagrams that keep the surface and the base points: isotopies
of the two families of circles in the complement of the base points, and handleslides of one
circle over another of its family.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Floer.Heegaard

namespace CurveSystem

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {m k : ℕ}

/-- A smooth one-parameter family of `m` parametrised circles leads from the family `c` to the
family `c'`: at every time in `[0, 1]` the circles are embedded, pairwise disjoint and avoid the
points `w`. -/
def IsCircleIsotopy (w : Fin k → S) (c c' : Fin m → Set S) : Prop :=
  ∃ F : Fin m → ℝ × Circle → S,
    (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 2) ∞ (F i)) ∧
    (∀ i, range (fun z => F i (0, z)) = c i) ∧ (∀ i, range (fun z => F i (1, z)) = c' i) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun z => F i (t, z))) ∧
      (∀ i, Disjoint (range fun z => F i (t, z)) (range w)) ∧
      Pairwise (Disjoint on fun i => range fun z => F i (t, z))

/-- The family `c'` is `c` with one circle `c j` replaced by a circle such that `c i`, `c j` and
the new circle, for some `i ≠ j`, are connected and bound a pair of pants that avoids the points
`w` and the other circles of the family. Three connected sets with this union are its three
boundary circles. -/
def IsCircleSlide (w : Fin k → S) (c c' : Fin m → Set S) : Prop :=
  ∃ i j, i ≠ j ∧ (∀ l, l ≠ j → c' l = c l) ∧
    ∃ P : Set S, Nonempty (P ≃ₜ discWithHoles 2) ∧
      Subtype.val '' manifoldBoundary 2 P = c i ∪ c j ∪ c' j ∧
      Disjoint P (range w) ∧ (∀ l, l ≠ i → l ≠ j → Disjoint P (c l)) ∧
      IsConnected (c i) ∧ IsConnected (c j) ∧ IsConnected (c' j)

/-- The system `c'` is isotopic to `c`: the base points are the same, and the alpha circles and
the beta circles move in two smooth families in the complement of the base points, each family
staying embedded and pairwise disjoint.


-/
def IsIsotopic (c c' : CurveSystem S m k) : Prop :=
  c'.base = c.base ∧ IsCircleIsotopy c.base c.alpha c'.alpha ∧
    IsCircleIsotopy c.base c.beta c'.beta

/-- The system `c'` is obtained from `c` by a handleslide: in one of the two families one circle
is replaced by a circle that bounds, with it and with another circle of the family, a pair of
pants free of base points and of the remaining circles of that family; all else is unchanged.


-/
def IsHandleslide (c c' : CurveSystem S m k) : Prop :=
  c'.base = c.base ∧
    (IsCircleSlide c.base c.alpha c'.alpha ∧ c'.beta = c.beta ∨
      IsCircleSlide c.base c.beta c'.beta ∧ c'.alpha = c.alpha)

end CurveSystem

namespace PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The diagram `H'` is `H` with its system of curves replaced by `c`: the surface, its
orientation, the genus and the number of base points are those of `H`. -/
def IsCurveChange (H : PointedHeegaardDiagram)
    (c : CurveSystem H.surface (H.genus + H.numBasepoints - 1) H.numBasepoints)
    (H' : PointedHeegaardDiagram) : Prop :=
  ∃ hα hβ hαd hβd ht hw hwα hwβ,
    H' = { H with
      curves := c
      alpha_circle := hα
      beta_circle := hβ
      alpha_disjoint := hαd
      beta_disjoint := hβd
      isTransverse := ht
      base_mem_complement := hw
      existsUnique_base_alpha := hwα
      existsUnique_base_beta := hwβ }

/-- The pointed diagram `H'` is obtained from `H` on the same surface by one isotopy or one
handleslide, the Heegaard moves that keep the surface and the base points.


-/
def IsIsotopyOrHandleslide (H H' : PointedHeegaardDiagram) : Prop :=
  ∃ c, H.IsCurveChange c H' ∧ (H.curves.IsIsotopic c ∨ H.curves.IsHandleslide c)

/-- A move of the beta circles alone: an isotopy or a handleslide of beta circles, the alpha
circles staying as they are.

-/
def IsBetaMove (H H' : PointedHeegaardDiagram) : Prop :=
  ∃ c, H.IsCurveChange c H' ∧ c.alpha = H.curves.alpha ∧
    (H.curves.IsIsotopic c ∨ H.curves.IsHandleslide c)

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
