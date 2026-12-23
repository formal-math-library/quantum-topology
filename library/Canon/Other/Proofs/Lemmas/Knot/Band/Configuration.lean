import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Band sites on a link

A band site is the image, under the end of an ambient isotopy, of a model: two straight strands
`x = ±1` of the plane `z = 0` with opposite directions in the ball of radius two. The surgery at
a site replaces them by the two caps `x² = 1 - 2χ(y)`, which agree with the strands near the
sphere. Sites are carried along by ambient isotopies, so a link with disjoint sites records a
link together with all the links got from it by sets of saddles.
-/

noncomputable section

open Set Metric

namespace Canon

/-- The cut-off along the strands of the model: one near their middle, zero for `3 / 2 ≤ y²`. -/
def siteCutoff (y : ℝ) : ℝ := Real.smoothTransition (3 - 2 * y ^ 2)

/-- The two strands of the model. -/
def siteStrands : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ closedBall 0 2 ∧ p 2 = 0 ∧ p 0 ^ 2 = 1}

/-- The two caps that replace the strands of the model. -/
def siteCaps : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ closedBall 0 2 ∧ p 2 = 0 ∧ p 0 ^ 2 = 1 - 2 * siteCutoff (p 1)}

/-- Disjoint band sites on a link: in each the link is the two strands of the model, the one at
`x = 1` running in the direction of `y` and the other against it. -/
structure BandConfiguration (X : Link) (ι : Type*) where
  /-- The isotopy whose end places a site. -/
  place : ι → AmbientIsotopy
  disjoint : Pairwise fun i j =>
    Disjoint ((place i).toFun 1 '' closedBall 0 2) ((place j).toFun 1 '' closedBall 0 2)
  mem_image_iff : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2,
    (place i).toFun 1 p ∈ X.image ↔ p ∈ siteStrands
  direction : ∀ i, ∀ p ∈ siteStrands, ∀ k t, X.curve k t = (place i).toFun 1 p →
    ∃ c : ℝ, 0 < c * p 0 ∧
      deriv (X.curve k) t = c • fderiv ℝ ((place i).toFun 1) p (EuclideanSpace.single 1 1)

namespace BandConfiguration

variable {X : Link} {ι : Type*} (C : BandConfiguration X ι)

/-- The closed ball of a site. -/
def site (i : ι) : Set (EuclideanSpace ℝ (Fin 3)) := (C.place i).toFun 1 '' closedBall 0 2

/-- The core of a site: the segment from one strand to the other. -/
def core (i : ι) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (C.place i).toFun 1 '' {p | p 0 ^ 2 ≤ 1 ∧ p 1 = 0 ∧ p 2 = 0}

/-- The points of the link after the surgeries at the sites in `S`. -/
def surgeryImage (S : Finset ι) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (X.image \ ⋃ i ∈ S, C.site i) ∪ ⋃ i ∈ S, (C.place i).toFun 1 '' siteCaps

/-- `Y` is the link after the surgeries at the sites in `S`, directed as `X` wherever it agrees
with `X` outside these sites. -/
def IsSurgery (S : Finset ι) (Y : Link) : Prop :=
  Y.image = C.surgeryImage S ∧
    ∀ k l s t, Y.curve k s = X.curve l t → (∀ i ∈ S, X.curve l t ∉ C.site i) →
      ∃ c : ℝ, 0 < c ∧ deriv (Y.curve k) s = c • deriv (X.curve l) t

/-- Two components are joined directly when one site meets both. -/
def Joins (k l : Fin X.numComponents) : Prop :=
  ∃ i s t, X.curve k s ∈ C.site i ∧ X.curve l t ∈ C.site i

/-- The sites join all components of the link together. -/
def IsConnected : Prop := ∀ k l, Relation.EqvGen C.Joins k l

end BandConfiguration

end Canon
