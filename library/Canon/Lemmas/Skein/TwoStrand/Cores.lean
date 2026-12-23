/-
The centre lines of the pictures of the two-strand twist lemma.
-/
import Canon.Lemmas.Skein.TwoStrand.PairData

/-!
# Centre lines of the turn-backs

The bands of the pictures of the two-strand twist lemma have explicit centre lines, which are
the cores of the bands of the links constructed in the lemma:

* `Skein.TwoStrand.orbitCores`: the centre lines of the two strands of the orbit picture
  `Skein.TwoStrand.orbitPair`;
* `Skein.TwoStrand.capCores`: the centre lines of the turn-backs `Skein.TwoStrand.capPair` of
  the orbit picture, the curves `profile (p 0) = corner (1 / 8) (p 1)`, `1 ≤ |p 0| ≤ 3`;
* `Skein.TwoStrand.loopCore`: the centre line of the loop `Skein.diamondLoop` which the
  smoothings of the two crossings of the orbit picture cut off;
* `Skein.TwoStrand.turnBackCores h μ δ`: the centre lines of `Skein.TwoStrand.turnBacks h w μ δ`,
  which do not depend on the half-width `w`;
* `Skein.TwoStrand.pairCores R Θ δ`: the centre lines of the pair of strips
  `Skein.TwoStrand.pairStrips R η Θ δ`.
-/

open Set

noncomputable section

namespace Skein.TwoStrand

open StripTube

/-- The centre lines of the two strands of the orbit picture `Skein.TwoStrand.orbitPair`. -/
def orbitCores : Set (EuclideanSpace ℝ (Fin 3)) :=
  orbitStrip 1 (-1) 1 '' (Icc (-3 : ℝ) 3 ×ˢ {0}) ∪
    orbitStrip 1 (-1) (-1) '' (Icc (-3 : ℝ) 3 ×ˢ {0})

/-- The centre line of the loop `Skein.diamondLoop`: the rounded square with its corners on the
first two axes. -/
def loopCore : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ corner (1 / 8) (p 0) + corner (1 / 8) (p 1) = 1}

/-- The centre lines of the two turn-backs of the orbit picture `Skein.TwoStrand.capPair`. -/
def capCores : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 1 ≤ |p 0| ∧ |p 0| ≤ 3 ∧ profile (p 0) = corner (1 / 8) (p 1)}

/-- The centre lines of the turn-backs `Skein.TwoStrand.turnBacks h w μ δ`. -/
def turnBackCores (h μ δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = 0 ∧ 8 * μ ≤ |p 0| ∧ |p 0| ≤ δ ∧
    ((|p 0| ≤ 24 * μ ∧ profile (p 0 / (8 * μ)) = corner (1 / 8) (p 1 / (8 * μ))) ∨
      (24 * μ ≤ |p 0| ∧ |p 1| = pinch h μ (p 0)))}

/-- The centre lines of the pair of strips with the data `R`, `Θ` over the heights
`|y| ≤ δ`. -/
def pairCores (R Θ : ℝ → ℝ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ∈ Icc (-δ) δ ∧ ∃ k, cx p = pairCentre R Θ k (p 0)}

/-- The centre lines of the turn-backs of the orbit picture lie in the turn-backs. -/
theorem capCores_subset_capPair : capCores ⊆ capPair := fun p hp =>
  ⟨hp.1, hp.2.1, hp.2.2.1, by rw [hp.2.2.2, sub_self, abs_zero]; norm_num⟩

end Skein.TwoStrand
