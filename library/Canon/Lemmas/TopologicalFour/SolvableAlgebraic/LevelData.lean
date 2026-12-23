/-
The data from which the Seifert form of a knot with a half solution is shown to be metabolic.
-/
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.Duality.Oriented.EndLagrangian
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The data of the level argument

A half solution, with an open collar added, is an oriented manifold `X` of dimension four with
an end `β` over the zero surgery `M`.  The circle map of the solution is recorded by a real
function on `X` which takes the values in `(-1, 1)` near the levels of a capped Seifert surface
and other values elsewhere.  The surface enters through curves `γ k` in each of its levels and
through the matrix `V` of the values at the upper copy of `γ l` of a primitive of a class dual
to `γ k`.

These are bookkeeping structures: they only collect hypotheses of lemmas.

## Main definitions

* `TopologicalFour.SolvableAlgebraic.band`: the levels in an interval.
* `TopologicalFour.SolvableAlgebraic.SurfaceLevels`: the data on `M`.
* `TopologicalFour.SolvableAlgebraic.EndLevels`: the data on `X`.
* `TopologicalFour.SolvableAlgebraic.OrthogonalOn`: the data of the Lagrangian.
-/

open Set AlgebraicTopology Topology

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

/-- The points whose level lies in the interval `(a, b)`. -/
abbrev band {X : Type} (g : X → ℝ) (a b : ℝ) : Set X := g ⁻¹' Ioo a b

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X]

/-- A loop for every height in `(-1, 1)`, as a singular `1`-chain. -/
def loopChain (γ : C(Ioo (-1 : ℝ) 1 × unitInterval, M)) (t : Ioo (-1 : ℝ) 1) :
    singularChain M 1 :=
  Finsupp.single (SingularSimplex.ofPath
    ({ toFun := fun s => γ (t, s), source' := rfl, target' := rfl } : Path (γ (t, 0)) (γ (t, 1)))) 1

/-- The levels of a surface in the oriented closed 3-manifold `M`: the function `level` has open
preimages of intervals and closed preimages of closed intervals inside `(-1, 1)`; the curves
`γ k` move through the levels and their values detect the first cohomology of every interval of
levels; every `γ k` has a dual class with compact support in every interval of levels, with a
primitive whose value on `γ l` above the interval is `V k l`. -/
structure SurfaceLevels (O : singularChain M 3 → M → Prop) (level : M → ℝ) {r : ℕ}
    (γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)) (V : Matrix (Fin r) (Fin r) ℚ) : Prop where
  isOpen_band : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band level a b)
  isClosed_preimage_Icc : ∀ a b : ℝ, -1 < a → b < 1 → IsClosed (level ⁻¹' Icc a b)
  level_curve : ∀ k t s, level (γ k (t, s)) = t
  curve_closed : ∀ k t, γ k (t, 0) = γ k (t, 1)
  /-- A class of an interval of levels that vanishes on the curves there is zero. -/
  mem_coboundariesOn : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → ∀ α ∈ cocyclesOn (band level a b) 1,
    (∀ k (t : Ioo (-1 : ℝ) 1), (t : ℝ) ∈ Ioo a b →
      Finsupp.linearCombination ℤ α (loopChain (γ k) t) = 0) →
    α ∈ coboundariesOn (band level a b) 1
  /-- The dual class of a curve, and its primitive. -/
  exists_dual : ∀ (k : Fin r) (a b : ℝ), -1 ≤ a → a < b → b ≤ 1 →
    ∃ φ ∈ compactSupportCocycles (band level a b) 2,
      (∀ α ∈ cocyclesOn (band level a b) 1, ∀ t : Ioo (-1 : ℝ) 1, (t : ℝ) ∈ Ioo a b →
        Oriented.cupPairing O (band level a b) α φ =
          Finsupp.linearCombination ℤ α (loopChain (γ k) t)) ∧
      ∃ η : singularCochain M ℚ 1, singularCoboundary ℚ M ℚ 1 η = φ ∧
        ∀ (l : Fin r) (t : Ioo (-1 : ℝ) 1), b ≤ (t : ℝ) →
          Finsupp.linearCombination ℤ η (loopChain (γ l) t) = V k l

/-- The level function of the manifold `X` with the end `β` over `M`, which extends `level` and
avoids the levels in `(-1, 1)` on the open set `G`. -/
structure EndLevels (β : C(ℝ × M, X)) (level : M → ℝ) (g : X → ℝ) (G : Set X) : Prop where
  isOpenEmbedding : IsOpenEmbedding β
  isClosed_end : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))
  isCompact_core : ∀ a : ℝ, IsCompact (β '' (Iio a ×ˢ univ))ᶜ
  apply_end : ∀ t v, g (β (t, v)) = level v
  isOpen_band : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band g a b)
  isClosed_preimage_Icc : ∀ a b : ℝ, -1 < a → b < 1 → IsClosed (g ⁻¹' Icc a b)
  isOpen_avoid : IsOpen G
  disjoint_end : Disjoint G (range β)
  level_avoid : ∀ x ∈ G, g x ∉ Ioo (-1 : ℝ) 1

/-- Any two compactly supported `2`-cocycles vanishing on `G` have cup pairing zero. -/
def OrthogonalOn (O : singularChain X 4 → X → Prop) (G : Set X) : Prop :=
  ∀ φ ∈ compactSupportCocycles (univ : Set X) 2, ∀ ψ ∈ compactSupportCocycles (univ : Set X) 2,
    IsVanishingOn φ G → IsVanishingOn ψ G → Oriented.cupPairing O univ φ ψ = 0

omit [TopologicalSpace X] in
/-- The intervals of levels grow with the interval. -/
theorem band_mono {g : X → ℝ} {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    band g a' b' ⊆ band g a b :=
  preimage_mono (Ioo_subset_Ioo ha hb)

/-- The slices of the end respect the intervals of levels. -/
theorem EndLevels.mapsTo_slice {β : C(ℝ × M, X)} {level : M → ℝ} {g : X → ℝ} {G : Set X}
    (h : EndLevels β level g G) (a b t : ℝ) :
    MapsTo (End.slice β t) (band level a b) (band g a b) := fun v hv => by
  show g (β (t, v)) ∈ Ioo a b
  rw [h.apply_end]
  exact hv

end TopologicalFour.SolvableAlgebraic
