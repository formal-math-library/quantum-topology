/-
The ways of fields that belong to one turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CopyWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightWay

/-!
# One turn about a handle

Two lifts of the points of the curves differ by one turn about a handle. Two ways lead from the
static field of one lift to that of the other one. The straight way leads through the field of the
plug. The closed way leads through copies, and in two of its parts a line slides in a neck.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay`: both ways.
-/

open HeegaardFloer Manifold Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The part of the way `K (u, 0)` from the time `k` to the time `k + 1`. -/
def partOfWay (K : ℝ × ℝ → ExactField o) (k s : ℝ) : ExactField o :=
  K (k + (projIcc 0 1 zero_le_one s : ℝ), 0)

/-- **One turn about the handle `j`.** The closed way `K` leads from the static field `G₁`, for one
turn more than `x`, through copies and two slides to the static field `G₀` for `x`. The isotopy
`Θ 0` is a full turn, and `Θ 1` and `Θ 2` are the slides. On this way the field is nowhere opposite
to that of the plug. The way `K'` leads from `G₁` through the field `G` to `G₀`. -/
structure AlignedField.IsTurnWay (N : AlignedField F A H P ν ε δ μ B)
    (y : SymmetricProductSpace S g) (x : Fin g ⊕ Fin g → ℝ) (j : Fin g ⊕ Fin g) (ζ : ℝ)
    (G G₀ G₁ : ExactField o) (Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K K' : ℝ × ℝ → ExactField o) :
    Prop where
  isCopyWay : IsCopyWay G₁ (N.calm y (Function.update x j (x j + w)) j) (Θ 0) (Θ 1) (Θ 2) K
  isStraightWay : IsStraightWay G G₀ G₁ (N.calm y x j) K K'
  isVariantFamily : F.IsVariantFamily A L ζ K
  isVariantFamily_straight : F.IsVariantFamily A L ζ K'
  isFullTurn : N.IsFullTurn j (Θ 0) (Θ 1)
  isSlide_out : N.IsSlide j (outSlide w d (x j + w)) (Θ 1) (partOfWay K 1)
  isStillAt_out : N.IsStillAt j (outSlide w d (x j + w)) (partOfWay K 1) y
    (Function.update x j (x j + w)) G₁ 0
  exists_leadsToSlide_out : ∃ Ψ,
    N.LeadsToSlide j (outSlide w d (x j + w)) (x j + w) G₁ (partOfWay K 1 0) Ψ
  isSlide_back : N.IsSlide j (backSlide w d (x j + w)) (Θ 2) (partOfWay K 4)
  isStillAt_back : N.IsStillAt j (backSlide w d (x j + w)) (partOfWay K 4) y x G₀ 1
  exists_leadsToSlide_back : ∃ Ψ,
    N.LeadsToSlide j (backSlide w d (x j + w)) (x j + w) G₁ (partOfWay K 4 0) Ψ
  exists_rising : ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ ∀ s, ∀ G,
    G = partOfWay K 1 s ∨ G = partOfWay K 4 s ∨ G = G₀ ∨ G = N.toExactField →
      ∀ z ∉ interior F.screen, G.field z ≠ 0 → 0 < G.gradient f z ⬝ᵥ G.field z
  vector_ne (u : ℝ) (z : M) (hz : (K (u, 0)).field z ≠ 0) (k : ℝ) (hk : 0 ≤ k) :
    (K (u, 0)).vector ((K (u, 0)).field z) z ≠ -k • F.vector (F.field z) z

end SeibergWitten.HeegaardPlug
