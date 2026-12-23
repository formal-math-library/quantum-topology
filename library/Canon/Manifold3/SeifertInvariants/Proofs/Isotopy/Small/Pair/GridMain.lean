/-
The pair of discs of the small case, by the grid.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.GridCrossingsMiddle
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Main

/-!
# The pair of discs, by the grid

On a middle level of genus two the circles of two side discs that miss a carried regular fibre are
the lines of a grid, so there is a pair of discs that miss it and can be passed by it.

## Main results

* `Manifold3.SeifertIsotopy.exists_isPair_of_sideDiscs`
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} {B : SeifertBlocks o α β a b} {ε : ℝ}
  [ConnectedSpace M] {hβ : ∀ i, 0 < β i} {I : SeifertSymbol}

/-- **The pair of discs, by the grid.** -/
theorem exists_isPair_of_sideDiscs (hI : I.IsNormalised) (hB : (B.fibration hβ).HasInvariants o I)
    (hsmall : I.IsSmallBase) (hs : B.IsSweep ε) {W : (B.fibration hβ).FibredTube} (hW : W.α = 1)
    (g : M ≃ₜ M) {t : ℝ}
    (ht : t ∈ Ioo (SeifertBlocks.Sweep.lowSaddle ε) (SeifertBlocks.Sweep.highSaddle ε))
    {L A₀ A₁ γ : Set M} (hL : L = B.height ε ⁻¹' {t}) (hA₀ : A₀ = B.height ε ⁻¹' Iic t)
    (hA₁ : A₁ = B.height ε ⁻¹' Ici t) (hγ : γ = g '' W.core) (hsub : γ ⊆ L)
    (hpow : IsProperPowerCurve A₀ γ) (hgenus : GenusTwoSides (B.height ε) t) {E E' : Set M}
    (hE : IsSideDisc L A₀ E) (hE' : IsSideDisc L A₁ E') (hd : Disjoint (E ∪ E') γ) :
    ∃ D D', IsPair L A₀ A₁ D D' ∧ Disjoint (D ∪ D') γ ∧ IsPassable L D γ ∧ IsPassable L D' γ :=
  exists_isPair_of_grid hI hB hsmall hs hW g ht hL hA₀ hA₁ hγ hsub hpow hgenus hE hE' hd
    fun _ _ _ _ hn hnc hnγ hn' hn'c hn'γ hfin htr hbig hcomm =>
      exists_gridPosition_of_sideDiscs (hL ▸ hgenus.isOfType) hsub
        (exists_essential_carried_core hI hB hsmall hW g hγ) hn hnc hnγ hn' hn'c hn'γ hfin
        (nontrivial_crossings_middle hI hB hsmall hs hW g ht hL hA₀ hγ hsub hpow hgenus hn hnγ hn'
          hn'c hn'γ htr hcomm)
        htr hbig hcomm

end Manifold3.SeifertIsotopy

end
