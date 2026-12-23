import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutSurfaces
import Canon.Other.Proofs.Manifold.Triangulation.Smooth

/-!
# The data of the surfaces of a surgery in a triangulation

Simplicial cells carry signs of congruence and a fundamental cycle, and the linking cocycles of a
surgery extend to cochains.

## Main results

* `Canon.IsSimplicialCells.exists_cutData`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CWComplex (univ : Set M)]

/-- Signs of congruence, a fundamental cycle and extensions of the linking cocycles. -/
theorem IsSimplicialCells.exists_cutData [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold (𝓡 3) ∞ M] [RelCWComplex.Finite (univ : Set M)] [Fintype (Cell M 3)]
    [DecidableEq (Cell M 2)] {V : Type} [Fintype V] [LinearOrder V] {q : M → V → ℝ}
    {face : ∀ n, Cell M n → Finset V} (hs : IsSimplicialCells q face)
    {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.toLink.IsSurgeryGluing o τ ψ σ) :
    ∃ (m : ∀ n, Cell M n → ℤˣ) (n : Cell M 3 → ℤ)
      (f : Fin L.numComponents → SingularSimplex M 1 → ℤ),
      (∀ k a, CellCongr (hs.simplexOf a).toChain
        ((m k a : ℤ) • SingularSimplex.toChain ((cellMap k a).comp (simplexToCube k)))) ∧
      (∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0) ∧
      IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain) ∧
      ∀ b s, f b ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s := by
  classical
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨m, hm, -⟩ := hs.exists_sign_cellCongr_simplexOf
  obtain ⟨n, hcyc, hfund⟩ := hs.exists_fundamentalCycle o
  have hinj : Injective fun s : SingularSimplex ↥(tubeCores σ)ᶜ 1 =>
      (subtypeInclusion (tubeCores σ)ᶜ).comp s := fun s s' e =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun e t)
  refine ⟨m, n, fun b => extend (fun s : SingularSimplex ↥(tubeCores σ)ᶜ 1 =>
      (subtypeInclusion (tubeCores σ)ᶜ).comp s) (g.coresLinkingCocycle b) 0,
    hm, hcyc, ?_, fun b s => hinj.extend_apply _ _ s⟩
  simpa using hfund (ContinuousMap.id M) (ContinuousMap.Homotopic.refl _)

end Canon

end
