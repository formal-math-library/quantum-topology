import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedProduct
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautCut

/-!
# Capped product sheets as taut cuts

A filling along filled sutures has both parts of the edge, from the caps. So a capped product
sheet of a filling with classes outside is a taut cut as soon as its narrow children are taut.

## Main results

* `Canon.Sutured.IsFilling.rPlus_nonempty`, `Canon.Sutured.IsFilling.rMinus_nonempty`
* `Canon.Sutured.IsCappedSheet.isTautCut_of_isProductSheet`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M} {ψ : M → ℂ}

omit [T2Space N] in
/-- A filling of a filled suture has a cap in `R₊`. -/
theorem IsFilling.rPlus_nonempty (hQ : IsFilling ι γ P Q) (hf : P.filled.Nonempty) :
    Q.rPlus.Nonempty := by
  obtain ⟨e, η, c, fp, fm, k, hloc, -⟩ := hQ.exists_handles
  obtain ⟨x, hx⟩ := hf
  obtain ⟨h1, h2⟩ := (hloc x hx).2.1.cap_pos.2.2.1 (mem_ball_self (one_pos : (0 : ℝ) < 1))
  exact ⟨fp x 0, h1, h2.le⟩

omit [T2Space N] in
/-- A filling of a filled suture has a cap in `R₋`. -/
theorem IsFilling.rMinus_nonempty (hQ : IsFilling ι γ P Q) (hf : P.filled.Nonempty) :
    Q.rMinus.Nonempty := by
  obtain ⟨e, η, c, fp, fm, k, hloc, -⟩ := hQ.exists_handles
  obtain ⟨x, hx⟩ := hf
  obtain ⟨h1, h2⟩ := (hloc x hx).2.1.cap_neg.2.2.1 (mem_ball_self (one_pos : (0 : ℝ) < 1))
  exact ⟨fm x 0, h1, h2.le⟩

variable [SigmaCompactSpace N] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]

/-- A capped product sheet with taut narrow children is a taut cut of a filling with classes
outside. -/
theorem IsCappedSheet.isTautCut_of_isProductSheet
    (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) (h : IsCappedSheet ι γ P φ Q ψ) (hφ : IsProductSheet P φ)
    (hf : P.filled.Nonempty) (hI : Q.HasClassOutside)
    (ht : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q', Q.IsChildOfWidth ψ δ Q' → Q'.IsTaut) : Q.IsTautCut ψ :=
  ⟨hI.spheresBoundBalls hM, h.isFilling.rPlus_nonempty hf, h.isFilling.rMinus_nonempty hf,
    h.isSheet, h.sphereFree hM hφ.meetsEdge, fun _ => h.isConnected_compl hφ.meetsEdge,
    h.hasNoBadLeaf_of_isProductSheet hM o hφ ht, ht⟩

end Canon.Sutured

end
