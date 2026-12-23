import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedLeaf
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedTautCut
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability

/-!
# The claim pulls back from the children

If the claim holds for the children of a sheet it holds for the piece, the sheet being normal, or a
product sheet: the capped sheet of a filling is a taut cut, as its children are fillings of
children of the piece.

## Main results

* `Canon.Sutured.claim_of_children`, `Canon.Sutured.claim_of_children_of_isProductSheet`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q : Piece M}

/-- The claim for the children gives it for the piece, where the capped sheets are taut cuts. -/
private theorem claim_of_children_aux [ConnectedSpace M]
    (o : ManifoldOrientation (𝓡 3) M) {ε : ℝ} (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hb : P.HasBandRim φ) (hf : P.filled.Nonempty) (hε : P.IsAdmissibleWidth φ ε)
    (h : ∀ P', P.IsChildOfWidth φ ε P' → Claim γ P')
    (hcut : ∀ (ι : N → M) (P₁ : Piece N) (φ₁ : N → ℂ) (Q₁ : Piece M) (ψ : M → ℂ),
      (P.IsNormal φ → P₁.IsNormal φ₁) → (IsProductSheet P φ → IsProductSheet P₁ φ₁) →
        IsCappedSheet ι γ P₁ φ₁ Q₁ ψ → P₁.IsSheet φ₁ → P₁.MeetsEdge φ₁ → P₁.filled.Nonempty →
        Q₁.HasClassOutside → (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ Q', Q₁.IsChildOfWidth ψ δ Q' → Q'.IsTaut) →
          Q₁.IsTautCut ψ) :
    Claim γ P := by
  intro ι Q hQ hI
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨P₁, φ₁, Q₁, ψ, ε₁, hPP, hs₁, -, hm₁, hn₁, hprod, hcap, hside, hsign, hε₁, hch⟩ :=
    hQ.exists_cappedSheet hφ hb hε
  have hQQ : Q.HasSameSets Q₁ :=
    .of_side_eq hside hsign (hcap.isFilling.filled.trans hQ.filled.symm)
  have hI₁ : Q₁.HasClassOutside := by
    have : {x | Q₁.height x ≤ 0} = {x | Q.height x ≤ 0} := Set.ext fun x => by
      show Q₁.height x ≤ 0 ↔ Q.height x ≤ 0
      rw [← not_lt, ← not_lt, hQQ.height_pos_iff]
    intro y hy
    rw [this]
    exact hI y (this.le hy)
  refine hQQ.symm.isTaut ((hcut ι P₁ φ₁ Q₁ ψ hn₁ hprod hcap hs₁ (hm₁ hm)
    (hPP.filled_eq ▸ hf) hI₁ ?_).isTaut (isOrientableManifold_of_manifoldOrientation o) o)
  filter_upwards [Ioc_mem_nhdsGT hε₁.1] with δ hδ Q' hQ'
  obtain ⟨P', ι', hP', hQ''⟩ := hch δ hδ Q' hQ'
  exact h P' hP' ι' Q' hQ'' (hcap.hasClassOutside_child (hm₁ hm) hI₁ ⟨δ, hQ'⟩)

/-- Pullback across a normal sheet: with the claim for its children, the piece has it. -/
theorem claim_of_children [ConnectedSpace M] (hN : IsOrientableManifold 3 N)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) {ε : ℝ} (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ)
    (hn : P.IsNormal φ) (hf : P.filled.Nonempty) (hε : P.IsAdmissibleWidth φ ε)
    (h : ∀ P', P.IsChildOfWidth φ ε P' → Claim γ P') : Claim γ P :=
  claim_of_children_aux o hφ hm hn.hasBandRim hf hε h
    fun _ι _P₁ _φ₁ _Q₁ _ψ hn₁ _ hcap hs₁ hm₁ hf₁ hI₁ ht =>
      ⟨hI₁.spheresBoundBalls hM, hcap.isFilling.rPlus_nonempty hf₁,
        hcap.isFilling.rMinus_nonempty hf₁, hcap.isSheet, hcap.sphereFree hM hm₁,
        fun _ => hcap.isConnected_compl hm₁, hcap.hasNoBadLeaf hN hs₁ (hn₁ hn), ht⟩

/-- Pullback across a product sheet: with the claim for its children, the piece has it. -/
theorem claim_of_children_of_isProductSheet [ConnectedSpace M]
    (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (o : ManifoldOrientation (𝓡 3) M) {ε : ℝ} (hφ : IsProductSheet P φ) (hb : P.HasBandRim φ)
    (hf : P.filled.Nonempty) (hε : P.IsAdmissibleWidth φ ε)
    (h : ∀ P', P.IsChildOfWidth φ ε P' → Claim γ P') : Claim γ P := by
  have hs : P.IsSheet φ := hφ.2.elim (fun h => h.1) fun h => h.1
  exact claim_of_children_aux o hs hφ.meetsEdge hb hf hε h
    fun _ι _P₁ _φ₁ _Q₁ _ψ _ hprod hcap _ _ hf₁ hI₁ ht =>
      hcap.isTautCut_of_isProductSheet hM o (hprod hφ) hf₁ hI₁ ht

end Canon.Sutured

end
