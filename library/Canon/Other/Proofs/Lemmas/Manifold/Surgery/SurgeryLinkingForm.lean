import Canon.Other.Proofs.Lemmas.LinearAlgebra.MatrixLinkingPairing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryLinkingValue
import Canon.Other.Proofs.Manifold.LinkingForm

/-!
# The linking form of a manifold presented by a framed link

A manifold presented by a framed link with linking matrix `A` has a linking form, and only one:
it takes classes `φ x` and `φ y` with `A w = k y` to `-(x · w) / k` modulo `1`.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.exists_linkingForm`
-/

noncomputable section

open Set Topology Function Matrix
open scoped Manifold ContDiff

namespace Canon

open AbelianizedFundamentalGroup

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L : SpatialFramedLink}

/-- The linking matrix of a framed link that presents a connected oriented manifold presents its
first homology; the manifold has a linking form, and every linking form takes `φ x` and `φ y`
with `A w = k y` to `-(x · w) / k`. -/
theorem IsPresentedBy.exists_linkingForm (h : M.IsPresentedBy L) [ConnectedSpace M.carrier]
    (x₀ : M.carrier) :
    ∃ φ : (Fin L.numComponents → ℤ) →+ AbelianizedFundamentalGroup M.carrier x₀,
      Surjective φ ∧ (∀ x, φ x = 0 ↔ ∃ u, L.linkingMatrix *ᵥ u = x) ∧
      (∃ lk, IsLinkingForm M.orientation x₀ lk) ∧
      ∀ lk, IsLinkingForm M.orientation x₀ lk →
        ∀ (a b : Submodule.torsion ℤ (AbelianizedFundamentalGroup M.carrier x₀))
          (x y w : Fin L.numComponents → ℤ) (k : ℤ), φ x = a → φ y = b → k ≠ 0 →
          L.linkingMatrix *ᵥ w = k • y →
          lk a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  obtain ⟨φ, hφ, hker, hval⟩ := h.exists_linkingValue x₀
  obtain ⟨lk₀, hlk₀⟩ := exists_matrixLinkingPairing L.isSymm_linkingMatrix hφ hker
  refine ⟨φ, hφ, hker, ⟨lk₀, ?_⟩, ?_⟩
  · intro a b K τ hτ γ p q r k m ha hb hk hrel
    obtain ⟨x, hx⟩ := hφ a
    obtain ⟨y, w, l, hy, hl, hw⟩ := exists_torsion_witness hφ hker b
    rw [hlk₀ a b x y w l hx hy hl hw]
    exact (hval hτ hτ.meridian (fun _ => rfl) γ p q r k m x y w l hrel (hx.trans ha.symm)
      (hy.trans hb.symm) hk hl hw).symm
  · intro lk hlk a b x y w l hx hy hl hw
    obtain ⟨K, τ, hτ, q, hq⟩ := exists_isOrientedTube_class M.orientation x₀
      (b : AbelianizedFundamentalGroup M.carrier x₀)
    obtain ⟨⟨k, hk⟩, hka⟩ := a.2
    obtain ⟨γ, p, r, m, hp, hrel⟩ := hτ.exists_linked_curve hτ.meridian (fun _ => rfl)
      (a : AbelianizedFundamentalGroup M.carrier x₀) (k := k) hka
    rw [hlk a b K τ hτ γ p q r k m hp hq (nonZeroDivisors.ne_zero hk) hrel]
    exact hval hτ hτ.meridian (fun _ => rfl) γ p q r k m x y w l hrel (hx.trans hp.symm)
      (hy.trans hq.symm) (nonZeroDivisors.ne_zero hk) hl hw

end ClosedOrientedManifold

end Canon

end
