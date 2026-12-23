/-
The signature of two fillings joined by the handles of a surgery in two stages.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleUnion
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.ExtensionSignature
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.HandleExact

/-!
# Signatures across the handles of a surgery in two stages

If on the middle manifold of a surgery done in two stages maps to the circle detect the new cores
of the first stage, and others the cores of the second, the interiors of bounding manifolds at the
two sides of all the handles differ by a class whose signature is the difference of theirs.

## Main results

* `Manifold3.KKT.signatureHom_delta_extend_handleCobordism_eq_sub`.
-/

open scoped Manifold ContDiff Topology
open Set Function
open BordismB (ClosedOrientedManifold Bounding)
open BordismPresentation.Signature
open Canon (IsFramedSurgeryGluing coreCircle)

noncomputable section

namespace Manifold3.KKT

/-- **The handles of a surgery in two stages**, each with its circles detected in the middle
manifold: for any model of the handles of the whole surgery the signature is the difference of
those of the two bounding manifolds. -/
theorem signatureHom_delta_extend_handleCobordism_eq_sub {N₀ N₁ N₂ : ClosedOrientedManifold 3}
    [Nonempty N₀.carrier] [Nonempty N₁.carrier] [Nonempty N₂.carrier] {ι₁ ι₂ : Type}
    {τ₁ : ι₁ → Circle × ℂ → N₀.carrier} {σ₁ : ι₁ → Circle × ℂ → N₁.carrier}
    {ψ₁ : N₀.carrier → N₁.carrier}
    {τ₂ : ι₂ → Circle × ℂ → N₁.carrier} {σ₂ : ι₂ → Circle × ℂ → N₂.carrier}
    {ψ₂ : N₁.carrier → N₂.carrier}
    {τ₁₂ : ι₂ → Circle × ℂ → N₀.carrier} {σ : ι₁ ⊕ ι₂ → Circle × ℂ → N₂.carrier}
    {ψ : N₀.carrier → N₂.carrier} {H : EndCobordism N₀ N₂} {left : ℝ × N₀.carrier → H.carrier}
    {handle : ι₁ ⊕ ι₂ → ℂ × ℂ → H.carrier}
    (g₁ : IsFramedSurgeryGluing N₀.toOther.orientation N₁.toOther.orientation τ₁ σ₁ ψ₁)
    (g₂ : IsFramedSurgeryGluing N₁.toOther.orientation N₂.toOther.orientation τ₂ σ₂ ψ₂)
    (h : IsHandleModel endProfile (Sum.elim τ₁ τ₁₂) σ ψ H left handle)
    (hτ : ∀ j, τ₂ j = ψ₁ ∘ τ₁₂ j)
    (hψ : ∀ p, p ∉ (⋃ c, coreCircle (Sum.elim τ₁ τ₁₂ c)) → ψ p = ψ₂ (ψ₁ p))
    (γ₁ : ι₁ → C(Circle, N₁.carrier)) (hγ₁ : ∀ a z, γ₁ a z = σ₁ a (z, 0))
    (f₁ : ι₁ → C(N₁.carrier, Circle)) (hdiag₁ : ∀ a, Circle.degree ((f₁ a).comp (γ₁ a)) ≠ 0)
    (hoff₁ : ∀ a b, a ≠ b → Circle.degree ((f₁ b).comp (γ₁ a)) = 0)
    (γ₂ : ι₂ → C(Circle, N₁.carrier)) (hγ₂ : ∀ a z, γ₂ a z = τ₂ a (z, 0))
    (f₂ : ι₂ → C(N₁.carrier, Circle)) (hdiag₂ : ∀ a, Circle.degree ((f₂ a).comp (γ₂ a)) ≠ 0)
    (hoff₂ : ∀ a b, a ≠ b → Circle.degree ((f₂ b).comp (γ₂ a)) = 0)
    {W : Bounding (𝓡 3) N₀.carrier N₀.orientation}
    {W' : Bounding (𝓡 3) N₂.carrier N₂.orientation} {A : Filling N₀} {B : Filling N₂}
    {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier} (hA : IsInterior W univ id A j)
    (hB : IsInterior W' univ id B j') {s s' : ℤ} (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signatureHom ((A.extend H).delta B) = s - s' := by
  obtain ⟨F⟩ := (isHandleModel_handleCobordism g₁).nonempty_iso_extend_extend
    (isHandleModel_handleCobordism g₂) h hτ hψ A
  rw [Filling.delta_congr_left F B]
  exact signatureHom_delta_extend_extend_eq_sub _ _ (disjoint_inMap_outMap_handleCobordism g₁)
    (fun φ hφ _ hout => mem_coboundariesOn_univ_of_outMap g₁ γ₁ hγ₁ f₁ hdiag₁ hoff₁ hφ hout)
    (disjoint_inMap_outMap_handleCobordism g₂)
    (fun φ hφ hin _ => mem_coboundariesOn_univ_of_inMap g₂ γ₂ hγ₂ f₂ hdiag₂ hoff₂ hφ hin)
    hA hB hs hs'

end Manifold3.KKT
