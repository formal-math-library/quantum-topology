import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Linking

/-!
# The dual of a presentation

Let `F` and `F₂` present one closed oriented three-manifold, the cores of the surgery on `F`
coming from space off `F₂`. Then `F₂` and those cores form a framed link `T` on which surgery gives
the sphere with `F` as the new cores, and the linking matrix of `F` is up to signs minus the
corresponding block of the inverse of the unimodular linking matrix of `T`.

## Main results

* `Canon.SpatialFramedLink.exists_dualPresentation`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

open SphereThree

variable {M : ClosedOrientedManifold 3} {F F₂ : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier}
  {τ₂ : Fin F₂.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ₂ : SphereThree → M.carrier}
  {σ₂ : Fin F₂.numComponents → ℝ × ℂ → M.carrier}

/-- Two presentations, the cores of the first off the second, give a presentation of the sphere by
the second link and the cores, with the first link as dual. -/
theorem exists_dualPresentation (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτ₂ : F₂.toLink.HasTubeFramings τ₂ F₂.framingNumber)
    (g₂ : F₂.toLink.IsSurgeryGluing M.orientation τ₂ ψ₂ σ₂)
    (hd : ∀ i t, ∃ x ∉ F₂.toLink.image, ψ₂ (toSphereThree x) = σ i (t, 0)) :
    ∃ (T : SpatialFramedLink)
      (e : Fin F₂.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents)
      (τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (χ : SphereThree → SphereThree)
      (σT : Fin T.numComponents → ℝ × ℂ → SphereThree) (δ δ₂ : ℝ),
      0 < δ ∧ 0 < δ₂ ∧ T.toLink.HasTubeFramings τT T.framingNumber ∧
      (∀ a t, T.framing a t = Link.tubeVector τT a t) ∧
      T.toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) τT χ σT ∧
      (∀ i p, τT (e (.inl i)) p = τ₂ i (p.1, squeeze δ₂ p.2)) ∧
      (∀ i, T.framingNumber (e (.inl i)) = F₂.framingNumber i) ∧
      (∀ j p, ψ₂ (toSphereThree (τT (e (.inr j)) p)) = σ j (p.1, squeeze δ p.2)) ∧
      (∀ i p, σT (e (.inl i)) p ∉ F.toLink.sphereImage) ∧
      (∀ j p, σT (e (.inr j)) p = toSphereThree (τ j (p.1, squeeze δ p.2))) ∧
      (∀ q ∉ T.toLink.sphereImage, q ∉ F₂.toLink.sphereImage ∧
        χ q ∉ F.toLink.sphereImage ∧ ψ (χ q) = ψ₂ q) ∧
      IsUnit T.linkingMatrix.det ∧
      ∃ s : Fin F.numComponents → ℤˣ, ∀ i j, F.linkingMatrix i j =
        -(s i * s j : ℤ) * T.linkingMatrix⁻¹ (e (.inr i)) (e (.inr j)) := by
  obtain ⟨δ, δ₂, T₀, σT, χ, hδ, hδ₂, hT, G, hl, hr, houtl, hσr, hq⟩ := g.exists_dualGluing g₂ hd
  let T : SpatialFramedLink :=
    ⟨hT.coreLink, Link.tubeVector T₀, hT.isOpenTubeFamily.isFraming_tubeVector⟩
  let e : Fin F₂.numComponents ⊕ Fin F.numComponents ≃ Fin T.numComponents := finSumFinEquiv
  have hτT : T.toLink.HasTubeFramings T₀ T.framingNumber :=
    Link.hasTubeFramings_of_hasPushOffLinking hT.isOpenTubeFamily
      fun i => T.hasPushOffLinking_framingNumber i
  have gT : T.toLink.IsSurgeryGluing (ManifoldOrientation.sphere 3) T₀ χ σT :=
    hT.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange G
  have hc : T.toLink.sphereImage = tubeCores fun a p => toSphereThree (T₀ a p) :=
    hT.isOpenTubeFamily.tubeCores_toSphereThree.symm
  have hq' : ∀ q ∉ T.toLink.sphereImage, q ∉ F₂.toLink.sphereImage ∧
      χ q ∉ F.toLink.sphereImage ∧ ψ (χ q) = ψ₂ q := fun q hm => hq q (hc ▸ hm)
  have hlin : ∀ i p, σT (e (.inl i)) p ∉ F.toLink.sphereImage := houtl
  refine ⟨T, e, T₀, χ, σT, δ, δ₂, hδ, hδ₂, hτT, fun _ _ => rfl, gT, hl, fun i => ?_, hr, hlin, hσr,
    hq',
    exists_linkingMatrix_eq_of_dualGluing e hτ hτT gT hδ (fun q hm => (hq' q hm).2.1) hlin hσr⟩
  refine T.framingNumber_eq_of_hasPushOffLinking (e (.inl i)) ?_
  have h := (hτ₂.shrink (δ := fun _ => δ₂) fun _ => hδ₂).hasPushOffLinking i
  have hT₀ : T₀ (e (.inl i)) = fun p => τ₂ i (p.1, squeeze δ₂ p.2) := funext (hl i)
  have h1 : T.curve (e (.inl i)) = F₂.curve i := funext fun t => by
    show T₀ (e (.inl i)) (t, 0) = _
    rw [hT₀, ← hτ₂.1.core i t]
    simp [squeeze_zero]
  have h2 : T.framing (e (.inl i)) =
      Link.tubeVector (L := F₂.toLink) (fun i p => τ₂ i (p.1, squeeze δ₂ p.2)) i :=
        funext fun t => by
    show fderiv ℝ (T₀ (e (.inl i))) (t, 0) (0, 1) = _
    rw [hT₀]
    rfl
  rw [h1, h2]
  exact h

end Canon.SpatialFramedLink
