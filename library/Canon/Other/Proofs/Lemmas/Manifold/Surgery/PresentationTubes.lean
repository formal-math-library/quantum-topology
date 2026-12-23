import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# Thin tubes for the gluing of a presentation

The surgery that a framed link presents may be made along any tubes with its framings, and along
positively oriented tubes that keep away from a given closed set off the link.

## Main results

* `Canon.SpatialFramedLink.IsSurgeryPresentation.exists_gluing_along`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.exists_gluing_avoiding`
* `Canon.Link.IsSurgeryGluing.exists_oriented_avoiding`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

open Link.IsOpenTubeFamily (sphereTube)

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The two squeezes of the plane into a disc agree. -/
theorem squeeze_eq_borromeanTubes_squeeze {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    squeeze δ z = BorromeanTubes.squeeze δ z := by
  rw [squeeze_eq hδ, BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- A surgery gluing may be given along positively oriented tubes with the same framings that
miss a closed set of the sphere off the link. -/
theorem Link.IsSurgeryGluing.exists_oriented_avoiding {L : Link}
    {T : Fin L.numComponents → ℝ × ℂ → V} {f : Fin L.numComponents → ℤ} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o T ψ σ)
    (hT : L.HasTubeFramings T f) {C : Set SphereThree} (hC : IsClosed C)
    (hd : Disjoint C L.sphereImage) :
    ∃ T' σ', L.HasTubeFramings T' f ∧ L.IsSurgeryGluing o T' ψ σ' ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T') ∧
      ∀ i, Disjoint (range (sphereTube T' i)) C := by
  obtain ⟨T₁, σ₁, hT₁, g₁, hl₁⟩ := g.exists_oriented hT
  obtain ⟨ε, hε, hl₂, hεC, -⟩ := hl₁.exists_squeeze (W := fun _ => Cᶜ)
    (fun _ => hC.isOpen_compl) fun k x hx hxC =>
      disjoint_left.1 hd hxC (by
        obtain ⟨z, rfl⟩ := hx
        exact hT₁.1.mem_sphereImage_iff.2 ⟨k, z, rfl⟩)
  have hsph : ∀ k, sphereTube (fun k p => T₁ k (p.1, squeeze (ε k) p.2)) k =
      sphereTube T₁ k ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze (ε k) q.2) := fun k =>
    funext fun q => by
      simp [sphereTube, Link.onSolidTorus, squeeze_eq_borromeanTubes_squeeze (hε k)]
  exact ⟨_, _, hT₁.shrink hε, g₁.shrink hε, (funext hsph).symm ▸ hl₂,
    fun k => disjoint_left.2 fun x hx => hεC k (hsph k ▸ hx)⟩

namespace SpatialFramedLink

/-- A surgery on a framed link presenting a manifold may be made along any tubes with its
framings. -/
theorem IsSurgeryPresentation.exists_gluing_along {A : SpatialFramedLink}
    (h : A.IsSurgeryPresentation o) {τ : Fin A.numComponents → ℝ × ℂ → V}
    (hτ : A.toLink.HasTubeFramings τ A.framingNumber) :
    ∃ ψ σ, A.toLink.IsSurgeryGluing o τ ψ σ := by
  obtain ⟨K, hK, hs⟩ := isSurgeryPresentation_iff_exists_isIsotopic.1 h
  obtain ⟨N, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_isIntegralSurgery hK ⟨τ, ψ, σ, hτ, g⟩ hs
  exact ⟨_, _, g.comp_diffeomorph φ hφ⟩

/-- A presentation gives a gluing along positively oriented tubes that miss a closed set of the
sphere off the link. -/
theorem IsSurgeryPresentation.exists_gluing_avoiding {A : SpatialFramedLink}
    (h : A.IsSurgeryPresentation o) {C : Set SphereThree} (hC : IsClosed C)
    (hd : Disjoint C A.toLink.sphereImage) :
    ∃ T ψ σ, A.toLink.HasTubeFramings T A.framingNumber ∧ A.toLink.IsSurgeryGluing o T ψ σ ∧
      IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T) ∧
      ∀ i, Disjoint (range (sphereTube T i)) C := by
  obtain ⟨τ, hτ⟩ := A.exists_hasTubeFramings
  obtain ⟨ψ, σ, g⟩ := h.exists_gluing_along hτ
  obtain ⟨T, σ', hT, g', hl, hTC⟩ := g.exists_oriented_avoiding hτ hC hd
  exact ⟨T, ψ, σ', hT, g', hl, hTC⟩

end SpatialFramedLink

end Canon

end
