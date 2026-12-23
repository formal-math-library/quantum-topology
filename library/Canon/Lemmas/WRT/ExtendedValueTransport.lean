/-
Transport of the values of closed extended bordisms with links along diffeomorphisms.
-/
import Canon.Lemmas.Skein.ImageClass
import Canon.Lemmas.WRT.PairTransport
import Canon.Lemmas.WRT.SurgeryTransport
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.WRT.TQFT

/-!
# The invariant `θ_p` is an invariant of diffeomorphism

An orientation-preserving diffeomorphism of two closed extended bordisms of the same weight which
carries one framed link onto the other carries the values of `θ_p`.

## Main results

* `WRT.IsExtendedValue.of_diffeomorph_closed`, `WRT.IsExtendedValue.of_diffeomorph`.
-/

open scoped Manifold ContDiff
open BordismB Set TopologicalSpace

noncomputable section

namespace WRT

/-- The values of `θ_p` are carried along orientation-preserving diffeomorphisms of closed extended
3-manifolds of the same weight which carry the link onto the link. -/
theorem IsExtendedValue.of_diffeomorph_closed {p : ℕ} {A : ℂˣ} {E E' F F' : ExtendedSurface}
    {X : ExtendedBordismB E E'} {X' : ExtendedBordismB F F'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z) (hF : IsEmpty F.surface.carrier)
    (hF' : IsEmpty F'.surface.carrier)
    (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier)
    (hψ : X.toBordismB.orientation.Preserves X'.toBordismB.orientation ψ)
    (hw : X.weight = X'.weight)
    (hL : (L' : Set X'.toBordismB.carrier) = ψ '' (L : Set X.toBordismB.carrier)) :
    IsExtendedValue p A X' L' z := by
  obtain ⟨-, -, n, U, v, hconn, hdisj, hcover, hU, hz⟩ := h
  let U' : Fin n → Opens X'.toBordismB.carrier := fun i =>
    ⟨ψ.symm ⁻¹' (U i : Set X.toBordismB.carrier), (U i).isOpen.preimage ψ.symm.continuous⟩
  have hU' : ∀ i, (U' i : Set X'.toBordismB.carrier) = ψ '' (U i : Set X.toBordismB.carrier) :=
    fun i => (ψ.toEquiv.image_eq_preimage_symm (U i : Set X.toBordismB.carrier)).symm
  refine ⟨hF, hF', n, U', v, fun i => ?_, fun i j hij => ?_, ?_, fun i => ?_, by rw [← hw, hz]⟩
  · rw [hU']
    exact (hconn i).image _ ψ.continuous.continuousOn
  · rw [← Opens.coe_disjoint, hU', hU']
    exact (disjoint_image_iff ψ.injective).2 (Opens.coe_disjoint.2 (hdisj i j hij))
  · simp only [hU', ← image_iUnion, hcover, image_univ]
    exact ψ.surjective.range_eq
  · obtain ⟨oU, Λ, hoU, hΛ, hv⟩ := hU i
    obtain rfl := Manifold.Orientation.eq_restrictOpens_of_preserves hoU
    let φ : U i ≃ₜ U' i := ψ.toHomeomorph.subtype fun x => by
      show x ∈ U i ↔ ψ.symm (ψ x) ∈ U i
      rw [ψ.symm_apply_apply]
    have hφ : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ :=
      Manifold.contMDiff_opens_iff.2 (ψ.contMDiff.comp contMDiff_subtype_val)
    have hφo : (X.toBordismB.orientation.restrictOpens (U i)).Preserves
        (X'.toBordismB.orientation.restrictOpens (U' i)) φ :=
      Manifold.Orientation.preserves_restrictOpens_of_eq (ψ.contMDiff.of_le (by simp))
        (fun x => hψ x) fun _ => rfl
    refine ⟨_, ⟨φ '' (Λ : Set (U i)),
      Skein.FramedLink.exists_bands_image_of_preserves hφ φ.injective hφo Λ⟩,
      X'.toBordismB.orientation.restrictOpens_preserves _, ?_,
      hv.of_homeomorph φ hφ hφo rfl⟩
    rw [hL]
    change φ '' (Λ : Set (U i)) = Subtype.val ⁻¹' (ψ '' (L : Set X.toBordismB.carrier))
    rw [hΛ]
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, congrArg Subtype.val hxy⟩
    · rintro ⟨x, hx, rfl⟩
      have hxU : x ∈ U i := by
        have h' : ψ.symm (ψ x) ∈ U i := hy
        rwa [ψ.symm_apply_apply] at h'
      exact ⟨⟨x, hxU⟩, hx, rfl⟩

/-- The values of `θ_p` are carried along orientation-preserving diffeomorphisms of extended
bordisms of the same weight which carry the link onto the link. -/
theorem IsExtendedValue.of_diffeomorph {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface}
    {X X' : ExtendedBordismB E E'} {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {L' : Skein.FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier} {z : ℂ}
    (h : IsExtendedValue p A X L z)
    (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier)
    (hψ : X.toBordismB.orientation.Preserves X'.toBordismB.orientation ψ)
    (hw : X.weight = X'.weight)
    (hL : (L' : Set X'.toBordismB.carrier) = ψ '' (L : Set X.toBordismB.carrier)) :
    IsExtendedValue p A X' L' z :=
  h.of_diffeomorph_closed h.1 h.2.1 ψ hψ hw hL

end WRT
