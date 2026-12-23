/-
Every simple element of the group of a closed surface is detectable.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.FiniteOrderSimple.CollarSmoothing
import Canon.Lemmas.Surface.FiniteOrderSimple.CrossingLift
import Canon.Lemmas.Surface.FiniteOrderSimple.Detection
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSplit
import Canon.Lemmas.Surface.EulerType
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The dichotomy of simple curves on a closed surface

A simple element of the group of a closed surface runs around the core of a smooth annulus.  If
the core does not separate, some homomorphism to `ℤ / p` is nontrivial on it for every prime `p`;
if it separates, some isomorphism with the standard group carries it to a conjugate of the
product of the first commutators.  Either way it is detectable.

## Main result

* `Surface.FiniteOrderSimple.isDetectable_of_isSimpleElement`
-/

open Set Topology
open scoped Manifold ContDiff

universe u

namespace Surface

namespace FiniteOrderSimple

/-- An embedding which is injective on the fundamental group carries simple elements to simple
elements. -/
theorem isSimpleElement_map {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) (hf : IsEmbedding f) {x₀ : X}
    (hinj : Function.Injective (FundamentalGroup.map f x₀)) {g : FundamentalGroup X x₀}
    (hg : IsSimpleElement g) : IsSimpleElement (FundamentalGroup.map f x₀ g) := by
  obtain ⟨hne, p, ℓ, γ, hgp, hp, hℓ, hγ⟩ := hg
  refine ⟨fun h1 => hne (hinj (h1.trans (map_one _).symm)), ?_⟩
  obtain ⟨p', ℓ', hp', hpℓ, hℓ'⟩ := FundamentalGroup.representsLoop_iff_exists_homotopic.1
    ((FundamentalGroup.representsLoop_iff_exists_homotopic.2 ⟨p, ℓ, hgp, hp, hℓ⟩).map f)
  exact ⟨p', ℓ', _, hp', hpℓ, hℓ', hf.comp hγ⟩

/-- Detectability does not see inversion. -/
theorem isDetectable_inv {g : ℕ} {x : SurfaceGroup g} (hx : IsDetectable x) :
    IsDetectable x⁻¹ := by
  rcases hx with hx | ⟨α, w, h, hh, h0, hg, hx⟩
  · refine Or.inl fun q hq => ?_
    obtain ⟨f, hf⟩ := hx q hq
    exact ⟨f, by rwa [map_inv, Ne, inv_eq_one]⟩
  · refine Or.inr ⟨α, w, h, hh, h0, hg, ?_⟩
    rcases hx with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (inv_inv _)

/-- A simple element of a smooth closed surface is detectable. -/
theorem isDetectable_of_isSimpleElement_smooth {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M]
    (o : Manifold.Orientation (𝓡∂ 2) M) {G : ℕ} (hM : IsOfType M G 0 0) {x₀ : M}
    (e : FundamentalGroup M x₀ ≃* SurfaceGroup G) {x : FundamentalGroup M x₀}
    (hx : IsSimpleElement x) : IsDetectable (e x) := by
  obtain ⟨U, Ψ, γ, hγ, hrep⟩ := exists_smooth_annulus o hx
  obtain rfl : γ = ⟨fun z => annulusMap Ψ (z, 0),
      (isOpenEmbedding_annulusMap Ψ).continuous.comp (by fun_prop)⟩ := ContinuousMap.ext hγ
  suffices key : ∀ y : FundamentalGroup M x₀, y ≠ 1 →
      FundamentalGroup.RepresentsLoop y (⟨fun z => annulusMap Ψ (z, 0),
        (isOpenEmbedding_annulusMap Ψ).continuous.comp (by fun_prop)⟩ : C(Circle, M)) →
      IsDetectable (e y) by
    rcases hrep with h | h
    · exact key x hx.1 h
    · simpa only [map_inv, inv_inv] using isDetectable_inv (key x⁻¹ (inv_ne_one.2 hx.1) h)
  intro y hy1 hy
  by_cases hc : IsPreconnected (core Ψ)ᶜ
  · refine Or.inl fun q hq => ?_
    have : Fact q.Prime := ⟨hq⟩
    have hopen : IsOpen (core Ψ)ᶜ := (isClosed_core Ψ).isOpen_compl
    have : LocallyPathConnectedSpace M := hM.locallyPathConnectedSpace
    have hne : ((core Ψ)ᶜ).Nonempty := ⟨annulusMap Ψ (1, 1), by
      rintro ⟨p, hp, hpe⟩
      rw [(isOpenEmbedding_annulusMap Ψ).injective hpe] at hp
      exact one_ne_zero hp⟩
    obtain ⟨a, ha⟩ := exists_monoidHom_zmod_ne_one_of_collar (p := q)
      (isOpenEmbedding_annulusMap Ψ) hopen (hopen.isConnected_iff_isPathConnected.1 ⟨hne, hc⟩)
      e hy
    exact ⟨a.comp e.symm.toMonoidHom, by simpa using ha⟩
  · obtain ⟨h, k, e', h0, k0, hM', hw⟩ := exists_separating_split o Ψ hc (fun _ => rfl) hy hy1
    obtain rfl : G = h + k := hM.genus_eq_of_punctured hM' rfl
    refine Or.inr ⟨e'.symm.trans e, 1, h, Nat.le_add_right h k, h0,
      Nat.lt_add_of_pos_right k0, Or.inl ?_⟩
    simp [← hw]

/-- **Every simple element of a closed surface is detectable.**  Under any isomorphism of the
fundamental group of a closed surface with the standard surface group a simple element becomes
detectable. -/
theorem isDetectable_of_isSimpleElement {S : Type u} [TopologicalSpace S] {G : ℕ}
    (hS : IsOfType S G 0 0) {x₀ : S} (e : FundamentalGroup S x₀ ≃* SurfaceGroup G)
    {x : FundamentalGroup S x₀} (hx : IsSimpleElement x) : IsDetectable (e x) := by
  have hstd : IsOfType (standard G) G 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨M, _, _, _, o, Φ, hM, -⟩ := Skein.exists_halfSpace_model (standardOrientation G) hstd
  have := hM.boundarylessManifold (𝓡∂ 2)
  obtain ⟨h⟩ := nonempty_homeomorph_of_isOfType hS hM
  have := hM.compactSpace
  have := hM.connectedSpace
  have := hM.t2Space
  have hbij := FundamentalGroup.map_homeomorph_bijective h x₀
  let ψ := MulEquiv.ofBijective _ hbij
  have := isDetectable_of_isSimpleElement_smooth o hM (ψ.symm.trans e)
    (isSimpleElement_map (h : C(S, M)) h.isEmbedding hbij.1 hx)
  rwa [MulEquiv.trans_apply, show FundamentalGroup.map (h : C(S, M)) x₀ x = ψ x from rfl,
    MulEquiv.symm_apply_apply] at this

end FiniteOrderSimple

end Surface
