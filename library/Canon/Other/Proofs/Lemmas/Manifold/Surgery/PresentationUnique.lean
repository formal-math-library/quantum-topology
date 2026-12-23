import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Reverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeChange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique

/-!
# A framed link presents one oriented manifold

Surgeries on isotopic framed links with their framing numbers give orientation-preservingly
diffeomorphic manifolds, whatever tubes are used. So the manifold presented by a framed link is
unique up to orientation-preserving homeomorphism.

## Main results

* `Canon.SpatialFramedLink.exists_diffeomorph_of_isIntegralSurgery`
* `Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o' : ManifoldOrientation (𝓡 3) N}

/-- An isotopy of links may be chosen to respect the parameters. -/
theorem Link.exists_ambientIsotopy_curve_eq {L L' : Link}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (h : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((h i).toFun t)) :
    ∃ θ : AmbientIsotopy, ∀ i t, θ.toFun 1 (L.curve i t) = L'.curve (e i) t := by
  let R : ℝ → Link := fun u =>
    { numComponents := L.numComponents
      curve := fun i t => L'.curve (e i) (((h i).path u).toFun t)
      smooth := fun i => (L'.smooth _).comp ((h i).path u).smooth
      periodic := fun i => periodic_comp_circleReparam (L'.periodic _) _
      deriv_ne_zero := fun i => L'.deriv_comp_circleReparam_ne_zero _ _
      eq_imp := fun i j s t hst => by
        obtain ⟨hij, -⟩ := L'.eq_imp _ _ _ _ hst
        obtain rfl := e.injective hij
        exact ⟨rfl, L'.exists_int_of_comp_circleReparam_eq _ _ hst⟩ }
  obtain ⟨θ, hθ⟩ := Link.exists_ambientIsotopy_of_family
    (H := fun i u t => L'.curve (e i) (((h i).path u).toFun t))
    (fun i => (L'.smooth _).comp (h i).contDiff_path) (a := 1) (b := 0)
    (fun u _ => ⟨R u, Equiv.refl _, fun i => rfl⟩)
  refine ⟨ψ.trans θ, fun i t => ?_⟩
  show θ.toFun 1 (ψ.toFun 1 (L.curve i t)) = _
  simpa [H, CircleReparam.path] using hθ i t

namespace SpatialFramedLink

variable {L K K' : SpatialFramedLink}

/-- Surgery gluings on isotopic framed links with their framing numbers differ on the exterior
by the end of an isotopy with compact support and a diffeomorphism of the manifolds. -/
theorem exists_diffeomorph_eqOn_of_isSurgeryGluing (hKK : K.IsIsotopic K')
    {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψM : SphereThree → M}
    {σ : Fin K.numComponents → ℝ × ℂ → M} (hτ : K.toLink.HasTubeFramings τ K.framingNumber)
    (g : K.toLink.IsSurgeryGluing o τ ψM σ)
    {τ' : Fin K'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψN : SphereThree → N}
    {σ' : Fin K'.numComponents → ℝ × ℂ → N} (hτ' : K'.toLink.HasTubeFramings τ' K'.framingNumber)
    (g' : K'.toLink.IsSurgeryGluing o' τ' ψN σ') :
    ∃ (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (φ : AmbientIsotopy)
      (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (e : Fin K.numComponents ≃ Fin K'.numComponents),
      IsOrientationPreserving o o' f ∧
      φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id ∧
      (∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) ∧
      (∀ i t, φ.toFun 1 (K.curve i t) = K'.curve (e i) t) ∧
      (∀ i, K'.framingNumber (e i) = K.framingNumber i) ∧
      (∀ q, Φ q ∈ K'.toLink.sphereImage ↔ q ∈ K.toLink.sphereImage) ∧
      ∀ q ∉ K.toLink.sphereImage, f (ψM q) = ψN (Φ q) := by
  obtain ⟨e, ψ, h, H, hF⟩ := hKK
  have hnum : K'.framingNumber ∘ e = K.framingNumber :=
    funext fun i => framingNumber_eq_of_isotopy e ψ h H hF i
  obtain ⟨θ, hθ⟩ := Link.exists_ambientIsotopy_curve_eq e ψ h H
  obtain ⟨φ₀, hφ₀c, hφ₀⟩ := θ.exists_compactEnd_eqOn K.toLink.isCompact_image
  have H₀ : ∀ i t, φ₀.toFun 1 (K.curve i t) = K'.curve (e i) (CircleReparam.id.toFun t) :=
    fun i t => (hφ₀.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans (hθ i t)
  have hpull := hτ'.pulledTube (g := fun _ => CircleReparam.id) H₀
  rw [hnum] at hpull
  obtain ⟨b, φ₁, hφ₁c, hφ₁⟩ := hτ.exists_hasTubeGerm hpull
  have hgerm : ∀ i, ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t : ℝ,
      (φ₁.trans φ₀).toFun 1 (τ i (t, z)) = τ' (e i) (t, Link.discFlip (b i) z) := fun i => by
    filter_upwards [hφ₁ i] with z hz t
    show φ₀.toFun 1 (φ₁.toFun 1 (τ i (t, z))) = _
    rw [hz t, Link.discFlip_apply]
    show φ₀.toFun 1 (φ₀.invFun 1 (τ' (e i) (t, _))) = _
    rw [φ₀.right_inv]
  have hc := AmbientIsotopy.compactEnd_trans hφ₁c hφ₀c
  obtain ⟨f, Φ, hf, hΦ, hmem, hfψ⟩ := g.exists_diffeomorph_eqOn_of_germ g' hc hgerm
  exact ⟨f, φ₁.trans φ₀, Φ, e, hf, hc, hΦ, g.curve_of_germ g' hgerm, congrFun hnum, hmem, hfψ⟩

/-- Surgeries on isotopic framed links with their framing numbers give orientation-preservingly
diffeomorphic manifolds. -/
theorem exists_diffeomorph_of_isIntegralSurgery (hKK : K.IsIsotopic K')
    (hK : K.toLink.IsIntegralSurgery K.framingNumber o)
    (hK' : K'.toLink.IsIntegralSurgery K'.framingNumber o') :
    ∃ f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, IsOrientationPreserving o o' f :=
  let ⟨_, _, _, hτ, g⟩ := hK
  let ⟨_, _, _, hτ', g'⟩ := hK'
  let ⟨f, _, _, _, hf, _⟩ := exists_diffeomorph_eqOn_of_isSurgeryGluing hKK hτ g hτ' g'
  ⟨f, hf⟩

/-- A framed link presents one manifold up to orientation-preserving diffeomorphism. -/
theorem IsSurgeryPresentation.exists_diffeomorph (h : L.IsSurgeryPresentation o)
    (h' : L.IsSurgeryPresentation o') :
    ∃ f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, IsOrientationPreserving o o' f := by
  obtain ⟨A, hA, hs⟩ := isSurgeryPresentation_iff_exists_isIsotopic.1 h
  obtain ⟨B, hB, hs'⟩ := isSurgeryPresentation_iff_exists_isIsotopic.1 h'
  exact exists_diffeomorph_of_isIntegralSurgery (hA.symm.trans hB) hs hs'

/-- A framed link presents one manifold up to orientation-preserving homeomorphism. -/
theorem IsSurgeryPresentation.areOrientedHomeomorphic (h : L.IsSurgeryPresentation o)
    (h' : L.IsSurgeryPresentation o') : AreOrientedHomeomorphic o o' :=
  let ⟨f, hf⟩ := h.exists_diffeomorph h'
  ⟨f.toHomeomorph,
    isTopologicallyOrientationPreserving_of_mdifferentiable (f.mdifferentiable (by simp)) hf⟩

/-- Isotopic framed links present orientation-preservingly homeomorphic manifolds. -/
theorem IsSurgeryPresentation.areOrientedHomeomorphic_of_isIsotopicUnoriented
    (h : L.IsSurgeryPresentation o) (h' : K.IsSurgeryPresentation o')
    (hLK : L.IsIsotopicUnoriented K) : AreOrientedHomeomorphic o o' :=
  h.areOrientedHomeomorphic (h'.of_isIsotopicUnoriented hLK)

end SpatialFramedLink

end Canon

end
