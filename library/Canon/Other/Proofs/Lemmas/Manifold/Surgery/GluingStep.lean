import Canon.Other.Proofs.Lemmas.Knot.HopfPair
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Manifold.Surgery.FullTwist

/-!
# Steps between surgery gluings onto one manifold

Two framed links with gluings onto one manifold differ by an isotopy step when the end of an
isotopy carries the one link to the other and matches the exterior maps, and by a unit circle
step when the exterior maps differ by a full twist along a circle in standard position.

## Main results

* `Canon.SpatialFramedLink.IsGluedBy`
* `Canon.SpatialFramedLink.IsIsotopyStep`
* `Canon.SpatialFramedLink.IsUnitCircleStep`
* `Canon.SpatialFramedLink.IsGluedBy.exists_isIsotopyStep`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.SpatialFramedLink

variable {M N : Type*} {A B : SpatialFramedLink}

/-- An isotopy step: after some components of `A` are reversed, the end of an ambient isotopy
with compact support carries them onto those of `B` with the same framing numbers, and the
exterior map of `A` is that of `B` composed with this end. -/
def IsIsotopyStep (A : SpatialFramedLink) (ψA : SphereThree → M) (B : SpatialFramedLink)
    (ψB : SphereThree → M) : Prop :=
  ∃ (r : Fin A.numComponents → Bool) (φ : AmbientIsotopy)
    (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree) (e : Fin A.numComponents ≃ Fin B.numComponents),
    φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id ∧
    (∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) ∧
    (∀ i t, φ.toFun 1 ((A.reverseComponents r).curve i t) = B.curve (e i) t) ∧
    (∀ i, B.framingNumber (e i) = A.framingNumber i) ∧
    (∀ q, Φ q ∈ B.toLink.sphereImage ↔ q ∈ A.toLink.sphereImage) ∧
    ∀ q ∉ A.toLink.sphereImage, ψB (Φ q) = ψA q

/-- A unit circle step: `A` is `B` with a horizontal unit circle of framing `ε = ±1` added, the
other components undoing `-ε` full twists in its cylinder, and on every compact set off the wall
of the cylinder the exterior maps differ by these twists, up to an isotopy fixed near `B`. -/
def IsUnitCircleStep (A : SpatialFramedLink) (ψA : SphereThree → M) (B : SpatialFramedLink)
    (ψB : SphereThree → M) : Prop :=
  ∃ (e : Option (Fin B.numComponents) ≃ Fin A.numComponents) (ε : ℤ),
    (ε = 1 ∨ ε = -1) ∧
    A.curve (e none) = HopfPair.horizontalCircle ∧
    A.framingNumber (e none) = ε ∧
    (∀ k t, A.curve (e (some k)) t ∉ twistWall ∧
      B.curve k t = fullTwist (-ε) (A.curve (e (some k)) t) ∧
      B.framing k t =
        fderiv ℝ (fullTwist (-ε)) (A.curve (e (some k)) t) (A.framing (e (some k)) t)) ∧
    ψA SphereThree.northPole = ψB SphereThree.northPole ∧
    (∀ q ∉ A.toLink.sphereImage, ∃ q' ∉ B.toLink.sphereImage, ψB q' = ψA q) ∧
    ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C → Disjoint C twistWall →
      ∃ φ : AmbientIsotopy,
        (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), ∀ s, φ.toFun s x = x) ∧
        (∀ᶠ x in 𝓝ˢ B.toLink.image, ∀ s, φ.toFun s x = x) ∧
        ∀ p ∈ C, p ∉ A.toLink.image →
          φ.toFun 1 (fullTwist (-ε) p) ∉ B.toLink.image ∧
          ψB (toSphereThree (φ.toFun 1 (fullTwist (-ε) p))) = ψA (toSphereThree p)

/-- Following both exterior maps by one map keeps a unit circle step. -/
theorem IsUnitCircleStep.comp {ψA ψB : SphereThree → M} (h : A.IsUnitCircleStep ψA B ψB)
    (f : M → N) : A.IsUnitCircleStep (f ∘ ψA) B (f ∘ ψB) := by
  obtain ⟨e, ε, hε, hc, hn, hk, hN, hsub, hC⟩ := h
  refine ⟨e, ε, hε, hc, hn, hk, congrArg f hN, fun q hq => ?_, fun C hCc hCW => ?_⟩
  · obtain ⟨q', hq', hqq⟩ := hsub q hq
    exact ⟨q', hq', congrArg f hqq⟩
  · obtain ⟨φ, hφc, hφB, hφ⟩ := hC C hCc hCW
    exact ⟨φ, hφc, hφB, fun p hp hpA => (hφ p hp hpA).imp_right (congrArg f)⟩

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o' : ManifoldOrientation (𝓡 3) N}

/-- The map `ψ` is the exterior map of a surgery gluing of the framed link, with its framing
numbers, onto the manifold. -/
def IsGluedBy (L : SpatialFramedLink) (o : ManifoldOrientation (𝓡 3) M)
    (ψ : SphereThree → M) : Prop :=
  ∃ τ σ, L.toLink.HasTubeFramings τ L.framingNumber ∧ L.toLink.IsSurgeryGluing o τ ψ σ

/-- A glued link presents the manifold. -/
theorem IsGluedBy.isSurgeryPresentation {ψ : SphereThree → M} (h : A.IsGluedBy o ψ) :
    A.IsSurgeryPresentation o :=
  let ⟨τ, σ, hτ, g⟩ := h
  ⟨A, isIsotopicUnoriented_refl A, τ, ψ, σ, hτ, g⟩

/-- A gluing followed by an orientation-preserving diffeomorphism is a gluing. -/
theorem IsGluedBy.comp_diffeomorph {ψ : SphereThree → M} (h : A.IsGluedBy o ψ)
    (f : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hf : IsOrientationPreserving o o' f) :
    A.IsGluedBy o' (f ∘ ψ) :=
  let ⟨τ, _, hτ, g⟩ := h
  ⟨τ, _, hτ, g.comp_diffeomorph f hf⟩

/-- Every framed link is glued onto some closed oriented manifold. -/
theorem exists_isGluedBy (L : SpatialFramedLink) :
    ∃ (X : ClosedOrientedManifold 3) (ψ : SphereThree → X.carrier),
      L.IsGluedBy X.orientation ψ :=
  let ⟨τ, hτ⟩ := L.exists_hasTubeFramings
  let ⟨X, ψ, σ, g⟩ := hτ.1.exists_isSurgeryGluing
  ⟨X, ψ, τ, σ, hτ, g⟩

/-- Gluings on isotopic framed links onto two manifolds become an isotopy step after a
diffeomorphism of the manifolds. -/
theorem IsGluedBy.exists_isIsotopyStep {ψA : SphereThree → M} {ψB : SphereThree → N}
    (hA : A.IsGluedBy o ψA) (hB : B.IsGluedBy o' ψB) (h : A.IsIsotopicUnoriented B) :
    ∃ f : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, IsOrientationPreserving o' o f ∧
      A.IsIsotopyStep ψA B (f ∘ ψB) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨τ, σ, hτ, g⟩ := hA
  obtain ⟨τ', σ', hτ', g'⟩ := hB
  obtain ⟨τr, σr, hτr, gr⟩ := g.reverseComponents hτ r
  have hfr : (A.reverseComponents r).framingNumber = A.framingNumber :=
    funext (A.framingNumber_reverseComponents r)
  have hτr' : (A.reverseComponents r).toLink.HasTubeFramings τr
      (A.reverseComponents r).framingNumber := by rw [hfr]; exact hτr
  obtain ⟨f, φ, Φ, e, hf, hc, hΦ, hcurve, hnum, hmem, hfψ⟩ :=
    exists_diffeomorph_eqOn_of_isSurgeryGluing hr hτr' gr hτ' g'
  have himg : (A.reverseComponents r).toLink.sphereImage = A.toLink.sphereImage :=
    congrArg (Set.image toSphereThree) (Link.image_reverseComponents_eq r)
  refine ⟨f.symm, hf.symm_diffeomorph, r, φ, Φ, e, hc, hΦ, hcurve, fun i => ?_,
    fun q => himg ▸ hmem q, fun q hq => ?_⟩
  · exact (hnum i).trans (congrFun hfr i)
  · show f.symm (ψB (Φ q)) = ψA q
    rw [← hfψ q (himg ▸ hq)]
    exact f.symm_apply_apply _

end Canon.SpatialFramedLink

end
