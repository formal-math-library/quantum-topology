import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Genus
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Moves
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.IntersectionNumber
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingExists
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingImage
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Regluing.Reglued
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SecondDerivative
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SwitchSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans

/-!
# Counting representations along all splittings of a homology sphere

A homology sphere is counted when every marking of every Heegaard splitting of it has intersection
number `(-1) ^ g` times twice the Casson invariant. One marking of a splitting decides for all,
stabilisations and homeomorphisms carry the property along, and so one splitting decides for all.
Surgery with coefficient `±1` on a knot bounding a thick surface of genus one keeps the property,
as a splitting along the surface is then reglued by a twist, and such surgeries reach every
homology sphere from the sphere, which is counted as its group is trivial.

## Main results

* `Canon.CassonHeegaard.isCountedEverywhere`: every homology sphere is counted.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

open CassonHeegaard
open OrientedHomologySphere (sphere)

namespace CassonHeegaard

/-- Every marking of the splitting has the expected number. -/
def IsCounted (lam : OrientedHomologySphere → ℤ) (M : OrientedHomologySphere) (g : ℕ)
    (U V : Set M.carrier) : Prop :=
  ∀ m : HeegaardMarking M.orientation g U V,
    2 * lam M = (-1) ^ g * intersectionNumber m.leftWord m.rightWord

/-- All splittings of the homology sphere are counted. -/
def IsCountedEverywhere (lam : OrientedHomologySphere → ℤ) (M : OrientedHomologySphere) :
    Prop :=
  ∀ g U V, IsCounted lam M g U V

variable {lam : OrientedHomologySphere → ℤ} {M N : OrientedHomologySphere} {g : ℕ}
  {U V : Set M.carrier}

/-- One marking decides. -/
theorem isCounted_iff (m : HeegaardMarking M.orientation g U V) :
    IsCounted lam M g U V ↔ 2 * lam M = (-1) ^ g * intersectionNumber m.leftWord m.rightWord :=
  ⟨fun h => h m, fun h m' => intersectionNumber_eq_of_markings m m' ▸ h⟩

/-- A positive homeomorphism keeping the invariant carries the property along. -/
theorem isCounted_image_iff (hs : IsHeegaardSplitting g U V) (f : M.carrier ≃ₜ N.carrier)
    (hf : IsTopologicallyOrientationPreserving M.orientation N.orientation f)
    (hl : lam M = lam N) : IsCounted lam M g U V ↔ IsCounted lam N g (f '' U) (f '' V) := by
  obtain ⟨m⟩ := nonempty_heegaardMarking M.orientation hs
  obtain ⟨m', hU, hV⟩ := m.exists_image f hf
  rw [isCounted_iff m, isCounted_iff m', hU, hV, hl]

/-- The property passes to an oriented homeomorphic homology sphere. -/
theorem IsCountedEverywhere.map (h : IsCountedEverywhere lam N) (f : M.carrier ≃ₜ N.carrier)
    (hf : IsTopologicallyOrientationPreserving M.orientation N.orientation f)
    (hl : lam M = lam N) : IsCountedEverywhere lam M := fun _ _ _ m =>
  (isCounted_image_iff m.splitting f hf hl).2 (h _ _ _) m

/-- A stabilisation keeps the property. -/
theorem isCounted_stabilisation_iff {U' V' : Set M.carrier} (hs : IsHeegaardSplitting g U V)
    (hs' : IsHeegaardSplitting (g + 1) U' V') (h : IsStabilisation U V U' V') :
    IsCounted lam M g U V ↔ IsCounted lam M (g + 1) U' V' := by
  obtain ⟨m, m', hn⟩ := h.exists_intersectionNumber_eq_neg hs hs'
  rw [isCounted_iff m, isCounted_iff m', hn]
  ring_nf

/-- One splitting decides for all. -/
theorem IsCounted.everywhere (h : IsCounted lam M g U V) (hs : IsHeegaardSplitting g U V) :
    IsCountedEverywhere lam M := fun _ _ _ m =>
  have := M.isIntegralHomologySphere.connectedSpace
  (IsHeegaardSplitting.iff_of_moves (M := M.toClosedOrientedManifold) (Q := IsCounted lam M)
    (fun f hf _ _ _ hs => isCounted_image_iff hs f hf rfl)
    (fun _ _ _ _ _ hs hs' h => isCounted_stabilisation_iff hs hs' h) hs m.splitting).1 h m

/-- Surgery on a knot bounding a thick surface keeps the property. -/
theorem isCountedEverywhere_iff_of_surgery (hlam : IsCassonInvariant lam)
    {K : Set M.carrier} {e} (he : IsThickSurface M.orientation K e)
    {ε : ℤˣ} (hR : IsReciprocalSurgery M.orientation N.orientation K ε) :
    IsCountedEverywhere lam M ↔ IsCountedEverywhere lam N := by
  have := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨g, U, V, e', he', hs, ha⟩ :=
    he.exists_isHeegaardSplitting_splitsAlong (M := M.toClosedOrientedManifold)
  have hg : 0 < g := ha.genus_pos he' hs
  obtain ⟨m, hm, ho⟩ := he'.exists_isAdapted_isOuterMarking ha hs hg
  obtain ⟨U₁, V₁, m₁, hU, hV⟩ := exists_marking_of_isReciprocalSurgery he' ha hm ho hg hR
  obtain ⟨τ, σ, ψ, hg₁⟩ := id hR
  obtain ⟨Δ, hΔ⟩ := M.exists_isNormalizedAlexanderPolynomialIn K τ hg₁.tube
  have h₁ : 2 * (lam N - lam M) = (ε : ℤ) * secondDerivAtOne Δ :=
    hlam.surgery M N K ε Δ hR hΔ
  rw [secondDerivAtOne_eq_twistDet he' ha hm hg m.isSplittingPair hΔ] at h₁
  have h₂ := m.isSplittingPair.intersectionNumber_twistRight hg ε
  have hsq : ((-1 : ℤ) ^ g) * (-1) ^ g = 1 := by rw [← mul_pow]; norm_num
  constructor
  · intro h
    refine IsCounted.everywhere ((isCounted_iff m₁).2 ?_) m₁.splitting
    rw [hU, hV]
    linear_combination h g U V m + h₁ - (-1 : ℤ) ^ g * h₂ -
      2 * (ε : ℤ) * twistDet m.leftWord m.rightWord * hsq
  · intro h
    refine IsCounted.everywhere ((isCounted_iff m).2 ?_) hs
    have h₃ := h g U₁ V₁ m₁
    rw [hU, hV] at h₃
    linear_combination h₃ - h₁ + (-1 : ℤ) ^ g * h₂ +
      2 * (ε : ℤ) * twistDet m.leftWord m.rightWord * hsq

/-- The sphere is counted. -/
theorem isCountedEverywhere_sphere (hlam : IsCassonInvariant lam) :
    IsCountedEverywhere lam sphere := fun _ _ _ m => by
  have : SimplyConnectedSpace sphere.carrier :=
    show SimplyConnectedSpace SphereThree from simplyConnectedSpace_sphere (by simp)
  rw [m.isSplittingPair.intersectionNumber_eq
      (m.isSplittingPair.hasIntersectionNumber_id_zero m.disjoint_handlebodyImage),
    hlam.sphere sphere ⟨Diffeomorph.refl (𝓡 3) SphereThree ∞⟩]
  simp

/-- Every homology sphere is counted. -/
theorem isCountedEverywhere (hlam : IsCassonInvariant lam) (M : OrientedHomologySphere) :
    IsCountedEverywhere lam M :=
  (eq_sphere_of_thickSurface (F := IsCountedEverywhere lam)
    (fun M N φ hφ => propext
      ⟨fun h => h.map φ.symm hφ.homeomorph_symm (hlam.invariant M N φ hφ).symm,
       fun h => h.map φ hφ (hlam.invariant M N φ hφ)⟩)
    (fun _ _ _ _ _ he hR => propext (isCountedEverywhere_iff_of_surgery hlam he hR)) M).symm ▸
    isCountedEverywhere_sphere hlam

end CassonHeegaard

end Canon

end
