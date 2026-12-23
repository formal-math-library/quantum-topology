import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.DualKnotted
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.Symm
import Canon.Other.Proofs.Lemmas.Knot.SmoothIntegerSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SphereValue
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoefficientSlope
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.OrientedTubeRestrict
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ReciprocalSurgeryDehn

/-!
# A surgery pair from a surgery that gives the sphere

A surgery on a knot along a slope other than the meridian that gives the three-sphere has, in the
Seifert-framed coordinates of a smooth model of the knot, the coefficient `1 / n` with `n ≠ 0`,
as the first homology shows. The smooth surgery is then diffeomorphic to the sphere, and the core
of the new solid torus is the dual knot.

## Main results

* `Canon.GordonLuecke.natAbs_eq_one_of_simplyConnected`
* `Canon.GordonLuecke.exists_surgeryPair_of_isDehnSurgery`
* `Canon.GordonLuecke.exists_surgeryPair`: both knots knotted when the core is.
-/

noncomputable section

open Set Topology Function Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

namespace GordonLuecke

/-- Surgery with coefficient `p / q` on a Seifert-framed smooth tube which gives a simply connected
space has `|p| = 1`. -/
theorem natAbs_eq_one_of_simplyConnected {L : Knot} {T : Circle × ℂ → SphereThree}
    (hT : IsSeifertFramedTube (ManifoldOrientation.sphere 3) L.1.sphereImage T) {p q : ℤ}
    {hpq : IsCoprime p q} {N : Type*} [TopologicalSpace N] [T2Space N]
    [LocallyPathConnectedSpace N] [SimplyConnectedSpace N]
    (hN : IsDehnSurgery (closedUnitTube T) (Slope.ofCoprime p q hpq) N) : p.natAbs = 1 := by
  obtain ⟨hS, hK⟩ := hT.isSeifertFramed_restrict
  obtain ⟨hTo, -⟩ := id hT
  have : Nonempty N := PathConnectedSpace.nonempty
  obtain ⟨x⟩ := this
  obtain ⟨e⟩ := IsRationalSurgery.nonempty_abelianization_mulEquiv (K := L) (p := p) hpq
    (N := N) ⟨closedUnitTube T, hTo.isOrientationPreservingTube_restrict, hS, hK,
      by rwa [Slope.ofRat_ite_eq_ofCoprime hpq]⟩ x
  have : Subsingleton (Abelianization (FundamentalGroup N x)) :=
    QuotientGroup.mk_surjective.subsingleton
  have := (e.toEquiv.trans Multiplicative.toAdd).symm.injective.subsingleton
  exact ZMod.subsingleton_iff.1 this

/-- Surgery along a slope other than the meridian of a tube that gives the three-sphere yields a
surgery pair whose knot is ambient isotopic to the core of the tube. -/
theorem exists_surgeryPair_of_isDehnSurgery {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {s : Slope} (hs : s ≠ Slope.meridian) {N : Type} [TopologicalSpace N]
    (hN : IsDehnSurgery τ s N) (e : N ≃ₜ SphereThree) :
    ∃ S : SurgeryPair, AreAmbientIsotopic (tubeCore τ) S.knot.1.sphereImage := by
  obtain ⟨L, T, p, q, hpq, hq, hKL, hT, hN⟩ := hτ.exists_knot_isDehnSurgery hs hN
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : T2Space N := e.isEmbedding.t2Space
  have : LocallyPathConnectedSpace N := e.isOpenEmbedding.locallyPathConnectedSpace
  have : SimplyConnectedSpace N := e.toHomotopyEquiv.simplyConnectedSpace
  have hp := natAbs_eq_one_of_simplyConnected hT hN
  have hn : p * q ≠ 0 := mul_ne_zero (by rintro rfl; simp at hp) hq
  have hslope : Slope.ofCoprime p q hpq = Slope.ofCoprime 1 (p * q) isCoprime_one_left := by
    refine (Slope.ofCoprime_eq_iff _ _).2 ?_
    rcases Int.natAbs_eq p with h | h <;> rw [hp] at h <;> subst h <;> simp
  obtain ⟨N₀, σ, ψ, hg⟩ := OrientedHomologySphere.sphere.exists_isReciprocalGluing
    (τ := T) hT (p * q)
  obtain ⟨_, hN₀⟩ := hg.isDehnSurgery
  rw [hslope] at hN
  obtain ⟨_, hN⟩ := hN
  obtain ⟨F⟩ := IsDehnFilling.nonempty_homeomorph hN₀ hN
  have : ConnectedSpace SphereThree := inferInstance
  have := N₀.isIntegralHomologySphere.connectedSpace
  have : ConnectedSpace OrientedHomologySphere.sphere.toClosedOrientedManifold.carrier :=
    ‹ConnectedSpace SphereThree›
  obtain ⟨e₁, he₁⟩ := OrientedHomologySphere.areOrientedHomeomorphic_sphere
    (nonempty_diffeomorph_of_homeomorph N₀.orientation (ManifoldOrientation.sphere 3) (F.trans e))
  obtain ⟨D₁, hD₁⟩ := exists_diffeomorph_of_homeomorph N₀.orientation
    (ManifoldOrientation.sphere 3) e₁ he₁
  have hg₁ : IsReciprocalGluing (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3)
      L.1.sphereImage (p * q) T (D₁ ∘ σ) (D₁ ∘ ψ) := hg.comp_diffeomorph D₁ hD₁
  have hsm : ∀ {f : Circle × ℂ → SphereThree}, IsOpenEmbedding f →
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f → IsSmoothTube (closedUnitTube f) :=
    fun {f} h h' => ⟨f, h, h'.contMDiff,
      fun p => ((h' p).mfderivToContinuousLinearEquiv (by simp)).injective, fun _ => rfl⟩
  obtain ⟨x, hx⟩ := (hsm hg₁.newTube_isOpenEmbedding
    hg₁.newTube_isLocalDiffeomorph).isSmoothKnot_tubeCore.exists_notMem
  obtain ⟨D₂, hD₂, -, hDx⟩ := exists_diffeomorph_apply_eq_sphereThree x SphereThree.northPole
  have hg₂ := hg₁.comp_diffeomorph D₂ hD₂
  obtain ⟨L', hL', hLC⟩ := (hsm hg₂.newTube_isOpenEmbedding
    hg₂.newTube_isLocalDiffeomorph).isSmoothKnot_tubeCore.exists_link_sphereImage_eq fun hmem => by
      obtain ⟨z, hz⟩ := hmem
      exact hx ⟨z, D₂.injective (hz.trans hDx.symm)⟩
  have hK : coreCircle T = L.1.sphereImage := hT.elim fun h _ => h.range_core
  exact ⟨{
    knot := L
    dual := ⟨L', hL'⟩
    framing := p * q
    framing_ne_zero := hn
    tube := T
    dualTube := D₂ ∘ D₁ ∘ σ
    seifert := hT
    dual_seifert := by rw [hLC]; exact hg₂.isSeifertFramedTube_newTube
    map := D₂ ∘ D₁ ∘ ψ
    contMDiffOn_map := hK ▸ hg₂.contMDiffOn
    injOn_map := hK ▸ hg₂.injOn
    image_map := hK ▸ hg₂.image_compl
    orientation_map := hK ▸ hg₂.orientation
    map_tube := hg₂.gluing }, hKL⟩

/-- Surgery along a slope other than the meridian of a tube about a non-trivial knot that gives the
three-sphere yields a surgery pair of two non-trivial knots, the first ambient isotopic to it. -/
theorem exists_surgeryPair {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {s : Slope} (hs : s ≠ Slope.meridian) {N : Type} [TopologicalSpace N]
    (hN : IsDehnSurgery τ s N) (e : N ≃ₜ SphereThree) (hK : ¬ IsUnknotInSphere (tubeCore τ)) :
    ∃ S : SurgeryPair, AreAmbientIsotopic (tubeCore τ) S.knot.1.sphereImage ∧
      ¬ IsUnknotInSphere S.knot.1.sphereImage ∧ ¬ IsUnknotInSphere S.dual.1.sphereImage := by
  obtain ⟨S, hS⟩ := exists_surgeryPair_of_isDehnSurgery hτ hs hN e
  have h : ¬ IsUnknotInSphere S.knot.1.sphereImage := fun hu =>
    hK (AreAmbientIsotopic.trans hu (AreAmbientIsotopic.symm hS))
  exact ⟨S, hS, h, S.not_isUnknotInSphere_dual h⟩

end GordonLuecke

end Canon

end
