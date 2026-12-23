import Canon.Bordism.Basic
import Canon.Bridge.Proofs.Kirby.Assembly
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Lyubashenko.SphereLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Framed links of space that present links of the sphere, in period one

A framed link of `ℝ × ℝ × ℝ` that presents an integer-framed link of the 3-sphere is, read in
Euclidean space and with period one, a framed link whose integer-framed link in the sphere is
isotopic to it; so the inertia of the linking matrices agree, and links with homeomorphic
surgeries give Kirby equivalent framed links.

## Main definitions

* `Knot.FramedLink.mapLinear`: a framed link read through a linear equivalence.

## Main results

* `Knot.FramedLink.PresentsSphereLink.exists_isotopicB`
* `Knot.IntFramedLink.exists_presentsSphereLink`
* `Lyubashenko.isKirbyEquivalent_of_homeomorphPreserves`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric TangleB

namespace Knot.FramedLink

variable {n : ℕ}

/-- A framed link read through a linear equivalence of the ambient spaces. -/
def mapLinear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (K : FramedLink F n) (e : F ≃L[ℝ] G) : FramedLink G n :=
  withFraming (K.toLink.map e e.contDiff.contMDiff e.injective fun x => by
      rw [mfderiv_eq_fderiv, e.fderiv]
      exact e.injective)
    (fun i t => e (K.framing i t)) (fun i => e.contDiff.comp (K.contDiff_framing i))
    (fun i t => congrArg e (K.periodic_framing i t)) fun i t c hc => by
      have h : HasDerivAt (fun s => e (K.toFun i s)) (e (deriv (K.toFun i) t)) t :=
        e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          ((K.toLink.contDiff i).differentiable (by simp) t).hasDerivAt
      refine K.not_tangent i t c (e.injective ?_)
      rw [map_smul, ← h.deriv]
      exact hc

/-- The framing number of a component is the framing number of the framed knot that it is. -/
theorem framingNumber_component (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    (K.component i).toPeriodOneFramed.framingNumber (0 : Fin 1) =
      K.toPeriodOneFramed.framingNumber i := by
  rfl

/-- **A presenting link of space, read in period one, gives the presented link of the sphere.** -/
theorem PresentsSphereLink.exists_isotopicB {K : FramedLink (ℝ × ℝ × ℝ) n}
    {L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.PresentsSphereLink L) :
    L.IsotopicB (IntFramedLink.ofPeriodOne (K.mapLinear tripleOfEuclid.symm).toPeriodOneFramed
      (Equiv.refl (Fin n))).toSphere := by
  obtain ⟨K', f, h1, h2, h3, h4⟩ := h
  have e : ∀ q : ℝ × ℝ × ℝ, tripleOfEuclid.symm q = !₂[q.1, q.2.1, q.2.2] := fun q =>
    tripleOfEuclid.injective (by rw [ContinuousLinearEquiv.apply_symm_apply, tripleOfEuclid_vec])
  have hK : K' = K.mapLinear tripleOfEuclid.symm :=
    ext' (fun i t => (h1 i t).trans (e _).symm) fun i t => (h2 i t).trans (e _).symm
  subst hK
  have hf : f = fun i => (K.mapLinear tripleOfEuclid.symm).toPeriodOneFramed.framingNumber i :=
    funext fun i => ((isSelfLinkingNumber_iff_framingNumber _).1 (h3 i)).symm.trans
      (framingNumber_component _ i)
  subst hf
  rw [IntFramedLink.ofPeriodOne_toPeriodOneFramed]
  exact h4.symm

end Knot.FramedLink

namespace Knot.IntFramedLink

variable {n : ℕ}

/-- **Every integer-framed link of the sphere is presented by a framed link of space.** -/
theorem exists_presentsSphereLink
    (L : IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ K : FramedLink (ℝ × ℝ × ℝ) n, K.PresentsSphereLink L := by
  obtain ⟨F, e, h⟩ := L.exists_isotopicB_ofPeriodOne
  let K' := FramedLink.ofPeriodOneFramed F e
  have hc : ∀ i : Fin n, K'.toPeriodOneFramed.framingNumber i = F.framingNumber (e i) :=
    fun i => by
    have hs : ∀ t : ℝ, (2 * Real.pi)⁻¹ * (2 * Real.pi * t) = t := fun t =>
      inv_mul_cancel_left₀ (by positivity) t
    have h1 : K'.toPeriodOneFramed.curve i = F.curve (e i) :=
      funext fun t => show F.curve (e i) _ = _ by rw [hs]
    have h2 : K'.toPeriodOneFramed.pushOff i = F.pushOff (e i) := funext₂ fun ε t =>
      show F.curve (e i) _ + ε • F.framing (e i) _ = _ by rw [hs]; rfl
    show round (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε =>
      Canon.gaussLinkingIntegral (K'.toPeriodOneFramed.curve i)
        (K'.toPeriodOneFramed.pushOff i ε)) = _
    rw [h1, h2]
    rfl
  refine ⟨K'.mapLinear tripleOfEuclid, K', fun i => F.framingNumber (e i),
    fun i t => ?_, fun i t => ?_, fun i => ?_, h.symm⟩
  · refine tripleOfEuclid.injective ?_
    rw [tripleOfEuclid_vec]
    rfl
  · refine tripleOfEuclid.injective ?_
    rw [tripleOfEuclid_vec]
    rfl
  · exact (FramedLink.isSelfLinkingNumber_iff_framingNumber _).2
      ((FramedLink.framingNumber_component _ i).trans (hc i))

end Knot.IntFramedLink

namespace Lyubashenko

/-- Links whose surgeries are homeomorphic with the orientation give Kirby equivalent framed
links of period one. -/
theorem isKirbyEquivalent_of_homeomorphPreserves {n n' : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {M M' : BordismB.ClosedOrientedManifold 3} {F F' : Canon.SpatialFramedLink}
    (hM : Kirby.IsSurgery L M.carrier M.orientation)
    (hM' : Kirby.IsSurgery L' M'.carrier M'.orientation)
    (hF : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere)
    (hF' : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne F' (Equiv.refl _)).toSphere)
    (h : M.carrier ≃ₜ M'.carrier) (hh : M.orientation.HomeomorphPreserves M'.orientation h) :
    F.IsKirbyEquivalent F' := by
  obtain ⟨e, -⟩ := id hF
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨e', -⟩ := id hF'
  obtain ⟨N', hN'⟩ := F'.exists_isSurgeryPresentation
  exact (hN.areOrientedHomeomorphic_iff_isKirbyEquivalent hN').1
    ((hM.areOrientedHomeomorphic_of_isSurgeryPresentation hN
        (hF.trans ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere _ e.symm).1
          F.isIsotopicUnoriented_refl))).symm.trans
      (Canon.AreOrientedHomeomorphic.trans
        ⟨h, (M.orientation.homeomorphPreserves_toOther_iff _ h).2 hh⟩
        (hM'.areOrientedHomeomorphic_of_isSurgeryPresentation hN'
          (hF'.trans ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere _ e'.symm).1
            F'.isIsotopicUnoriented_refl)))))

end Lyubashenko
