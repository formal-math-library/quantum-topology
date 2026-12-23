/-
The invariant of 3-manifolds of a Kirby colour.
-/
import Canon.Bridge.Proofs.LMO.Geometry
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Links3.Proofs.WRT.HandleSlideColour
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie
import Canon.Published3.WRT.KirbyColourInvariant

/-!
# The invariant of 3-manifolds of a Kirby colour

Some proofs take the invariant of a Kirby colour of a simple Lie algebra from framed links of space
and colours with complex coefficients.  The official links are in the sphere, and the coefficients
of the colours are Laurent polynomials.  The numbers of links and the invariants of manifolds agree
when the coefficients of the one colour are the values at `ζ` of those of the other.

## Main results

* `Published3.Links.KirbyColourInvariant.isKirbyColourValue_iff`: the numbers of framed links.
* `Published3.Links.KirbyColourInvariant.isKirbyColourInvariant_iff`: the invariants.
-/

open scoped Manifold ContDiff
open Metric QuantumGroup
open Canon (SpatialFramedLink)
open Canon.ClosedOrientedManifold (IsPresentedBy)
open Published3.WRT.Lie (IsColour IsColouredValue)
open Published3.Links.HandleSlides Published3.Links.HandleSlideColour

namespace Published3.Links.KirbyColourInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ}
  {Ω : (I → ℤ) → RatFunc ℂ} {Γ : Canon.CartanDatum.Colour I ℂ}

/-- The values of the unknots with the framings `1` and `-1`. -/
theorem isColouredValue_unknot_iff (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) (ε : ℤˣ) (x : ℂ) :
    IsColouredValue C (ζ : ℂ) ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩ (fun _ => Ω) x ↔
      C.toOther.IsColourValue ζ (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
        (fun _ : Unit => Γ) x := by
  have hD := C.isFiniteType_toOther hC.1
  obtain ⟨F, a, hF, hβ⟩ := exists_isModel_unknot ε
  rw [isColouredValue_iff_of_isModel hC hΩ hΓ hF]
  refine ⟨fun h => ?_, fun h =>
    ⟨hD, _, _, _, hβ, h.rename hD ((Equiv.ofUnique Unit (Fin 1)).trans a)⟩⟩
  obtain ⟨y, hy⟩ := Canon.CartanDatum.exists_isColourValue hD ζ (fun _ => Γ) hβ
  rw [h.unique ⟨hD, _, _, _, hβ, hy⟩]
  exact hy.rename hD (a.symm.trans (Equiv.ofUnique (Fin 1) Unit))

/-- **The numbers of framed links.**  Let the framed link `F` of space represent the framed link `L`
of the sphere.  The official number of `L` is that of `F`, and it only exists for Kirby colours. -/
theorem isKirbyColourValue_iff (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {F : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents} (h : IsModel L F a) (x : ℂ) :
    WRT.Lie.IsKirbyColourValue C (ζ : ℂ) Ω L x ↔
      C.toOther.IsKirbyColour ζ Γ ∧ F.IsKirbyColourValue C.toOther ζ Γ x := by
  have hp := h.isotopicB.posInertia_linkingMatrix_eq.symm.trans
    (Knot.IntFramedLink.posInertia_eq_sigmaPos rfl fun _ => rfl)
  have hn := h.isotopicB.negInertia_linkingMatrix_eq.symm.trans
    (Knot.IntFramedLink.negInertia_eq_sigmaNeg rfl fun _ => rfl)
  have hK := isKirbyColour_iff hC hΩ hΓ
  have hL := isColouredValue_iff_of_isModel hC hΩ hΓ h
  have hU := isColouredValue_unknot_iff hC hΩ hΓ
  rw [WRT.Lie.IsKirbyColourValue, SpatialFramedLink.IsKirbyColourValue, hp, hn, ← hK]
  refine and_congr_right fun hΓK => ?_
  constructor
  · rintro ⟨y, p, q, hy, hp, hq, rfl⟩
    have hu (ε : ℤˣ) : IsColouredValue C (ζ : ℂ) ⟨Knot.unknot.toSphere, fun _ : Fin 1 => (ε : ℤ)⟩
        (fun _ => Ω) (if ε = 1 then p else q) := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact hp
      · exact hq
    exact ⟨y, fun ε => if ε = 1 then p else q, (hL y).1 hy,
      fun ε => ⟨fun h0 => (hK.1 hΓK).2 ε (h0 ▸ hu ε), (hU ε _).1 (hu ε)⟩, rfl⟩
  · rintro ⟨y, u, hy, hu, rfl⟩
    exact ⟨y, u 1, u (-1), (hL y).2 hy, (hU 1 _).2 (hu 1).2, (hU (-1) _).2 (hu (-1)).2, rfl⟩

/-- **The invariants of 3-manifolds.**  The invariant of the colour `Γ` is the official invariant of
a colour `Ω` whose coefficients have the values `Γ` at `ζ`. -/
theorem isKirbyColourInvariant_iff (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ)))
    (M : BordismB.ClosedOrientedManifold 3) (x : ℂ) :
    M.toOther.IsKirbyColourInvariant C.toOther ζ Γ x ↔
      WRT.Lie.IsKirbyColourInvariant C (ζ : ℂ) Ω M.carrier M.orientation x := by
  have hM : M.orientation.Diffeomorphic (Manifold.Orientation.ofOther M.toOther.orientation) :=
    ⟨Diffeomorph.refl _ _ _, M.orientation.preserves_diffeomorph_refl⟩
  constructor
  · rintro ⟨hK, F, hF, hx⟩
    have : ConnectedSpace M.toOther.carrier := IsPresentedBy.connectedSpace hF
    exact ⟨_, _, IsPresentedBy.isSurgery hF hM rfl fun _ => rfl,
      (isKirbyColourValue_iff hC hΩ hΓ (isModel_ofPeriodOne F (Equiv.refl _)) x).2 ⟨hK, hx⟩⟩
  · rintro ⟨m, L, hL, hx⟩
    obtain ⟨F, a, hF⟩ := exists_isModel L
    obtain ⟨hK, hx⟩ := (isKirbyColourValue_iff hC hΩ hΓ hF x).1 hx
    exact ⟨hK, F, hL.isPresentedBy_other hM hF.isotopicB rfl fun _ => rfl, hx⟩

end Published3.Links.KirbyColourInvariant
