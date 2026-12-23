/-
Handle slide colours and Kirby colours of a simple Lie algebra.
-/
import Canon.Lemmas.Links3.Proofs.WRT.ColouredValue
import Canon.Lemmas.Links3.Proofs.WRT.HandleSlides
import Canon.Other.Proofs.QuantumInvariant.WRT.StrongKirbyColour

/-!
# Handle slide colours and Kirby colours

Some proofs take the colours of a simple Lie algebra with complex coefficients and the values of
links of space; the official colours have coefficients in `ℂ[v, v⁻¹]`, and their links are in the
sphere.  A colour whose coefficients are the values at `ζ` of those of an official colour is a
handle slide colour or a Kirby colour at `ζ` exactly when the official colour is one.

## Main results

* `Published3.Links.HandleSlideColour.isHandleSlideColour_iff`: the handle slide colours agree.
* `Published3.Links.HandleSlideColour.isKirbyColour_iff`: the Kirby colours agree.
-/

open scoped Manifold ContDiff
open Metric QuantumGroup
open Canon (SpatialFramedLink)
open Published3.WRT.Lie (IsColour IsColouredValue)
open Published3.Links.HandleSlides

namespace Published3.Links.HandleSlideColour

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ}
  {Ω : (I → ℤ) → RatFunc ℂ} {Γ : Canon.CartanDatum.Colour I ℂ}

/-- The value of a link of the sphere whose components all carry one colour is the value of a link
of space that represents it. -/
theorem isColouredValue_iff_of_isModel (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {F : SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents} (h : IsModel L F a) (x : ℂ) :
    IsColouredValue C (ζ : ℂ) L (fun _ => Ω) x ↔
      C.toOther.IsLinkColourValue ζ F (fun _ => Γ) x :=
  Iff.trans ⟨isColouredValue_of_isotopicB h.1 h.2,
      isColouredValue_of_isotopicB h.1.symm fun k => (h.2 k).symm⟩
    (ColouredValue.isLinkColourValue_iff hC.1 hC.2.2 ζ a (fun _ => hΩ) (fun _ => hΓ) x).symm

/-- **Handle slide colours.**  A colour is a handle slide colour at `ζ` exactly when an official
colour is one whose coefficients have its coefficients as their values at `ζ`. -/
theorem isHandleSlideColour_iff (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) :
    C.toOther.IsHandleSlideColour ζ Γ ↔ WRT.Lie.IsHandleSlideColour C (ζ : ℂ) Ω := by
  have hD := C.isFiniteType_toOther hC.1
  have hfin : IsOfFinOrder ζ ↔ IsOfFinOrder (ζ : ℂ) := Units.isOfFinOrder_val.symm
  refine Iff.trans (and_congr_right fun _ => slides_iff
    (fun F x => C.toOther.IsLinkColourValue ζ F (fun _ => Γ) x)
    (fun F => Canon.CartanDatum.exists_isLinkColourValue hD ζ F _)
    fun F G x y h hx hy => (hx.of_isIsotopic h).unique hy) ?_
  constructor
  · rintro ⟨⟨-, hζ⟩, h⟩
    refine ⟨hC, hfin.1 hζ, hΩ, fun m n L L' z z' hL hz hz' => ?_⟩
    obtain ⟨F, a, hF⟩ := exists_isModel L
    obtain ⟨G, b, hG⟩ := exists_isModel L'
    exact h m n L L' F G a b z z' hF hG hL ((isColouredValue_iff_of_isModel hC hΩ hΓ hF z).1 hz)
      ((isColouredValue_iff_of_isModel hC hΩ hΓ hG z').1 hz')
  · rintro ⟨-, hζ, -, h⟩
    exact ⟨⟨hD, hfin.2 hζ⟩, fun m n L L' F G a b x y hF hG hL hx hy => h m n L L' x y hL
      ((isColouredValue_iff_of_isModel hC hΩ hΓ hF x).2 hx)
      ((isColouredValue_iff_of_isModel hC hΩ hΓ hG y).2 hy)⟩

/-- **Kirby colours.**  A colour is a Kirby colour at `ζ` exactly when an official colour is one
whose coefficients have its coefficients as their values at `ζ`. -/
theorem isKirbyColour_iff (hC : C.IsSimple) (hΩ : IsColour C Ω)
    (hΓ : ∀ g, Γ g = RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω fun i => (g i : ℤ))) :
    C.toOther.IsKirbyColour ζ Γ ↔ WRT.Lie.IsKirbyColour C (ζ : ℂ) Ω := by
  have hD := C.isFiniteType_toOther hC.1
  refine and_congr (isHandleSlideColour_iff hC hΩ hΓ) (forall_congr' fun ε => ?_)
  obtain ⟨F, a, hF, hβ⟩ := exists_isModel_unknot ε
  rw [isColouredValue_iff_of_isModel hC hΩ hΓ hF]
  constructor
  · rintro ⟨x, hx0, hx⟩ h0
    have hx' : C.toOther.IsLinkColourValue ζ F (fun _ => Γ) x :=
      ⟨hD, _, _, _, hβ, hx.rename hD ((Equiv.ofUnique Unit (Fin 1)).trans a)⟩
    exact hx0 (hx'.unique h0)
  · intro h
    obtain ⟨x, hx⟩ := Canon.CartanDatum.exists_isColourValue hD ζ (fun _ => Γ) hβ
    refine ⟨x, fun h0 => h ?_, hx.rename hD (a.symm.trans (Equiv.ofUnique (Fin 1) Unit))⟩
    rw [← h0]
    exact ⟨hD, _, _, _, hβ, hx⟩

end Published3.Links.HandleSlideColour
