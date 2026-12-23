/-
Isotopic webs have drawings that a homeomorphism carries onto each other.
-/
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy

/-!
# Drawings of isotopic webs

## Main results

* `Skein.PlanarWebSignature.Isotopic.exists_homeomorph`: isotopic webs have drawings that are
  carried onto each other.
-/

open Set

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- Isotopic webs are drawn the same way: a homeomorphism of the plane that does not move the points
above carries the drawings onto each other. -/
theorem Isotopic.exists_homeomorph {t : List S.Colour} {d d' : S.Web [] t} (h : Isotopic d d') :
    ∃ φ : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → φ z = z) ∧ φ '' drawing d.1 = drawing d'.1 :=
  h.exists_carriesLabels.imp fun _ hψ => ⟨hψ.fix, hψ.image_drawing⟩

end Skein.PlanarWebSignature
