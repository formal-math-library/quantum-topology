/-
Property F into the simple objects for the Verlinde categories of quantum `sl₂`: the braid group
images on the morphism spaces out of the tensor powers.
-/
import Canon.Lemmas.PropertyF.Into
import Canon.Lemmas.QuantumSl2.TiltingPropertyF
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq

/-!
# Property F on the morphism spaces out of the tensor powers, for the Verlinde categories

In a semisimple category the braid group images on the morphism spaces `Hom(X^{⊗m}, a)` to the
simple objects are finite exactly when those on `Hom(a, X^{⊗m})` are, so for `C(sl₂, q, ℓ)`
property F into the simple objects joins the list of equivalent properties: it holds exactly for
`ℓ ∈ {2, 3, 4, 6}`.
-/

namespace QuantumSl2.VerlindeCat

open CategoryTheory

variable {ℓ : ℕ} {s : ℂˣ}

/-- For `q ^ 2 = s ^ 4` a primitive root of unity of order `ℓ ≥ 2`, the Verlinde category has
property F into the simple objects exactly when it has property F. -/
theorem hasPropertyFInto_iff (hℓ : 2 ≤ ℓ) (h4 : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    PropertyF.HasPropertyFInto ℂ (VerlindeCat s) ↔ PropertyF.HasPropertyF ℂ (VerlindeCat s) :=
  have := isFusion hℓ h4
  PropertyF.hasPropertyFInto_iff_hasPropertyF ℂ

/-- For `q ^ 2 = s ^ 4` a primitive root of unity of order `ℓ ≥ 2`, the Verlinde category has
finite braid group images, equivalently property F, equivalently property F into the simple
objects, exactly for `ℓ ∈ {2, 3, 4, 6}`, and it is weakly integral for exactly these `ℓ`. -/
theorem tfae_propertyFInto (hℓ : 2 ≤ ℓ) (h4 : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    List.TFAE [PropertyF.HasFiniteBraidGroupImages (VerlindeCat s),
      PropertyF.HasPropertyF ℂ (VerlindeCat s),
      PropertyF.HasPropertyFInto ℂ (VerlindeCat s),
      ℓ ∈ ({2, 3, 4, 6} : Set ℕ),
      TensorCat.IsWeaklyIntegral ℂ (VerlindeCat s)] := by
  have h := tfae_propertyF hℓ h4
  tfae_have 1 ↔ 2 := h.out 0 1
  tfae_have 3 ↔ 2 := hasPropertyFInto_iff hℓ h4
  tfae_have 2 ↔ 4 := h.out 1 2
  tfae_have 4 ↔ 5 := h.out 2 3
  tfae_finish

end QuantumSl2.VerlindeCat
