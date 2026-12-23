/-
The diagonal Tambara–Yamagami datum of the Klein four-group.
-/
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Published3.TambaraYamagami.KleinDatum

/-!
# The Klein datum and its bicharacter

* `Published3.Links.TambaraYamagami.kleinDatum_eq`: the datum of the bicharacter
  `(-1) ^ (x₁ y₁ + x₂ y₂)` is the case `c = 0` of the bicharacters
  `(-1) ^ (x₁ y₁ + c x₁ y₂ + x₂ y₂)`.
-/

namespace Published3.Links.TambaraYamagami

/-- The datum of the Klein four-group with the diagonal bicharacter is that with the bicharacter
`kleinBicharacter k 0`. -/
theorem kleinDatum_eq (k : Type*) [Field k] [NeZero (2 : k)] :
    Published3.TambaraYamagami.kleinDatum k =
      _root_.TambaraYamagami.kleinDatum (two_ne_zero : (2 : k) ≠ 0) := by
  have h1 : (Published3.TambaraYamagami.kleinDatum k).χ =
      _root_.TambaraYamagami.kleinBicharacter k 0 := by
    refine MonoidHom.ext fun a => MonoidHom.ext fun b => ?_
    rw [_root_.TambaraYamagami.kleinBicharacter_apply, zero_mul, zero_mul, add_zero]
    rfl
  have h2 : (Published3.TambaraYamagami.kleinDatum k).τ = 2⁻¹ := one_div 2
  generalize Published3.TambaraYamagami.kleinDatum k = d at h1 h2
  cases d
  cases h1
  cases h2
  rfl

end Published3.Links.TambaraYamagami
