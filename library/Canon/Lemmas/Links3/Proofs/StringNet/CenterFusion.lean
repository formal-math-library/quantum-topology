import Canon.Lemmas.StringNet.BulkFusion.CenterFusion
import Canon.Published3.StringNet.CenterFusion

/-!
# The fusion of the excitations of the Drinfeld centre

The excitations `StringNet.BulkFusion.centerExcitation Z k` and `Published3.centerExcitation k Z` of
an object `Z` of the Drinfeld centre are the same by definition.  So are the structures that exhibit
the excitation of a tensor product as a fusion, and the isomorphisms of the excitation of the unit
object with the vacuum.

## Main results

* `Published3.Links.centerFusion_eq`: the fusions are equal.
* `Published3.Links.centerUnitIso_eq`: the isomorphisms with the vacuum are equal.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (k : Type w) [Field k]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The two structures that exhibit the excitation of `F ⊗ G` as the fusion of the excitations of
`F` and `G` are equal. -/
theorem centerFusion_eq (F G : DrinfeldCenter C) :
    StringNet.BulkFusion.centerFusion k F G = centerFusion k F G :=
  rfl

variable (C) in
/-- The two isomorphisms of the excitation of the unit object with the vacuum are equal. -/
theorem centerUnitIso_eq : StringNet.BulkFusion.centerUnitIso C k = centerUnitIso k :=
  rfl

end Published3.Links
