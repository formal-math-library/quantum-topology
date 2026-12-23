import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Published3.PDG.HomComplex

/-!
# The differential on the maps between two p-DG modules

The cone of a morphism of p-DG modules is computed with the commutator `h ↦ ∂ ∘ h - h ∘ ∂` of a
module map with the differentials, `PDG.Mod.commA`, and with that of the underlying linear map,
`PDG.Mod.commD`.  They are the differential of the p-complex `Published3.PDG.homComplex`.
-/

namespace Published3.Links.HomComplex

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : PDG.Alg k p δ}
  (M N : PDG.Mod A) (f : (Published3.PDG.homComplex M N).carrier)

/-- **Differential on module maps.** The commutator of a module map with the differentials is its
image under the differential of the p-complex of these maps. -/
theorem commA_eq : PDG.Mod.commA f.1 = ((Published3.PDG.homComplex M N).d f).1 :=
  rfl

/-- **Differential on linear maps.** The commutator of the linear map under a module map with the
differentials is the linear map under the differential of the module map. -/
theorem commD_eq : PDG.Mod.commD (f.1.restrictScalars k) =
    ((Published3.PDG.homComplex M N).d f).1.restrictScalars k :=
  rfl

end Published3.Links.HomComplex
