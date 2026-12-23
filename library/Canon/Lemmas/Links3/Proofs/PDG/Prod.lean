/-
Direct sums of p-DG modules.
-/
import Canon.Lemmas.PDG.Derived.ConeHomotopy
import Canon.Published3.PDG.ProdMaps

/-!
# Direct sums of p-DG modules

The direct sum of two p-DG modules in the proofs (`PDG.Mod.prod`) is the official one
(`Published3.PDG.prod`), with the same projections.

## Main results

* `Published3.Links.PDG.prod_eq`: the direct sums agree.
* `Published3.Links.PDG.prodFst_eq`: their first projections agree.
-/

open CategoryTheory

namespace Published3.Links.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : _root_.PDG.Alg k p δ}

/-- The **direct sums** of two p-DG modules agree. -/
theorem prod_eq (M N : _root_.PDG.Mod A) : _root_.PDG.Mod.prod M N = Published3.PDG.prod M N :=
  rfl

/-- The **first projections** `(m, n) ↦ m` of the direct sum of two p-DG modules agree. -/
theorem prodFst_eq (M N : _root_.PDG.Mod A) :
    _root_.PDG.Mod.prodFst M N = Published3.PDG.prodFst M N :=
  rfl

end Published3.Links.PDG
