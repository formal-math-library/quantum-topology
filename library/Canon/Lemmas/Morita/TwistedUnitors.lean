/-
The canonical isomorphism from a Morita context transferred along the identity, twisted by a
unit of the ground ring.
-/
import Canon.Lemmas.Morita.Involution
import Canon.Lemmas.Morita.StellarLaws

/-!
# The canonical isomorphism `(1_A)_*s ≅ s` twisted by a scalar

For a unit `u` of the ground ring, the canonical isomorphism `(1_A)_*s ≅ s` followed by the
automorphism `(u, u⁻¹)` of `s` respects every morphism `s ⟶ s̄`
(`Morita.Context.transferRefl_smulIso_comp_conj`).
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The canonical isomorphism `(1_A)_*s ≅ s` followed by the automorphism `(u, u⁻¹)` of `s`
respects every morphism `σ : s ⟶ s̄`, as the canonical isomorphism does. -/
theorem transferRefl_smulIso_comp_conj (u : kˣ) {s : Context A A.op} (σ : s ⟶ s.conj) :
    (transferRefl s ≪≫ smulIso u s).hom ≫ σ =
      (transferMap (refl A) σ ≫ (transferConj (refl A) s).hom) ≫
        conjMap (transferRefl s ≪≫ smulIso u s).hom := by
  rw [Iso.trans_hom, Category.assoc, smulIso_hom_comp, ← Category.assoc, transferRefl_comp_conj,
    Category.assoc, conjMap_comp, conjMap_smulIso_hom]

end Context

end Morita
