import Canon.AlgebraicGeometry.AbelianVariety.GroupVariety
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace NT.Witnesses.AlgebraicGeometry.AbelianVariety.GroupVariety

variable (k : Type u) [Field k]

/-- The coordinate ring `k[ℤ] = k[t, t⁻¹]` of `𝔾_m`, the group algebra of `ℤ`. -/
abbrev gmRing : Type u := MonoidAlgebra k (Multiplicative ℤ)

/-- The multiplicative group `𝔾_m = Spec k[t, t⁻¹]` as a `k`-scheme. -/
abbrev gm : Over (Spec (.of k)) := (Spec (.of (gmRing k))).asOver (Spec (.of k))

/-- `𝔾_m` is geometrically reduced over `k`: `k[ℤ] ⊗_k K ≅ K[ℤ]` is a domain. -/
instance geometricallyReduced_gm : GeometricallyReduced (gm k).hom := by
  change GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k (gmRing k))))
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : gmRing k ⊗[k] K ≃ₐ[k] MonoidAlgebra K (Multiplicative ℤ) :=
    (Algebra.TensorProduct.comm k _ _).trans
      ((MonoidAlgebra.scalarTensorEquiv k K).restrictScalars k)
  have : _root_.IsReduced (gmRing k ⊗[k] K) := isReduced_of_injective e e.injective
  exact ObjectProperty.prop_of_iso _ (pullbackSpecIso k _ K).symm inferInstance

instance locallyOfFiniteType_gm : LocallyOfFiniteType (gm k).hom :=
  inferInstanceAs (LocallyOfFiniteType (Spec (.of (gmRing k)) ↘ Spec (.of k)))

instance quasiCompact_gm : QuasiCompact (gm k).hom := by
  change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (gmRing k))))
  infer_instance

instance isSeparated_gm : IsSeparated (gm k).hom := by
  change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k (gmRing k))))
  infer_instance

/-- `𝔾_m = Spec k[t, t⁻¹]` over any field `k` is a group variety. -/
theorem isGroupVariety_gm : IsGroupVariety (gm k) where
  toIsAlgebraicVariety := { }

/-- The multiplicative group `𝔾_m = Spec ℚ[t, t⁻¹]` over `ℚ` is a group variety (of dimension
one; Milne, Abelian varieties, §1, p. 7). -/
theorem isGroupVariety_gm_rat : IsGroupVariety (gm ℚ) :=
  isGroupVariety_gm ℚ

end NT.Witnesses.AlgebraicGeometry.AbelianVariety.GroupVariety

