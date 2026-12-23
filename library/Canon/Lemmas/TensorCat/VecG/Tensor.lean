/-
Graded vector spaces in the matrix model: the tensor category structure, for every group.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# `Vec_G^ω` is a tensor category

For every group `G`, finite or not, every field `k` and every 3-cocycle `ω`, the category
`TensorCat.VecG k ω` of finite-dimensional graded vector spaces is a tensor category over `k`:
it is locally finite, rigid, and the endomorphisms of the unit object are the scalars.  When
`G` is infinite it has infinitely many classes of simple objects, so it is not a fusion
category.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For every group `G` and every field `k`, the category `Vec_G^ω` is a tensor category. -/
theorem isTensor : IsTensor k (VecG k ω) :=
  { toIsLocallyFinite := SemisimpleAbelian.isLocallyFinite_of_family k (single k ω)
      (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf)
      (fun _ _ => finite_hom _ _) exists_bicone_single
    rigid := ⟨inferInstance⟩
    monoidalPreadditiveB := inferInstance
    monoidalLinear := inferInstance
    unit_end := unit_end }

end VecG

end TensorCat
