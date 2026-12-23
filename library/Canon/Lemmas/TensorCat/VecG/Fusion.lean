/-
Graded vector spaces in the matrix model: the fusion category structure.
-/
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# `Vec_G^ω` is a fusion category

For a finite group `G`, a field `k` and a 3-cocycle `ω`, the category `TensorCat.VecG k ω`
is a fusion category over `k`: its simple objects are the one-dimensional objects
`single k ω g`, every object is a finite direct sum of them, it is rigid, and the
endomorphisms of the unit object are the scalars.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For a finite group `G` and a field `k`, the category `Vec_G^ω` is a fusion category. -/
instance isFusion [Finite G] : IsFusion k (VecG k ω) :=
  SemisimpleAbelian.isFusion_of_family k (single k ω)
    (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf)
    (fun _ _ => finite_hom _ _) exists_bicone_single ⟨inferInstance⟩ inferInstance
    inferInstance unit_end

end VecG

end TensorCat
