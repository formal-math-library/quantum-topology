/-
Adjoints of finite semisimple bimodule categories between separable tensor categories.
-/
import Canon.Lemmas.TensorCat.Dual.SemisimpleAdjoint
import Canon.Lemmas.TensorCat.Dual.SemisimpleComposite

/-!
# Semisimple bimodule categories between separable tensor categories have adjoints

* `TensorCat.FinBimodCat.exists_adjunction_of_isSeparable`: a finite semisimple bimodule
  category `M` from `A` to `B`, separable tensor categories, has a right adjoint and a left
  adjoint 1-morphism in the 3-category of finite tensor categories, and the underlying
  categories of both are semisimple.

Both adjoints are the dual of `M` (`TensorCat.FinBimodCat.dualOp`): the left adjunction is the
one of the dual pairing of `M` with its dual, and the right adjunction is that adjunction
turned around, which asks that the composites of `M` with semisimple bimodule categories be
semisimple; they are, because the tensor categories over which they are formed are separable
(`TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable_middle`).
-/

universe w

open CategoryTheory

namespace TensorCat.FinBimodCat

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k}

/-- A finite semisimple bimodule category `M` from `A` to `B`, separable tensor categories,
has a right adjoint and a left adjoint in the 3-category of finite tensor categories, both
with semisimple underlying category. -/
theorem exists_adjunction_of_isSeparable (hA : IsSeparable k A.carrier)
    (hB : IsSeparable k B.carrier) (M : FinBimodCat k A B) [IsSemisimple M.carrier] :
    (∃ (N : FinBimodCat k B A) (_ : Adjunction M N), IsSemisimple N.carrier) ∧
      ∃ (N : FinBimodCat k B A) (_ : Adjunction N M), IsSemisimple N.carrier := by
  have : IsSemisimple A.carrier := hA.2.1.toIsSemisimple
  have : IsSemisimple B.carrier := hB.2.1.toIsSemisimple
  refine ⟨M.exists_adjunction_of_isSemisimple (fun N GF hN ⟨c⟩ => ?_)
    (fun N GF X hN ⟨c⟩ ⟨c'⟩ => ?_) (fun N GF X hN ⟨c⟩ ⟨c'⟩ => ?_), ?_⟩
  · exact c.isSemisimple_of_isSeparable_middle hA
  · have := c.isSemisimple_of_isSeparable_middle hA
    exact c'.isSemisimple_of_isSeparable_middle hB
  · have := c.isSemisimple_of_isSeparable_middle hA
    exact c'.isSemisimple_of_isSeparable_middle hB
  · obtain ⟨adj⟩ := M.dualOpDualPairing.nonempty_adjunction
    exact ⟨M.dualOp, adj, M.isSemisimple_dualOp⟩

end TensorCat.FinBimodCat
