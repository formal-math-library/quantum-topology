/-
Graded vector spaces in the matrix model: coequalizers, and the tensor product preserves
colimits.
-/
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Rigid

/-!
# Colimits in `Vec_G^ω`

For a finite group `G` the category `TensorCat.VecG k ω` has coequalizers, being abelian, and
for any group `G` tensoring with a fixed object on either side preserves colimits, being a
left adjoint by rigidity.  These are the hypotheses under which the local modules over a
commutative algebra of `Vec_G^ω` form a braided monoidal category.
-/

universe w w' u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- For a finite group `G` the category `Vec_G^ω` has coequalizers: it is abelian. -/
theorem hasCoequalizers [Finite G] : HasCoequalizers (VecG k ω) := by
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := VecG k ω)
  infer_instance

variable {ω}

/-- Tensoring on the left with an object of `Vec_G^ω` preserves colimits: it is left adjoint
to tensoring with the left dual. -/
theorem preservesColimits_tensorLeft (X : VecG k ω) :
    PreservesColimitsOfSize.{w, w'} (tensorLeft X) :=
  (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits

/-- Tensoring on the right with an object of `Vec_G^ω` preserves colimits: it is left adjoint
to tensoring with the right dual. -/
theorem preservesColimits_tensorRight (X : VecG k ω) :
    PreservesColimitsOfSize.{w, w'} (tensorRight X) :=
  (tensorRightAdjunction X (Xᘁ)).leftAdjoint_preservesColimits

end VecG

end TensorCat
