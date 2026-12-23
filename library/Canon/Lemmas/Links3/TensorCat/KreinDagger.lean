import Canon.Lemmas.TensorCat.KreinSpace
import Canon.TensorCat.Unitary

/-!
# The dagger of finite-dimensional Kreĭn spaces

* `TensorCat.KreinSpace.daggerCategory`: the adjoint for the indefinite forms as a dagger.
-/

namespace TensorCat.KreinSpace

/-- The adjoint for the indefinite forms, as a dagger on finite-dimensional Kreĭn spaces. -/
@[reducible]
noncomputable def daggerCategory : DaggerCategory KreinSpace where
  dagger := kreinAdjoint
  dagger_comp := kreinAdjoint_comp
  dagger_dagger := kreinAdjoint_kreinAdjoint

end TensorCat.KreinSpace
