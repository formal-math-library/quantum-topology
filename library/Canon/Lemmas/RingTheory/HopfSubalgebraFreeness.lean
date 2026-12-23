import Canon.Lemmas.RingTheory.ComoduleFreeness
import Canon.Lemmas.RingTheory.HopfSubalgebraCoaction
import Canon.RingTheory.HopfAlgebra.HopfSubalgebra
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Freeness over a Hopf subalgebra

* `HopfAlgebra.IsHopfSubalgebra.module_free`: a finite-dimensional Hopf algebra is a free left
  module over a Hopf subalgebra, by Skryabin's rank argument for its comultiplication.
* `HopfAlgebra.IsHopfSubalgebra.finrank_dvd_finrank`: so the dimension of the Hopf subalgebra
  divides that of the algebra.
-/

open scoped TensorProduct

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A finite-dimensional Hopf algebra is a free left module over each Hopf subalgebra. -/
theorem IsHopfSubalgebra.module_free {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.Free K H := by
  obtain ⟨r, hr⟩ := exists_leftCoaction K hK.comul_mem
  exact SemilinearCoaction.free r ((TensorProduct.comm k H H).toLinearMap ∘ₗ Coalgebra.comul)
    (leftCoaction_semilinear K r hr) (leftCoaction_span K)
    (fun P _ hP a ha =>
      leftCoaction_mkQ_injective K hK.comul_mem hK.antipode_mem r hr P hP a ha)
    ((Bialgebra.counitAlgHom k H).comp K.val)

/-- The dimension of a Hopf subalgebra divides that of the algebra: freeness and the tower law. -/
theorem IsHopfSubalgebra.finrank_dvd_finrank {K : Subalgebra k H} (hK : IsHopfSubalgebra K) :
    Module.finrank k K ∣ Module.finrank k H := by
  have := hK.module_free
  have : Nontrivial K :=
    ((Bialgebra.counitAlgHom k H).comp K.val).toRingHom.domain_nontrivial
  have : IsNoetherianRing K := isNoetherian_of_tower k inferInstance
  exact ⟨_, (Module.finrank_mul_finrank k K H).symm⟩

end HopfAlgebra
