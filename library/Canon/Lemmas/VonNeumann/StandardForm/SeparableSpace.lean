import Canon.Lemmas.VonNeumann.NormalHom.SeparableOrbit
import Canon.Lemmas.VonNeumann.SpatialTensor.StandardForm

/-!
# Standard spaces of separably acting algebras

On a separable space a von Neumann algebra has in each standard form a cyclic separating vector,
and the orbit of a vector under a normal representation is separable. So every standard space is
separable.

## Main results

* `VonNeumannAlgebra.StandardForm.separableSpace`: the standard space is separable.
-/

universe u

open TopologicalSpace TomitaTakesaki

noncomputable section

namespace VonNeumannAlgebra.StandardForm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- The standard space of an algebra on a separable space is separable. -/
theorem separableSpace [SeparableSpace H] (S : StandardForm M) : SeparableSpace S.space := by
  obtain ⟨ξ, -, hξ⟩ := S.exists_isCyclicSeparating
  have h : IsSeparable (Set.range fun x => S.rep x ξ) :=
    IsNormalMap.isSeparable_range_apply S.rep.toAlgHom.toLinearMap S.rep_normal ξ
  refine isSeparable_univ_iff.1 (IsSeparable.mono h.closure fun v _ => ?_)
  refine closure_mono ?_ (hξ.dense v)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
  exact ⟨x, rfl⟩

end VonNeumannAlgebra.StandardForm
