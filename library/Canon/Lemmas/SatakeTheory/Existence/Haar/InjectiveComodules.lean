import Canon.Lemmas.AffineGroup.Cohomological.EquivariantModule
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.InvariantTheory.Comodule.Construction

/-!
# Comodules of a reductive group are injective

A normalised integral on a commutative Hopf algebra, read through the antipode, is a total integral
of the ground field with the trivial coaction.  So every comodule is injective, in particular those
of a connected reductive group in characteristic zero.

## Main results

* `SatakeTheory.isTotalIntegral_comp_antipode`: the total integral.
* `SatakeTheory.injective_comod`: comodules of a reductive group are injective.
-/

universe u

open Coalgebra TensorProduct CategoryTheory HopfAlgebra

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A normalised integral, read through the antipode, is a total integral of the ground field. -/
theorem isTotalIntegral_comp_antipode {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ) :
    (RightComodule.trivialAlgebra k H k).IsTotalIntegral (μ ∘ₗ antipode k) := by
  refine ⟨LinearMap.ext fun h => (TensorProduct.lid k H).injective ?_, by simp [hμ.map_one]⟩
  have key := congrArg (antipode k) (hμ.contract (antipode k h))
  rw [Hopf.comul_antipode] at key
  change TensorProduct.lid k H ((μ ∘ₗ antipode k).rTensor H (comul h)) =
    TensorProduct.lid k H (μ (antipode k h) ⊗ₜ 1)
  rw [TensorProduct.lid_tmul]
  refine .trans ?_ (key.trans (by simp))
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [RightComodule.antipode_antipode_of_commRing]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **Comodules of a connected reductive group in characteristic zero are injective.** -/
theorem injective_comod [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (M : Comod.{u, u, u} k H) :
    Injective M := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  refine RightComodule.EquivariantModule.injective (P := RightComodule.trivialAlgebra k H k)
    ⟨M, fun a m => ?_⟩ (isTotalIntegral_comp_antipode hμ)
  rw [map_smul, RightComodule.trivialAlgebra_coact]
  induction M.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul x h => simp [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

end SatakeTheory
