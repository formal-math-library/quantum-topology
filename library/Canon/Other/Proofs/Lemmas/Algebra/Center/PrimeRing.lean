import Canon.Other.Proofs.Algebra.PrimeRing
import Canon.Other.Proofs.Algebra.CenterSpectrum
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The centre of a prime ring

The centre of a prime ring is a domain acting without torsion, and the rank over the centre is
the rank of the ring as a module over its centre.
-/

open TensorProduct

namespace Canon

variable {A : Type*} [Ring A]

/-- The rank over the centre is the rank as a module over the centre. -/
theorem rankOverCenter_eq_rank : rankOverCenter A = Module.rank (Subring.center A) A := by
  rw [rankOverCenter,
    IsLocalization.rank_eq (N := FractionRing (Subring.center A) ⊗[Subring.center A] A)
      (FractionRing (Subring.center A)) (nonZeroDivisors (Subring.center A)) le_rfl,
    IsLocalizedModule.rank_eq (nonZeroDivisors (Subring.center A)) le_rfl
      (TensorProduct.mk (Subring.center A) (FractionRing (Subring.center A)) A 1)]

variable [IsPrimeRing A]

theorem eq_zero_or_eq_zero_of_mem_center {z a : A} (hz : z ∈ Subring.center A)
    (h : z * a = 0) : z = 0 ∨ a = 0 :=
  IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_eq_zero fun r => by
    rw [← Subring.mem_center_iff.1 hz r, mul_assoc, h, mul_zero]

instance : IsDomain (Subring.center A) :=
  have : NoZeroDivisors (Subring.center A) :=
    ⟨fun {x y} h => (eq_zero_or_eq_zero_of_mem_center x.2
        (by simpa using congrArg Subtype.val h)).imp
      Subtype.ext Subtype.ext⟩
  NoZeroDivisors.to_isDomain _

instance : Module.IsTorsionFree (Subring.center A) A :=
  .of_smul_eq_zero fun z a h =>
    (eq_zero_or_eq_zero_of_mem_center z.2 (by simpa [Subring.smul_def] using h)).imp
      Subtype.ext id

end Canon
