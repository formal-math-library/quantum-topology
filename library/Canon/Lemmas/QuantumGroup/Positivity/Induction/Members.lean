/-
Lefschetz algebras on the rings of configurations.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Ring
import Canon.Lemmas.QuantumGroup.Positivity.Induction.Signature

/-!
# Models of the rings of configurations

* `HodgeRiemann.Configuration.IsRingModel`: a Lefschetz algebra on the ring of a configuration with
  the images of the homogeneous polynomials as pieces and the degree functional as functional.
* `HodgeRiemann.Configuration.isNef_of_combination`: nonnegative combinations of the generators of
  the cone are nef.
-/

open MvPolynomial

namespace HodgeRiemann

namespace Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  {k : ℕ} {arr : Fin k → c.Arrow}

/-- A Lefschetz algebra structure on the ring of a configuration whose pieces are the images of
the homogeneous polynomials and whose functional is the degree. -/
structure IsRingModel (L : LefschetzAlgebra (c.CohomologyRing arr)) : Prop where
  gr_eq : ∀ n, L.gr n = (homogeneousSubmodule c.Gen ℝ n).map
    (Ideal.Quotient.mkₐ ℝ (c.radical arr)).toLinearMap
  dim_eq : L.dim = (c.dimension arr).toNat
  deg_mk : ∀ f, L.deg (Ideal.Quotient.mk (c.radical arr) f) = c.degree arr f

/-- A nonnegative combination of nef generators is nef. -/
theorem isNef_of_combination {L : LefschetzAlgebra (c.CohomologyRing arr)}
    {x : c.CohomologyRing arr}
    (hx : x ∈ L.gr 1) {t : c.Gen → ℝ} (ht : ∀ y, 0 ≤ t y)
    (h : x = ∑ y, t y • Ideal.Quotient.mk (c.radical arr) (c.coneGen arr y)) :
    IsNef L (c.ampleCone arr) x := by
  refine ⟨hx, fun s hs => ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨fun y => s * t y + u y, fun y => add_pos_of_nonneg_of_pos (mul_nonneg hs (ht y)) (hu y),
    ?_⟩
  rw [h, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [smul_smul, add_smul]

end Configuration

end HodgeRiemann
