import Canon.Lemmas.Port.Manifold.Surgery.FillingUnique
import Canon.Lemmas.Port.Manifold.Tube.Exterior

/-!
# Choosing the gluing maps of a filling

The solid tori of a Dehn filling can be reparametrised so that they are glued by any given
homeomorphisms of the torus that carry the meridian to curves of the filling slopes, in particular
by linear ones.

## Main results

* `Port.IsDehnFillingBy.exists_gluing`
* `Port.linearGluing`
-/

noncomputable section

open Set Topology

namespace Port

open SolidTorus

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {e : ι → Torus → M} {s : ι → Slope} {j : M → N} {h : ι → SolidTorus → N}

/-- The linear homeomorphism of the torus that takes the meridian to the curve `p μ + q λ`, given
integers with `α p + β q = 1`. -/
def linearGluing (p q α β : ℤ) (hαβ : α * p + β * q = 1) : Torus ≃ₜ Torus where
  toFun x := (x.1 ^ α * x.2 ^ q, x.1 ^ (-β) * x.2 ^ p)
  invFun x := (x.1 ^ p * x.2 ^ (-q), x.1 ^ β * x.2 ^ α)
  left_inv x := by
    refine Prod.ext ?_ ?_ <;>
      simp only [mul_zpow, ← zpow_mul] <;> rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    · rw [show α * p + -β * -q = 1 by linear_combination hαβ,
        show q * p + p * -q = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [show α * β + -β * α = 0 by ring, show q * β + p * α = 1 by linear_combination hαβ,
        zpow_one, zpow_zero, one_mul]
  right_inv x := by
    refine Prod.ext ?_ ?_ <;>
      simp only [mul_zpow, ← zpow_mul] <;> rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    · rw [show p * α + β * q = 1 by linear_combination hαβ,
        show -q * α + α * q = 0 by ring, zpow_one, zpow_zero, mul_one]
    · rw [show p * -β + β * p = 0 by ring, show -q * -β + α * p = 1 by linear_combination hαβ,
        zpow_one, zpow_zero, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The linear gluing takes the meridian to a curve of slope `p μ + q λ`. -/
theorem isRepresentedBy_linearGluing {p q α β : ℤ} (hαβ : α * p + β * q = 1)
    (h : IsCoprime p q) :
    (Slope.ofCoprime p q h).IsRepresentedBy (linearGluing p q α β hαβ '' meridian) := by
  refine Slope.ofCoprime_isRepresentedBy h ?_
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, by simp [linearGluing, torusCurve, show y.1 = 1 from hy]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(1, z), rfl, by simp [linearGluing, torusCurve]⟩

end Port

end
