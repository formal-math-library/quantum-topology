/-
Examples of data of the braiding for tori and general linear groups.
-/
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.QuantumGroup.GlDatum
import Canon.QuantumGroup.LusztigRepBraiding
import Mathlib.Data.Complex.Basic

/-!
# Data of the braiding for tori and general linear groups

* `ShortProofs.torusData f d hd v`: rank one, with form `d B (x, y) = f x y` and root `v`.
* `ShortProofs.torusData₂ a b v`: rank two, with a symmetric form with entries `a`, `b`.
* `ShortProofs.glData N q`: `GL_N` with the form `δ_ab`, denominator `1` and root `q`.
-/

open QuantumGroup

namespace ShortProofs

/-- The data of a torus with weights `ℤ`: the form `d B` is `(x, y) ↦ f x y`, the root is `v`. -/
noncomputable def torusData (f d : ℤ) (hd : d ≠ 0) (v : ℂˣ) :
    RibbonDatum (ReductiveDatum.torus ℤ) ℂ (v ^ d) where
  denom := d
  denom_ne_zero := hd
  form := f • AddMonoidHom.mul
  form_symm x y := by simp [mul_comm x y]
  form_root _ i := i.elim0
  qRoot := v
  qRoot_zpow := rfl
  parity := 0
  parity_root i := i.elim0

/-- The form of the data of a torus of rank one. -/
theorem torusData_form (f d : ℤ) (hd : d ≠ 0) (v : ℂˣ) (x y : ℤ) :
    (torusData f d hd v).form x y = f * (x * y) := by
  simp [torusData]

/-- The data of the torus of rank two with form `a (x₀ y₀ + x₁ y₁) + b (x₀ y₁ + x₁ y₀)`. -/
noncomputable def torusData₂ (a b : ℤ) (v : ℂˣ) :
    RibbonDatum (ReductiveDatum.torus (Fin 2 → ℤ)) ℂ (v ^ (1 : ℤ)) where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => a * (x 0 * y 0 + x 1 * y 1) + b * (x 0 * y 1 + x 1 * y 0))
      (fun y y' => by simp only [Pi.add_apply]; ring))
    (fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, Pi.add_apply, AddMonoidHom.add_apply]
      ring)
  form_symm x y := by simp only [AddMonoidHom.mk'_apply]; ring
  form_root _ i := i.elim0
  qRoot := v
  qRoot_zpow := rfl
  parity := 0
  parity_root i := i.elim0

/-- The form of the data of the torus of rank two. -/
theorem torusData₂_form (a b : ℤ) (v : ℂˣ) (x y : Fin 2 → ℤ) :
    (torusData₂ a b v).form x y = a * (x 0 * y 0 + x 1 * y 1) + b * (x 0 * y 1 + x 1 * y 0) :=
  rfl

/-- The data of `GL_N` with the form `(ε_a, ε_b) = δ_ab` and the root `q` of `q`. -/
noncomputable def glData (N : ℕ) (q : ℂˣ) : RibbonDatum (ReductiveDatum.gl N) ℂ q where
  denom := 1
  denom_ne_zero := one_ne_zero
  form := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => ∑ a, x a * y a)
      (fun y y' => by simp [mul_add, Finset.sum_add_distrib]))
    (fun x x' => AddMonoidHom.ext fun y => by simp [add_mul, Finset.sum_add_distrib])
  form_symm x y := by simp [mul_comm]
  form_root x i := by
    simp [ReductiveDatum.rootPairing, ReductiveDatum.gl, glCartan, CartanDatum.typeA,
      CartanDatum.ofSymm, mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  qRoot := q
  qRoot_zpow := zpow_one q
  parity := 0
  parity_root _ := rfl

end ShortProofs
