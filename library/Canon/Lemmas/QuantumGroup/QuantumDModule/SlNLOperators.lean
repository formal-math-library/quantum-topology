/-
The torus form and the L-operators of the modules of type one of `U_t(sl_N)`.
-/
import Canon.QuantumGroup.QuantumDModule.SlN
import Canon.Lemmas.QuantumGroup.LOperatorTensor
import Canon.Lemmas.QuantumGroup.LOperatorExtreme
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.TypeADet
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The L-operators of `U_t(sl_N)`

The form `(x, y) ↦ q ^ (N (x, y))` is a torus form for `U_t(sl_N)` at `t = q ^ N`, and its
modules of type one are the modules of type 1. So every such module has the two L-operators of
`Uq.lPlusOp`, `Uq.lMinusOp`, with the values on extreme vectors that the standard ribbon structure
asks for.

## Main definitions

* `SlN.torusForm`: the form.
* `SlN.lPlusUnit`, `SlN.lMinusUnit`: the L-operators as units.

## Main results

* `SlN.isTorusForm_torusForm`, `SlN.isTypeOne_iff`, `SlN.isWeightVector_iff`.
* `SlN.rTensor_applyₗ_lPlusUnit`, `SlN.rTensor_applyₗ_lMinusUnit`.
-/

universe u

open TensorProduct

namespace QuantumGroup

namespace SlN

variable {k : Type u} [Field k] {m : ℕ} {q : kˣ}

/-- The form `(x, y) ↦ q ^ (N (x, y))` on the weights of `sl_N`. -/
def torusForm (m : ℕ) (q : kˣ) (x y : Fin m → ℤ) : kˣ :=
  q ^ form m x y

/-- A unit that is not a root of unity has no positive power equal to one, nor does `q ^ N`. -/
theorem pow_ne_one (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (r : ℕ) (hr : r ≠ 0) :
    (q ^ (m + 1)) ^ r ≠ 1 := by
  rw [← pow_mul]
  exact hgen _ (Nat.pos_of_ne_zero (mul_ne_zero (Nat.succ_ne_zero m) hr))

/-- The form of a simple root with a weight. -/
theorem form_root (i : Fin m) (x : Fin m → ℤ) :
    form m ((CartanDatum.typeA m).weightDatum.root i) x =
      ((m : ℤ) + 1) * (CartanDatum.typeA m).weightDatum.pairing i x := by
  have hroot : (CartanDatum.typeA m).weightDatum.root i =
      (CartanDatum.typeA m).toWeight (Pi.single i 1) := by
    rw [CartanDatum.toWeight_single]
    rfl
  rw [form, hroot, CartanDatum.scaledWeightForm_toWeight_left, CartanDatum.index,
    TypeAVector.det_cartan_typeA]
  congr 1
  simp [CartanDatum.form, CartanDatum.weightDatum, LatticeDatum.weightLattice, Pi.single_apply,
    mul_comm]

/-- The form is a torus form at `t = q ^ N`. -/
theorem isTorusForm_torusForm (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    Uq.IsTorusForm (q ^ (m + 1)) (CartanDatum.typeA m).weightDatum (torusForm m q) where
  add_left μ ν x := by
    rw [torusForm, torusForm, torusForm, ← zpow_add]
    congr 1
    simp [form, CartanDatum.scaledWeightForm, add_dotProduct]
  symm x y := by
    rw [torusForm, torusForm]
    exact congrArg (q ^ ·) (CartanDatum.scaledWeightForm_comm _ x y)
  root_left i x := by
    rw [torusForm, form_root, zpow_mul]
    congr 1
  separating x y h := by
    funext i
    have h' := h ((CartanDatum.typeA m).weightDatum.root i)
    rw [torusForm, torusForm, form_root, form_root] at h'
    have hinf : ¬ IsOfFinOrder q := fun hf => by
      obtain ⟨r, hr, hr'⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
      exact hgen r hr hr'
    have e := mul_left_cancel₀ (show ((m : ℤ) + 1) ≠ 0 by omega)
      (injective_zpow_iff_not_isOfFinOrder.mpr hinf h')
    simpa [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA,
      CartanDatum.ofSymm] using e

/-- Weight vectors are the vectors of the weight spaces of the form. -/
theorem isWeightVector_iff (W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))) (y : Fin m → ℤ) (w : W.V) :
    IsWeightVector m q W y w ↔ w ∈ Uq.torusWeightSpace (torusForm m q) W.ρ y :=
  (Uq.mem_torusWeightSpace (χ := torusForm m q) (π := W.ρ)).symm

/-- The modules of type 1 are the modules of type one for the form. -/
theorem isTypeOne_iff (W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))) :
    IsTypeOne m q W ↔ Uq.IsTypeOne (torusForm m q) W.ρ := by
  have e : {w : W.V | ∃ y, IsWeightVector m q W y w} =
      ⋃ y, (Uq.torusWeightSpace (torusForm m q) W.ρ y : Set W.V) := by
    ext w
    simp [isWeightVector_iff]
  rw [IsTypeOne, Uq.IsTypeOne, e, Submodule.span_iUnion]
  simp only [Submodule.span_eq]

variable (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) {W : Hopf.FDRep k (Algebra m (q ^ (m + 1)))}
  (hW : IsTypeOne m q W)
include hgen

/-- `(ρ_W ⊗ id) R` of a module of type 1, as a unit. -/
noncomputable def lPlusUnit : (Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1)))ˣ :=
  (Uq.isUnit_lPlusOp (CartanDatum.isFiniteType_typeA m) (pow_ne_one hgen)
    (isTorusForm_torusForm hgen) ((isTypeOne_iff W).mp hW)).unit

/-- `(ρ_W ⊗ id) R₂₁` of a module of type 1, as a unit. -/
noncomputable def lMinusUnit : (Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1)))ˣ :=
  (Uq.isUnit_lMinusOp (CartanDatum.isFiniteType_typeA m) (pow_ne_one hgen)
    (isTorusForm_torusForm hgen) ((isTypeOne_iff W).mp hW)).unit

/-- `R` sends a highest weight vector in its first leg to `v ⊗ K_x`. -/
theorem rTensor_applyₗ_lPlusUnit {x : Fin m → ℤ} {v : W.V} (hv : IsWeightVector m q W x v)
    (hE : ∀ i, W.ρ (CartanDatum.simplyConnectedQuantumGroup.E _ k _ i) v = 0) :
    (LinearMap.applyₗ (R := k) v).rTensor (Algebra m (q ^ (m + 1)))
        (lPlusUnit hgen hW : Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1))) =
      v ⊗ₜ[k] CartanDatum.simplyConnectedQuantumGroup.K _ k _ x :=
  Uq.rTensor_applyₗ_lPlusOp (CartanDatum.isFiniteType_typeA m) (pow_ne_one hgen)
    (isTorusForm_torusForm hgen) ((isTypeOne_iff W).mp hW) ((isWeightVector_iff W x v).mp hv) hE

/-- `R₂₁` sends a lowest weight vector in the second leg of `R` to `w ⊗ K_y`. -/
theorem rTensor_applyₗ_lMinusUnit {y : Fin m → ℤ} {w : W.V} (hw : IsWeightVector m q W y w)
    (hF : ∀ i, W.ρ (CartanDatum.simplyConnectedQuantumGroup.F _ k _ i) w = 0) :
    (LinearMap.applyₗ (R := k) w).rTensor (Algebra m (q ^ (m + 1)))
        (lMinusUnit hgen hW : Module.End k W.V ⊗[k] Algebra m (q ^ (m + 1))) =
      w ⊗ₜ[k] CartanDatum.simplyConnectedQuantumGroup.K _ k _ y :=
  Uq.rTensor_applyₗ_lMinusOp (CartanDatum.isFiniteType_typeA m) (pow_ne_one hgen)
    (isTorusForm_torusForm hgen) ((isTypeOne_iff W).mp hW) ((isWeightVector_iff W y w).mp hw) hF

end SlN

end QuantumGroup
