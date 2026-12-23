/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.Ribbon

/-!
# The ribbon structure of `Rep_q^fd(G)` for a root `s` of `q` and a form on the weights

The braiding and the twist of `Rep_q^fd(G)` are written in the literature with a symmetric
bilinear form `B` on the weight lattice with `B(x, α_i) = d_i ⟨x, α_i^∨⟩`, which takes values
in `(1/d) ℤ`, and a `d`-th root `s` of `q`: the braiding is `q ^ B(x, y) = s ^ (d B)(x, y)` on
a highest weight vector of degree `x` and a vector of degree `y`, and the twist is
`(-1) ^ φ x * q ^ B(x, x + 2ρ)` on a highest weight vector of degree `x`.  This file rewrites
the theorems of `Canon.Lemmas.QuantumGroup.LusztigRep.Ribbon`, which are stated for a braiding
form `χ` and the scalar `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)`, in these terms.

## Main results

Throughout, `s : kˣ`, `d : ℤ` with `s ^ d = q`, and `B : Λ →+ Λ →+ ℤ` (the form `d B`) is
symmetric with `B x α_i = d * (d_i ⟨x, α_i^∨⟩)`.

* `ReductiveDatum.isBraidingForm_zpow`: `(x, y) ↦ s ^ B x y` is a braiding form;
* `ReductiveDatum.zpow_twoRhoCoweight`: `q ^ ⟨x, 2ρ⟩ = s ^ B x (2ρ)`, for the sum
  `2ρ = ∑ i, c_i α_i` of the positive roots;
* `ReductiveDatum.pivotUnit_mul_zpow`:
  `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * s ^ B x x = (-1) ^ φ x * s ^ B x (x + 2ρ)`;
* `FreeLusztigRep.braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero`,
  `FreeLusztigRep.twist_braidedCategory_hom_app_apply_zpow`,
  `FreeLusztigRep.isRibbon_twist_braidedCategory_zpow`: the braiding on (highest weight vector)
  `⊗` (homogeneous vector), the twist on highest weight vectors and the ribbon condition, for
  the braiding of the form `s ^ B`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace ReductiveDatum

variable {s : kˣ} {d : ℤ} (hs : s ^ d = q) {B : Λ →+ Λ →+ ℤ}
  (hB : ∀ x i, B x (G.root i) = d * G.rootPairing i x)

include hs hB

/-- For a `d`-th root `s` of `q` and a symmetric form `B` on the weights with
`B x α_i = d * (d_i ⟨x, α_i^∨⟩)`, the function `(x, y) ↦ s ^ B x y` is a braiding form. -/
theorem isBraidingForm_zpow (hsymm : ∀ x y, B x y = B y x) :
    Uq.IsBraidingForm G q fun x y => s ^ B x y where
  add_left x x' y := by simp only [map_add, AddMonoidHom.add_apply, zpow_add]
  add_right x y y' := by simp only [map_add, zpow_add]
  root_left i y := by
    change s ^ B (G.root i) y = q ^ G.rootPairing i y
    rw [hsymm, hB, zpow_mul, hs]
  root_right i x := by
    change s ^ B x (G.root i) = q ^ G.rootPairing i x
    rw [hB, zpow_mul, hs]

/-- `q ^ ⟨x, 2ρ⟩ = s ^ B x (2ρ)`, where `2ρ = ∑ i, c_i α_i` is the sum of the positive
roots. -/
theorem zpow_twoRhoCoweight (x : Λ) :
    q ^ G.twoRhoCoweight x = s ^ B x (∑ i, G.cartan.twoRho i • G.root i) := by
  have h : B x (∑ i, G.cartan.twoRho i • G.root i) = d * G.twoRhoCoweight x := by
    rw [map_sum, twoRhoCoweight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, hB, smul_eq_mul, rootPairing, AddMonoidHom.smul_apply, smul_eq_mul]
    ring
  rw [h, zpow_mul, hs]

/-- The scalar `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * s ^ B x x` of the twist on highest weight vectors of
degree `x` is `(-1) ^ φ x * s ^ B x (x + 2ρ)`. -/
theorem pivotUnit_mul_zpow (φ : Λ →+ ZMod 2) (x : Λ) :
    G.pivotUnit q φ x * s ^ B x x =
      weightSign φ x * s ^ B x (x + ∑ i, G.cartan.twoRho i • G.root i) := by
  rw [pivotUnit, zpow_twoRhoCoweight hs hB, mul_assoc, map_add, zpow_add, mul_comm (s ^ B x x)]

end ReductiveDatum

namespace FreeLusztigRep

variable [IsDomain k] (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {s : kˣ} {d : ℤ} (hs : s ^ d = q)
  {B : Λ →+ Λ →+ ℤ} (hsymm : ∀ x y, B x y = B y x)
  (hB : ∀ x i, B x (G.root i) = d * G.rootPairing i x)

/-- **The braiding on a highest weight vector and a homogeneous vector**: over an integral
domain in which `q` is not a root of unity, the R-matrix braiding of the form `s ^ B` sends
`v ⊗ w` to `s ^ B x y • w ⊗ v`, for `v` of degree `x` killed by all `E_i^(1)` and `w` of
degree `y`. -/
theorem braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero (X Y : FreeLusztigRep G k q) {x y : Λ}
    {v : X.obj.V} {w : Y.obj.V} (hv : v ∈ X.obj.weight x)
    (hE : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0)
    (hw : w ∈ Y.obj.weight y) :
    letI := braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
    (β_ X Y).hom.hom.1 (v ⊗ₜ[k] w) = ((s ^ B x y : kˣ) : k) • (w ⊗ₜ[k] v) :=
  braiding_hom_tmul_of_forall_E_eq_zero hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
    X Y hv hE hw

variable (φ : Λ →+ ZMod 2) (hφ : ∀ i, φ (G.root i) = 0)

/-- **The twist on highest weight vectors**: for the R-matrix braiding of the form `s ^ B`, the
twist of `φ` multiplies every vector of degree `x` killed by all `E_i^(1)` by
`(-1) ^ φ x * s ^ B x (x + 2ρ)`, where `2ρ = ∑ i, c_i α_i` is the sum of the positive roots. -/
theorem twist_braidedCategory_hom_app_apply_zpow (X : FreeLusztigRep G k q) {x : Λ}
    {v : X.obj.V} (hv : v ∈ X.obj.weight x)
    (hE : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) :
    letI := braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
    ((twist φ hφ).hom.app X).hom.1 v =
      ((weightSign φ x * s ^ B x (x + ∑ i, G.cartan.twoRho i • G.root i) : kˣ) : k) • v := by
  rw [← ReductiveDatum.pivotUnit_mul_zpow hs hB]
  exact twist_braidedCategory_hom_app_apply hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
    φ hφ X hv hE

/-- **`Rep_q^fd(G)` is a ribbon category** for the R-matrix braiding of the form `s ^ B` and the
twist of `φ`, over an integral domain in which `2 ≠ 0` and `q` is not a root of unity. -/
theorem isRibbon_twist_braidedCategory_zpow (h2 : (2 : k) ≠ 0) :
    letI := braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm)
    TensorCat.IsRibbon (twist (k := k) (q := q) φ hφ) :=
  isRibbon_twist_braidedCategory hq (ReductiveDatum.isBraidingForm_zpow hs hB hsymm) φ hφ h2

end FreeLusztigRep

end QuantumGroup
