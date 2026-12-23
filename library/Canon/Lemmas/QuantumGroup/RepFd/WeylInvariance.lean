/-
Invariance of the eigenvalues of the twist under the longest element of the Weyl group.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement
import Canon.Lemmas.QuantumGroup.RepFd.LowestWeight
import Canon.Lemmas.QuantumInvariant.WeightFormRing
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# The longest element of the Weyl group and the eigenvalues of the twist

The twist of the representations of the quantum group of a connected reductive group `G`
multiplies a highest weight vector of weight `x` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * χ (x, x)`, where
`χ = q ^ B` is a braiding form.  This file proves the invariance properties of these scalars
under the Weyl group that make the twist compatible with duals:

* `QuantumGroup.Uq.IsBraidingForm.weightWord`: a braiding form is invariant under the Weyl
  group;
* `QuantumGroup.weightSign_weightWord`, `QuantumGroup.weightSign_neg`: the sign `(-1) ^ φ x` is
  invariant under the Weyl group and under `x ↦ -x`, when `φ` vanishes on the roots;
* `QuantumGroup.ReductiveDatum.twoRhoCoweight_weightWord`: `⟨w₀ x, 2ρ⟩ = -⟨x, 2ρ⟩` for the
  longest element `w₀`;
* `QuantumGroup.ReductiveDatum.pivotUnit_weightWord`: hence the pivotal scalar of `w₀ x` is that
  of `-x`.
-/

namespace QuantumGroup

/-- The sign `(-1) ^ φ x` is the same for a weight and its opposite. -/
theorem weightSign_neg {Λ : Type*} [AddCommGroup Λ] {k : Type*} [CommRing k] (φ : Λ →+ ZMod 2)
    (x : Λ) : weightSign (k := k) φ (-x) = weightSign φ x := by
  rw [weightSign, weightSign, map_neg, ZMod.neg_eq_self_mod_two]

section WeightSign

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {k : Type*} [CommRing k] {φ : Λ →+ ZMod 2}
  (hφ : ∀ i, φ (G.root i) = 0)

include hφ

/-- When `φ` vanishes on the simple roots, the sign `(-1) ^ φ x` is invariant under the simple
reflections. -/
theorem weightSign_reflection (i : I) (x : Λ) :
    weightSign (k := k) φ (G.reflection i x) = weightSign φ x := by
  rw [ReductiveDatum.reflection, sub_eq_add_neg, ← neg_smul]
  exact weightSign_add_of_eq_zero φ x (by rw [map_zsmul, hφ, smul_zero])

/-- When `φ` vanishes on the simple roots, the sign `(-1) ^ φ x` is invariant under the Weyl
group. -/
theorem weightSign_weightWord (u : List I) (x : Λ) :
    weightSign (k := k) φ (G.weightWord u x) = weightSign φ x := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [ReductiveDatum.weightWord_cons, weightSign_reflection G hφ, ih]

end WeightSign

namespace Uq.IsBraidingForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [Monoid k] {q : kˣ}
  {χ : Λ → Λ → kˣ}

/-- A braiding form at an integer multiple in the first variable. -/
theorem zsmul_left (hχ : IsBraidingForm G q χ) (n : ℤ) (x y : Λ) :
    χ (n • x) y = χ x y ^ n :=
  map_zsmul (AddMonoidHom.mk' (fun x => Additive.ofMul (χ x y)) fun a b => hχ.add_left a b y)
    n x

/-- A braiding form at an integer multiple in the second variable. -/
theorem zsmul_right (hχ : IsBraidingForm G q χ) (n : ℤ) (x y : Λ) :
    χ x (n • y) = χ x y ^ n :=
  map_zsmul (AddMonoidHom.mk' (fun y => Additive.ofMul (χ x y)) fun a b => hχ.add_right x a b)
    n y

/-- A braiding form at an opposite in the first variable. -/
theorem neg_left (hχ : IsBraidingForm G q χ) (x y : Λ) : χ (-x) y = (χ x y)⁻¹ := by
  have h := hχ.zsmul_left (-1) x y
  rwa [neg_one_smul, zpow_neg_one] at h

/-- A braiding form at an opposite in the second variable. -/
theorem neg_right (hχ : IsBraidingForm G q χ) (x y : Λ) : χ x (-y) = (χ x y)⁻¹ := by
  have h := hχ.zsmul_right (-1) x y
  rwa [neg_one_smul, zpow_neg_one] at h

/-- A braiding form is invariant under the simple reflections. -/
theorem reflection (hχ : IsBraidingForm G q χ) (i : I) (x y : Λ) :
    χ (G.reflection i x) (G.reflection i y) = χ x y := by
  have h1 : ∀ z, χ z (G.root i) = q ^ ((G.cartan.d i : ℤ) * G.coroot i z) := fun z => by
    rw [hχ.root_right, G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul]
  have h2 : ∀ z, χ (G.root i) z = q ^ ((G.cartan.d i : ℤ) * G.coroot i z) := fun z => by
    rw [hχ.root_left, G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul]
  rw [ReductiveDatum.reflection, ReductiveDatum.reflection, hχ.sub_left, hχ.sub_right,
    hχ.sub_right, hχ.zsmul_left, hχ.zsmul_left, hχ.zsmul_right, hχ.zsmul_right, h1, h2, h1,
    G.coroot_root, G.cartan.cartan_diag, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    mul_assoc, ← zpow_neg, ← zpow_neg, ← zpow_add, ← zpow_neg, ← zpow_add, mul_eq_left]
  convert zpow_zero q using 2
  ring

/-- A braiding form is invariant under the Weyl group. -/
theorem weightWord (hχ : IsBraidingForm G q χ) (u : List I) (x y : Λ) :
    χ (G.weightWord u x) (G.weightWord u y) = χ x y := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [ReductiveDatum.weightWord_cons, ReductiveDatum.weightWord_cons,
      hχ.reflection, ih]

end Uq.IsBraidingForm

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The coordinates `⟨s_i x, α_j^∨⟩` of a reflected weight are the reflected coordinates. -/
theorem coroot_reflection (i : I) (x : Λ) :
    (fun j => G.coroot j (G.reflection i x)) =
      G.cartan.simpleReflection i fun j => G.coroot j x := by
  funext j
  rw [reflection, map_sub, map_zsmul, G.coroot_root, CartanDatum.simpleReflection,
    Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot]

/-- The coordinates `⟨w x, α_j^∨⟩` of the image of a weight under a word are the images of the
coordinates. -/
theorem coroot_weightWord (u : List I) (x : Λ) :
    (fun j => G.coroot j (G.weightWord u x)) = G.cartan.weightWord u fun j => G.coroot j x := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [weightWord_cons, coroot_reflection, ih, CartanDatum.weightWord_cons]

/-- **`⟨w₀ x, 2ρ⟩ = -⟨x, 2ρ⟩`** for the element `w₀` of the Weyl group spelled by a longest
reduced word. -/
theorem twoRhoCoweight_weightWord {u : List I} (hu : G.cartan.IsLongestWord u) (x : Λ) :
    G.twoRhoCoweight (G.weightWord u x) = -G.twoRhoCoweight x := by
  classical
  have h1 : ∀ z, G.twoRhoCoweight z = G.cartan.form G.cartan.twoRho fun j => G.coroot j z :=
    fun z => by rw [twoRhoCoweight_apply, CartanDatum.form]
  have h2 := CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord G.cartan hu
    fun j => G.coroot j x
  rw [← G.isFiniteType.toWeight_twoRho, CartanDatum.scaledWeightForm_toWeight_left,
    CartanDatum.scaledWeightForm_toWeight_left, ← mul_neg] at h2
  rw [h1, h1, coroot_weightWord]
  exact mul_left_cancel₀ (G.cartan.index_ne_zero G.isFiniteType) h2

variable {k : Type*} [CommRing k] (q : kˣ) {φ : Λ →+ ZMod 2} (hφ : ∀ i, φ (G.root i) = 0)

include hφ in
/-- **The pivotal scalar of `w₀ x` is that of `-x`**, for the element `w₀` of the Weyl group
spelled by a longest reduced word, when `φ` vanishes on the simple roots. -/
theorem pivotUnit_weightWord {u : List I} (hu : G.cartan.IsLongestWord u) (x : Λ) :
    G.pivotUnit q φ (G.weightWord u x) = G.pivotUnit q φ (-x) := by
  rw [pivotUnit, pivotUnit, weightSign_weightWord G hφ, weightSign_neg,
    G.twoRhoCoweight_weightWord hu, map_neg]

end ReductiveDatum

end QuantumGroup
