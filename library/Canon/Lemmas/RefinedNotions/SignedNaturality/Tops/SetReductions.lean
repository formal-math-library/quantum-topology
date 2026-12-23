/-
The reduction modulo two of chains on a set of generators.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.TopReductions
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Reductions of chains on a set

A chain on a set of generators with integral coefficients reduces to a chain on all generators
modulo two.  Linear and bilinear maps whose matrices respect the set commute with the reduction.

## Main definitions

* `RefinedNotions.SignedNaturality.setReduction S`: the reduction.

## Main results

* `RefinedNotions.SignedNaturality.setReduction_matrixMap`: linear maps.
* `RefinedNotions.SignedNaturality.setReduction_productMap`: bilinear maps.
* `RefinedNotions.SignedNaturality.setReduction_mem_range`: boundaries.
-/

open Set Finsupp
open scoped TensorProduct

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {G G₁ G₂ : Type*}

/-- The reduction modulo two of a chain on a set of generators, as a chain on all generators. -/
def setReduction (S : Set G) : (S →₀ ℤ) →+ (G →₀ ZMod 2) :=
  (mapDomain.addMonoidHom Subtype.val).comp (reduction S)

variable {S : Set G} {S₁ : Set G₁} {S₂ : Set G₂}

/-- The coefficients at the set. -/
theorem setReduction_apply (s : S →₀ ℤ) (x : S) : setReduction S s x = s x :=
  mapDomain_apply Subtype.val_injective (reduction S s) x

/-- The other coefficients. -/
theorem setReduction_of_notMem (s : S →₀ ℤ) {x : G} (hx : x ∉ S) : setReduction S s x = 0 :=
  mapDomain_of_notMem_range _ _ (by simpa using hx)

/-- The reduction of a generator. -/
theorem setReduction_single (x : S) (r : ℤ) :
    setReduction S (single x r) = single x.1 (r : ZMod 2) := by
  simp [setReduction, reduction, mapDomain_single]

/-- **Linear maps** whose matrix respects the sets. -/
theorem setReduction_matrixMap [Finite G] {c : G₁ → G → ℤ}
    {f : (G₁ →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hf : ∀ x v, f (single x 1) v = c x v)
    (hS : ∀ x ∈ S₁, ∀ v, c x v ≠ 0 → v ∈ S) (s : S₁ →₀ ℤ) :
    setReduction S (matrixMap (fun (x : S₁) (v : S) => c x v) s) = f (setReduction S₁ s) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single x r =>
    refine Finsupp.ext fun v => ?_
    rw [setReduction_single, ← mul_one (r : ZMod 2), ← smul_eq_mul, ← smul_single, map_smul,
      Finsupp.smul_apply, hf, smul_eq_mul]
    by_cases hv : v ∈ S
    · refine (setReduction_apply _ ⟨v, hv⟩).trans ?_
      rw [matrixMap_single_apply, Int.cast_mul]
    · rw [setReduction_of_notMem _ hv, (by_contra fun h => hv (hS x x.2 v h) : c x v = 0),
        Int.cast_zero, mul_zero]

/-- **Bilinear maps** whose matrix respects the sets. -/
theorem setReduction_productMap [Finite G] {c : G₁ → G₂ → G → ℤ}
    {f : (G₁ →₀ ZMod 2) ⊗[ZMod 2] (G₂ →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hf : ∀ x y v, f (single x 1 ⊗ₜ single y 1) v = c x y v)
    (hS : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v, c x y v ≠ 0 → v ∈ S) (s : S₁ →₀ ℤ) (t : S₂ →₀ ℤ) :
    setReduction S (productMap (fun (x : S₁) (y : S₂) (v : S) => c x y v) s t) =
      f (setReduction S₁ s ⊗ₜ setReduction S₂ t) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs', TensorProduct.add_tmul]
  | single x r =>
    have := setReduction_matrixMap (c := c x)
      (f := f ∘ₗ TensorProduct.mk _ _ _ (single x.1 (1 : ZMod 2))) (fun y v => hf x y v)
      (hS x x.2) t
    rw [productMap_single, LinearMap.smul_apply, map_zsmul, this, setReduction_single,
      ← mul_one (r : ZMod 2), ← smul_eq_mul, ← smul_single, ← TensorProduct.smul_tmul', map_smul,
      Int.cast_smul_eq_zsmul]
    rfl

/-- **Boundaries** on all generators are boundaries on a set that the matrix respects. -/
theorem setReduction_mem_range [Finite G] {c : G → G → ℤ}
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} (hf : ∀ x v, f (single x 1) v = c x v)
    (hS : ∀ x, ∀ v ∈ S, c x v ≠ 0 → x ∈ S) {s : S →₀ ℤ}
    (h : setReduction S s ∈ LinearMap.range f) :
    reduction S s ∈ LinearMap.range (matrixMap fun x v : S => (c x v : ZMod 2)) := by
  obtain ⟨u, hu⟩ := h
  have hf' : f = matrixMap fun x v => (c x v : ZMod 2) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    simp [hf, matrixMap_single_apply]
  refine ⟨u.comapDomain Subtype.val Subtype.val_injective.injOn, Finsupp.ext fun v => ?_⟩
  rw [reduction_apply, ← setReduction_apply, ← hu, hf', matrixMap_apply, matrixMap_apply]
  refine (finsum_set_coe_eq_finsum_mem (f := fun x => u x * (c x v : ZMod 2)) S).trans ?_
  rw [finsum_mem_def, indicator_eq_self.2]
  exact fun x hx => hS x v v.2 fun h0 => hx (by simp [h0])

end RefinedNotions.SignedNaturality
