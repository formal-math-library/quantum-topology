import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The pairing of a symmetric integer matrix on the torsion of its cokernel

A symmetric integer matrix `A` presents a group `G` through a surjection `φ` whose kernel is the
image of `A`. On torsion classes `φ x`, `φ y` with `k y = A w` and `k` nonzero the number
`-(x · w) / k` modulo `1` is a bilinear pairing.

## Main results

* `Canon.exists_matrixLinkingPairing`
* `Canon.exists_torsion_witness`
* `Canon.eq_zero_of_forall_dvd`
-/

noncomputable section

open Matrix

namespace Canon

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {A : Matrix ι ι ℤ} {φ : (ι → ℤ) →+ G}

/-- A torsion class has a representative a nonzero multiple of which lies in the image. -/
theorem exists_torsion_witness (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) (a : Submodule.torsion ℤ G) :
    ∃ (x w : ι → ℤ) (k : ℤ), φ x = a ∧ k ≠ 0 ∧ A *ᵥ w = k • x := by
  obtain ⟨x, hx⟩ := hφ a
  obtain ⟨⟨k, hk⟩, hka⟩ := a.2
  have h0 : φ (k • x) = 0 := by rw [map_zsmul, hx]; exact hka
  obtain ⟨w, hw⟩ := (hker _).1 h0
  exact ⟨x, w, k, hx, nonZeroDivisors.ne_zero hk, hw⟩

/-- The pairing of a symmetric presentation on torsion classes: its values do not depend on the
representatives and the multiple. -/
theorem exists_matrixLinkingPairing (hA : A.IsSymm) (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) :
    ∃ lk : Submodule.torsion ℤ G →+ Submodule.torsion ℤ G →+ AddCircle (1 : ℚ),
      ∀ (a b : Submodule.torsion ℤ G) (x y w : ι → ℤ) (k : ℤ), φ x = a → φ y = b → k ≠ 0 →
        A *ᵥ w = k • y → lk a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
  classical
  have hadj : ∀ u v : ι → ℤ, (A *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (A *ᵥ v) := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  choose X V K hX hK hV using exists_torsion_witness (A := A) hφ hker
  let val : Submodule.torsion ℤ G → Submodule.torsion ℤ G → AddCircle (1 : ℚ) := fun a b =>
    ((-(V a ⬝ᵥ X b : ℤ) / K a : ℚ) : AddCircle (1 : ℚ))
  have spec : ∀ (a b : Submodule.torsion ℤ G) (x y w : ι → ℤ) (k : ℤ), φ x = a → φ y = b →
      k ≠ 0 → A *ᵥ w = k • y →
      val a b = ((-(x ⬝ᵥ w : ℤ) / k : ℚ) : AddCircle (1 : ℚ)) := by
    intro a b x y w k hx hy hk hw
    obtain ⟨u, hu⟩ := (hker (x - X a)).1 (by rw [map_sub, hx, hX, sub_self])
    obtain ⟨u', hu'⟩ := (hker (y - X b)).1 (by rw [map_sub, hy, hX, sub_self])
    obtain rfl : x = X a + A *ᵥ u := by rw [hu]; abel
    obtain rfl : y = X b + A *ᵥ u' := by rw [hu']; abel
    have h1 : k * (V a ⬝ᵥ X b) + k * (K a * (X a ⬝ᵥ u')) = K a * (X a ⬝ᵥ w) := by
      have := hadj (V a) w
      rw [hw, hV, smul_dotProduct, dotProduct_smul, dotProduct_add, ← hadj (V a) u', hV,
        smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul] at this
      linear_combination -this
    have h2 : (A *ᵥ u) ⬝ᵥ w = k * (u ⬝ᵥ (X b + A *ᵥ u')) := by
      rw [hadj, hw, dotProduct_smul, smul_eq_mul]
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨X a ⬝ᵥ u' + u ⬝ᵥ (X b + A *ᵥ u'), ?_⟩
    rw [zsmul_one, add_dotProduct, h2]
    have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hK' : (K a : ℚ) ≠ 0 := Int.cast_ne_zero.2 (hK a)
    have h1' := congrArg (Int.cast : ℤ → ℚ) h1
    push_cast at h1' ⊢
    field_simp
    linear_combination h1'
  have hrep : ∀ b : Submodule.torsion ℤ G, ∃ (y w : ι → ℤ) (k : ℤ),
      φ y = b ∧ k ≠ 0 ∧ A *ᵥ w = k • y := exists_torsion_witness hφ hker
  refine ⟨AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (val a) fun b b' => ?_) fun a a' => ?_,
    spec⟩
  · obtain ⟨y, w, k, hy, hk, hw⟩ := hrep b
    obtain ⟨y', w', k', hy', hk', hw'⟩ := hrep b'
    rw [spec a b (X a) y w k (hX a) hy hk hw, spec a b' (X a) y' w' k' (hX a) hy' hk' hw',
      spec a (b + b') (X a) (y + y') (k' • w + k • w') (k * k') (hX a)
        (by rw [map_add, hy, hy']; rfl) (mul_ne_zero hk hk')
        (by rw [mulVec_add, mulVec_smul, mulVec_smul, hw, hw']; module),
      ← AddCircle.coe_add]
    congr 1
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    have hk₁ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hk₂ : (k' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk'
    push_cast [smul_eq_mul]
    field_simp
    ring
  · ext b
    obtain ⟨y, w, k, hy, hk, hw⟩ := hrep b
    show val (a + a') b = val a b + val a' b
    rw [spec a b (X a) y w k (hX a) hy hk hw, spec a' b (X a') y w k (hX a') hy hk hw,
      spec (a + a') b (X a + X a') y w k (by rw [map_add, hX, hX]; rfl) hy hk hw,
      ← AddCircle.coe_add]
    congr 1
    rw [add_dotProduct]
    push_cast
    ring

/-- The pairing is nonsingular: a torsion class `φ x`, with `A u = l x`, is zero when `l` divides
`u · y` for every `y` of torsion class. -/
theorem eq_zero_of_forall_dvd (hA : A.IsSymm) (hφ : Function.Surjective φ)
    (hker : ∀ x, φ x = 0 ↔ ∃ u, A *ᵥ u = x) {x u : ι → ℤ} {l : ℤ} (hl : l ≠ 0)
    (hu : A *ᵥ u = l • x)
    (h : ∀ (y w : ι → ℤ) (k : ℤ), k ≠ 0 → A *ᵥ w = k • y → l ∣ u ⬝ᵥ y) : φ x = 0 := by
  classical
  let q : (ι → ℤ) →ₗ[ℤ] G ⧸ Submodule.torsion ℤ G :=
    (Submodule.torsion ℤ G).mkQ.comp φ.toIntLinearMap
  have hq : Function.Surjective q := (Submodule.mkQ_surjective _).comp hφ
  have : Module.Finite ℤ (G ⧸ Submodule.torsion ℤ G) := Module.Finite.of_surjective q hq
  have : Module.Free ℤ (G ⧸ Submodule.torsion ℤ G) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
  let P : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - s.comp q
  have hdvd : ∀ y, l ∣ u ⬝ᵥ P y := fun y => by
    have hy : φ (P y) ∈ Submodule.torsion ℤ G := by
      refine (Submodule.Quotient.mk_eq_zero _).1 (show q (P y) = 0 from ?_)
      simp [P, show ∀ z, q (s z) = z from LinearMap.congr_fun hs]
    obtain ⟨⟨k, hk⟩, hka⟩ := hy
    obtain ⟨w, hw⟩ := (hker (k • P y)).1 (by rw [map_zsmul]; exact hka)
    exact h _ w k (nonZeroDivisors.ne_zero hk) hw
  choose u' hu' using fun j => hdvd (Pi.single j 1)
  refine (hker x).2 ⟨u', funext fun i => mul_left_cancel₀ hl ?_⟩
  have hAi : P (A i) = A i := by
    have : φ (A i) = 0 := (hker _).2 ⟨Pi.single i 1, funext fun j => by simp [hA.apply i j]⟩
    simp [P, q, this]
  have hcol : A i = ∑ j, A i j • Pi.single j (1 : ℤ) := funext fun k => by
    simp [Pi.single_apply, Finset.sum_apply]
  calc l * (A *ᵥ u') i = ∑ j, A i j * (l * u' j) := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = u ⬝ᵥ P (∑ j, A i j • Pi.single j (1 : ℤ)) := by
        simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, hu', smul_eq_mul]
    _ = u ⬝ᵥ A i := by rw [← hcol, hAi]
    _ = (A *ᵥ u) i := dotProduct_comm _ _
    _ = l * x i := by rw [hu]; simp

end Canon

end
