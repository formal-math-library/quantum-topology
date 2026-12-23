import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Canon.Lemmas.RootSystem.RationalHighestRoot
import Mathlib.LinearAlgebra.RootSystem.Irreducible
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# The root system of type `B₂` and its affine reflections

The root pairing `RationalRootPairing.b2` of type `B₂` over `ℚ`, in the coordinates of the simple
roots `α₁` (long) and `α₂` (short), is reduced and irreducible. Its highest root is the long root
`γ = α₁ + 2 α₂`: the difference of `γ` and any root is a sum of simple roots. The highest short
root is `α₁ + α₂`.

The affine reflections `s_{α,n}` act on the space of the coroots, in the dual coordinates:
`s_{α,n}(x) = x - (⟨α, x⟩ - n) α^∨`. The three reflections `s_{α₁,0}`, `s_{α₂,0}` and `s_{γ,1}`
are computed, and no other reflection `s_{α,1}` in a simple root or in the highest short root is
among them.
-/

open RootPairing RationalRootPairing

namespace AffineWeylRankTwo

/-- The roots of `b2` in the coordinates of the simple roots. -/
theorem b2_root (i : Fin 8) (k : Fin 2) :
    b2.root i k =
      ((![![1, 0], ![0, 1], ![1, 1], ![1, 2], ![-1, 0], ![0, -1], ![-1, -1], ![-1, -2]] :
        Fin 8 → Fin 2 → ℤ) i k : ℚ) :=
  rfl

/-- The coroots of `b2` in the dual coordinates. -/
theorem b2_coroot (i : Fin 8) (k : Fin 2) :
    b2.coroot i k =
      ((![![2, -1], ![-2, 2], ![2, 0], ![0, 1], ![-2, 1], ![2, -2], ![-2, 0], ![0, -1]] :
        Fin 8 → Fin 2 → ℤ) i k : ℚ) :=
  rfl

/-- The simple roots of `b2Base` are `α₁` and `α₂`. -/
theorem b2Base_support : b2Base.support = {0, 1} := rfl

/-- The simple roots `α₁ = (1, 0)` and `α₂ = (0, 1)`, the short root `α₁ + α₂` and the long root
`α₁ + 2 α₂` of `b2`, with their coroots in the dual coordinates. -/
theorem b2_values :
    b2Base.support = {0, 1} ∧ b2.root 0 = ![1, 0] ∧ b2.root 1 = ![0, 1] ∧
      b2.root 2 = ![1, 1] ∧ b2.root 3 = ![1, 2] ∧ b2.coroot 0 = ![2, -1] ∧
      b2.coroot 1 = ![-2, 2] ∧ b2.coroot 2 = ![2, 0] ∧ b2.coroot 3 = ![0, 1] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [b2_root, b2_coroot]

/-- Two linearly dependent roots of `b2` are equal or opposite. -/
instance b2_isReduced : b2.IsReduced := by
  refine ⟨fun i j h => ?_⟩
  by_contra hne
  rw [not_or] at hne
  refine h (LinearIndependent.pair_iff.2 fun s t hst => ?_)
  have h0 := congrFun hst 0
  have h1 := congrFun hst 1
  obtain ⟨hne1, hne2⟩ := hne
  have e1 : ¬ (b2.root i 0 = b2.root j 0 ∧ b2.root i 1 = b2.root j 1) := fun e =>
    hne1 (funext fun k => by fin_cases k <;> [exact e.1; exact e.2])
  have e2 : ¬ (b2.root i 0 = -b2.root j 0 ∧ b2.root i 1 = -b2.root j 1) := fun e =>
    hne2 (funext fun k => by fin_cases k <;> [exact e.1; exact e.2])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b2_root] at h0 h1 e1 e2
  revert e1 e2 h0 h1
  fin_cases i <;> fin_cases j <;> simp <;> intros <;> constructor <;> linarith

/-- The reflection of `b2` in a root, in coordinates. -/
theorem b2_reflection_apply (i : Fin 8) (x : Fin 2 → ℚ) :
    b2.reflection i x = x - (x 0 * b2.coroot i 0 + x 1 * b2.coroot i 1) • b2.root i := by
  rw [RootPairing.reflection_apply, b2_coroot'_apply]

/-- The root pairing of type `B₂` is irreducible: a nonzero subspace of the plane stable under
the reflections in `α₁` and `α₂` contains both simple roots. -/
instance b2_isIrreducible : b2.IsIrreducible := by
  refine RootPairing.IsIrreducible.mk' b2 fun q hq hq0 => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff q).mp hq0
  have hr : ∀ i, ∀ x ∈ q, (x 0 * b2.coroot i 0 + x 1 * b2.coroot i 1) • b2.root i ∈ q := by
    intro i x hx
    have h1 : b2.reflection i x ∈ q := (Module.End.mem_invtSubmodule _).mp (hq i) hx
    rw [b2_reflection_apply] at h1
    have h2 := q.sub_mem hx h1
    rwa [sub_sub_cancel] at h2
  have hsmul : ∀ (c : ℚ) (w : Fin 2 → ℚ), c ≠ 0 → c • w ∈ q → w ∈ q := fun c w hc hw => by
    have := q.smul_mem c⁻¹ hw
    rwa [inv_smul_smul₀ hc] at this
  have h01 : b2.root 0 ∈ q ∧ b2.root 1 ∈ q := by
    by_cases hc0 : v 0 * b2.coroot 0 0 + v 1 * b2.coroot 0 1 = 0
    · have hc1 : v 0 * b2.coroot 1 0 + v 1 * b2.coroot 1 1 ≠ 0 := fun hc1 => by
        apply hv0
        simp only [b2_coroot] at hc0 hc1
        norm_num at hc0 hc1
        ext k
        fin_cases k
        · show v 0 = 0
          linarith
        · show v 1 = 0
          linarith
      have h1 : b2.root 1 ∈ q := hsmul _ _ hc1 (hr 1 v hv)
      have h2 := hr 0 _ h1
      have hcoef : b2.root 1 0 * b2.coroot 0 0 + b2.root 1 1 * b2.coroot 0 1 = -1 := by
        simp only [b2_root, b2_coroot]
        norm_num
      rw [hcoef] at h2
      exact ⟨hsmul _ _ (by norm_num) h2, h1⟩
    · have h0 : b2.root 0 ∈ q := hsmul _ _ hc0 (hr 0 v hv)
      have h2 := hr 1 _ h0
      have hcoef : b2.root 0 0 * b2.coroot 1 0 + b2.root 0 1 * b2.coroot 1 1 = -2 := by
        simp only [b2_root, b2_coroot]
        norm_num
      rw [hcoef] at h2
      exact ⟨h0, hsmul _ _ (by norm_num) h2⟩
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  have hy : y = y 0 • b2.root 0 + y 1 • b2.root 1 := by
    ext k
    fin_cases k <;> simp [b2_root]
  rw [hy]
  exact q.add_mem (q.smul_mem _ h01.1) (q.smul_mem _ h01.2)

/-- The long root `γ = α₁ + 2 α₂` is the highest root of `b2Base`: the difference of `γ` and any
root is a sum of simple roots. -/
theorem root_three_sub_mem (j : Fin 8) :
    b2.root 3 - b2.root j ∈ AddSubmonoid.closure (b2.root '' b2Base.support) := by
  have h0 : b2.root 0 ∈ AddSubmonoid.closure (b2.root '' b2Base.support) :=
    AddSubmonoid.subset_closure ⟨0, by simp [b2Base_support], rfl⟩
  have h1 : b2.root 1 ∈ AddSubmonoid.closure (b2.root '' b2Base.support) :=
    AddSubmonoid.subset_closure ⟨1, by simp [b2Base_support], rfl⟩
  have key : ∀ a c : ℕ, b2.root 3 - b2.root j = a • b2.root 0 + c • b2.root 1 →
      b2.root 3 - b2.root j ∈ AddSubmonoid.closure (b2.root '' b2Base.support) := fun a c e => by
    rw [e]
    exact add_mem (nsmul_mem h0 a) (nsmul_mem h1 c)
  fin_cases j
  · exact key 0 2 (by ext k; fin_cases k <;> simp [b2_root])
  · exact key 1 1 (by ext k; (fin_cases k <;> simp [b2_root]); norm_num)
  · exact key 0 1 (by ext k; (fin_cases k <;> simp [b2_root]); norm_num)
  · exact key 0 0 (by ext k; fin_cases k <;> simp [b2_root])
  · exact key 2 2 (by ext k; (fin_cases k <;> simp [b2_root]); norm_num)
  · exact key 1 3 (by ext k; (fin_cases k <;> simp [b2_root]); norm_num)
  · exact key 2 3 (by ext k; fin_cases k <;> simp [b2_root] <;> norm_num)
  · exact key 2 4 (by ext k; fin_cases k <;> simp [b2_root] <;> norm_num)

/-- The affine reflection `s_{α,n}` of the space of the coroots of `b2`, in coordinates:
`s_{α,n}(x) = x - (⟨α, x⟩ - n) α^∨`. -/
theorem flip_affineReflection_apply (i : Fin 8) (m : ℤ) (x : Fin 2 → ℚ) :
    b2.flip.affineReflection i m x =
      x - (x 0 * b2.root i 0 + x 1 * b2.root i 1 - m) • b2.coroot i := by
  rw [RootPairing.affineReflection_apply, RootPairing.reflection_apply]
  have h : b2.flip.coroot' i x = x 0 * b2.root i 0 + x 1 * b2.root i 1 := by
    simp [RootPairing.coroot', b2, ofTables, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [h]
  ext k
  simp only [RootPairing.flip_root, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [zsmul_eq_mul]
  ring

/-- The reflection `s_{α₁,0}` is `(x₀, x₁) ↦ (-x₀, x₀ + x₁)`. -/
theorem flip_affineReflection_zero_zero (x : Fin 2 → ℚ) :
    b2.flip.affineReflection 0 0 x = ![-x 0, x 0 + x 1] := by
  rw [flip_affineReflection_apply]
  ext k
  fin_cases k <;> simp [b2_root, b2_coroot] <;> ring

/-- The reflection `s_{α₂,0}` is `(x₀, x₁) ↦ (x₀ + 2 x₁, -x₁)`. -/
theorem flip_affineReflection_one_zero (x : Fin 2 → ℚ) :
    b2.flip.affineReflection 1 0 x = ![x 0 + 2 * x 1, -x 1] := by
  rw [flip_affineReflection_apply]
  ext k
  fin_cases k <;> simp [b2_root, b2_coroot] <;> ring

/-- The reflection `s_{γ,1}` in the highest root `γ = α₁ + 2 α₂` is
`(x₀, x₁) ↦ (x₀, 1 - x₀ - x₁)`. -/
theorem flip_affineReflection_three_one (x : Fin 2 → ℚ) :
    b2.flip.affineReflection 3 1 x = ![x 0, 1 - x 0 - x 1] := by
  rw [flip_affineReflection_apply]
  ext k
  fin_cases k <;> simp [b2_root, b2_coroot]
  ring

/-- The reflection `s_{γ,1}` in the highest root `γ = α₁ + 2 α₂`, with `γ^∨ = (0, 1)`, by the
formula `x ↦ x - (⟨γ, x⟩ - 1) γ^∨`. -/
theorem flip_affineReflection_three_one_eq_sub (x : Fin 2 → ℚ) :
    b2.flip.affineReflection 3 1 x = x - (x 0 + 2 * x 1 - 1) • ![0, 1] := by
  rw [flip_affineReflection_apply]
  ext k
  fin_cases k <;> simp [b2_root, b2_coroot, mul_comm]

/-- The reflection `s_{β,1}` in the highest short root `β = α₁ + α₂`, with `β^∨ = (2, 0)`, by
the formula `x ↦ x - (⟨β, x⟩ - 1) β^∨`. -/
theorem flip_affineReflection_two_one_eq_sub (x : Fin 2 → ℚ) :
    b2.flip.affineReflection 2 1 x = x - (x 0 + x 1 - 1) • ![2, 0] := by
  rw [flip_affineReflection_apply]
  ext k
  fin_cases k <;> simp [b2_root, b2_coroot]

/-- The set `Ŝ` of `b2Base` with the highest root `γ = α₁ + 2 α₂` consists of `s_{α₁,0}`,
`s_{α₂,0}` and `s_{γ,1}`. -/
theorem image_support_union_eq :
    (fun i => b2.flip.affineReflection i 0) '' b2Base.support ∪ {b2.flip.affineReflection 3 1} =
      {b2.flip.affineReflection 0 0, b2.flip.affineReflection 1 0,
        b2.flip.affineReflection 3 1} := by
  rw [b2Base_support]
  ext f
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    Set.union_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The value at the origin of the reflection `s_{α,1}` is the coroot `α^∨`. -/
theorem flip_affineReflection_one_zero_apply (i : Fin 8) :
    b2.flip.affineReflection i 1 0 = b2.coroot i := by
  rw [flip_affineReflection_apply]
  ext k
  simp

/-- The reflections `s_{α₁,1}`, `s_{α₂,1}` and `s_{β,1}`, with `β = α₁ + α₂` the highest short
root, are not in the set `Ŝ` of `b2Base`: they do not fix the origin and do not send it to
`γ^∨`. -/
theorem flip_affineReflection_one_notMem {i : Fin 8} (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    b2.flip.affineReflection i 1 ∉
      ({b2.flip.affineReflection 0 0, b2.flip.affineReflection 1 0,
        b2.flip.affineReflection 3 1} : Set ((Fin 2 → ℚ) ≃ᵃ[ℚ] (Fin 2 → ℚ))) := by
  intro h
  have h0 : b2.coroot i = 0 ∨ b2.coroot i = ![0, 1] := by
    rcases h with h | h | h
    · left
      rw [← flip_affineReflection_one_zero_apply, h, flip_affineReflection_zero_zero]
      ext k
      fin_cases k <;> simp
    · left
      rw [← flip_affineReflection_one_zero_apply, h, flip_affineReflection_one_zero]
      ext k
      fin_cases k <;> simp
    · right
      rw [← flip_affineReflection_one_zero_apply, h, flip_affineReflection_three_one]
      ext k
      fin_cases k <;> simp
  rcases h0 with h0 | h0
  · have := congrFun h0 0
    rcases hi with rfl | rfl | rfl <;> simp [b2_coroot] at this
  · have := congrFun h0 0
    rcases hi with rfl | rfl | rfl <;> simp [b2_coroot] at this

/-- The reflections `s_{α₁,0}` and `s_{γ,1}` commute and are distinct: their product has order
`2`. -/
theorem orderOf_zero_mul_three :
    orderOf (b2.flip.affineReflection 0 0 * b2.flip.affineReflection 3 1) = 2 := by
  refine orderOf_eq_prime ?_ ?_
  · refine AffineEquiv.ext fun x => ?_
    simp only [pow_two, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
      flip_affineReflection_zero_zero, flip_affineReflection_three_one]
    ext k
    fin_cases k <;> simp
    ring
  · intro h
    have := congrFun (DFunLike.congr_fun h 0) 1
    simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
      flip_affineReflection_zero_zero, flip_affineReflection_three_one] at this
    simp at this

/-- The product of the reflections `s_{α₁,0}` and `s_{α₂,0}` has order `4`. -/
theorem orderOf_zero_mul_one :
    orderOf (b2.flip.affineReflection 0 0 * b2.flip.affineReflection 1 0) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · intro h
    have := congrFun (DFunLike.congr_fun h ![1, 0]) 0
    simp only [pow_one, pow_two, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one,
      id_eq, flip_affineReflection_zero_zero, flip_affineReflection_one_zero] at this
    simp at this
  · refine AffineEquiv.ext fun x => ?_
    simp only [show (2 : ℕ) ^ (1 + 1) = 4 from rfl, pow_succ, pow_zero, one_mul,
      AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
      flip_affineReflection_zero_zero, flip_affineReflection_one_zero]
    ext k
    fin_cases k <;> simp <;> ring

/-- The product of the reflections `s_{α₂,0}` and `s_{γ,1}` has order `4`. -/
theorem orderOf_one_mul_three :
    orderOf (b2.flip.affineReflection 1 0 * b2.flip.affineReflection 3 1) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
  · intro h
    have := congrFun (DFunLike.congr_fun h 0) 0
    simp only [pow_one, pow_two, AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one,
      id_eq, flip_affineReflection_three_one, flip_affineReflection_one_zero] at this
    simp at this
    norm_num at this
  · refine AffineEquiv.ext fun x => ?_
    simp only [show (2 : ℕ) ^ (1 + 1) = 4 from rfl, pow_succ, pow_zero, one_mul,
      AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.coe_one, id_eq,
      flip_affineReflection_three_one, flip_affineReflection_one_zero]
    ext k
    fin_cases k <;> simp <;> ring

end AffineWeylRankTwo
