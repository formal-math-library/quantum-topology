/-
The lower central series of a group and the degree filtration of the units of a graded
completion.
-/
import Canon.Lemmas.GroupTheory.MagnusLie

/-!
# The lower central series and the degree filtration of a graded completion

Let `ρ` be a homomorphism from a group `G` to the units of the completion of a graded algebra
such that every series `ρ g` has the constant term `1`.  Then `ρ` carries the lower central
series of `G` into the filtration of the completion by the degree: for `g` in the term
`F_{k+1}` of the lower central series (index `k` in Mathlib), the series `ρ g` is `1` plus terms
of degree at least `k + 1`.  This holds because the commutator of a series which is `1` plus
terms of degree at least `m` and one which is `1` plus terms of degree at least `n` is `1` plus
terms of degree at least `m + n`.

## Main results

* `GradedCompletion.sub_one_mem_degreeGE_of_mem_lowerCentralSeries`: the lower central series
  goes into the degree filtration.
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- A series with the constant term `1` is `1` plus terms of positive degree. -/
theorem sub_one_mem_degreeGE_one {x : GradedCompletion 𝒜} (hx : component 𝒜 0 x = 1) :
    x - 1 ∈ degreeGE 𝒜 1 := by
  refine mem_degreeGE.mpr fun d hd => ?_
  obtain rfl : d = 0 := by omega
  rw [map_sub, hx, component_zero_one, sub_self]

/-- A right inverse of a series with the constant term `1` has the constant term `1`. -/
theorem component_zero_of_mul_eq_one {x y : GradedCompletion 𝒜} (h : x * y = 1)
    (hx : component 𝒜 0 x = 1) : component 𝒜 0 y = 1 := by
  have h1 := congrArg (component 𝒜 0) h
  rwa [component_zero_mul, hx, one_mul, component_zero_one] at h1

variable {G : Type*} [Group G] {ρ : G →* (GradedCompletion 𝒜)ˣ}

/-- **The lower central series goes into the degree filtration.**  Let `ρ` be a homomorphism from
a group to the units of the completion of a graded algebra such that every series `ρ g` has the
constant term `1`.  For `g` in the term of index `k` of the lower central series, the series
`ρ g` is `1` plus terms of degree at least `k + 1`. -/
theorem sub_one_mem_degreeGE_of_mem_lowerCentralSeries
    (h0 : ∀ g, component 𝒜 0 (ρ g : GradedCompletion 𝒜) = 1) (k : ℕ) {g : G}
    (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries k) :
    (ρ g : GradedCompletion 𝒜) - 1 ∈ degreeGE 𝒜 (k + 1) := by
  have hinv : ∀ a : G, (ρ a : GradedCompletion 𝒜) * (ρ a⁻¹ : (GradedCompletion 𝒜)ˣ) = 1 :=
    fun a => by rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  induction k generalizing g with
  | zero => exact sub_one_mem_degreeGE_one (h0 g)
  | succ k ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, -, rfl⟩ := hx
      rw [commutatorElement_def, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
        Units.val_mul, commutator_sub_one_eq (hinv a) (hinv b)]
      have hc : ((ρ a : GradedCompletion 𝒜) - 1) * ((ρ b : GradedCompletion 𝒜) - 1) -
          ((ρ b : GradedCompletion 𝒜) - 1) * ((ρ a : GradedCompletion 𝒜) - 1) ∈
            degreeGE 𝒜 (k + 1 + 1) :=
        Submodule.sub_mem _ (mul_mem_degreeGE (ih ha) (sub_one_mem_degreeGE_one (h0 b)))
          (by
            rw [add_comm (k + 1) 1]
            exact mul_mem_degreeGE (sub_one_mem_degreeGE_one (h0 b)) (ih ha))
      have := mul_mem_degreeGE hc (show (ρ a⁻¹ : GradedCompletion 𝒜) *
        (ρ b⁻¹ : (GradedCompletion 𝒜)ˣ) ∈ degreeGE 𝒜 0 by simp)
      rwa [add_zero] at this
    | one =>
      rw [map_one, Units.val_one, sub_self]
      exact Submodule.zero_mem _
    | mul x y _ _ hx hy =>
      rw [map_mul, Units.val_mul]
      exact sub_one_mul_mem_degreeGE hx hy
    | inv x _ hx => exact sub_one_mem_degreeGE_of_mul_eq_one (hinv x) hx

end GradedCompletion
