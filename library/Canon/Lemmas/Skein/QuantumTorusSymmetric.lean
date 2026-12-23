import Canon.Lemmas.Skein.QuantumTorus
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Abel

/-!
# The symmetric part of a quantum torus: splitting and bases

The involution `sigma` of `Skein.QuantumTorus R q ω` has order two. When `2` is invertible the
quantum torus is the direct sum of the symmetric part (the fixed elements) and the antisymmetric
part (the elements that `sigma` negates). The symmetric elements `e a + e (-a)`, with `a` running
over a set that meets each pair `{a, -a}` once, are linearly independent, and they form a basis
of the symmetric part.

## Main results

* `Skein.QuantumTorus.sigma_sigma`, `Skein.QuantumTorus.sigma_unique`
* `Skein.QuantumTorus.isCompl_symmetric_antisymmetric`
* `Skein.QuantumTorus.linearIndependent_threaded`, `Skein.QuantumTorus.span_threaded_eq`
-/

namespace Skein

namespace QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- The involution `sigma` is its own inverse. -/
theorem sigma_sigma (x : QuantumTorus R q ω) : sigma q ω (sigma q ω x) = x := by
  have h : ((sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω).comp
      (sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω)) = AlgHom.id R _ :=
    algHom_ext fun a => by simp [sigma_e]
  exact congrArg (fun f => f x) h

/-- `sigma` is the only algebra map of the quantum torus to itself sending each `e a` to
`e (-a)`. -/
theorem sigma_unique (f : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω)
    (hf : ∀ a, f (e q ω a) = e q ω (-a)) :
    f = (sigma q ω : QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω) :=
  algHom_ext fun a => (hf a).trans (sigma_e a).symm

/-- The symmetric part is the eigenspace of `sigma` for the eigenvalue `1`. -/
theorem symmetricSubalgebra_toSubmodule_eq_eigenspace :
    Subalgebra.toSubmodule (symmetricSubalgebra q ω) =
      Module.End.eigenspace (sigma q ω).toLinearMap 1 := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_symmetricSubalgebra, Module.End.mem_eigenspace_iff, one_smul]
  rfl

/-- When `2` is invertible the quantum torus is the direct sum of its symmetric part and its
antisymmetric part, the eigenspace of `sigma` for the eigenvalue `-1`. -/
theorem isCompl_symmetric_antisymmetric [Invertible (2 : R)] :
    IsCompl (Subalgebra.toSubmodule (symmetricSubalgebra q ω))
      (Module.End.eigenspace (sigma q ω).toLinearMap (-1)) := by
  have hanti : ∀ x : QuantumTorus R q ω,
      x ∈ Module.End.eigenspace (sigma q ω).toLinearMap (-1) ↔ sigma q ω x = -x := by
    intro x
    rw [Module.End.mem_eigenspace_iff, neg_smul, one_smul]
    rfl
  have hhalf : ∀ x : QuantumTorus R q ω, (⅟2 : R) • (x + x) = x := by
    intro x
    rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    rw [Subalgebra.mem_toSubmodule, mem_symmetricSubalgebra] at hx
    rw [hanti, hx] at hx'
    have h2 : x + x = 0 := by
      nth_rewrite 1 [hx']
      exact neg_add_cancel x
    rw [← hhalf x, h2, smul_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [Submodule.mem_sup]
    refine ⟨(⅟2 : R) • (x + sigma q ω x), ?_, (⅟2 : R) • (x - sigma q ω x), ?_, ?_⟩
    · rw [Subalgebra.mem_toSubmodule, mem_symmetricSubalgebra, map_smul, map_add, sigma_sigma,
        add_comm]
    · rw [hanti, map_smul, map_sub, sigma_sigma, ← neg_sub x (sigma q ω x), smul_neg]
    · rw [← smul_add, show x + sigma q ω x + (x - sigma q ω x) = x + x by abel, hhalf]

/-- The symmetric elements `e a + e (-a)`, for `a` in a set `S` that contains no pair `a`, `-a`
other than `0`, `0`, are linearly independent, provided `2` is not a zero divisor. -/
theorem linearIndependent_threaded (S : Set Λ) (hS : ∀ a ∈ S, -a ∈ S → a = 0)
    (h2 : ∀ r : R, 2 * r = 0 → r = 0) :
    LinearIndependent R (fun a : S => (threaded q ω (a : Λ) : QuantumTorus R q ω)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg j hj
  have h1 := congrArg (fun x => (basis q ω).repr x (j : Λ)) hg
  simp only [map_sum, map_smul, coe_threaded, map_add, repr_e, map_zero, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul,
    Finsupp.zero_apply] at h1
  rw [Finset.sum_eq_single j] at h1
  · by_cases hjj : -(j : Λ) = j
    · rw [if_pos rfl, if_pos hjj, ← two_mul, mul_comm] at h1
      have : (2 : R) * g j = 0 := by rw [← h1]; ring
      exact h2 _ this
    · rw [if_pos rfl, if_neg hjj, add_zero, mul_one] at h1
      exact h1
  · intro i _ hij
    have hne : (i : Λ) ≠ j := fun h => hij (Subtype.ext h)
    rw [if_neg hne]
    by_cases hneg : -(i : Λ) = j
    · exfalso
      have hj0 : (j : Λ) = 0 := hS j j.2 (by rw [← hneg, neg_neg]; exact i.2)
      apply hne
      rw [hj0] at hneg ⊢
      exact neg_eq_zero.mp hneg
    · rw [if_neg hneg, add_zero, mul_zero]
  · intro hj'
    exact absurd hj hj'

/-- If the set `S` contains `a` or `-a` for every `a`, the symmetric elements `e a + e (-a)`
with `a` in `S` span the same submodule as all of them. -/
theorem span_threaded_eq (S : Set Λ) (hS : ∀ a, a ∈ S ∨ -a ∈ S) :
    Submodule.span R (Set.range fun a : S => (threaded q ω (a : Λ) : QuantumTorus R q ω)) =
      Submodule.span R (Set.range fun a : Λ => (threaded q ω a : QuantumTorus R q ω)) := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨a, rfl⟩
    exact ⟨a, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rcases hS a with h | h
    · exact Submodule.subset_span ⟨⟨a, h⟩, rfl⟩
    · refine Submodule.subset_span ⟨⟨-a, h⟩, ?_⟩
      show (threaded q ω (-a) : QuantumTorus R q ω) = threaded q ω a
      rw [threaded_neg]

/-- When `2` is invertible and the set `S` meets each pair `a`, `-a` exactly once (so `Λ` has no
element of order two), the symmetric elements `e a + e (-a)` with `a` in `S` form a basis of the
symmetric part. -/
noncomputable def threadedBasis [Invertible (2 : R)] (S : Set Λ) (hS : ∀ a, a ∈ S ∨ -a ∈ S)
    (hS' : ∀ a ∈ S, -a ∈ S → a = 0) : Module.Basis S R (symmetricSubalgebra q ω) :=
  Module.Basis.mk (v := fun a : S => threaded q ω (a : Λ))
    (LinearIndependent.of_comp (symmetricSubalgebra q ω).val.toLinearMap
      (linearIndependent_threaded S hS' fun r hr => by
        rw [← one_mul r, ← invOf_mul_self (2 : R), mul_assoc, hr, mul_zero]))
    (by
      have h2 : ∀ a : Λ, a + a = 0 → a = 0 := by
        intro a ha
        have hneg : -a = a := neg_eq_of_add_eq_zero_left ha
        have ha' : a ∈ S := by
          rcases hS a with h | h
          · exact h
          · rwa [hneg] at h
        exact hS' a ha' (by rwa [hneg])
      rintro x -
      have hx : (x : QuantumTorus R q ω) ∈
          Submodule.span R (Set.range fun a : S => (threaded q ω (a : Λ) : QuantumTorus R q ω)) := by
        rw [span_threaded_eq S hS, ← symmetricSubalgebra_toSubmodule_of_invertible h2]
        exact x.2
      have hmap : Submodule.span R (Set.range fun a : S => (threaded q ω (a : Λ) :
          QuantumTorus R q ω)) = (Submodule.span R (Set.range fun a : S => threaded q ω (a : Λ))).map
            (symmetricSubalgebra q ω).val.toLinearMap := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [hmap] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = x := Subtype.ext hyx
      rw [← this]
      exact hy)

/-- The vectors of `threadedBasis` are the symmetric elements `e a + e (-a)`. -/
theorem threadedBasis_apply [Invertible (2 : R)] (S : Set Λ) (hS : ∀ a, a ∈ S ∨ -a ∈ S)
    (hS' : ∀ a ∈ S, -a ∈ S → a = 0) (a : S) :
    threadedBasis (q := q) (ω := ω) S hS hS' a = threaded q ω (a : Λ) := by
  simp [threadedBasis]

end QuantumTorus

end Skein
