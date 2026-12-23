/-
Uniform approximation of odd functions on a compact space.
-/
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Approximation of odd functions

The theorem of Stone and Weierstrass for an algebra of continuous functions that need not separate
all points, and for functions that change their sign under an involution.

## Main results

* `WebFoams.exists_mem_abs_sub_lt`: a continuous function whose values are told apart by an algebra
  of continuous functions is a uniform limit of functions of this algebra.
* `WebFoams.exists_odd_mem_abs_sub_lt`: an odd one is a uniform limit of odd ones.
-/

namespace WebFoams

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {A : Subalgebra ℝ C(X, ℝ)} {f : C(X, ℝ)}
  {ε : ℝ}

/-- **Uniform approximation.**  If the algebra `A` tells apart all points at which `f` has different
values, there are functions in `A` as near to `f` as one likes. -/
theorem exists_mem_abs_sub_lt (hf : ∀ x y, f x ≠ f y → ∃ g ∈ A, g x ≠ g y) (hε : 0 < ε) :
    ∃ g ∈ A, ∀ x, |g x - f x| < ε := by
  let s : Setoid X :=
    { r := fun x y => ∀ g ∈ A, g x = g y
      iseqv := ⟨fun _ _ _ => rfl, fun h g hg => (h g hg).symm,
        fun h h' g hg => (h g hg).trans (h' g hg)⟩ }
  let π : C(X, Quotient s) := ⟨Quotient.mk s, continuous_quotient_mk'⟩
  let B : Subalgebra ℝ C(Quotient s, ℝ) := A.comap (ContinuousMap.compRightAlgHom ℝ ℝ π)
  have hB : B.SeparatesPoints := by
    intro x y
    induction x using Quotient.inductionOn with | _ x
    induction y using Quotient.inductionOn with | _ y
    intro h
    obtain ⟨g, hg, hne⟩ : ∃ g ∈ A, g x ≠ g y := by
      by_contra! h'
      exact h (Quotient.sound h')
    exact ⟨_, ⟨⟨Quotient.lift g fun a b h => h g hg, g.continuous.quotient_lift _⟩, hg, rfl⟩, hne⟩
  have hf' (x y : X) (h : x ≈ y) : f x = f y := by
    by_contra hne
    obtain ⟨g, hg, h'⟩ := hf x y hne
    exact h' (h g hg)
  obtain ⟨⟨g, hg⟩, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints B hB
    (Quotient.lift f hf') (f.continuous.quotient_lift hf') ε hε
  exact ⟨g.comp π, hg, fun x => h (π x)⟩

/-- **Uniform approximation of odd functions.**  If `f` changes its sign under the involution `σ`
and `A` is stable under it, there are such functions in `A`. -/
theorem exists_odd_mem_abs_sub_lt {σ : C(X, X)} (hσ : ∀ x, σ (σ x) = x)
    (hA : ∀ g ∈ A, g.comp σ ∈ A) (hf : ∀ x y, f x ≠ f y → ∃ g ∈ A, g x ≠ g y)
    (hfσ : ∀ x, f (σ x) = -f x) (hε : 0 < ε) :
    ∃ g ∈ A, (∀ x, g (σ x) = -g x) ∧ ∀ x, |g x - f x| < ε := by
  obtain ⟨g, hg, h⟩ := exists_mem_abs_sub_lt hf hε
  refine ⟨(1 / 2 : ℝ) • (g - g.comp σ), A.smul_mem (A.sub_mem hg (hA g hg)) _, fun x => ?_,
    fun x => ?_⟩
  · simp [hσ, ← mul_neg]
  · have h1 := h x
    have h2 := h (σ x)
    rw [hfσ] at h2
    simp only [ContinuousMap.coe_smul, ContinuousMap.coe_sub, ContinuousMap.coe_comp, Pi.smul_apply,
      Pi.sub_apply, Function.comp_apply, smul_eq_mul]
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith

end WebFoams
