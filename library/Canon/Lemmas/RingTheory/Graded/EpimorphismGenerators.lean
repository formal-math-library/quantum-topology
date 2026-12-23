import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Homogeneous elements that determine all maps are generators

Let `A` be an algebra graded by the natural numbers, with scalars in degree zero.  If maps of
algebras from `A` that agree at some homogeneous elements are equal, then these elements generate
`A`.

## Main results

* `GradedAlgebra.adjoin_eq_top_of_forall_algHom_eq`
-/

universe u

namespace GradedAlgebra

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

/-- **Homogeneous elements that determine all maps of algebras generate.** -/
theorem adjoin_eq_top_of_forall_algHom_eq (h₀ : 𝒜 0 ≤ 1) {s : Set A}
    (hs : ∀ a ∈ s, SetLike.IsHomogeneousElem 𝒜 a)
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (f g : A →ₐ[k] R), Set.EqOn f g s → f = g) :
    Algebra.adjoin k s = ⊤ := by
  let t : Set A := {a ∈ s | ∃ n, n ≠ 0 ∧ a ∈ 𝒜 n}
  let I : Ideal A := Ideal.span t
  let g : A →ₐ[k] A ⧸ I := (Ideal.Quotient.mkₐ k I).comp
    { GradedRing.projZeroRingHom 𝒜 with
      commutes' := fun r => DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) }
  have hg : Ideal.Quotient.mkₐ k I = g := h _ _ _ fun a ha => by
    obtain ⟨n, hn⟩ := hs a ha
    obtain rfl | h0 := eq_or_ne n 0
    · exact congrArg (Ideal.Quotient.mk I) (DirectSum.decompose_of_mem_same 𝒜 hn).symm
    · have hat : a ∈ t := ⟨ha, n, h0, hn⟩
      refine (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hat)).trans ?_
      refine ((congrArg (Ideal.Quotient.mk I) ?_).trans (map_zero _)).symm
      exact DirectSum.decompose_of_mem_ne 𝒜 hn h0
  have hI {n : ℕ} (hn : n ≠ 0) {a : A} (ha : a ∈ 𝒜 n) : a ∈ I := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun hg a).trans ?_)
    exact (congrArg (Ideal.Quotient.mk I) (DirectSum.decompose_of_mem_ne 𝒜 ha hn)).trans
      (map_zero _)
  have key (n : ℕ) : ∀ a ∈ 𝒜 n, a ∈ Algebra.adjoin k s := by
    induction n using Nat.strong_induction_on with
    | _ n ih => ?_
    intro a ha
    obtain rfl | hn := eq_or_ne n 0
    · obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (h₀ ha)
      exact Subalgebra.algebraMap_mem _ r
    suffices H : ∀ b ∈ I, (DirectSum.decompose 𝒜 b n : A) ∈ Algebra.adjoin k s by
      simpa [DirectSum.decompose_of_mem_same 𝒜 ha] using H a (hI hn ha)
    intro b hb
    induction hb using Submodule.closure_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [DirectSum.decompose_add]; exact add_mem hx hy
    | smul_mem c x hx =>
      obtain ⟨hx, m, hm, hm'⟩ := hx
      rw [smul_eq_mul]
      by_cases hmn : m ≤ n
      · rw [DirectSum.coe_decompose_mul_of_right_mem_of_le 𝒜 hm' hmn]
        exact mul_mem (ih _ (by omega) _ (SetLike.coe_mem _)) (Algebra.subset_adjoin hx)
      · rw [DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hm' hmn]
        exact zero_mem _
  refine eq_top_iff.2 fun a _ => ?_
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  exact sum_mem fun n _ => key n _ (SetLike.coe_mem _)

end GradedAlgebra
