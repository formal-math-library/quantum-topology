/-
Systems of signs form a smooth affine scheme.
-/
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Systems of signs

Over a field of characteristic zero, families of square roots of one with relations that say that a
product of two of them is a third are the points of a smooth affine scheme.

## Main results

* `SatakeTheory.exists_signAlgebra`
-/

open MvPolynomial

universe u

namespace SatakeTheory

/-- Square roots of one, indexed by a finite set, with relations that products of two of them are
third ones, are the points of a smooth algebra. -/
theorem exists_signAlgebra (k : Type u) [Field k] [CharZero k] (I : Type) [Finite I]
    (T : Set (I × I × I)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra.Smooth k C) (ε : I → C),
      (∀ i, ε i * ε i = 1) ∧ (∀ t ∈ T, ε t.1 * ε t.2.1 = ε t.2.2) ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (δ : I → R), (∀ i, δ i * δ i = 1) →
        (∀ t ∈ T, δ t.1 * δ t.2.1 = δ t.2.2) → ∃! γ : C →ₐ[k] R, ∀ i, γ (ε i) = δ i := by
  let J : Ideal (MvPolynomial I k) := Ideal.span
    (Set.range (fun i => X i * X i - 1) ∪ (fun t => X t.1 * X t.2.1 - X t.2.2) '' T)
  let ε (i : I) : MvPolynomial I k ⧸ J := Ideal.Quotient.mk J (X i)
  have h₁ (i : I) : ε i * ε i = 1 :=
    Ideal.Quotient.eq.2 (Ideal.subset_span (.inl ⟨i, rfl⟩))
  have h₂ : ∀ t ∈ T, ε t.1 * ε t.2.1 = ε t.2.2 := fun t ht =>
    Ideal.Quotient.eq.2 (Ideal.subset_span (.inr ⟨t, ht, rfl⟩))
  have hu (R : Type u) [CommRing R] [Algebra k R] (δ : I → R) (hδ : ∀ i, δ i * δ i = 1)
      (hT : ∀ t ∈ T, δ t.1 * δ t.2.1 = δ t.2.2) :
      ∃! γ : MvPolynomial I k ⧸ J →ₐ[k] R, ∀ i, γ (ε i) = δ i := by
    have hJ : J ≤ RingHom.ker (aeval δ : MvPolynomial I k →ₐ[k] R) := by
      refine Ideal.span_le.2 ?_
      rintro _ (⟨i, rfl⟩ | ⟨t, ht, rfl⟩)
      · simp [RingHom.mem_ker, hδ]
      · simp [RingHom.mem_ker, hT t ht]
    refine ⟨Ideal.Quotient.liftₐ J (aeval δ) hJ, fun i => aeval_X δ i, fun γ hγ => ?_⟩
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => ?_)
    exact (hγ i).trans (aeval_X δ i).symm
  have hs : Algebra.FormallySmooth k (MvPolynomial I k ⧸ J) := by
    refine .of_comp_surjective fun B _ _ N hN f => ?_
    have hN' {x y : B} (hx : x ∈ N) (hy : y ∈ N) : x * y = 0 :=
      (Submodule.mem_bot B).1 (hN ▸ pow_two N ▸ Ideal.mul_mem_mul hx hy)
    choose b hb using fun i => Ideal.Quotient.mk_surjective (I := N) (f (ε i))
    let h : B := algebraMap k B (1 / 2)
    have hh : 2 * h = 1 := by
      rw [← map_ofNat (algebraMap k B), ← map_mul, mul_one_div_cancel two_ne_zero, map_one]
    have hn (i : I) : b i * b i - 1 ∈ N := Ideal.Quotient.eq.1 (by
      rw [map_mul, hb, ← map_mul, h₁, map_one, map_one])
    let c (i : I) : B := b i * (1 - (b i * b i - 1) * h)
    have hc (i : I) : Ideal.Quotient.mk N (c i) = f (ε i) := by
      rw [map_mul, map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hn i), zero_mul, sub_zero,
        map_one, mul_one, hb]
    have hc₁ (i : I) : c i * c i = 1 := by
      linear_combination (-2 * h + h * h + h * h * (b i * b i - 1)) * hN' (hn i) (hn i) -
        (b i * b i - 1) * hh
    have hc₂ (t) (ht : t ∈ T) : c t.1 * c t.2.1 = c t.2.2 := by
      have hm : c t.1 * c t.2.1 - c t.2.2 ∈ N := Ideal.Quotient.eq.1 (by
        rw [map_mul, hc, hc, hc, ← map_mul, h₂ t ht])
      linear_combination h * c t.2.2 * (c t.2.1 * c t.2.1 * hc₁ t.1 + hc₁ t.2.1 - hc₁ t.2.2 -
        hN' hm hm) - (c t.1 * c t.2.1 - c t.2.2) * (hh + 2 * h * hc₁ t.2.2)
    obtain ⟨γ, hγ, -⟩ := hu B c hc₁ hc₂
    refine ⟨γ, Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i => ?_)⟩
    exact (congrArg (Ideal.Quotient.mk N) (hγ i)).trans (hc i)
  exact ⟨_, _, _, ⟨hs, (Algebra.FinitePresentation.of_finiteType).1 inferInstance⟩, ε, h₁, h₂, hu⟩

end SatakeTheory
