/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.SixOperations.Tensor.Chart

/-!
# Differences of coordinates on pairs of operators

Let `D` be a ring of operators with a frame over coordinates `xₗ`.  The differences
`xₗ ⊗ 1 - 1 ⊗ xₗ` form a regular sequence on `D ⊗ D`, since they do on the functions.  This is
stated for the ring of pairs over a smaller open set, with the coordinates of the larger one.

## Main statements

* `SatakeTheory.SixOperations.areRegularDifferences`
-/

noncomputable section

universe u

open TensorProduct DerivedGeometry

namespace SatakeTheory.SixOperations

/-- A function that is no zero divisor modulo others is regular modulo them on a ring of
operators. -/
theorem isRegularModulo_coeff {R E ι : Type*} [CommRing R] [Ring E] {N : ℕ}
    (Φ : DifferentialFrame R E N) [Fintype ι] (a : ι → R) (b : R)
    (h : ∀ q, b * q ∈ Ideal.span (Set.range a) → q ∈ Ideal.span (Set.range a)) :
    IsRegularModulo (fun l => Φ.coeff (a l)) (Φ.coeff b) := by
  rintro r ⟨z, hz⟩
  have hC : Ideal.span (Set.range fun l => MvPolynomial.C (a l)) =
      (Ideal.span (Set.range a)).map (MvPolynomial.C : R →+* MvPolynomial (Fin N) R) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨s, rfl⟩ := Φ.nf.surjective r
  have hs : MvPolynomial.C b * s = ∑ l, MvPolynomial.C (a l) * Φ.nf.symm (z l) :=
    Φ.nf.injective (by
      simpa only [smul_eq_mul, map_sum, Φ.nf_C_mul, AddEquiv.apply_symm_apply] using hz)
  have hs' : s ∈ Ideal.span (Set.range fun l => MvPolynomial.C (a l)) := by
    rw [hC, MvPolynomial.mem_map_C_iff]
    refine fun m => h _ ?_
    rw [← MvPolynomial.coeff_C_mul, hs]
    refine MvPolynomial.mem_map_C_iff.1 ?_ m
    rw [← hC]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs'
  refine ⟨fun l => Φ.nf (y l), ?_⟩
  simp only [smul_eq_mul, ← hy, map_sum, ← Φ.nf_C_mul, mul_comm]

/-- Regular elements are kept by isomorphisms. -/
theorem IsRegularModulo.map_ringEquiv {A B ι : Type*} [Ring A] [Ring B] [Fintype ι] (e : A ≃+* B)
    {a : ι → A} {b : A} (h : IsRegularModulo a b) : IsRegularModulo (fun i => e (a i)) (e b) := by
  rintro r ⟨z, hz⟩
  obtain ⟨y, hy⟩ := h (e.symm r) ⟨fun i => e.symm (z i), e.injective (by
    simpa only [smul_eq_mul, map_mul, map_sum, RingEquiv.apply_symm_apply] using hz)⟩
  refine ⟨fun i => e (y i), e.symm.injective ?_⟩
  simpa only [smul_eq_mul, map_mul, map_sum, RingEquiv.symm_apply_apply] using hy

/-- Ring maps from pairs of operators. -/
abbrev PairsHom (k D B : Type*) [Field k] [Ring D] [Algebra k D] [Ring B] : Type _ :=
  D ⊗[k] D →+* B

variable {k A D A' D' : Type u} [Field k] [CommRing A] [Algebra k A] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame A D n}

/-- The differences of the coordinates are regular over a smaller open set. -/
def AreRegularDifferences (hk : ∀ a, Φ.coeff (algebraMap k A a) = algebraMap k D a)
    (c : CoordinateSystem k A (Fin n)) {B B' : RingCat.{u}} (β : PairsHom k D B) (r : B ⟶ B') :
    Prop :=
  ∀ j : Fin n, IsRegularModulo
    (fun l : {l // l < j} => r (β (DifferentialFrame.prodCoeff hk hk (c.diagonalDifference l.1))))
    (r (β (DifferentialFrame.prodCoeff hk hk (c.diagonalDifference j))))

/-- **The differences of coordinates are regular on pairs of operators** over a smaller open set
whose coordinates come from the larger one. -/
theorem areRegularDifferences [CharZero k] [CommRing A'] [Algebra k A'] [Algebra.FiniteType k A']
    [Ring D'] [Algebra k D'] {Φ' : DifferentialFrame A' D' n}
    (hk : ∀ a, Φ.coeff (algebraMap k A a) = algebraMap k D a)
    (hk' : ∀ a, Φ'.coeff (algebraMap k A' a) = algebraMap k D' a) (c : CoordinateSystem k A (Fin n))
    (c' : CoordinateSystem k A' (Fin n)) (ρ : A →+* A') (hρ : ∀ l, ρ (c.coord l) = c'.coord l)
    {B B' : RingCat.{u}} (r : B ⟶ B') (β : PairsHom k D B) (β' : PairsHom k D' B')
    (h' : Function.Bijective β')
    (hβ : ∀ f g, r (β (Φ.coeff f ⊗ₜ Φ.coeff g)) = β' (Φ'.coeff (ρ f) ⊗ₜ Φ'.coeff (ρ g))) :
    AreRegularDifferences hk c β r := fun j => by
  have hd : ∀ l, r (β (DifferentialFrame.prodCoeff hk hk (c.diagonalDifference l))) =
      β' ((DifferentialFrame.prod hk' hk').coeff (c'.diagonalDifference l)) := fun l => by
    change _ = β' (DifferentialFrame.prodCoeff hk' hk' (c'.diagonalDifference l))
    rw [CoordinateSystem.diagonalDifference, CoordinateSystem.diagonalDifference, map_sub, map_sub,
      map_sub, map_sub, map_sub]
    simp only [DifferentialFrame.prodCoeff_tmul, hβ, hρ, map_one ρ]
  simp only [hd]
  refine (isRegularModulo_coeff (DifferentialFrame.prod hk' hk')
    (fun l : {l // l < j} => c'.diagonalDifference l.1) (c'.diagonalDifference j)
    fun q hq => ?_).map_ringEquiv (RingEquiv.ofBijective β' h')
  have : Set.range (fun l : {l // l < j} => c'.diagonalDifference l.1) =
      c'.diagonalDifference '' {l | l < j} := by
    ext
    simp
  rw [this] at hq ⊢
  exact c'.mem_of_diagonalDifference_mul_mem j hq

end SatakeTheory.SixOperations
