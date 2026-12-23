/-
Endomorphisms of the generic fibre of a module over an algebra of finite rank.
-/
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Endomorphisms of the generic fibre

An algebra `F` of finite rank over a domain `R` acts on a vector space `V` over an extension `L` of
the fractions of `R`, and `L` is an algebra over a ring `K` that is free over `A`. These lemmas
decide when the endomorphisms of `V` are sums of members of `F` with coefficients in a basis of `K`,
and when in only one way.

## Main results

* `StatementNotions.GenusOne.exists_sum_smul_eq_smul`: when they are such sums.
* `StatementNotions.GenusOne.eq_zero_of_sum_smul_apply_eq_zero`: when in only one way.
-/

open Module

namespace StatementNotions.GenusOne

variable {A K R L F V : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] [IsDomain R]
  [Field L] [Algebra R L] [Algebra K L] [Ring F] [Algebra R F] [AddCommGroup V] [Module L V] {n : ℕ}
  (e : Basis (Fin n) A K) (ρ : F →+* Module.End L V)
  (hR : ∀ r, ρ (algebraMap R F r) = algebraMap R L r • 1)

include hR

/-- **Endomorphisms of the generic fibre** come from `F` and `K`, up to elements of `R`, if `F`
spans the endomorphisms over `L` and the integral elements of `L` come from `R` and `K`. -/
theorem exists_sum_smul_eq_smul [Algebra A F] [Algebra.IsAlgebraic R L]
    (hA : ∀ a, ρ (algebraMap A F a) = algebraMap K L (algebraMap A K a) • 1)
    (hspan : Submodule.span L (Set.range ρ) = ⊤)
    (hint : ∀ u : L, IsIntegral R u → ∃ (m : ℕ) (c : Fin m → R) (k : Fin m → K),
      u = ∑ i, algebraMap R L (c i) * algebraMap K L (k i)) (g : Module.End L V) :
    ∃ r : R, r ≠ 0 ∧ ∃ a : Fin n → F,
      ∑ j, algebraMap K L (e j) • ρ (a j) = algebraMap R L r • g := by
  have hρ (r : R) (f : F) : ρ (algebraMap R F r * f) = algebraMap R L r • ρ f := by
    rw [map_mul, hR, smul_mul_assoc, one_mul]
  obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hspan ▸ Submodule.mem_top : g ∈ Submodule.span L (Set.range ρ))
  refine Finset.sum_induction _ (fun g => ∃ r : R, r ≠ 0 ∧ ∃ a : Fin n → F,
    ∑ j, algebraMap K L (e j) • ρ (a j) = algebraMap R L r • g) ?_ ⟨1, one_ne_zero, 0, by simp⟩
    fun f _ => ?_
  · rintro g h ⟨r, hr, a, ha⟩ ⟨s, hs, b, hb⟩
    refine ⟨r * s, mul_ne_zero hr hs, fun j => algebraMap R F s * a j + algebraMap R F r * b j, ?_⟩
    simp only [map_add, hρ, smul_add, Finset.sum_add_distrib, smul_comm (algebraMap K L _)]
    rw [← Finset.smul_sum, ← Finset.smul_sum, ha, hb, smul_smul, smul_smul, map_mul, mul_comm]
  · obtain ⟨r, hr, hr'⟩ :=
      (Algebra.IsAlgebraic.isAlgebraic (R := R) (u f)).exists_integral_multiple
    obtain ⟨m, c, k, hk⟩ := hint _ hr'
    refine ⟨r, hr, fun j => ∑ i, algebraMap R F (c i) * (algebraMap A F (e.repr (k i) j) * f), ?_⟩
    have h1 (i : Fin m) (j : Fin n) : algebraMap K L (e j) •
        ρ (algebraMap R F (c i) * (algebraMap A F (e.repr (k i) j) * f)) =
        (algebraMap R L (c i) * algebraMap K L (e.repr (k i) j • e j)) • ρ f := by
      rw [hρ, map_mul, hA, smul_mul_assoc, one_mul, smul_smul, smul_smul,
        Algebra.smul_def (e.repr (k i) j), map_mul]
      congr 1
      ring
    simp only [map_sum, Finset.smul_sum, h1]
    rw [Finset.sum_comm, smul_smul, ← Algebra.smul_def, hk, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← map_sum, e.sum_repr]

omit [IsDomain R] e in
/-- The products of the members `e j` with a basis of `F` span the endomorphisms over the fractions
of `R`. -/
theorem top_le_span_range_smul {e : Fin n → L}
    (hspan : ∀ g : Module.End L V, ∃ r : R, r ≠ 0 ∧ ∃ a : Fin n → F,
      ∑ j, e j • ρ (a j) = algebraMap R L r • g) (Q : Type*) [Field Q] [Algebra R Q]
    [IsFractionRing R Q] [Algebra Q L] [IsScalarTower R Q L] [Module Q (Module.End L V)]
    [IsScalarTower Q L (Module.End L V)] {κ : Type*} [Fintype κ] (b : Basis κ R F) :
    ⊤ ≤ Submodule.span Q (Set.range fun i : Fin n × κ => e i.1 • ρ (b i.2)) := fun g _ => by
  obtain ⟨r, hr, a, ha⟩ := hspan g
  have hr' : algebraMap R Q r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Q)).2 hr
  have hQ (r : R) (g : Module.End L V) : algebraMap R Q r • g = algebraMap R L r • g := by
    rw [IsScalarTower.algebraMap_apply R Q L, algebraMap_smul L (algebraMap R Q r)]
  have hρ (r : R) (f : F) : ρ (r • f) = algebraMap R L r • ρ f := by
    rw [Algebra.smul_def, map_mul, hR, smul_mul_assoc, one_mul]
  rw [← Submodule.smul_mem_iff _ hr', hQ, ← ha]
  refine sum_mem fun j _ => ?_
  rw [← b.sum_repr (a j), map_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  rw [hρ, smul_comm, ← hQ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)

omit e in
/-- **Endomorphisms of the generic fibre come from `F` and `K` in one way**, if the rank of `K ⊗ F`
is at most the dimension of the endomorphisms over the fractions of `R`. -/
theorem eq_zero_of_sum_smul_apply_eq_zero {e : Fin n → L} [FiniteDimensional L V] [Module.Free R F]
    [Module.Finite R F]
    (hspan : ∀ g : Module.End L V, ∃ r : R, r ≠ 0 ∧ ∃ a : Fin n → F,
      ∑ j, e j • ρ (a j) = algebraMap R L r • g)
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    (hle : n * finrank R F ≤ finrank L V ^ 2 * finrank (FractionRing R) L) {a : Fin n → F}
    (ha : ∑ j, e j • ρ (a j) = 0) : a = 0 := by
  have hρ (r : R) (f : F) : ρ (r • f) = algebraMap R L r • ρ f := by
    rw [Algebra.smul_def, map_mul, hR, smul_mul_assoc, one_mul]
  let Q := FractionRing R
  let _ : Module Q (Module.End L V) := Module.compHom _ (algebraMap Q L)
  have : IsScalarTower Q L (Module.End L V) := .of_algebraMap_smul fun _ _ => rfl
  let b := Module.Free.chooseBasis R F
  have h := linearIndependent_of_top_le_span_of_card_le_finrank
    (top_le_span_range_smul ρ hR hspan Q b) (by
      rw [Fintype.card_prod, Fintype.card_fin, ← finrank_eq_card_chooseBasisIndex,
        ← finrank_mul_finrank Q L (Module.End L V), finrank_linearMap L L V V, ← sq,
        mul_comm _ (_ ^ 2)]
      exact hle)
  have h3 := Fintype.linearIndependent_iff.1 h (fun i => algebraMap R Q (b.repr (a i.1) i.2)) (by
    rw [← ha, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← b.sum_repr (a j), map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hρ, smul_comm, IsScalarTower.algebraMap_apply R Q L]
    rfl)
  exact funext fun j => b.ext_elem fun i => IsFractionRing.injective R Q (by simpa using h3 (j, i))

end StatementNotions.GenusOne
