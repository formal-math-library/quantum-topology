/-
The Chebyshev polynomials of the core of the solid torus, in the Laurent model.
-/
import Canon.Lemmas.Skein.SolidTorus
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Jones–Wenzl skeins of the solid torus

In the skein module of the solid torus the closure of the `c`-th Jones–Wenzl idempotent around
the core is `S_c(α)`, the Chebyshev polynomial `S_c` of the core `α`, with `S_0 = 1`, `S_1 = α`
and `S_(c + 2) = α S_(c + 1) - S_c`.  Here the skein module of the solid torus is
`Skein.SolidTorusSkein R A`, in which the core is the class of the longitude `(1, 0)_T` of the
boundary torus, so that `S_c(α)` is the class of `S_c((1, 0)_T)`.

In the Laurent model, where the empty link is `a₁ = l - l⁻¹`, the element `S_c(α)` is
`a_(c + 1) = l ^ (c + 1) - l ^ (-(c + 1))`.  It follows that the elements `S_c(α)` are linearly
independent and span the skein module, and that the meridian `(0, 1)_T` of the boundary torus
acts on `S_c(α)` as the multiplication by `-(A ^ (2 c + 2) + A ^ (-(2 c + 2)))`.

## Main results

* `Skein.toLaurent_aeval_chebyshevS`: `S_c((1, 0)_T) a₁ = a_(c + 1)`.
* `Skein.linearIndependent_solidTorusClass_aeval_chebyshevS`,
  `Skein.span_solidTorusClass_aeval_chebyshevS`: the classes `S_c(α)` are linearly independent
  and span.
* `Skein.meridian_smul_solidTorusClass_aeval_chebyshevS`: the action of the meridian.
-/

namespace Skein

open QuantumTorus LaurentModel Polynomial

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The longitude `(1, 0)_T` sends `aₖ` to `a_(k + 1) + a_(k - 1)` in the Laurent model. -/
theorem rep_longitude_anti (k : ℤ) :
    rep A (threaded A detForm (1, 0) : QuantumTorus R A detForm) (anti k) =
      anti (k + 1) + anti (k - 1) := by
  rw [rep_threaded_anti]
  simp

/-- In the Laurent model the Chebyshev polynomial `S_c` of the longitude sends `a₁` to
`a_(c + 1)`. -/
theorem toLaurent_aeval_chebyshevS (c : ℕ) :
    toLaurent A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c)) = anti ((c : ℤ) + 1) := by
  induction c using Nat.twoStepInduction with
  | zero =>
    rw [Nat.cast_zero, Chebyshev.S_zero, map_one, LaurentModel.toLaurent_one, zero_add]
  | one =>
    rw [Nat.cast_one, Chebyshev.S_one, aeval_X, toLaurent_longitude]
    norm_num
  | more c ih0 ih1 =>
    have h : ((c + 2 : ℕ) : ℤ) = (c : ℤ) + 2 := by push_cast; ring
    have h1 : ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 := by push_cast; ring
    rw [h, Chebyshev.S_add_two, map_sub, map_mul, aeval_X, map_sub, toLaurent_mul, ← h1, ih1, ih0,
      rep_longitude_anti, h1]
    have e1 : (c : ℤ) + 1 + 1 + 1 = (c : ℤ) + 2 + 1 := by ring
    have e2 : (c : ℤ) + 1 + 1 - 1 = (c : ℤ) + 1 := by ring
    rw [e1, e2, add_sub_cancel_right]

/-- The classes `S_c(α)` of the Chebyshev polynomials of the core are linearly independent in
the skein module of the solid torus. -/
theorem linearIndependent_solidTorusClass_aeval_chebyshevS :
    LinearIndependent R fun c : ℕ =>
      solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c)) := by
  apply LinearIndependent.of_comp (solidTorusToLaurent R A)
  have h : (solidTorusToLaurent R A ∘ fun c : ℕ =>
      solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))) =
      fun c : ℕ => (anti ((c : ℤ) + 1) : ℤ →₀ R) := by
    funext c
    rw [Function.comp_apply, solidTorusToLaurent_class, toLaurent_aeval_chebyshevS]
  rw [h]
  refine linearIndependent_of_leading _ (fun n => ?_) (fun n m hm => ?_)
  · rw [anti, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega),
      sub_zero]
  · rw [anti, Finsupp.sub_apply, Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), sub_zero]

/-- The class `S_c(α)` is not zero over a nontrivial ring. -/
theorem solidTorusClass_aeval_chebyshevS_ne_zero [Nontrivial R] (c : ℕ) :
    solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c)) ≠ 0 :=
  (linearIndependent_solidTorusClass_aeval_chebyshevS R A).ne_zero c

/-- The classes `S_c(α)` of the Chebyshev polynomials of the core span the skein module of the
solid torus. -/
theorem span_solidTorusClass_aeval_chebyshevS :
    Submodule.span R (Set.range fun c : ℕ =>
      solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))) = ⊤ := by
  have hstab : ∀ x ∈ Submodule.span R (Set.range fun c : ℕ =>
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))),
      threaded A detForm (1, 0) • x ∈ Submodule.span R (Set.range fun c : ℕ =>
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      have key : threaded A detForm (1, 0) * aeval (threaded A detForm (1, 0)) (Chebyshev.S R c) =
          aeval (threaded A detForm (1, 0)) (Chebyshev.S R ((c : ℤ) + 1)) +
            aeval (threaded A detForm (1, 0)) (Chebyshev.S R ((c : ℤ) - 1)) := by
        rw [Chebyshev.S_add_one, map_sub, map_mul, aeval_X, sub_add_cancel]
      rw [← solidTorusClass_mul, key, map_add]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨c + 1, by push_cast; rfl⟩) ?_
      cases c with
      | zero =>
        rw [Nat.cast_zero, zero_sub, Chebyshev.S_neg_one, map_zero, map_zero]
        exact Submodule.zero_mem _
      | succ k =>
        refine Submodule.subset_span ⟨k, ?_⟩
        have e : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        simp only [e]
    | zero =>
      rw [smul_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [smul_add]
      exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [smul_algebra_smul_comm]
      exact Submodule.smul_mem _ r hx
  have hpow : ∀ n : ℕ, solidTorusClass R A (threaded A detForm (1, 0) ^ n) ∈
      Submodule.span R (Set.range fun c : ℕ =>
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c))) := by
    intro n
    induction n with
    | zero =>
      refine Submodule.subset_span ⟨0, ?_⟩
      simp only [Nat.cast_zero, Chebyshev.S_zero, map_one, pow_zero]
    | succ n ih =>
      rw [pow_succ', solidTorusClass_mul]
      exact hstab _ ih
  rw [eq_top_iff, ← span_solidTorusClass_pow R A]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, rfl⟩
  exact hpow n

/-- **The meridian acts on `S_c(α)` as a scalar.**  In the skein module of the solid torus the
meridian `(0, 1)_T` of the boundary torus sends the class `S_c(α)` to its multiple by
`-(A ^ (2 c + 2) + A ^ (-(2 c + 2)))`. -/
theorem meridian_smul_solidTorusClass_aeval_chebyshevS (c : ℕ) :
    threaded A detForm (0, 1) •
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c)) =
      (-((A : R) ^ (2 * c + 2) + ((A⁻¹ : Rˣ) : R) ^ (2 * c + 2))) •
        solidTorusClass R A (aeval (threaded A detForm (1, 0)) (Chebyshev.S R c)) := by
  apply solidTorusToLaurent_injective R A
  rw [← solidTorusClass_mul, map_smul, solidTorusToLaurent_class, solidTorusToLaurent_class,
    toLaurent_mul, toLaurent_aeval_chebyshevS, rep_threaded_anti]
  have h1 : ((-1 : Rˣ) ^ (1 : ℤ) * A ^ (-((0 : ℤ) * 1)) : Rˣ) = -1 := by simp
  have h2 : (A ^ (-((2 : ℤ) * ((c : ℤ) + 1) * 1)) : Rˣ) = A⁻¹ ^ (2 * c + 2) := by
    rw [show -((2 : ℤ) * ((c : ℤ) + 1) * 1) = -((2 * c + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]
  have h3 : (A ^ ((2 : ℤ) * ((c : ℤ) + 1) * 1) : Rˣ) = A ^ (2 * c + 2) := by
    rw [show (2 : ℤ) * ((c : ℤ) + 1) * 1 = ((2 * c + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [h1, h2, h3, add_zero, sub_zero]
  simp only [Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
  module

end Skein
