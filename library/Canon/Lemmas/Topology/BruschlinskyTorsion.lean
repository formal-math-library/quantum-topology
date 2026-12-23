/-
The Bruschlinsky group has no torsion.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Bruschlinsky group has no torsion

A continuous map to the circle some positive power of which has a continuous logarithm has a
continuous logarithm itself: dividing by the exponential of the fraction of the logarithm of the
power leaves a map into the roots of unity, which is locally constant.  So a Bruschlinsky group
that is finitely generated of rank zero is trivial.

## Main statements

* `Bruschlinsky.isNull_of_pow`: a map to the circle with a null positive power is null.
* `Bruschlinsky.isNull_of_finrank_eq_zero`: if the Bruschlinsky group of a space is finitely
  generated of rank zero, every map from the space to the circle is null.
-/

open Set

namespace Bruschlinsky

variable {X : Type*} [TopologicalSpace X]

/-- A continuous map to the circle a positive power of which is null is null. -/
theorem isNull_of_pow {u : C(X, Circle)} {n : ℕ} (hn : n ≠ 0) (h : IsNull (u ^ n)) :
    IsNull u := by
  obtain ⟨F, hF⟩ := h
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- the quotient by a root of the power
  set v : X → Circle := fun x => u x * Circle.exp (-(F x / n)) with hv
  have hvc : Continuous v :=
    u.continuous.mul (Circle.exp.continuous.comp (F.continuous.div_const _).neg)
  have hvn : ∀ x, v x ^ n = 1 := by
    intro x
    have h1 : u x ^ n = Circle.exp (F x) := hF x
    have h2 : Circle.exp (-(F x / n)) ^ n = Circle.exp (-(F x)) := by
      rw [← Circle.exp_nsmul, nsmul_eq_mul]
      congr 1
      field_simp
    rw [hv]
    simp only
    rw [mul_pow, h1, h2, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  -- the roots of unity form a finite set
  have hfin : {ζ : Circle | ζ ^ n = 1}.Finite := by
    have h1 : ((↑) : Circle → ℂ) '' {ζ : Circle | ζ ^ n = 1} ⊆
        ↑(Polynomial.nthRoots n (1 : ℂ)).toFinset := by
      rintro _ ⟨ζ, hζ, rfl⟩
      have hζ' : ζ ^ n = 1 := hζ
      simp only [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]
      have h2 := congrArg ((↑) : Circle → ℂ) hζ'
      simpa using h2
    exact ((Finset.finite_toSet _).subset h1).of_finite_image
      (Circle.coe_injective.injOn)
  have hloc : IsLocallyConstant v := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨v ⁻¹' ({ζ : Circle | ζ ^ n = 1} \ {v x})ᶜ,
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.preimage hvc, fun hx => hx.2 rfl,
      fun y hy => ?_⟩
    by_contra hne
    exact hy ⟨hvn y, hne⟩
  have hG : Continuous fun x => Complex.arg (v x : ℂ) :=
    (hloc.comp fun ζ : Circle => Complex.arg (ζ : ℂ)).continuous
  refine ⟨⟨fun x => Complex.arg (v x : ℂ) + F x / n, hG.add (F.continuous.div_const _)⟩,
    fun x => ?_⟩
  show u x = Circle.exp (Complex.arg (v x : ℂ) + F x / n)
  rw [Circle.exp_add, Circle.exp_arg, hv]
  simp only
  rw [mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, mul_one]

/-- If the Bruschlinsky group of a space is finitely generated of rank zero, every continuous
map from the space to the circle is null. -/
theorem isNull_of_finrank_eq_zero [Module.Finite ℤ (H1 X)]
    (h0 : Module.finrank ℤ (H1 X) = 0) (u : C(X, Circle)) : IsNull u := by
  have ht : Module.IsTorsion ℤ (H1 X) := Module.finrank_eq_zero_iff_isTorsion.1 h0
  obtain ⟨⟨m, hm⟩, hmu⟩ := @ht (cls u)
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have h1 : m.natAbs • cls u = 0 := by
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq m with h | h
    · rw [← h]
      exact hmu
    · have h2 : ((m.natAbs : ℤ)) = -m := le_antisymm (le_neg.2 h.le) (neg_le.2 h.ge)
      rw [h2, neg_smul]
      exact neg_eq_zero.2 hmu
  have h2 : cls (u ^ m.natAbs) = 0 := by
    rw [← h1]
    rfl
  exact isNull_of_pow (Int.natAbs_ne_zero.2 hm0) (cls_eq_zero_iff.1 h2)

end Bruschlinsky
