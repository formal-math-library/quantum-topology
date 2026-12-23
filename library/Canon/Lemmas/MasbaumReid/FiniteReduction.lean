import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Reducing a finitely generated ring of complex numbers modulo primes

A finitely generated subring of `ℂ` has a point over a number field, and a number field generated
by a root of a monic integer polynomial maps, away from a denominator, to `ZMod q` at every prime
`q` modulo which the polynomial has a root. There are infinitely many such primes.

## Main results

* `MasbaumReid.exists_gt_prime_dvd_eval`: a non-constant integer polynomial has a root modulo
  arbitrarily large primes.
* `MasbaumReid.infinite_setOf_nonempty_ringHom_zmod`: a finitely generated subring of `ℂ` maps to
  `ZMod q` for infinitely many primes `q`.
-/

open Polynomial

namespace MasbaumReid

/-- A non-constant integer polynomial has a root modulo some prime greater than any given bound. -/
theorem exists_gt_prime_dvd_eval (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∃ x : ℤ, (q : ℤ) ∣ f.eval x := by
  by_cases h0 : f.coeff 0 = 0
  · obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨q, hq, hqp, 0, by simp [← coeff_zero_eq_eval_zero, h0]⟩
  set c := f.coeff 0
  let N : ℤ := c * (B.factorial : ℤ)
  have hN : N ≠ 0 := mul_ne_zero h0 (by exact_mod_cast B.factorial_ne_zero)
  have hne : ∀ d : ℤ, f - C d ≠ 0 := fun d h ↦ by
    simp [sub_eq_zero.1 h] at hf
  have hfin : {m : ℤ | f.eval (N * m) = c ∨ f.eval (N * m) = -c}.Finite :=
    (((finite_setOfPred_isRoot (hne c)).preimage (mul_right_injective₀ hN).injOn).union
      ((finite_setOfPred_isRoot (hne (-c))).preimage (mul_right_injective₀ hN).injOn)).subset
      fun m hm ↦ hm.imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]
  obtain ⟨m, hm⟩ := hfin.infinite_compl.nonempty
  let u : ℤ := 1 + (B.factorial : ℤ) * (m * f.divX.eval (N * m))
  have hu : f.eval (N * m) = c * u := by
    conv_lhs => rw [← X_mul_divX_add f]
    simp only [eval_add, eval_mul, eval_X, eval_C, u, N, c]
    ring
  have hu1 : u.natAbs ≠ 1 := fun h ↦ hm <| by
    rcases Int.natAbs_eq_iff.1 h with h | h
    · exact Or.inl (by simp [hu, h])
    · exact Or.inr (by simp [hu, h])
  obtain ⟨q, hqp, hq⟩ := Nat.exists_prime_and_dvd hu1
  have hqu : (q : ℤ) ∣ u := Int.natCast_dvd.2 hq
  refine ⟨q, not_le.1 fun hqB ↦ hqp.ne_one ?_, hqp, N * m, hu ▸ hqu.mul_left c⟩
  have hqf : (q : ℤ) ∣ (B.factorial : ℤ) := Int.natCast_dvd_natCast.2
    (Nat.dvd_factorial hqp.pos hqB)
  have h1 : (q : ℤ) ∣ 1 := by
    simpa [u] using hqu.sub (hqf.mul_right (m * f.divX.eval (N * m)))
  exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1

/-- A finitely generated subring of a number field maps to `ZMod q` for arbitrarily large primes
`q`. -/
theorem exists_gt_nonempty_ringHom_zmod {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (t : Finset K) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ Nonempty (Subring.closure (t : Set K) →+* ZMod q) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨a, ha, hθ⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2
    (IsAlgebraic.of_finite ℚ α)).exists_integral_multiple
  let g := minpoly ℤ (a • α)
  let j : AdjoinRoot g →+* K :=
    ((Algebra.adjoin ℤ {a • α}).val.comp (minpoly.equivAdjoin hθ).toAlgHom).toRingHom
  have hj : Function.Injective j :=
    Subtype.val_injective.comp (minpoly.equivAdjoin hθ).injective
  have hroot : j (AdjoinRoot.root g) = a • α := by simp [j, g, AdjoinRoot.Minpoly.toAdjoin]
  have hclear : ∀ x : K, ∃ d : ℤ, d ≠ 0 ∧ (d : K) * x ∈ j.range := by
    intro x
    have hx : x ∈ Algebra.adjoin ℚ ({α} : Set K) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (IsAlgebraic.of_finite ℚ α), hα]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact ⟨a, ha, AdjoinRoot.root g, by rw [hroot, zsmul_eq_mul]⟩
    | algebraMap r =>
      refine ⟨r.den, by exact_mod_cast r.den_nz, (r.num : AdjoinRoot g), ?_⟩
      rw [eq_ratCast, map_intCast, Int.cast_natCast, ← Rat.cast_natCast (α := K), ← Rat.cast_mul,
        r.den_mul_eq_num, Rat.cast_intCast]
    | add y z _ _ ihy ihz =>
      obtain ⟨d, hd, u, hu⟩ := ihy
      obtain ⟨e, he, v, hv⟩ := ihz
      refine ⟨d * e, mul_ne_zero hd he, e * u + d * v, ?_⟩
      rw [map_add, map_mul, map_mul, hu, hv, map_intCast, map_intCast, Int.cast_mul]
      ring
    | mul y z _ _ ihy ihz =>
      obtain ⟨d, hd, u, hu⟩ := ihy
      obtain ⟨e, he, v, hv⟩ := ihz
      refine ⟨d * e, mul_ne_zero hd he, u * v, ?_⟩
      rw [map_mul, hu, hv, Int.cast_mul]
      ring
  choose d hd u hu using hclear
  let D := ∏ x ∈ t, d x
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ ↦ hd x
  obtain ⟨q, hBq, hq, x₀, hx₀⟩ :=
    exists_gt_prime_dvd_eval g (minpoly.natDegree_pos hθ) (max B D.natAbs)
  have : Fact q.Prime := ⟨hq⟩
  have hDq : (D : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact fun h ↦ absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hD) h) (by omega)
  let r : AdjoinRoot g →+* ZMod q := AdjoinRoot.lift (Int.castRingHom _) (x₀ : ZMod q) <| by
    rw [← eq_intCast (Int.castRingHom (ZMod q)) x₀, eval₂_at_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 hx₀
  let S := Localization.Away (D : AdjoinRoot g)
  have hjD : IsUnit (j D) := by rw [map_intCast]; exact (Int.cast_ne_zero.2 hD).isUnit
  have hrD : IsUnit (r D) := by rw [map_intCast]; exact hDq.isUnit
  let φ : S →+* K := IsLocalization.Away.lift (D : AdjoinRoot g) hjD
  have hφj : ∀ z, φ (algebraMap _ S z) = j z := IsLocalization.Away.lift_eq _ hjD
  have hφ : Function.Injective φ := by
    refine (IsLocalization.lift_injective_iff _).2 fun y z ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [hj h]⟩
    rw [← hφj, ← hφj, h]
  have hmem : Subring.closure (t : Set K) ≤ φ.range := by
    refine Subring.closure_le.2 fun x hx ↦
      ⟨algebraMap _ S (u x * ∏ y ∈ t.erase x, (d y : AdjoinRoot g)) *
        IsLocalization.Away.invSelf (D : AdjoinRoot g), ?_⟩
    refine mul_left_cancel₀ hjD.ne_zero ?_
    calc j D * φ (_ * IsLocalization.Away.invSelf (D : AdjoinRoot g))
        = φ (algebraMap _ S (u x * ∏ y ∈ t.erase x, (d y : AdjoinRoot g))) := by
          rw [← hφj, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]
      _ = j D * x := by
          rw [hφj, map_mul, hu, map_prod, map_intCast, Int.cast_prod,
            ← Finset.mul_prod_erase t _ hx]
          simp only [map_intCast]
          ring
  exact ⟨q, (le_max_left _ _).trans_lt hBq, hq,
    ⟨(IsLocalization.Away.lift (D : AdjoinRoot g) hrD).comp
      ((RingEquiv.ofBijective φ.rangeRestrict ⟨fun y z h ↦ hφ (congrArg Subtype.val h),
        φ.rangeRestrict_surjective⟩).symm.toRingHom.comp (Subring.inclusion hmem))⟩⟩

/-- A finitely generated subring of `ℂ` maps to `ZMod q` for infinitely many primes `q`. -/
theorem infinite_setOf_nonempty_ringHom_zmod (s : Finset ℂ) :
    {q : ℕ | q.Prime ∧ Nonempty (Subring.closure (s : Set ℂ) →+* ZMod q)}.Infinite := by
  classical
  let A := Algebra.adjoin ℚ (s : Set ℂ)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType ℚ A := A.fg_iff_finiteType.1 ⟨s, rfl⟩
  have : Algebra.FiniteType ℚ (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  have : Module.Finite ℚ (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ m)
  let incl : Subring.closure (s : Set ℂ) →+* A :=
    Subring.inclusion (S := Subring.closure (s : Set ℂ)) (T := A.toSubring)
      (Subring.closure_le.2 Algebra.subset_adjoin)
  let φ := (Ideal.Quotient.mk m).comp incl
  let t : Finset (A ⧸ m) := s.attach.image fun x : {z // z ∈ s} ↦ φ ⟨x, Subring.subset_closure x.2⟩
  have hrange : ∀ x, φ x ∈ Subring.closure (t : Set (A ⧸ m)) := by
    rintro ⟨x, hx⟩
    induction hx using Subring.closure_induction with
    | mem y hy => exact Subring.subset_closure (Finset.mem_image.2 ⟨⟨y, hy⟩, by simp, rfl⟩)
    | zero => exact (map_zero φ) ▸ zero_mem _
    | one => exact (map_one φ) ▸ one_mem _
    | add y z hy hz ihy ihz => exact (map_add φ ⟨y, hy⟩ ⟨z, hz⟩) ▸ add_mem ihy ihz
    | neg y hy ihy => exact (map_neg φ ⟨y, hy⟩) ▸ neg_mem ihy
    | mul y z hy hz ihy ihz => exact (map_mul φ ⟨y, hy⟩ ⟨z, hz⟩) ▸ mul_mem ihy ihz
  refine Set.infinite_of_forall_exists_gt fun B ↦ ?_
  obtain ⟨q, hqB, hqp, ⟨ψ⟩⟩ := exists_gt_nonempty_ringHom_zmod t B
  exact ⟨q, ⟨hqp, ⟨ψ.comp (φ.codRestrict _ hrange)⟩⟩, hqB⟩

end MasbaumReid
