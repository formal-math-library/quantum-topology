import Mathlib.RingTheory.Polynomial.Basic

/-!
# The Hilbert basis theorem for rings that are not commutative

Polynomials in one central variable over a left noetherian ring are a left noetherian ring.

## Main results

* `Polynomial.isNoetherianRing_of_isNoetherianRing`: the theorem.
-/

namespace Polynomial

variable {D : Type*} [Ring D]

/-- **The Hilbert basis theorem** for left ideals: polynomials in a central variable over a left
noetherian ring are left noetherian. -/
theorem isNoetherianRing_of_isNoetherianRing [IsNoetherianRing D] : IsNoetherianRing D[X] := by
  classical
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hX {n : ℕ} {p : D[X]} (hp : p ∈ Ideal.degreeLE I n) :
      X * p ∈ Ideal.degreeLE I (n + 1 : ℕ) := by
    refine ⟨mem_degreeLE.2 ((degree_le_iff_coeff_zero _ _).2 fun m hm => ?_), I.smul_mem X hp.2⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.cast_lt.1 hm))
    rw [Nat.succ_eq_add_one, coeff_X_mul]
    exact (degree_le_iff_coeff_zero _ _).1 (mem_degreeLE.1 hp.1) m
      (Nat.cast_lt.2 (Nat.lt_of_succ_lt_succ (Nat.cast_lt.1 hm)))
  let L : ℕ →o Ideal D :=
    { toFun n := (Ideal.degreeLE I n).map (lcoeff D n)
      monotone' := monotone_nat_of_le_succ fun n => by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨X * p, hX hp, coeff_X_mul p n⟩ }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing D› L
  obtain ⟨s, hs⟩ : (Ideal.degreeLE I N).FG :=
    isNoetherian_submodule_left.1
      (isNoetherian_of_fg_of_noetherian _ ⟨_, degreeLE_eq_span_X_pow.symm⟩) _
  have hsI : Submodule.span D[X] (s : Set D[X]) ≤ I :=
    Submodule.span_le.2 fun p hp => (hs.le (Submodule.subset_span hp)).2
  have key (n : ℕ) : Ideal.degreeLE I n ≤
      (Submodule.span D[X] (s : Set D[X])).restrictScalars D := by
    have hle {n : ℕ} (hn : n ≤ N) : Ideal.degreeLE I n ≤
        (Submodule.span D[X] (s : Set D[X])).restrictScalars D :=
      (inf_le_inf_right _ (degreeLE_mono (WithBot.coe_le_coe.2 hn))).trans
        (hs.ge.trans (Submodule.span_le_restrictScalars D D[X] _))
    induction n with
    | zero => exact hle N.zero_le
    | succ n ih =>
      rcases le_or_gt (n + 1) N with hn | hn
      · exact hle hn
      intro p hp
      obtain ⟨q, hq, hpq⟩ : p.coeff (n + 1) ∈ L n := by
        rw [← hN n (Nat.le_of_lt_succ hn), hN (n + 1) hn.le]
        exact ⟨p, hp, rfl⟩
      have h : p - X * q ∈ Ideal.degreeLE I n := by
        refine ⟨mem_degreeLE.2 ((degree_le_iff_coeff_zero _ _).2 fun m hm => ?_),
          I.sub_mem hp.2 (hX hq).2⟩
        rcases (Nat.succ_le_of_lt (Nat.cast_lt.1 hm)).eq_or_lt with rfl | hm'
        · rw [coeff_sub, Nat.succ_eq_add_one, coeff_X_mul, sub_eq_zero]
          exact hpq.symm
        · exact (degree_le_iff_coeff_zero _ _).1
            (mem_degreeLE.1 (Submodule.sub_mem _ hp (hX hq)).1) m (Nat.cast_lt.2 hm')
      rw [← sub_add_cancel p (X * q)]
      exact add_mem (ih h) (Submodule.smul_mem (Submodule.span D[X] (s : Set D[X])) X (ih hq))
  exact ⟨s, hsI.antisymm fun p hp => key p.natDegree ⟨mem_degreeLE.2 degree_le_natDegree, hp⟩⟩

end Polynomial
