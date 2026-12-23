import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.SetTheory.Cardinal.ENat

/-!
# Height and transcendence degree in a polynomial ring

For a prime of a polynomial ring in `n` variables over a field, `n` is at most the sum of its height
and the transcendence degree of the quotient.
-/

open Cardinal Polynomial

namespace Canon.Lemmas

universe u v

/-- Passing to a polynomial ring in one more variable raises the sum of height and transcendence
degree of a prime by at least one over that of its contraction. -/
theorem height_add_trdeg_comap_succ_le {k : Type v} {R : Type u} [Field k] [CommRing R]
    [Algebra k R] [IsNoetherianRing R] (Q : Ideal R[X]) [Q.IsPrime] :
    (Q.comap C).height + Cardinal.toENat (Algebra.trdeg k (R ⧸ Q.comap C)) + 1 ≤
      Q.height + Cardinal.toENat (Algebra.trdeg k (R[X] ⧸ Q)) := by
  let _ : Algebra (R ⧸ Q.comap C) (R[X] ⧸ Q) :=
    (Ideal.quotientMap Q C le_rfl).toAlgebra
  have : IsScalarTower k (R ⧸ Q.comap C) (R[X] ⧸ Q) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  have hinj : Function.Injective (algebraMap (R ⧸ Q.comap C) (R[X] ⧸ Q)) :=
    Ideal.quotientMap_injective
  have : FaithfulSMul (R ⧸ Q.comap C) (R[X] ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : FaithfulSMul k (R ⧸ Q.comap C) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (R ⧸ Q.comap C)).injective
  have hle : (Q.comap C).map (C : R →+* R[X]) ≤ Q := Ideal.map_comap_le
  have : ((Q.comap C).map (C : R →+* R[X])).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have hadd : Algebra.trdeg k (R ⧸ Q.comap C) + Algebra.trdeg (R ⧸ Q.comap C) (R[X] ⧸ Q) ≤
      Algebra.trdeg k (R[X] ⧸ Q) := trdeg_add_le
  have hheight : (Q.comap C).height ≤ ((Q.comap C).map (C : R →+* R[X])).height := by
    have : ((Q.comap C).map (C : R →+* R[X])).LiesOver (Q.comap C) :=
      ⟨le_antisymm Ideal.le_comap_map (Ideal.comap_mono hle)⟩
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.comap C)
      (P := (Q.comap C).map (C : R →+* R[X]))]
    exact le_self_add
  rcases hle.eq_or_lt with heq | hlt
  · have htr : Algebra.Transcendental (R ⧸ Q.comap C) (R[X] ⧸ Q) := by
      refine ⟨Ideal.Quotient.mk Q X, transcendental_iff.2 fun p hp => ?_⟩
      obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective p
      rw [aeval_def, eval₂_map, show (algebraMap (R ⧸ Q.comap C) (R[X] ⧸ Q)).comp
        (Ideal.Quotient.mk (Q.comap C)) = (Ideal.Quotient.mk Q).comp C from rfl,
        show Ideal.Quotient.mk Q X = (Ideal.Quotient.mk Q) (X : R[X]) from rfl,
        ← hom_eval₂, eval₂_C_X, Ideal.Quotient.eq_zero_iff_mem] at hp
      rw [← heq, Ideal.mem_map_C_iff] at hp
      ext n
      rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hp n
    calc (Q.comap C).height + toENat (Algebra.trdeg k (R ⧸ Q.comap C)) + 1
      _ ≤ Q.height + (toENat (Algebra.trdeg k (R ⧸ Q.comap C)) +
          toENat (Algebra.trdeg (R ⧸ Q.comap C) (R[X] ⧸ Q))) := by
        rw [add_assoc]
        refine add_le_add (hheight.trans (Ideal.height_mono hle)) (add_le_add le_rfl ?_)
        simpa using toENat.monotone'
          (Cardinal.one_le_iff_ne_zero.2 (trdeg_pos (R ⧸ Q.comap C) (R[X] ⧸ Q)).ne')
      _ ≤ Q.height + toENat (Algebra.trdeg k (R[X] ⧸ Q)) := by
        rw [← map_add]
        exact add_le_add le_rfl (toENat.monotone' hadd)
  · rw [add_right_comm]
    exact add_le_add
      ((add_le_add hheight le_rfl).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt))
      (toENat.monotone' (le_self_add.trans hadd))

/-- For a prime in a polynomial ring over a field the number of variables is at most the height
plus the transcendence degree of the quotient. -/
theorem natCard_le_height_add_trdeg {k : Type v} [Field k] {σ : Type u} [Finite σ]
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime] :
    (Nat.card σ : ℕ∞) ≤ Q.height + toENat (Algebra.trdeg k (MvPolynomial σ k ⧸ Q)) := by
  suffices h : ∀ n (Q : Ideal (MvPolynomial (Fin n) k)), Q.IsPrime →
      (n : ℕ∞) ≤ Q.height + toENat (Algebra.trdeg k (MvPolynomial (Fin n) k ⧸ Q)) by
    let e := MvPolynomial.renameEquiv k (Finite.equivFin σ)
    have := Ideal.map_isPrime_of_equiv e.toRingEquiv (I := Q)
    have he := h (Nat.card σ) (Q.map (e.toRingEquiv)) this
    rw [e.toRingEquiv.height_map] at he
    refine he.trans (add_le_add le_rfl (le_of_eq ?_))
    have h' := congrArg toENat (Ideal.quotientEquivAlg Q (Q.map e.toRingEquiv) e rfl).lift_trdeg_eq
    rw [toENat_lift, toENat_lift] at h'
    exact h'.symm
  intro n
  induction n with
  | zero => intro Q _; simp
  | succ n ih =>
    intro Q _
    let e := MvPolynomial.finSuccEquiv k n
    have := Ideal.map_isPrime_of_equiv e.toRingEquiv (I := Q)
    let Q' := Q.map e.toRingEquiv
    have h := (add_le_add (ih (Q'.comap C) inferInstance) (le_refl (1 : ℕ∞))).trans
      (height_add_trdeg_comap_succ_le (k := k) Q')
    rw [← Nat.cast_one, ← Nat.cast_add] at h
    refine h.trans (le_of_eq ?_)
    rw [e.toRingEquiv.height_map, ← (Ideal.quotientEquivAlg Q Q' e rfl).trdeg_eq]

end Canon.Lemmas
