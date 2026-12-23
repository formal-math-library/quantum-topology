import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.RepeatedSum
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.EigenCertificate

/-!
# Certificates for the modulus of a finite graph on an interval

As `SmallIndexSubfactors.modulusCheck`, for squared moduli between two given integers: a list `y`
of integer polynomials in `t` with `(t - A) y = t ^ e * c(t ^ 2) * f(t ^ 2)` at the base and `0`
elsewhere, where `c` has no root between `a` and `b`.

## Main definitions

* `FarTopology.Subf.eigenCheck`: the check of the identity.

## Main results

* `FarTopology.Subf.aeval_eq_zero_of_eigenCheck`: the modulus and the weights from the identity.
* `FarTopology.Subf.aeval_sq_eq_zero_of_eigenCheck`: the squared modulus on an interval.
-/

open Polynomial Finset SmallIndexSubfactors Subfactor.Gap

namespace FarTopology.Subf

/-- The check that `(t - A) y` is `P` at `b` and `0` elsewhere. -/
def eigenCheck (A : List (List ℕ)) (y : List (List ℤ)) (b : ℕ) (P : List ℤ) : Bool :=
  -- the rows of `A` are run through once, as the kernel evaluates indexing slowly
  (List.range A.length).all fun j =>
    polyEq (0 :: y.getD j []) (addCoeffs
      (SmallIndexSubfactors.sumCoeffs
        (((A.getD j []).take A.length).zipWith List.replicate y).flatten)
      (if j = b then P else []))

variable {V : Type*} {G : WGraph V} {d : ℝ}

/-- **The modulus and the weights of a graph with a certificate.** The modulus is a root of `P`
and the values of `y` are a multiple of the weights. -/
theorem aeval_eq_zero_of_eigenCheck (hG : G.IsGraded d) {A : List (List ℕ)}
    (φ : Fin A.length ≃ V)
    (hA : ∀ i j : Fin A.length, nearAdj G (φ i) (φ j) = (A.getD i []).getD j 0)
    {y : List (List ℤ)} {b : ℕ} (hb : (φ.symm G.base : ℕ) = b) {P : List ℤ}
    (hc : eigenCheck A y b P = true) :
    aeval d (coeffPoly P) = 0 ∧
      ∀ i : Fin A.length, certVector y d b * G.wt (φ i) = certVector y d i := by
  simp only [eigenCheck, List.all_eq_true, List.mem_range] at hc
  set p := aeval d (coeffPoly P)
  let z : Fin A.length → ℝ := fun i => certVector y d i
  have hz : ∀ j : Fin A.length,
      d * z j - ∑ i, (nearAdj G (φ i) (φ j) : ℝ) * z i = if (j : ℕ) = b then p else 0 := fun j => by
    have h := congrArg (aeval d) (coeffPoly_eq_of_polyEq (hc j j.isLt))
    rw [coeffPoly_addCoeffs, map_add, aeval_coeffPoly_sumCoeffs,
      sum_map_flatten_zipWith_replicate (z := []) (by simp [coeffPoly]),
      apply_ite (fun l => aeval d (coeffPoly l)) ((j : ℕ) = b)] at h
    simp only [coeffPoly, map_zero, map_mul, aeval_X, zero_add] at h
    rw [eq_sub_iff_add_eq'.2 h.symm, ← Fin.sum_univ_eq_sum_range]
    refine congrArg₂ (· - ·) rfl (sum_congr rfl fun i _ => ?_)
    rw [nearAdj_comm hG, hA]
    rfl
  have hp : p = 0 := by
    have h1 : ∑ j, G.wt (φ j) * (d * z j - ∑ i, (nearAdj G (φ i) (φ j) : ℝ) * z i) = p := by
      simp only [hz, mul_ite, mul_zero]
      rw [sum_eq_single (φ.symm G.base)
        (fun j _ hj => if_neg fun e => hj (Fin.ext (e.trans hb.symm)))
        (fun h => absurd (mem_univ _) h), if_pos hb, φ.apply_symm_apply, hG.wt_base, one_mul]
    rw [← h1]
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm, sub_eq_zero]
    refine sum_congr rfl fun i _ => ?_
    calc G.wt (φ i) * (d * z i) = (d * G.wt (φ i)) * z i := by ring
      _ = (∑ j, (nearAdj G (φ i) (φ j) : ℝ) * G.wt (φ j)) * z i := by
          rw [sum_nearAdj_mul_wt_eq hG φ i]
      _ = _ := by
          rw [sum_mul]
          exact sum_congr rfl fun j _ => by ring
  refine ⟨hp, fun i => ?_⟩
  have heig : ∀ i, ∑ j, (nearAdj G (φ i) (φ j) : ℝ) * z j = d * z i := fun i => by
    have h := hz i
    rw [hp, ite_self, sub_eq_zero] at h
    rw [h]
    exact sum_congr rfl fun j _ => by rw [nearAdj_comm hG]
  have := mul_wt_eq_of_eigen hG φ heig i
  rwa [show z (φ.symm G.base) = certVector y d b by rw [← hb]] at this

/-- **The squared modulus of a graph with a certificate on an interval.** If the cofactor `c` has
constant sign between `a` and `b`, the squared modulus, lying there, is a root of `f`. -/
theorem aeval_sq_eq_zero_of_eigenCheck (hG : G.IsGraded d) {A : List (List ℕ)}
    (φ : Fin A.length ≃ V)
    (hA : ∀ i j : Fin A.length, nearAdj G (φ i) (φ j) = (A.getD i []).getD j 0)
    {y : List (List ℤ)} {k : ℕ} (hb : (φ.symm G.base : ℕ) = k) {a b : ℤ} {e : ℕ} {c f : List ℤ}
    (h0 : d ≠ 0) (ha : (a : ℝ) < d ^ 2) (hab : d ^ 2 < b) (hsign : signCheck a b c = true)
    (hc : eigenCheck A y k (List.replicate e 0 ++ mulCoeffs (expandSq c) (expandSq f)) = true) :
    aeval (d ^ 2) (coeffPoly f) = 0 ∧
      ∀ i : Fin A.length, certVector y d k * G.wt (φ i) = certVector y d i := by
  obtain ⟨hP, hw⟩ := aeval_eq_zero_of_eigenCheck hG φ hA hb hc
  have h : aeval d (coeffPoly (List.replicate e 0 ++ mulCoeffs (expandSq c) (expandSq f))) =
      d ^ e * (aeval (d ^ 2) (coeffPoly c) * aeval (d ^ 2) (coeffPoly f)) := by
    clear * -
    induction e with
    | zero => simp [coeffPoly_mulCoeffs, aeval_coeffPoly_expandSq]
    | succ e ih => simp [List.replicate_succ, coeffPoly, ih]; ring
  rw [h] at hP
  exact ⟨((mul_eq_zero.1 hP).resolve_left (pow_ne_zero _ h0) |> mul_eq_zero.1).resolve_left
    (aeval_ne_zero_of_signCheck hsign ha hab), hw⟩

end FarTopology.Subf
