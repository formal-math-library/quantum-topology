import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Lemmas.VonNeumann.Trace

/-!
# A Bessel inequality for Pimsner–Popa bases

Let `E` be a conditional expectation of `M` onto `N` that preserves a trace `τ` of `M`. A family
`x` in `M` with `E (star (x k) * x l) = 1` for `k = l` and `0` otherwise is orthonormal over `N`,
and the coefficients `E (star (x k) * u)` of any `u` in `M` satisfy a Bessel inequality
(`Subfactor.sum_trace_star_map_mul_self_le`). Consequently a finite Pimsner–Popa basis `u` bounds
the number of members of such a family by `∑ i, τ (star (u i) * u i)`
(`Subfactor.IsQuasiBasis.natCast_le_sum_trace`): an inclusion with arbitrarily long
orthonormal families has no finite Pimsner–Popa basis.
-/

open scoped ComplexOrder

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {τ : (H →L[ℂ] H) → ℂ}

/-- **Bessel inequality** for a trace-preserving conditional expectation `E` of `M` onto `N`: if
`E (star (x k) * x l)` is `1` for `k = l` and `0` otherwise, then the coefficients
`E (star (x k) * u)` of an element `u` of `M` satisfy
`∑ k, τ (star (E (star (x k) * u)) * E (star (x k) * u)) ≤ τ (star u * u)`. -/
theorem sum_trace_star_map_mul_self_le (hτ : M.IsTrace τ) (hE : IsExpectation N M E)
    (hτE : ∀ y ∈ M, τ (E y) = τ y) {m : ℕ} (x : Fin m → H →L[ℂ] H) (hx : ∀ k, x k ∈ M)
    (horth : ∀ k l, E (star (x k) * x l) = if k = l then 1 else 0) {u : H →L[ℂ] H}
    (hu : u ∈ M) :
    ∑ k, τ (star (E (star (x k) * u)) * E (star (x k) * u)) ≤ τ (star u * u) := by
  set a : Fin m → H →L[ℂ] H := fun k => E (star (x k) * u) with ha
  have haN : ∀ k, a k ∈ N := fun k => hE.map_mem (mul_mem (star_mem (hx k)) hu)
  have haM : ∀ k, a k ∈ M := fun k => hE.le (haN k)
  set v : H →L[ℂ] H := ∑ k, x k * a k with hv
  have hvM : v ∈ M := sum_mem fun k _ => mul_mem (hx k) (haM k)
  set S : H →L[ℂ] H := ∑ k, star (a k) * a k with hS
  have hSN : S ∈ N := sum_mem fun k _ => mul_mem (star_mem (haN k)) (haN k)
  have hSs : star S = S := by
    rw [hS, star_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [star_mul, star_star]
  have h1 : E (star v * u) = S := by
    rw [hv, star_sum, Finset.sum_mul,
      hE.map_sum _ (fun k _ => mul_mem (star_mem (mul_mem (hx k) (haM k))) hu)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, mul_assoc, hE.map_mul_left (star_mem (haN k)) (mul_mem (star_mem (hx k)) hu)]
  have h2 : E (star u * v) = S := by
    have : star u * v = star (star v * u) := by rw [star_mul, star_star]
    rw [this, hE.map_star (mul_mem (star_mem hvM) hu), h1, hSs]
  have h3 : E (star v * v) = S := by
    have e : star v * v = ∑ k, ∑ l, star (a k) * (star (x k) * x l) * a l := by
      rw [hv, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul]
      simp only [mul_assoc]
    have hmem : ∀ k l, star (a k) * (star (x k) * x l) * a l ∈ M := fun k l =>
      mul_mem (mul_mem (star_mem (haM k)) (mul_mem (star_mem (hx k)) (hx l))) (haM l)
    rw [e, hE.map_sum _ (fun k _ => sum_mem fun l _ => hmem k l)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hE.map_sum _ (fun l _ => hmem k l), Finset.sum_eq_single k]
    · rw [hE.map_mul_mul (star_mem (haN k)) (mul_mem (star_mem (hx k)) (hx k)) (haN k),
        horth k k, if_pos rfl, mul_one]
    · intro l _ hlk
      rw [hE.map_mul_mul (star_mem (haN k)) (mul_mem (star_mem (hx k)) (hx l)) (haN l),
        horth k l, if_neg (Ne.symm hlk), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hw : 0 ≤ τ (star (u - v) * (u - v)) := hτ.star_mul_self_nonneg (sub_mem hu hvM)
  have e4 : star (u - v) * (u - v) = star u * u - star u * v - star v * u + star v * v := by
    rw [star_sub]
    noncomm_ring
  have huu : star u * u ∈ M := mul_mem (star_mem hu) hu
  have huv : star u * v ∈ M := mul_mem (star_mem hu) hvM
  have hvu : star v * u ∈ M := mul_mem (star_mem hvM) hu
  have hvv : star v * v ∈ M := mul_mem (star_mem hvM) hvM
  have e5 : τ (star (u - v) * (u - v)) = τ (star u * u) - τ S := by
    rw [← hτE _ (mul_mem (star_mem (sub_mem hu hvM)) (sub_mem hu hvM)), e4,
      hE.map_add (sub_mem (sub_mem huu huv) hvu) hvv, hE.map_sub (sub_mem huu huv) hvu,
      hE.map_sub huu huv, h1, h2, h3]
    have : E (star u * u) - S - S + S = E (star u * u) - S := by abel
    rw [this, hτ.map_sub (hE.map_mem' huu) (hE.le hSN), hτE _ huu]
  have e6 : τ S = ∑ k, τ (star (a k) * a k) :=
    hτ.map_sum _ _ (fun k _ => mul_mem (star_mem (haM k)) (haM k))
  rw [e5, e6] at hw
  exact sub_nonneg.mp hw

/-- A family `x` in `M` that is orthonormal for a trace-preserving conditional expectation `E`
with a finite Pimsner–Popa basis `u` has at most `∑ i, τ (star (u i) * u i)` members. -/
theorem IsQuasiBasis.natCast_le_sum_trace (hτ : M.IsTrace τ)
    (hE : IsExpectation N M E) (hτE : ∀ y ∈ M, τ (E y) = τ y) {n m : ℕ}
    {u : Fin n → H →L[ℂ] H} (hu : IsQuasiBasis M E u) (x : Fin m → H →L[ℂ] H)
    (hx : ∀ k, x k ∈ M) (horth : ∀ k l, E (star (x k) * x l) = if k = l then 1 else 0) :
    (m : ℂ) ≤ ∑ i, τ (star (u i) * u i) := by
  have hk : ∀ k, ∑ i, τ (star (E (star (x k) * u i)) * E (star (x k) * u i)) = 1 := by
    intro k
    have hxu : ∀ i, star (x k) * u i ∈ M := fun i => mul_mem (star_mem (hx k)) (hu.mem i)
    have hux : ∀ i, star (u i) * x k ∈ M := fun i => mul_mem (star_mem (hu.mem i)) (hx k)
    have h1 : star (x k) * x k = ∑ i, star (x k) * u i * E (star (u i) * x k) := by
      have e : star (x k) * x k = star (x k) * ∑ i, u i * E (star (u i) * x k) := by
        rw [hu.expansion (hx k)]
      rw [e, Finset.mul_sum]
      simp only [mul_assoc]
    have h3 : ∀ i, E (star (x k) * u i * E (star (u i) * x k)) =
        E (star (x k) * u i) * star (E (star (x k) * u i)) := by
      intro i
      rw [hE.map_mul_right (hxu i) (hE.map_mem (hux i)), ← hE.map_star (hxu i), star_mul,
        star_star]
    have h2 := congrArg E h1
    rw [horth k k, if_pos rfl,
      hE.map_sum _ (fun i _ => mul_mem (hxu i) (hE.map_mem' (hux i)))] at h2
    simp_rw [h3] at h2
    have h4 := congrArg τ h2
    rw [hτ.map_one, hτ.map_sum _ _ (fun i _ =>
      mul_mem (hE.map_mem' (hxu i)) (star_mem (hE.map_mem' (hxu i))))] at h4
    rw [h4]
    exact Finset.sum_congr rfl fun i _ =>
      hτ.mul_comm (star_mem (hE.map_mem' (hxu i))) (hE.map_mem' (hxu i))
  calc (m : ℂ) = ∑ _k : Fin m, (1 : ℂ) := by simp
    _ = ∑ k, ∑ i, τ (star (E (star (x k) * u i)) * E (star (x k) * u i)) := by
        simp_rw [hk]
    _ = ∑ i, ∑ k, τ (star (E (star (x k) * u i)) * E (star (x k) * u i)) := Finset.sum_comm
    _ ≤ ∑ i, τ (star (u i) * u i) := Finset.sum_le_sum fun i _ =>
        sum_trace_star_map_mul_self_le hτ hE hτE x hx horth (hu.mem i)

end Subfactor
