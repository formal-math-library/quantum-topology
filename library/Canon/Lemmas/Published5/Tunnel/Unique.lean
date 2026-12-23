import Canon.Lemmas.Published5.Tunnel.Basic

/-!
# Uniqueness of downward Jones projections and of tunnels

Two downward Jones projections of `Q ⊆ R` are conjugate by a unitary of `Q`, and two tunnels of
`N ⊆ M` are conjugate by unitaries of `N` up to every finite level.
-/

namespace Published5

open VonNeumannAlgebra Subfactor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M Q R : VonNeumannAlgebra H} {e e' : H →L[ℂ] H}

/-- Two projections of a factor with a trace whose expectations onto `Q` are the same scalar, and
which multiply `R` into `Q`, are conjugate by a unitary of `Q`. -/
theorem IsMarkovProjection.exists_unitary {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} {c : ℂ}
    (h : IsMarkovProjection Q R e tr c) (h' : IsMarkovProjection Q R e' tr c) :
    ∃ u ∈ Q, star u * u = 1 ∧ u * star u = 1 ∧ u * e * star u = e' := by
  obtain ⟨Ξ, hΞ, htr⟩ := h.isTrace.exists_isTraceVector
  obtain ⟨v, hv, hve, hve'⟩ := hΞ.exists_partialIsometry_of_vecSum_eq h.isFactor h.mem h'.mem
    h.isStarProjection h'.isStarProjection
    (by rw [← htr e h.mem, ← htr e' h'.mem, h.tr_eq, h'.tr_eq])
  obtain ⟨u, hu, huv⟩ := h.exists_mul_eq v hv
  have hv1 : v * e = v := mul_eq_of_star_mul_self h.isStarProjection hve
  have hue : u * e * star u = e' := by
    rw [← hve', ← hv1, huv, star_mul, h.star_eq, ← mul_assoc (u * e), mul_assoc u e e, h.mul_self]
  have huQ := star_mem hu
  have huu : u * star u = 1 := by
    refine h.eq_of_tr_mul_eq (mul_mem hu huQ) (one_mem Q) fun z hz => ?_
    have h1 := h'.tr_mul z hz
    rw [← hue, mul_assoc, mul_assoc, h.tr_mul_comm (h.le hu)
      (mul_mem h.mem (h.le (mul_mem huQ hz))), mul_assoc, h.tr_mul _ (mul_mem (mul_mem huQ hz) hu),
      mul_assoc, h.tr_mul_comm (h.le huQ) (h.le (mul_mem hz hu)), mul_assoc,
      h.tr_mul_comm (h.le hz) (h.le (mul_mem hu huQ))] at h1
    rw [one_mul, mul_left_cancel₀ h.ne_zero h1]
  refine ⟨u, hu, ?_, huu, hue⟩
  have h2 := (h.isTrace.of_le h.le).mul_star_eq_one_of_star_mul_eq_one huQ (by rw [star_star, huu])
  rwa [star_star] at h2

/-- Conjugation by a unitary `u` of an algebra `M` with a trace carries a projection of this kind
for `Q ⊆ R` to one for `u Q u⋆ ⊆ u R u⋆`. -/
theorem IsMarkovProjection.conj {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ} {c : ℂ} {Q' R' : VonNeumannAlgebra H}
    (h : IsMarkovProjection Q R e tr c) (hM : M.IsTrace (fun x => tr x)) (hRM : R ≤ M)
    {u : H →L[ℂ] H} (hu : u ∈ M) (h1 : star u * u = 1) (h2 : u * star u = 1)
    (hQ' : ∀ x, x ∈ Q ↔ u * x * star u ∈ Q') (hR' : ∀ x, x ∈ R ↔ u * x * star u ∈ R')
    (hQR : Q' ≤ R') (hRM' : R' ≤ M) (hf : R'.IsFactorB) :
    IsMarkovProjection Q' R' (u * e * star u) tr c := by
  have hus := star_mem hu
  have hback : ∀ x, u * (star u * x * u) * star u = x := fun x => by
    rw [mul_assoc, mul_assoc (star u * x), h2, mul_one, ← mul_assoc, h2, one_mul]
  refine ⟨hQR, hf, hM.of_le hRM', (hR' e).1 h.mem, ⟨?_, ?_⟩, h.ne_zero, fun z hz => ?_,
    fun x hx => ?_⟩
  · show u * e * star u * (u * e * star u) = u * e * star u
    rw [mul_assoc, ← mul_assoc (star u), ← mul_assoc (star u), h1, one_mul, ← mul_assoc,
      mul_assoc u e e, h.mul_self]
  · show star (u * e * star u) = u * e * star u
    rw [star_mul, star_mul, star_star, h.star_eq, mul_assoc]
  · have hzM := hRM' (hQR hz)
    have heM := hRM h.mem
    have hzQ : star u * z * u ∈ Q := (hQ' _).2 (by rw [hback]; exact hz)
    have h3 : tr (star u * z * u) = tr z := by
      rw [hM.mul_comm (mul_mem hus hzM) hu, ← mul_assoc, h2, one_mul]
    rw [← h3, ← h.tr_mul _ hzQ, mul_assoc, mul_assoc,
      hM.mul_comm hu (mul_mem heM (mul_mem hus hzM)), mul_assoc, mul_assoc]
  · obtain ⟨y, hy, hxy⟩ := h.exists_mul_eq (star u * x * u) ((hR' _).2 (by rw [hback]; exact hx))
    refine ⟨u * y * star u, (hQ' y).1 hy, ?_⟩
    calc x * (u * e * star u) = u * (star u * x * u) * star u * (u * e * star u) := by rw [hback]
      _ = u * (star u * x * u * ((star u * u) * e)) * star u := by simp only [mul_assoc]
      _ = u * y * (star u * u) * e * star u := by rw [h1, one_mul, hxy, mul_one, mul_assoc u y e]
      _ = u * y * star u * (u * e * star u) := by simp only [mul_assoc]

/-- **Uniqueness of downward Jones projections.** Two downward Jones projections of `Q ⊆ R` are
conjugate by a unitary of `Q`. -/
theorem IsDownwardJonesProjection.exists_unitary (h : IsDownwardJonesProjection Q R e)
    (h' : IsDownwardJonesProjection Q R e') :
    ∃ u ∈ Q, star u * u = 1 ∧ u * star u = 1 ∧ u * e * star u = e' := by
  obtain ⟨τ, hτ⟩ := h.2.1.2.2
  obtain ⟨tr, htr⟩ := exists_linearMap_eq_of_isTrace hτ
  exact (h.isMarkovProjection (hτ.of_forall_eq htr)).exists_unitary
    (h'.isMarkovProjection (hτ.of_forall_eq htr))

variable {P P' : ℕ → VonNeumannAlgebra H} {p p' : ℕ → H →L[ℂ] H}

/-- **Uniqueness of tunnels up to a finite level.** For two tunnels of `N ⊆ M` and every `n`, some
unitary of `N` conjugates the first `n + 2` terms of one tunnel to those of the other, and the first
`n` projections to each other. -/
theorem IsTunnel.exists_unitary (h : IsTunnel N M P p) (h' : IsTunnel N M P' p') (n : ℕ) :
    ∃ u ∈ N, star u * u = 1 ∧ u * star u = 1 ∧
      (∀ k ≤ n + 1, ∀ x, x ∈ P k ↔ u * x * star u ∈ P' k) ∧
      ∀ k < n, u * p k * star u = p' k := by
  have hP0 : P 0 = M := h.2.2.2.1
  have hP1 : P 1 = N := h.2.2.2.2.1
  have hP0' : P' 0 = M := h'.2.2.2.1
  have hP1' : P' 1 = N := h'.2.2.2.2.1
  have hanti : Antitone P := antitone_nat_of_succ_le h.2.2.2.2.2.1
  have hanti' : Antitone P' := antitone_nat_of_succ_le h'.2.2.2.2.2.1
  obtain ⟨tr, htr, -⟩ := h.2.2.2.2.2.2
  have hM : ∀ k, P k ≤ M := fun k => hP0 ▸ hanti (Nat.zero_le k)
  have hM' : ∀ k, P' k ≤ M := fun k => hP0' ▸ hanti' (Nat.zero_le k)
  have hNM : N ≤ M := hP1 ▸ hM 1
  induction n with
  | zero =>
    refine ⟨1, one_mem N, by rw [star_one, one_mul], by rw [star_one, one_mul], fun k hk x => ?_,
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    rw [one_mul, star_one, mul_one]
    interval_cases k
    · rw [hP0, hP0']
    · rw [hP1, hP1']
  | succ n ih =>
    obtain ⟨u, hu, hu1, hu2, huP, hup⟩ := ih
    have hus := star_mem hu
    have h1 := ((h.isDownwardJonesProjection n).isMarkovProjection (htr.of_le (hM n))).conj htr
      (hM n) (hNM hu) hu1 hu2 (huP (n + 1) le_rfl) (huP n (by omega)) (hanti' n.le_succ) (hM' n)
      (h'.isIIOneFactor n).1
    have h2 := (h'.isDownwardJonesProjection n).isMarkovProjection (htr.of_le (hM' n))
    rw [h.jonesIndex_eq n] at h1
    rw [h'.jonesIndex_eq n] at h2
    obtain ⟨v, hv, hv1, hv2, hve⟩ := h1.exists_unitary h2
    have hvs := star_mem hv
    have hassoc : ∀ x, v * u * x * star (v * u) = v * (u * x * star u) * star v := fun x => by
      rw [star_mul]; simp only [mul_assoc]
    have hback : ∀ x, star v * (v * x * star v) * v = x := fun x => by
      rw [mul_assoc v, ← mul_assoc (star v), hv1, one_mul, mul_assoc, hv1, mul_one]
    have hvP : ∀ k ≤ n + 1, ∀ x, x ∈ P' k ↔ v * x * star v ∈ P' k := fun k hk x => by
      have hvk : v ∈ P' k := hanti' hk hv
      refine ⟨fun hx => mul_mem (mul_mem hvk hx) (star_mem hvk), fun hx => ?_⟩
      rw [← hback x]
      exact mul_mem (mul_mem (star_mem hvk) hx) hvk
    have hvuP : ∀ k ≤ n + 1, ∀ x, x ∈ P k ↔ v * u * x * star (v * u) ∈ P' k := fun k hk x => by
      rw [huP k hk x, hvP k hk, hassoc]
    have hvup : ∀ k < n + 1, v * u * p k * star (v * u) = p' k := fun k hk => by
      rw [hassoc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · have h3 : p' k * v = v * p' k := ((h'.mem_iff k v).1 (hanti' (by omega) hv)).2
        rw [hup k hk, ← h3, mul_assoc, hv2, mul_one]
      · exact hve
    have hvu1 : star (v * u) * (v * u) = 1 := by
      rw [star_mul, mul_assoc, ← mul_assoc (star v), hv1, one_mul, hu1]
    refine ⟨v * u, mul_mem (hP1' ▸ hanti' (by omega) hv) hu, hvu1, ?_, fun k hk x => ?_, hvup⟩
    · rw [star_mul, mul_assoc, ← mul_assoc u, hu2, one_mul, hv2]
    · rcases Nat.le_succ_iff.1 hk with hk | rfl
      · exact hvuP k hk x
      · rw [h.mem_iff n x, h'.mem_iff n, hvuP (n + 1) le_rfl x, ← hvup n (Nat.lt_succ_self n)]
        refine and_congr_right fun _ => ?_
        set w := v * u
        have hprod : ∀ a b, w * a * star w * (w * b * star w) = w * (a * b) * star w := by
          intro a b
          rw [mul_assoc w b, ← mul_assoc (w * a * star w), mul_assoc (w * a) (star w) w, hvu1,
            mul_one]
          simp only [mul_assoc]
        rw [hprod, hprod]
        refine ⟨fun hx => by rw [hx], fun hx => ?_⟩
        have h4 := congrArg (fun y => star w * y * w) hx
        simp only [mul_assoc, hvu1, mul_one] at h4
        simpa only [← mul_assoc, hvu1, one_mul] using h4

end Published5
