import Canon.Lemmas.Subfactor.TowerPositive

/-!
# Unitaries that normalise the first level of a Jones tower

Let `T 0 ⊆ T 1 ⊆ T 2` be the first levels of an algebraic Jones tower of an irreducible inclusion:
only scalars of `T 1` commute with `T 0`. A unitary `m` of `T 1` with `star m * T 0 * m ⊆ T 0`
gives the projection `m * e 1 * star m` of trace `τ = tr (e 1)` in `(T 0)' ∩ T 2`, two of these
projections are equal or orthogonal, and so the classes of such unitaries modulo `T 0` form a
group with at most `τ⁻¹` elements. Conversely a projection of `(T 0)' ∩ T 2` that is equivalent to
`e 1` in `T 2` comes from such a unitary.

## Main results

* `Subfactor.Normalizer.IsNormalizing`: the unitaries.
* `Subfactor.Normalizer.IsNormalizing.star_mul_mem_or_cexp_eq_zero`: the dichotomy.
* `Subfactor.Normalizer.IsNormalizing.exists_pow_mem`: finite order modulo `T 0`.
* `Subfactor.Normalizer.IsNormalizing.inv`: the inverses normalise as well.
* `Subfactor.Normalizer.exists_isNormalizing_of_partialIsometry`: the converse.
-/

namespace Subfactor.Normalizer

open Tower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]

/-- A unitary of `T 1` that conjugates `T 0` into itself. -/
structure IsNormalizing [StarModule ℂ B] (T : ℕ → StarSubalgebra ℂ B) (m : B) : Prop where
  /-- It lies in `T 1`. -/
  mem : m ∈ T 1
  /-- It is an isometry. -/
  isometry : star m * m = 1
  /-- It is a co-isometry. -/
  coisometry : m * star m = 1
  /-- It conjugates `T 0` into itself. -/
  conj_mem : ∀ n ∈ T 0, star m * n * m ∈ T 0

variable [StarModule ℂ B] {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {m m' : B}

/-- The unit normalises. -/
theorem isNormalizing_one : IsNormalizing T (1 : B) :=
  ⟨one_mem _, by rw [star_one, one_mul], by rw [star_one, one_mul],
    fun n hn => by rwa [star_one, one_mul, mul_one]⟩

/-- Products of normalising unitaries normalise. -/
theorem IsNormalizing.mul (hm : IsNormalizing T m) (hm' : IsNormalizing T m') :
    IsNormalizing T (m * m') where
  mem := mul_mem hm.mem hm'.mem
  isometry := by
    rw [star_mul, mul_assoc, ← mul_assoc (star m), hm.isometry, one_mul, hm'.isometry]
  coisometry := by
    rw [star_mul, mul_assoc, ← mul_assoc m', hm'.coisometry, one_mul, hm.coisometry]
  conj_mem n hn := by
    have h1 : star (m * m') * n * (m * m') = star m' * (star m * n * m) * m' := by
      rw [star_mul]
      simp only [mul_assoc]
    rw [h1]
    exact hm'.conj_mem _ (hm.conj_mem n hn)

/-- Powers of normalising unitaries normalise. -/
theorem IsNormalizing.pow (hm : IsNormalizing T m) : ∀ k : ℕ, IsNormalizing T (m ^ k)
  | 0 => by rw [pow_zero]; exact isNormalizing_one
  | k + 1 => by rw [pow_succ]; exact (hm.pow k).mul hm

/-- A normalising unitary moves a level-zero element across itself. -/
theorem IsNormalizing.mul_comm_conj (hm : IsNormalizing T m) (n : B) :
    m * (star m * n * m) = n * m := by
  rw [← mul_assoc, ← mul_assoc, hm.coisometry, one_mul]

/-- A unitary of `T 0` normalises. -/
theorem isNormalizing_of_mem (hmono : T 0 ≤ T 1) (hm : m ∈ T 0) (h1 : star m * m = 1)
    (h2 : m * star m = 1) : IsNormalizing T m :=
  ⟨hmono hm, h1, h2, fun _ hn => mul_mem (mul_mem (star_mem hm) hn) hm⟩

/-- The projection of a normalising unitary. -/
def proj (e : ℕ → B) (m : B) : B := m * e 1 * star m

section Tower

variable (h : IsAlgebraicJonesTower T e tr)
include h

/-- The projection of a normalising unitary lies in `T 2`. -/
theorem IsNormalizing.proj_mem (hm : IsNormalizing T m) : proj e m ∈ T 2 :=
  mul_mem (mul_mem (h.mono 1 hm.mem) (h.e_mem 0)) (h.mono 1 (star_mem hm.mem))

/-- The projection of a normalising unitary commutes with `T 0`. -/
theorem IsNormalizing.proj_commute (hm : IsNormalizing T m) {n : B} (hn : n ∈ T 0) :
    n * proj e m = proj e m * n := by
  have h1 : e 1 * (star m * n * m) = star m * n * m * e 1 := h.e_commute 0 (hm.conj_mem n hn)
  calc n * proj e m = n * m * e 1 * star m := by simp only [proj, mul_assoc]
    _ = m * (star m * n * m) * e 1 * star m := by rw [hm.mul_comm_conj]
    _ = m * (star m * n * m * e 1) * star m := by simp only [mul_assoc]
    _ = m * (e 1 * (star m * n * m)) * star m := by rw [h1]
    _ = m * e 1 * (star m * n * (m * star m)) := by simp only [mul_assoc]
    _ = proj e m * n := by rw [hm.coisometry, mul_one, proj]; simp only [mul_assoc]

/-- The projection of a normalising unitary lies in the relative commutant of `T 0` in `T 2`. -/
theorem IsNormalizing.proj_mem_relativeCommutant (hm : IsNormalizing T m) :
    proj e m ∈ relativeCommutant (T 0) (T 2) :=
  StarSubalgebra.mem_inf.mpr ⟨(StarSubalgebra.mem_centralizer_iff ℂ).mpr fun _ hn =>
    ⟨hm.proj_commute h hn, hm.proj_commute h (star_mem hn)⟩, hm.proj_mem h⟩

/-- It is a projection. -/
theorem IsNormalizing.isStarProjection_proj (hm : IsNormalizing T m) :
    IsStarProjection (proj e m) := by
  refine ⟨?_, ?_⟩
  · show proj e m * proj e m = proj e m
    calc proj e m * proj e m = m * e 1 * (star m * m) * (e 1 * star m) := by
          simp only [proj, mul_assoc]
      _ = m * (e 1 * e 1) * star m := by rw [hm.isometry, mul_one]; simp only [mul_assoc]
      _ = proj e m := by rw [h.e_mul_self 0, proj]
  · show star (proj e m) = proj e m
    rw [proj, star_mul, star_mul, star_star, h.star_e 0, ← mul_assoc]

/-- Its trace is `τ`. -/
theorem IsNormalizing.tr_proj (hm : IsNormalizing T m) : tr (proj e m) = tr (e 1) := by
  rw [proj, mul_assoc, h.tr_mul_comm 2 _ (h.mono 1 hm.mem) _
    (mul_mem (h.e_mem 0) (h.mono 1 (star_mem hm.mem))), mul_assoc, hm.isometry, mul_one]

/-- The product of two of the projections. -/
theorem IsNormalizing.proj_mul_proj (hm : IsNormalizing T m) (hm' : IsNormalizing T m') :
    proj e m * proj e m' = m * cexp T tr 0 (star m * m') * e 1 * star m' := by
  calc proj e m * proj e m' = m * (e 1 * (star m * m') * e 1) * star m' := by
        simp only [proj, mul_assoc]
    _ = _ := by
        rw [e_mul_mul_e_eq_cexp h (mul_mem (star_mem hm.mem) hm'.mem)]
        simp only [mul_assoc]

variable (hirr : ∀ x ∈ T 1, (∀ n ∈ T 0, n * x = x * n) → ∃ c : ℂ, x = c • (1 : B))
include hirr

omit h in
/-- The relative commutant of `star m * T 0 * m` is scalar as well. -/
theorem IsNormalizing.exists_eq_smul_one (hm : IsNormalizing T m) {x : B} (hx : x ∈ T 1)
    (hcomm : ∀ n ∈ T 0, star m * n * m * x = x * (star m * n * m)) :
    ∃ c : ℂ, x = c • (1 : B) := by
  obtain ⟨c, hc⟩ := hirr (m * x * star m) (mul_mem (mul_mem hm.mem hx) (star_mem hm.mem))
    fun n hn => by
      calc n * (m * x * star m) = n * m * x * star m := by simp only [mul_assoc]
        _ = m * (star m * n * m * x) * star m := by
            rw [← hm.mul_comm_conj n]; simp only [mul_assoc]
        _ = m * x * (star m * n * (m * star m)) := by
            rw [hcomm n hn]; simp only [mul_assoc]
        _ = m * x * star m * n := by rw [hm.coisometry, mul_one]; simp only [mul_assoc]
  refine ⟨c, ?_⟩
  have h2 := congrArg (fun y => star m * y * m) hc
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, hm.isometry] at h2
  rwa [← mul_assoc, ← mul_assoc, hm.isometry, one_mul, mul_assoc, hm.isometry, mul_one] at h2

/-- **The dichotomy.** For two normalising unitaries `star m * m'` lies in `T 0` or has no
component in it. -/
theorem IsNormalizing.star_mul_mem_or_cexp_eq_zero (hm : IsNormalizing T m)
    (hm' : IsNormalizing T m') :
    star m * m' ∈ T 0 ∨ cexp T tr 0 (star m * m') = 0 := by
  set d := star m * m' with hd_def
  have hd : d ∈ T 1 := mul_mem (star_mem hm.mem) hm'.mem
  set c := cexp T tr 0 d with hc_def
  have hc : c ∈ T 0 := cexp_mem T tr 0 d
  have hc1 : c ∈ T 1 := h.mono 0 hc
  by_cases hc0 : c = 0
  · exact Or.inr hc0
  left
  -- the intertwining relations
  have hdrel : ∀ n : B, star m * n * m * d = d * (star m' * n * m') := fun n => by
    rw [hd_def]
    calc star m * n * m * (star m * m') = star m * n * (m * star m) * m' := by
          simp only [mul_assoc]
      _ = star m * n * m' := by rw [hm.coisometry, mul_one]
      _ = star m * (m' * star m') * n * m' := by rw [hm'.coisometry, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hcrel : ∀ n ∈ T 0, star m * n * m * c = c * (star m' * n * m') := fun n hn => by
    rw [hc_def, ← cexp_mul_left h (hm.conj_mem n hn) hd, hdrel,
      cexp_mul_right h (hm'.conj_mem n hn) hd]
  have hcrel' : ∀ n ∈ T 0, star c * (star m * n * m) = star m' * n * m' * star c := fun n hn => by
    have h1 := congrArg star (hcrel (star n) (star_mem hn))
    simp only [star_mul, star_star, mul_assoc] at h1 ⊢
    exact h1
  obtain ⟨l, hl⟩ := hm.exists_eq_smul_one hirr (mul_mem hd (star_mem hc1)) fun n hn => by
    rw [← mul_assoc, hdrel, mul_assoc, ← hcrel' n hn, ← mul_assoc]
  obtain ⟨l', hl'⟩ := hm'.exists_eq_smul_one hirr (mul_mem (star_mem hc1) hd) fun n hn => by
    rw [← mul_assoc, ← hcrel' n hn, mul_assoc, hdrel, ← mul_assoc]
  have hcc : c * star c = l • (1 : B) := by
    have h1 := congrArg (cexp T tr 0) hl
    rwa [cexp_mul_right h (star_mem hc) hd, cexp_smul h l (one_mem _),
      cexp_eq h (one_mem _) (one_mem (T 0)) (fun _ _ => rfl)] at h1
  have hcc' : star c * c = l' • (1 : B) := by
    have h1 := congrArg (cexp T tr 0) hl'
    rwa [cexp_mul_left h (star_mem hc) hd, cexp_smul h l' (one_mem _),
      cexp_eq h (one_mem _) (one_mem (T 0)) (fun _ _ => rfl)] at h1
  have hll : l = l' := by
    have h1 := h.tr_mul_comm 0 c hc (star c) (star_mem hc)
    rwa [hcc, hcc', map_smul, map_smul, h.tr_one, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h1
  have hl0 : l ≠ 0 := fun h0 => by
    refine hc0 (h.eq_zero_of_tr_mul_star_self hc ?_)
    rw [hcc, h0, zero_smul, map_zero]
  have h1 : l • d = l • c := by
    have h2 : d * (star c * c) = d * star c * c := (mul_assoc _ _ _).symm
    rw [hcc', hl, ← hll, mul_smul_comm, mul_one, smul_mul_assoc, one_mul] at h2
    exact h2
  rw [(smul_right_injective B hl0) h1]
  exact hc

/-- A normalising unitary has a positive power in `T 0`. -/
theorem IsNormalizing.exists_pow_mem (hm : IsNormalizing T m) :
    ∃ k, 1 ≤ k ∧ m ^ k ∈ T 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, htr⟩ := h.exists_tau_pos
  obtain ⟨K, hK⟩ := exists_nat_gt t⁻¹
  have horth : ∀ i j : ℕ, i < j → proj e (m ^ i) * proj e (m ^ j) = 0 := fun i j hij => by
    rw [(hm.pow i).proj_mul_proj h (hm.pow j)]
    rcases (hm.pow i).star_mul_mem_or_cexp_eq_zero h hirr (hm.pow j) with h1 | h1
    · refine absurd ?_ (hcon (j - i) (by omega))
      rwa [show j = i + (j - i) by omega, pow_add, ← mul_assoc, (hm.pow i).isometry,
        one_mul] at h1
    · rw [h1, mul_zero, zero_mul, zero_mul]
  have horth' : ∀ i j : ℕ, i ≠ j → proj e (m ^ i) * proj e (m ^ j) = 0 := fun i j hij => by
    rcases Nat.lt_or_lt_of_ne hij with h1 | h1
    · exact horth i j h1
    · have h2 := congrArg star (horth j i h1)
      rwa [star_zero, star_mul, ((hm.pow i).isStarProjection_proj h).isSelfAdjoint.star_eq,
        ((hm.pow j).isStarProjection_proj h).isSelfAdjoint.star_eq] at h2
  set P := ∑ i ∈ Finset.range K, proj e (m ^ i) with hP
  have hPs : star P = P := by
    rw [hP, star_sum]
    exact Finset.sum_congr rfl fun i _ =>
      ((hm.pow i).isStarProjection_proj h).isSelfAdjoint.star_eq
  have hPP : P * P = P := by
    rw [hP, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => horth' i j hj.symm)
      (fun h1 => absurd hi h1)]
    exact ((hm.pow i).isStarProjection_proj h).isIdempotentElem.eq
  have hmem : 1 - P ∈ T 2 := sub_mem (one_mem _) (sum_mem fun i _ => (hm.pow i).proj_mem h)
  have hQ : star (1 - P) * (1 - P) = 1 - P := by
    rw [star_sub, star_one, hPs, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  have htrP : tr (1 - P) = ((1 - K * t : ℝ) : ℂ) := by
    rw [map_sub, h.tr_one, hP, map_sum, Finset.sum_congr rfl fun i _ => (hm.pow i).tr_proj h,
      Finset.sum_const, Finset.card_range, htr, nsmul_eq_mul]
    push_cast
    ring
  have hneg : 1 - (K : ℝ) * t < 0 := by
    have h1 := mul_lt_mul_of_pos_right hK ht
    rw [inv_mul_cancel₀ ht.ne'] at h1
    linarith
  by_cases h0 : 1 - P = 0
  · rw [h0, map_zero] at htrP
    have h1 : (1 : ℝ) - K * t = 0 := by exact_mod_cast htrP.symm
    linarith
  · obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos 2 _ hmem h0
    rw [hQ, htrP] at hr'
    have h1 : (1 : ℝ) - K * t = r := by exact_mod_cast hr'
    linarith

/-- The inverse of a normalising unitary normalises. -/
theorem IsNormalizing.inv (hm : IsNormalizing T m) : IsNormalizing T (star m) := by
  obtain ⟨k, hk, hu⟩ := hm.exists_pow_mem h hirr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hN := hm.pow (k + 1)
  have hu' : IsNormalizing T (star (m ^ (k + 1))) :=
    isNormalizing_of_mem (h.mono 0) (star_mem hu) (by rw [star_star, hN.coisometry])
      (by rw [star_star, hN.isometry])
  have h1 : star m = m ^ k * star (m ^ (k + 1)) := by
    rw [pow_succ, star_mul]
    calc star m = 1 * star m := (one_mul _).symm
      _ = m ^ k * star (m ^ k) * star m := by rw [(hm.pow k).coisometry]
      _ = _ := by
        have h2 : m ^ k * m = m * m ^ k := (Commute.pow_self m k).eq
        have h3 : star (m ^ k) * star m = star m * star (m ^ k) := by
          rw [← star_mul, ← star_mul, h2]
        rw [mul_assoc, h3]
  rw [h1]
  exact (hm.pow k).mul hu'

omit hirr in
/-- Every element of `T 2` becomes an element of `T 1` in front of `e 1`. -/
theorem exists_mem_mul_e_one_eq {z : B} (hz : z ∈ T 2) : ∃ x ∈ T 1, z * e 1 = x * e 1 := by
  have hz' : z ∈ Submodule.span ℂ {z : B | ∃ x ∈ T 1, ∃ y ∈ T 1, z = x * e 1 * y} := by
    rw [h.span_eq 0]; exact hz
  clear hz
  induction hz' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    refine ⟨x * cexp T tr 0 y, mul_mem hx (h.mono 0 (cexp_mem T tr 0 y)), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_assoc (e 1), e_mul_mul_e_eq_cexp h hy, ← mul_assoc]
  | zero => exact ⟨0, zero_mem _, rfl⟩
  | add z w _ _ hz hw =>
    obtain ⟨x, hx, hxe⟩ := hz
    obtain ⟨y, hy, hye⟩ := hw
    exact ⟨x + y, add_mem hx hy, by rw [add_mul, add_mul, hxe, hye]⟩
  | smul c z _ hz =>
    obtain ⟨x, hx, hxe⟩ := hz
    exact ⟨c • x, (T 1).smul_mem hx c, by rw [smul_mul_assoc, smul_mul_assoc, hxe]⟩

/-- **Projections of trace `τ` come from normalising unitaries.** A partial isometry of `T 2`
from `e 1` to a projection that commutes with `T 0` gives a normalising unitary with that
projection. -/
theorem exists_isNormalizing_of_partialIsometry {v : B} (hv : v ∈ T 2)
    (hve : v * e 1 = v) (hvv : star v * v = e 1)
    (hcomm : ∀ n ∈ T 0, n * (v * star v) = v * star v * n) :
    ∃ m, IsNormalizing T m ∧ proj e m = v * star v := by
  obtain ⟨m, hm, hme⟩ := exists_mem_mul_e_one_eq h hv
  rw [hve] at hme
  have hp : v * star v = m * e 1 * star m := by
    rw [hme, star_mul, h.star_e 0, ← mul_assoc, mul_assoc m, h.e_mul_self 0]
  have hmm : star m * m ∈ T 1 := mul_mem (star_mem hm) hm
  have hE : cexp T tr 0 (star m * m) = 1 := by
    have h1 : cexp T tr 0 (star m * m) * e 1 = 1 * e 1 := by
      rw [← e_mul_mul_e_eq_cexp h hmm, one_mul]
      calc e 1 * (star m * m) * e 1 = star v * v := by
            rw [hme, star_mul, h.star_e 0]; simp only [mul_assoc]
        _ = e 1 := hvv
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (h.mono 0 (cexp_mem T tr 0 _)) (one_mem _)) ?_)
    rw [sub_mul, h1, sub_self]
  have hms : m * star m ∈ T 1 := mul_mem hm (star_mem hm)
  have htrp : ∀ x ∈ T 1, tr (m * e 1 * star m * x) = tr (e 1) * tr (m * star m * x) := by
    intro x hx
    rw [← tr_cexp h (mul_mem (mul_mem (mul_mem (h.mono 1 hm) (h.e_mem 0))
      (h.mono 1 (star_mem hm))) (h.mono 1 hx)),
      cexp_mul_right h hx (mul_mem (mul_mem (h.mono 1 hm) (h.e_mem 0))
        (h.mono 1 (star_mem hm))), cexp_mul_e_mul h hm (star_mem hm), smul_mul_assoc,
      map_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ := hirr (m * star m) hms fun n hn => by
    have hn1 := h.mono 0 hn
    refine h.eq_of_tr_mul_eq (mul_mem hn1 hms) (mul_mem hms hn1) fun x hx => ?_
    apply mul_left_cancel₀ h.tau_ne_zero
    rw [mul_assoc n, h.tr_mul_comm 1 n hn1 _ (mul_mem hms hx), mul_assoc (m * star m) x n,
      mul_assoc (m * star m) n x, ← htrp _ (mul_mem hx hn1), ← htrp _ (mul_mem hn1 hx),
      ← mul_assoc (m * e 1 * star m) n x, ← hp, ← hcomm n hn, hp]
    have hp2 : m * e 1 * star m ∈ T 2 :=
      mul_mem (mul_mem (h.mono 1 hm) (h.e_mem 0)) (h.mono 1 (star_mem hm))
    rw [mul_assoc n, h.tr_mul_comm 2 n (h.mono 1 hn1) _ (mul_mem hp2 (h.mono 1 hx))]
    simp only [mul_assoc]
  have htmm : tr (star m * m) = 1 := by rw [← tr_cexp h hmm, hE, h.tr_one]
  have hc1 : c = 1 := by
    have h1 := h.tr_mul_comm 1 m hm (star m) (star_mem hm)
    rwa [hc, map_smul, h.tr_one, smul_eq_mul, mul_one, htmm] at h1
  rw [hc1, one_smul] at hc
  have hsm : star m * m = 1 := by
    refine (sub_eq_zero.1 (h.eq_zero_of_tr_star_mul_self (sub_mem (one_mem _) hmm) ?_)).symm
    have hQ : star (1 - star m * m) * (1 - star m * m) = 1 - star m * m := by
      have h1 : star m * m * (star m * m) = star m * m := by
        rw [mul_assoc, ← mul_assoc m, hc, one_mul]
      rw [star_sub, star_one, star_mul, star_star, sub_mul, one_mul, mul_sub, mul_one, h1,
        sub_self, sub_zero]
    rw [hQ, map_sub, h.tr_one, htmm, sub_self]
  refine ⟨m, ⟨hm, hsm, hc, fun n hn => ?_⟩, hp.symm⟩
  rw [h.mem_iff_commute_e 0 (mul_mem (mul_mem (star_mem hm) (h.mono 0 hn)) hm)]
  have h1 : star m * (n * (v * star v)) * m = star m * (v * star v * n) * m := by
    rw [hcomm n hn]
  rw [hp] at h1
  calc e 1 * (star m * n * m) = star m * m * (e 1 * (star m * n * m)) := by rw [hsm, one_mul]
    _ = star m * (m * e 1 * star m * n) * m := by simp only [mul_assoc]
    _ = star m * (n * (m * e 1 * star m)) * m := h1.symm
    _ = star m * n * m * e 1 * (star m * m) := by simp only [mul_assoc]
    _ = star m * n * m * e 1 := by rw [hsm, mul_one]

end Tower

end Subfactor.Normalizer
