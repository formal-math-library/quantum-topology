/-
Runs and saddle feet in a free group.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PuncturedSurface

/-!
# The algebra of runs

Runs of consecutive arcs form a cocycle. If the feet `L`, `H` of two saddles conjugate the runs of
full cycles and the run of one cycle has value `±1` under a homomorphism to the integers, then the
centraliser of this run consists of its powers, so the feet and a run between compose to a run.
Moving a foot along the cycles keeps this equation; where corners meet, the two feet compose to a
run by themselves.

## Main definitions

* `Manifold3.SeifertIsotopy.arcRun`

## Main results

* `Manifold3.SeifertIsotopy.exists_feet_eq_run`
* `Manifold3.SeifertIsotopy.slid_feet_eq_run`
* `Manifold3.SeifertIsotopy.feet_eq_run_of_dvd`
-/

namespace Manifold3.SeifertIsotopy

variable {G : Type*} [Group G]

/-- The product of the values of `k` arcs that follow one another from `l`. -/
def forwardRun (A : ℤ → G) (sh l : ℤ) : ℕ → G
  | 0 => 1
  | k + 1 => forwardRun A sh l k * A (l + k * sh)

/-- The value of the run of `j` arcs from `l`, backwards if `j` is negative. -/
def arcRun (A : ℤ → G) (sh l : ℤ) : ℤ → G
  | .ofNat k => forwardRun A sh l k
  | .negSucc k => (forwardRun A sh (l - (k + 1) * sh) (k + 1))⁻¹

variable {A : ℤ → G} {sh n : ℤ}

theorem forwardRun_succ_left (l : ℤ) (k : ℕ) :
    forwardRun A sh l (k + 1) = A l * forwardRun A sh (l + sh) k := by
  induction k with
  | zero => simp [forwardRun]
  | succ k ih =>
    rw [forwardRun, ih, forwardRun, mul_assoc]
    congr 3
    push_cast
    ring

@[simp] theorem arcRun_natCast (l : ℤ) (k : ℕ) : arcRun A sh l k = forwardRun A sh l k := rfl

@[simp] theorem arcRun_zero (l : ℤ) : arcRun A sh l 0 = 1 := rfl

theorem arcRun_succ (l j : ℤ) : arcRun A sh l (j + 1) = arcRun A sh l j * A (l + j * sh) := by
  match j with
  | .ofNat k =>
    show arcRun A sh l ((k + 1 : ℕ) : ℤ) = _
    rfl
  | .negSucc 0 =>
    show 1 = (forwardRun A sh (l - (0 + 1) * sh) 1)⁻¹ * A (l + Int.negSucc 0 * sh)
    simp [forwardRun, Int.negSucc_eq, sub_eq_add_neg]
  | .negSucc (k + 1) =>
    show (forwardRun A sh (l - (k + 1) * sh) (k + 1))⁻¹ =
      (forwardRun A sh (l - ((k + 1 : ℕ) + 1) * sh) (k + 1 + 1))⁻¹ * A _
    rw [forwardRun_succ_left (l - _) (k + 1), mul_inv_rev,
      show l + Int.negSucc (k + 1) * sh = l - ((k + 1 : ℕ) + 1) * sh by
        rw [Int.negSucc_eq]; ring, inv_mul_cancel_right]
    congr 2
    push_cast
    ring

/-- **Runs form a cocycle.** -/
theorem arcRun_add (l i j : ℤ) :
    arcRun A sh l (i + j) = arcRun A sh l i * arcRun A sh (l + i * sh) j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih => rw [← add_assoc, arcRun_succ, ih, arcRun_succ, mul_assoc]; ring_nf
  | pred j ih =>
    have h1 := arcRun_succ (A := A) (sh := sh) l (i + (-(j : ℤ) - 1))
    have h2 := arcRun_succ (A := A) (sh := sh) (l + i * sh) (-(j : ℤ) - 1)
    rw [show i + (-(j : ℤ) - 1) + 1 = i + -(j : ℤ) by ring, ih] at h1
    rw [sub_add_cancel] at h2
    rw [h2, ← mul_assoc, show l + i * sh + (-(j : ℤ) - 1) * sh = l + (i + (-(j : ℤ) - 1)) * sh by
      ring] at h1
    exact (mul_right_cancel h1).symm

theorem arcRun_inv (l j : ℤ) : (arcRun A sh l j)⁻¹ = arcRun A sh (l + j * sh) (-j) :=
  inv_eq_of_mul_eq_one_right (by rw [← arcRun_add, add_neg_cancel, arcRun_zero])

variable (hA : ∀ l, A (l + n) = A l)
include hA

/-- Runs from congruent positions are equal. -/
theorem arcRun_congr {l l' : ℤ} (h : n ∣ l' - l) (j : ℤ) :
    arcRun A sh l' j = arcRun A sh l j := by
  obtain ⟨z, hz⟩ := h
  have hp : ∀ y, A (y + n * z) = A y := fun y => by
    have hper : Function.Periodic A n := hA
    simpa [mul_comm] using hper.int_mul z y
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [arcRun_succ, arcRun_succ, ih, ← hp (l + _)]
    congr 2
    linarith
  | pred j ih =>
    have h1 := arcRun_succ (A := A) (sh := sh) l' (-(j : ℤ) - 1)
    have h2 := arcRun_succ (A := A) (sh := sh) l (-(j : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih, h2, ← hp (l + _), show l + (-(j : ℤ) - 1) * sh + n * z = l' + (-(j : ℤ) - 1) * sh by
      linarith] at h1
    exact (mul_right_cancel h1).symm

variable {k' : ℤ} (hk' : n ∣ k' * sh)
include hk'

/-- A run conjugates the full cycle at its end to the one at its beginning. -/
theorem arcRun_mul_cycle {l l' i : ℤ} (h : n ∣ l' - (l + i * sh)) :
    arcRun A sh l i * arcRun A sh l' k' = arcRun A sh l k' * arcRun A sh l i := by
  rw [arcRun_congr hA h, ← arcRun_add, add_comm, arcRun_add,
    arcRun_congr hA (l := l) (l' := l + k' * sh) (by simpa using hk')]

/-- Powers of a full cycle are runs. -/
theorem arcRun_zpow (l z : ℤ) : arcRun A sh l k' ^ z = arcRun A sh l (z * k') := by
  induction z using Int.induction_on with
  | zero => simp
  | succ z ih =>
    rw [zpow_add_one, ih, add_mul, one_mul, arcRun_add,
      arcRun_congr hA (l := l) (l' := l + (z : ℤ) * k' * sh)]
    rw [add_sub_cancel_left, mul_assoc]
    exact hk'.mul_left _
  | pred z ih =>
    rw [zpow_sub_one, ih, arcRun_inv,
      arcRun_congr hA (l := l) (l' := l + k' * sh) (by simpa using hk'),
      show (-(z : ℤ) - 1) * k' = -(z : ℤ) * k' + -k' by ring, arcRun_add,
      arcRun_congr hA (l := l) (l' := l + -(z : ℤ) * k' * sh)]
    rw [add_sub_cancel_left, mul_assoc]
    exact hk'.mul_left _

omit hA hk' in
/-- **Two feet and a run between compose to a run.** -/
theorem exists_feet_eq_run [IsFreeGroup G] (hA : ∀ l, A (l + n) = A l) (hk' : n ∣ k' * sh)
    (f : G →* Multiplicative ℤ) {k l i j : ℤ} {L H : G}
    (hL : L * arcRun A sh (k + 1) k' * L⁻¹ = arcRun A sh k k')
    (hH : H * arcRun A sh (l + 1) k' * H⁻¹ = arcRun A sh l k')
    (hi : n ∣ l - (k + 1 + i * sh)) (hj : n ∣ l + 1 - (k + j * sh))
    (hunit : IsUnit (f (arcRun A sh k k')).toAdd) :
    ∃ D, n ∣ D * sh - 2 ∧ L * arcRun A sh (k + 1) i * H = arcRun A sh k (i + D) := by
  set K := arcRun A sh k k'
  set Ri := arcRun A sh (k + 1) i
  set Rj := arcRun A sh k j
  have h1 := arcRun_mul_cycle hA hk' hi
  have h2 := arcRun_mul_cycle hA hk' hj
  have hcomm : Commute (L * Ri * H * Rj⁻¹) K := by
    show L * Ri * H * Rj⁻¹ * K = K * (L * Ri * H * Rj⁻¹)
    have e2 : Rj⁻¹ * K = arcRun A sh (l + 1) k' * Rj⁻¹ :=
      (inv_mul_eq_iff_eq_mul).2 (by rw [← mul_assoc, h2, mul_inv_cancel_right])
    calc L * Ri * H * Rj⁻¹ * K = L * Ri * (H * arcRun A sh (l + 1) k') * Rj⁻¹ := by
          simp only [mul_assoc, e2]
      _ = L * (Ri * arcRun A sh l k') * H * Rj⁻¹ := by
          rw [← hH]; simp only [mul_assoc, inv_mul_cancel_left]
      _ = L * arcRun A sh (k + 1) k' * Ri * H * Rj⁻¹ := by rw [h1]; simp only [mul_assoc, Ri]
      _ = K * (L * Ri * H * Rj⁻¹) := by
          rw [← hL]; simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, L * Ri * H * Rj⁻¹ = K ^ z :=
    ⟨_, IsFreeGroup.eq_zpow_of_commute_of_isUnit f hunit hcomm⟩
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  obtain ⟨c, hc⟩ := hk'
  refine ⟨z * k' + j - i, ⟨a - b + z * c, by linear_combination ha - hb + z * hc⟩, ?_⟩
  rw [mul_inv_eq_iff_eq_mul] at hz
  rw [hz, arcRun_zpow hA ⟨c, hc⟩, show i + (z * k' + j - i) = z * k' + j by ring, arcRun_add,
    arcRun_congr hA (l := k) (l' := k + z * k' * sh) ⟨z * c, by linear_combination z * hc⟩]

omit hk' in
/-- **Feet moved along the cycles** by `u` and `v` arcs. -/
theorem slid_feet_eq_run {k l i D : ℤ} {L H : G} (hi : n ∣ l - (k + 1 + i * sh))
    (h : L * arcRun A sh (k + 1) i * H = arcRun A sh k (i + D)) (hD : n ∣ D * sh - 2) (u v : ℤ) :
    ((arcRun A sh k u)⁻¹ * L * arcRun A sh (k + 1) u) *
        arcRun A sh (k + 1 + u * sh) (i + v - u) *
        ((arcRun A sh l v)⁻¹ * H * arcRun A sh (l + 1) v) =
      arcRun A sh (k + u * sh) (i + v - u + D) := by
  have hl1 : n ∣ k + (i + D) * sh - (l + 1) := by
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hD
    exact ⟨b - a, by linear_combination hb - ha⟩
  have e1 : arcRun A sh (k + 1) u * arcRun A sh (k + 1 + u * sh) (i + v - u) =
      arcRun A sh (k + 1) i * arcRun A sh l v := by
    rw [← arcRun_add, arcRun_congr hA hi, ← arcRun_add]
    ring_nf
  rw [show ((arcRun A sh k u)⁻¹ * L * arcRun A sh (k + 1) u) *
        arcRun A sh (k + 1 + u * sh) (i + v - u) *
        ((arcRun A sh l v)⁻¹ * H * arcRun A sh (l + 1) v) =
      (arcRun A sh k u)⁻¹ * L * (arcRun A sh (k + 1) u *
        arcRun A sh (k + 1 + u * sh) (i + v - u)) * (arcRun A sh l v)⁻¹ * H *
        arcRun A sh (l + 1) v by simp only [mul_assoc], e1]
  rw [show (arcRun A sh k u)⁻¹ * L * (arcRun A sh (k + 1) i * arcRun A sh l v) *
        (arcRun A sh l v)⁻¹ * H * arcRun A sh (l + 1) v =
      (arcRun A sh k u)⁻¹ * (L * arcRun A sh (k + 1) i * H) * arcRun A sh (l + 1) v by
    simp only [mul_assoc, mul_inv_cancel_left], h, arcRun_inv, mul_assoc,
    ← arcRun_congr hA hl1, ← arcRun_add,
    show k = k + u * sh + -u * sh by ring]
  conv_lhs => rw [show k + u * sh + -u * sh + u * sh = k + u * sh by ring, ← arcRun_add]
  ring_nf

/-- **Meeting corners**: the feet compose to runs by themselves. -/
theorem feet_eq_run_of_dvd {k l i D : ℤ} {L H : G}
    (hL : L * arcRun A sh (k + 1) k' * L⁻¹ = arcRun A sh k k')
    (h : L * arcRun A sh (k + 1) i * H = arcRun A sh k (i + D))
    (hi : n ∣ l - (k + 1 + i * sh)) :
    (k' ∣ i → L * H = arcRun A sh k D) ∧ (k' ∣ i + D → H * L = arcRun A sh l D) := by
  constructor
  · rintro ⟨z, rfl⟩
    have e : L * arcRun A sh (k + 1) (k' * z) = arcRun A sh k (k' * z) * L := by
      rw [mul_comm k' z, ← arcRun_zpow hA hk', ← arcRun_zpow hA hk', ← hL, conj_zpow]
      simp [mul_assoc]
    rw [e, arcRun_add, mul_assoc] at h
    rw [mul_left_cancel h, arcRun_congr hA]
    rw [add_sub_cancel_left, mul_comm k' z, mul_assoc]
    exact hk'.mul_left _
  · rintro ⟨z, hz⟩
    have e : (arcRun A sh k (k' * z)) = L * arcRun A sh (k + 1) (k' * z) * L⁻¹ := by
      rw [mul_comm k' z, ← arcRun_zpow hA hk', ← arcRun_zpow hA hk', ← hL, conj_zpow]
    rw [hz, e] at h
    have h2 : arcRun A sh (k + 1) i * H * L = arcRun A sh (k + 1) (k' * z) := by
      rw [mul_assoc L, mul_assoc L] at h
      rw [mul_left_cancel h]
      simp [mul_assoc]
    rw [← hz, arcRun_add, mul_assoc] at h2
    rw [mul_left_cancel h2, arcRun_congr hA hi]

end Manifold3.SeifertIsotopy
