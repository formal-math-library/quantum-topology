import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StrandCrossing

/-!
# A strand slides over a twisted petal

Take vectors for a strand beside a petal of `m` strands, for every `m`, so that cups and caps
slide over the hole and the colour `r - 1` vanishes. With the weights
`[m + 1] A ^ (± (m ^ 2 + 2 m))`
of a twist, the strand carried round a leg of the petal then gives the same as the strand spliced
to a parallel of the petal, up to a kink. This is the handle slide over a curve round a hole.

## Main definitions

* `Canon.StrandShift.strandRound`: a strand carried once round a bundle.

## Main results

* `Canon.StrandShift.strandRound_mul_shift_projection`
* `Canon.StrandShift.sum_twistWeight_round_eq`: the slide.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  (A : Kˣ)

/-- The first strand carried once round the `m` strands after it. -/
def strandRound (m : ℕ) : R := S.strandBack A 0 m * S.strandOver A 0 m

/-- The weight of the colour `m` in the twist along a curve. -/
def twistWeight (m : ℕ) : K :=
  qInt (A ^ 2) (m + 1 : ℕ) * (A : K) ^ (m ^ 2 + 2 * m)

theorem arcCup_succ' (x : ℕ) : S.arcCup (x + 1) = S.shift (S.arcCup x) * S.cup := by
  have h := S.op.arcCap_succ' x
  rw [op_arcCap, op_arcCap] at h
  exact congrArg MulOpposite.unop h

theorem sh_cap_mul_arcCup_succ (c : ℕ) :
    S.sh (2 * c + 1) S.cap * S.arcCup (c + 1) = S.shift (S.arcCup c) := by
  have h := S.op.arcCap_succ_mul_sh_cup c
  rw [op_arcCap, op_arcCap, show S.op.cup = MulOpposite.op S.cap from rfl, op_sh] at h
  exact congrArg MulOpposite.unop h

variable {A} (hδ : δ = -qInt (A ^ 2) 2) {r : ℕ}
  (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
include hδ hq

/-- A strand on its way back to an arc with the first strand of a bundle. -/
theorem shift_projection_mul_strandBack_mul_sh_cup {a n : ℕ} (han : a + 1 ≤ n) (h : n < r) :
    S.shift (S.projection (A ^ 2) n) * S.strandBack A 0 a * S.sh a S.cup =
      ((A⁻¹ : Kˣ) : K) ^ a • (S.shift (S.projection (A ^ 2) n) * S.cup) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hkill : S.shift (S.projection (A ^ 2) n) * (S.strandBack A 0 a * S.sh (a + 1) S.cup) =
        0 := by
      rw [(S.isHom_strandBack A (k := 0) (n := a) (m := a + 1) (by omega)).comm _ (j := 0) rfl rfl,
        ← mul_assoc]
      exact mul_eq_zero_of_left
        (S.sh_projection_mul_sh_cup hδ hq h (i := 1) (by omega) (by omega)) _
    rw [strandBack_succ, zero_add, ← mul_assoc, mul_assoc _ (S.crossing A a), crossing, add_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, map_mul, mul_assoc (S.sh a S.cup),
      sh_cap_mul_sh_cup_succ, mul_one, mul_add, mul_smul_comm, mul_smul_comm, ih (by omega),
      mul_assoc, hkill, smul_zero, zero_add, smul_smul, ← pow_succ']

/-- A strand carried round a bundle: the grown bundle and the arc with its first strand. -/
theorem strandRound_mul_shift_projection {m : ℕ} (h : m + 1 < r) :
    S.strandRound A m * S.shift (S.projection (A ^ 2) m) =
      (A : K) ^ (2 * m) • S.projection (A ^ 2) (m + 1) -
        (qInt (A ^ 2) m / qInt (A ^ 2) (m + 1 : ℕ) * ((A⁻¹ : Kˣ) : K) ^ (2 * m + 4)) •
          (S.shift (S.projection (A ^ 2) m) * S.cup *
            (S.cap * S.shift (S.projection (A ^ 2) m))) := by
  rcases m with - | a
  · simp [strandRound, qInt, qNat]
  set P := S.projection (A ^ 2) (a + 1)
  have hover := S.strandOver_mul_sh_projection hδ (A ^ 2) (k := 0) (m := a + 1) (n := a + 1) le_rfl
  have hback := S.strandBack_mul_sh_projection A hδ (A ^ 2) (k := 0) (m := a + 1) (n := a + 1)
    le_rfl
  simp only [sh_zero, zero_add] at hover hback
  change S.strandOver A 0 (a + 1) * S.shift P = P * _ at hover
  change S.strandBack A 0 (a + 1) * P = S.shift P * _ at hback
  have htop : S.strandRound A (a + 1) * S.projection (A ^ 2) (a + 2) =
      (A : K) ^ (2 * (a + 1)) • S.projection (A ^ 2) (a + 2) := by
    have h₁ := S.strandOver_mul_sh_projection_succ (A := A) hδ hq (k := 0) (a := a + 1)
      (n := a + 1) le_rfl h
    rw [sh_zero] at h₁
    rw [strandRound, mul_assoc, h₁, mul_smul_comm]
    have hcross : S.strandBack A 0 (a + 1) * S.projection (A ^ 2) (a + 1 + 1) =
        (A : K) ^ (a + 1) • S.projection (A ^ 2) (a + 1 + 1) := by
      suffices ∀ b ≤ a + 1, S.strandBack A 0 b * S.projection (A ^ 2) (a + 1 + 1) =
          (A : K) ^ b • S.projection (A ^ 2) (a + 1 + 1) from this _ le_rfl
      intro b hb
      induction b with
      | zero => simp
      | succ b ih =>
        rw [strandBack_succ, mul_assoc,
          S.crossing_mul_of_cap A (S.sh_cap_mul_projection hδ hq h (by omega)), mul_smul_comm,
          ih (by omega), smul_smul, ← pow_succ']
    rw [hcross, smul_smul, ← pow_add]
    ring_nf
  have harc : S.strandRound A (a + 1) * (S.shift P * S.cup) =
      ((A⁻¹ : Kˣ) : K) ^ (2 * (a + 1) + 4) • (S.shift P * S.cup) := by
    have h₁ := S.projection_mul_strandOver_mul_sh_cup A hδ hq rfl (k := 0) (a := a) (by omega)
    simp only [sh_zero, zero_add] at h₁
    have hkink := S.crossing_mul_sh_cup (A := A) hδ a
    rw [← mul_assoc, strandRound, mul_assoc (S.strandBack A 0 (a + 1)), hover,
      mul_assoc (S.strandBack A 0 (a + 1)), h₁, mul_smul_comm, ← mul_assoc, hback,
      mul_assoc (S.shift P), strandBack_succ, zero_add, mul_assoc (S.strandBack A 0 a), hkink,
      mul_smul_comm, mul_smul_comm, ← mul_assoc,
      S.shift_projection_mul_strandBack_mul_sh_cup hδ hq le_rfl (by omega), smul_smul, smul_smul]
    congr 1
    ring
  have hrec := S.projection_succ hδ hq h
  conv_lhs => rw [eq_sub_of_add_eq hrec.symm]
  rw [mul_sub, mul_smul_comm, htop, ← mul_assoc, harc, smul_mul_assoc, smul_smul]

omit hδ hq in
/-- An idempotent is invisible to a linear map on a space that its arc pairs keep and the map
sends to zero after them. -/
theorem map_sh_projection_mul {V : Type*} [AddCommGroup V] [Module K V] {f : R →ₗ[K] V} {i : ℕ}
    {M : Submodule K R} : ∀ {n : ℕ},
    (∀ k, k + 2 ≤ n → ∀ y ∈ M, S.sh (i + k) (S.cup * S.cap) * y ∈ M ∧
      f (S.sh (i + k) (S.cup * S.cap) * y) = 0) →
    ∀ y ∈ M, S.sh i (S.projection (A ^ 2) n) * y ∈ M ∧
      f (S.sh i (S.projection (A ^ 2) n) * y) = f y
  | 0, _, y, hy => by simpa using hy
  | n + 1, h, y, hy => by
    have ih := map_sh_projection_mul (n := n) fun k hk => h k (by omega)
    obtain ⟨h₁, h₂⟩ := ih y hy
    rcases n with - | n
    · simpa using hy
    obtain ⟨h₃, h₄⟩ := h n le_rfl _ h₁
    obtain ⟨h₅, h₆⟩ := ih _ h₃
    rw [projection, map_add, map_smul, map_mul, map_mul, S.sh_sh rfl, Nat.add_sub_cancel,
      add_mul, smul_mul_assoc, mul_assoc _ (S.sh (i + n) _), mul_assoc _ (S.sh (i + n) _ * _)]
    simp only [mul_assoc] at h₅ h₆ ⊢
    exact ⟨M.add_mem h₁ (M.smul_mem _ h₅), by
        rw [map_add, map_smul, h₆, h₄, smul_zero, add_zero, h₂]⟩

section Slide

variable {V : Type*} [AddCommGroup V] [Module K V] {w : ℕ → R →ₗ[K] V}
  (hleft : ∀ c k x, k ≤ c → S.IsHom 1 (2 * c + 3) x →
    w (c + 2) (S.sh (1 + k) S.cup * x) = w c (S.sh (1 + c + (c - k)) S.cap * x))
  (hright : ∀ c k x, k ≤ c → S.IsHom 1 (2 * c + 3) x →
    w (c + 2) (S.sh (1 + (c + 2) + k) S.cup * x) = w c (S.sh (1 + (c - k)) S.cap * x))

omit hδ hq in
/-- The elements of a type that caps at some places kill. -/
private def killedBy (N : ℕ) (s : Set ℕ) : Submodule K R where
  carrier := {y | S.IsHom 1 N y ∧ ∀ p ∈ s, S.sh p S.cap * y = 0}
  zero_mem' := ⟨fun g => by simp, fun p _ => mul_zero _⟩
  add_mem' hx hy := ⟨hx.1.add hy.1, fun p hp => by rw [mul_add, hx.2 p hp, hy.2 p hp, add_zero]⟩
  smul_mem' c x hx := ⟨hx.1.smul c, fun p hp => by rw [mul_smul_comm, hx.2 p hp, smul_zero]⟩

include hleft in
omit hδ hq in
/-- An idempotent on left legs is invisible if the caps on the opposite legs kill. -/
theorem map_left_projection_mul {m i n : ℕ} {y : R} (hn : i + n ≤ m) (hy : S.IsHom 1 (2 * m + 1) y)
    (hcap : ∀ k, i ≤ k → k + 2 ≤ i + n → S.sh (1 + m + (m - 2 - k)) S.cap * y = 0) :
    w m (S.sh (1 + i) (S.projection (A ^ 2) n) * y) = w m y := by
  refine (S.map_sh_projection_mul (M := S.killedBy (2 * m + 1)
    {p | ∃ k, i ≤ k ∧ k + 2 ≤ i + n ∧ p = 1 + m + (m - 2 - k)}) ?_ y
    ⟨hy, fun p ⟨k, h₁, h₂, e⟩ => e ▸ hcap k h₁ h₂⟩).2
  rintro k hk z ⟨hz, hz'⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 2 := ⟨m - 2, by omega⟩
  have hd : ∀ p, (∃ l, i ≤ l ∧ l + 2 ≤ i + n ∧ p = 1 + (c + 2) + (c + 2 - 2 - l)) →
      S.sh p S.cap * S.sh (1 + i + k) (S.cup * S.cap) =
        S.sh (1 + i + k) (S.cup * S.cap) * S.sh p S.cap := by
    rintro p ⟨l, hl₁, hl₂, rfl⟩
    exact ((((isHom_cup S).mul (isHom_cap S)).sh (1 + i + k)).comm S.cap
      (j := 1 + (c + 2) + (c + 2 - 2 - l) - (1 + i + k + 2)) (by omega) (by omega)).symm
  refine ⟨⟨?_, fun p hp => by rw [← mul_assoc, hd p hp, mul_assoc, hz' p hp, mul_zero]⟩, ?_⟩
  · have he := (((isHom_cup S).mul (isHom_cap S)).sh (1 + i + k)).stable
      (2 * (c + 2) + 1 - (1 + i + k + 2))
    rw [show 1 + i + k + 2 + (2 * (c + 2) + 1 - (1 + i + k + 2)) = 2 * (c + 2) + 1 by omega] at he
    exact he.mul hz
  · have hcz : S.IsHom 1 (2 * c + 3) (S.sh (1 + (i + k)) S.cap * z) := by
      have he := ((isHom_cap S).sh (1 + (i + k))).stable (2 * c + 3 - (1 + (i + k)))
      rw [show 1 + (i + k) + 2 + (2 * c + 3 - (1 + (i + k))) = 2 * (c + 2) + 1 by omega,
        show 1 + (i + k) + 0 + (2 * c + 3 - (1 + (i + k))) = 2 * c + 3 by omega] at he
      exact he.mul hz
    rw [add_assoc 1, map_mul (S.sh _), mul_assoc, hleft c (i + k) _ (by omega) hcz, ← mul_assoc,
      show S.sh (1 + c + (c - (i + k))) S.cap * S.sh (1 + (i + k)) S.cap =
          S.sh (1 + (i + k)) S.cap *
          S.sh (1 + (c + 2) + (c + 2 - 2 - (i + k))) S.cap by
        rw [S.sh_cap_mul_sh S.cap (i := 1 + (i + k)) (j := c + (c - (i + k)) - (i + k))
          (k := 1 + (c + 2) + (c + 2 - 2 - (i + k))) (by omega)]
        congr 2
        congr 1
        omega,
      mul_assoc, hz' _ ⟨i + k, by omega, by omega, by omega⟩, mul_zero, map_zero]

include hright in
omit hδ hq in
/-- An idempotent on right legs is invisible if the caps on the opposite legs kill. -/
theorem map_right_projection_mul {m i n : ℕ} {y : R} (hn : i + n ≤ m) (hy : S.IsHom 1 (2 * m + 1) y)
    (hcap : ∀ k, i ≤ k → k + 2 ≤ i + n → S.sh (1 + (m - 2 - k)) S.cap * y = 0) :
    w m (S.sh (1 + m + i) (S.projection (A ^ 2) n) * y) = w m y := by
  refine (S.map_sh_projection_mul (M := S.killedBy (2 * m + 1)
    {p | ∃ k, i ≤ k ∧ k + 2 ≤ i + n ∧ p = 1 + (m - 2 - k)}) ?_ y
    ⟨hy, fun p ⟨k, h₁, h₂, e⟩ => e ▸ hcap k h₁ h₂⟩).2
  rintro k hk z ⟨hz, hz'⟩
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 2 := ⟨m - 2, by omega⟩
  have hd : ∀ p, (∃ l, i ≤ l ∧ l + 2 ≤ i + n ∧ p = 1 + (c + 2 - 2 - l)) →
      S.sh p S.cap * S.sh (1 + (c + 2) + i + k) (S.cup * S.cap) =
        S.sh (1 + (c + 2) + i + k - 2) (S.cup * S.cap) * S.sh p S.cap := by
    rintro p ⟨l, hl₁, hl₂, rfl⟩
    rw [S.sh_cap_mul_sh _ (j := 1 + (c + 2) + i + k - 2 - (1 + (c + 2 - 2 - l))) (by omega)]
    congr 2
    congr 1
    omega
  refine ⟨⟨?_, fun p hp => by rw [← mul_assoc, hd p hp, mul_assoc, hz' p hp, mul_zero]⟩, ?_⟩
  · have he := (((isHom_cup S).mul (isHom_cap S)).sh (1 + (c + 2) + i + k)).stable
      (2 * (c + 2) + 1 - (1 + (c + 2) + i + k + 2))
    rw [show 1 + (c + 2) + i + k + 2 + (2 * (c + 2) + 1 - (1 + (c + 2) + i + k + 2)) =
      2 * (c + 2) + 1 by omega] at he
    exact he.mul hz
  · have hcz : S.IsHom 1 (2 * c + 3) (S.sh (1 + (c + 2) + (i + k)) S.cap * z) := by
      have he := ((isHom_cap S).sh (1 + (c + 2) + (i + k))).stable
        (2 * c + 3 - (1 + (c + 2) + (i + k)))
      rw [show 1 + (c + 2) + (i + k) + 2 + (2 * c + 3 - (1 + (c + 2) + (i + k))) =
          2 * (c + 2) + 1 by omega,
        show 1 + (c + 2) + (i + k) + 0 + (2 * c + 3 - (1 + (c + 2) + (i + k))) = 2 * c + 3 by
          omega] at he
      exact he.mul hz
    rw [add_assoc (1 + (c + 2)), map_mul (S.sh _), mul_assoc, hright c (i + k) _ (by omega) hcz,
      ← mul_assoc, S.sh_cap_mul_sh S.cap (j := 1 + (c + 2) + (i + k) - 2 - (1 + (c - (i + k))))
        (by omega), mul_assoc, hz' _ ⟨i + k, by omega, by omega, by omega⟩, mul_zero, map_zero]

include hleft hright in
/-- The strand round a leg of the twisted petal is the strand spliced to a parallel of it. -/
theorem sum_twistWeight_round_eq {n : ℕ} (hr : n + 1 < r)
    (hX : ∀ x, w n (S.projection (A ^ 2) (n + 1) * x) = 0)
    (hY : ∀ x, w (n + 1) (S.shift (S.projection (A ^ 2) (n + 1)) * x) = 0) :
    ∑ m ∈ Finset.range (n + 1), twistWeight A m •
        w m (S.strandRound A m * (S.shift (S.projection (A ^ 2) m) * S.shift (S.arcCup m))) =
      (-((A⁻¹ : Kˣ) : K) ^ 3) • ∑ m ∈ Finset.range (n + 1), twistWeight A m •
        w (m + 1) (S.cup * (S.projection (A ^ 2) m * S.arcCup m)) := by
  set P := S.projection (A ^ 2)
  set X := fun m => w m (P (m + 1) * S.shift (S.arcCup m))
  set Y := fun m => w m (S.shift (P m) * S.cup * S.arcCup (m - 1))
  set k : ℕ → K := fun m => qInt (A ^ 2) m / qInt (A ^ 2) (m + 1 : ℕ)
  have hrec : ∀ m, m + 1 < r → S.shift (P m) =
      P (m + 1) - k m • (S.shift (P m) * S.cup * (S.cap * S.shift (P m))) := fun m hm =>
    eq_sub_of_add_eq (S.projection_succ hδ hq hm).symm
  have hround : ∀ m ≤ n, w m (S.strandRound A m * (S.shift (P m) * S.shift (S.arcCup m))) =
      (A : K) ^ (2 * m) • X m - (k m * ((A⁻¹ : Kˣ) : K) ^ (2 * m + 4)) • Y m := by
    intro m hm
    rw [← mul_assoc, S.strandRound_mul_shift_projection hδ hq (by omega), sub_mul, smul_mul_assoc,
      smul_mul_assoc, map_sub, map_smul, map_smul]
    rcases m with - | a
    · simp [k, X, P, qInt, qNat]
    refine congrArg₂ (· - ·) rfl (congrArg _ ?_)
    have hy : S.IsHom 1 (2 * (a + 1) + 1) (S.shift (P (a + 1)) * S.cup * S.arcCup a) := by
      have h₁ := ((isHom_projection (A ^ 2) S (a + 1)).sh 1).stable (a + 1)
      have h₂ := ((isHom_cup S).stable (2 * a + 1))
      have h₃ := (S.isHom_arcCup a).stable 1
      rw [show 1 + (a + 1) + (a + 1) = 2 * (a + 1) + 1 by omega] at h₁
      rw [show 0 + (2 * a + 1) = 2 * a + 1 by omega,
        show 2 + (2 * a + 1) = 2 * (a + 1) + 1 by omega] at h₂
      exact (h₁.mul h₂).mul h₃
    calc w (a + 1) (S.shift (P (a + 1)) * S.cup * (S.cap * S.shift (P (a + 1))) *
          S.shift (S.arcCup (a + 1)))
        = w (a + 1) (S.sh (1 + (a + 1) + 0) (P (a + 1)) *
            (S.shift (P (a + 1)) * S.cup * S.arcCup a)) := by
          have e₁ : S.shift (P (a + 1)) * S.shift (S.arcCup (a + 1)) =
              S.sh (a + 2) (P (a + 1)) * S.shift (S.arcCup (a + 1)) := by
            rw [← map_mul, S.projection_mul_arcCup hδ hq (by omega), map_mul, ← S.sh_succ']
          have e₂ : S.cap * S.shift (S.arcCup (a + 1)) = S.arcCup a := by
            rw [arcCup_succ', map_mul, ← mul_assoc, S.cap_mul_shift_shift, mul_assoc,
              S.cap_mul_shift_cup, mul_one]
          have e₃ : S.cap * S.sh (a + 2) (P (a + 1)) = S.sh a (P (a + 1)) * S.cap := by
            simpa using S.sh_cap_mul_sh (P (a + 1)) (i := 0) (j := a) (k := a + 2) (by omega)
          have e₄ : S.sh (a + 2) (P (a + 1)) * S.cup = S.cup * S.sh a (P (a + 1)) := by
            simpa using S.sh_mul_sh_cup (P (a + 1)) (i := 0) (j := a) (k := a + 2) (by omega)
          have e₅ : S.sh (a + 2) (P (a + 1)) * S.shift (P (a + 1)) =
              S.shift (P (a + 1)) * S.sh (a + 2) (P (a + 1)) :=
            (((isHom_projection (A ^ 2) S (a + 1)).sh 1).comm _ (j := 0) (by omega) (by omega)).symm
          simp only [mul_assoc]
          rw [e₁, ← mul_assoc S.cap, e₃, mul_assoc, e₂, ← mul_assoc S.cup, ← e₄, ← mul_assoc,
            ← mul_assoc, ← e₅]
          simp only [mul_assoc, show 1 + (a + 1) + 0 = a + 2 by omega]
      _ = Y (a + 1) := by
          rw [S.map_right_projection_mul hright (by omega) hy fun l hl hl' => ?_]
          · simp [Y]
          rw [← mul_assoc, ← mul_assoc, ← S.sh_sh (show 1 + (a + 1 - 2 - l) = _ from rfl) S.cap,
            show S.sh 1 (S.sh (a + 1 - 2 - l) S.cap) = S.shift (S.sh (a + 1 - 2 - l) S.cap) from
              rfl, ← map_mul, S.sh_cap_mul_projection hδ hq (by omega) (by omega)]
          simp
  have hsplice : ∀ m ≤ n, w (m + 1) (S.cup * (P m * S.arcCup m)) =
      Y (m + 1) - k m • X (m - 1) := by
    intro m hm
    have e₁ : S.cup * P m = S.shift (S.shift (P m)) * S.cup := (S.shift_shift_mul_cup _).symm
    rw [← mul_assoc, e₁]
    conv_lhs => rw [hrec m (by omega)]
    rw [map_sub, map_smul, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul]
    rcases m with - | b
    · simp [k, Y, qInt, qNat]
    refine congrArg₂ (· - ·) (by simp [Y]) (congrArg _ ?_)
    set Z := P (b + 1) * S.arcCup (b + 1) with hZ
    have hZ' : S.IsHom 1 (2 * (b + 1) + 1) Z := by
      have h₁ := (isHom_projection (A ^ 2) S (b + 1)).stable (b + 2)
      rw [show b + 1 + (b + 2) = 2 * (b + 1) + 1 by omega] at h₁
      exact h₁.mul ((S.isHom_arcCup (b + 1)).stable 1)
    have hy : S.IsHom 1 (2 * (b + 2) + 1) (S.sh 1 S.cup * Z) := by
      have h₂ := ((isHom_cup S).sh 1).stable (2 * (b + 1))
      rw [show 1 + 0 + 2 * (b + 1) = 2 * (b + 1) + 1 by omega,
        show 1 + 2 + 2 * (b + 1) = 2 * (b + 2) + 1 by omega] at h₂
      exact h₂.mul hZ'
    calc w (b + 1 + 1) (S.shift (S.shift (P (b + 1)) * S.cup * (S.cap * S.shift (P (b + 1)))) *
          S.cup * S.arcCup (b + 1))
        = w (b + 2) (S.sh (1 + 1) (P (b + 1)) * (S.sh 1 S.cup * Z)) := by
          have e₂ : S.shift (S.shift (P (b + 1))) * S.cup = S.cup * P (b + 1) :=
            S.shift_shift_mul_cup _
          simp only [map_mul, mul_assoc, hZ]
          rw [← mul_assoc (S.shift (S.shift (P (b + 1)))) S.cup, e₂, mul_assoc,
            ← mul_assoc (S.shift S.cap), S.shift_cap_mul_cup, one_mul]
          rfl
      _ = w (b + 2) (S.sh 1 S.cup * Z) := by
          refine S.map_left_projection_mul hleft (by omega) hy fun l hl hl' => ?_
          have e₃ : S.sh (1 + (b + 2) + (b + 2 - 2 - l)) S.cap * S.sh 1 S.cup =
              S.sh 1 S.cup * S.sh (b + 1 + (b - l)) S.cap := by
            rw [S.sh_mul_sh_cup S.cap (i := 1) (j := b + (b - l)) (by omega)]
            congr 2; congr 1; omega
          rw [← mul_assoc, e₃, hZ, S.projection_mul_arcCup hδ hq (by omega), mul_assoc,
            ← mul_assoc (S.sh (b + 1 + (b - l)) S.cap),
            S.sh_cap_mul_sh_projection hδ hq (by omega) (by omega) (by omega)]
          simp
      _ = X (b + 1 - 1) := by
          have := hleft b 0 Z (Nat.zero_le _) (by rwa [show 2 * b + 3 = 2 * (b + 1) + 1 by omega])
          simp only [add_zero, Nat.sub_zero] at this
          rw [this, hZ, ← mul_assoc, show 1 + b + b = 2 * b + 1 by omega,
            ← (isHom_projection (A ^ 2) S (b + 1)).comm S.cap (j := b) (i := 2 * b + 1)
              (k := 2 * b + 1) (by omega) (by omega), mul_assoc, sh_cap_mul_arcCup_succ]
          rfl
  rw [Finset.sum_congr rfl fun m hm => congrArg (twistWeight A m • ·)
      (hround m (by simp at hm; omega)),
    Finset.sum_congr rfl fun m hm => congrArg (twistWeight A m • ·)
      (hsplice m (by simp at hm; omega))]
  have hXn : X n = 0 := hX _
  have hYn : Y (n + 1) = 0 := by simp only [Y, mul_assoc]; exact hY _
  have hA : (A : K) ≠ 0 := A.ne_zero
  have ht : ∀ m, m < n → twistWeight A m * (A : K) ^ (2 * m) =
      ((A⁻¹ : Kˣ) : K) ^ 3 * (twistWeight A (m + 1) * k (m + 1)) ∧
      twistWeight A (m + 1) * (k (m + 1) * ((A⁻¹ : Kˣ) : K) ^ (2 * (m + 1) + 4)) =
        ((A⁻¹ : Kˣ) : K) ^ 3 * twistWeight A m := by
    intro m hm
    have hne := hq (m + 1 + 1) (by omega) (by omega)
    simp only [twistWeight, k, Units.val_inv_eq_inv_val, inv_pow]
    constructor <;> field_simp <;> ring_nf
  have hk0 : k 0 = 0 := by simp [k, qInt, qNat]
  simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.smul_sum]
  rw [Finset.sum_range_succ (fun m => (twistWeight A m * (A : K) ^ (2 * m)) • X m),
    Finset.sum_range_succ' (fun m => (twistWeight A m * (k m * _)) • Y m),
    Finset.sum_range_succ (fun m => (_ * twistWeight A m) • Y (m + 1)),
    Finset.sum_range_succ' (fun m => (_ * (twistWeight A m * k m)) • X (m - 1))]
  simp only [hXn, hYn, hk0, smul_zero, zero_mul, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
  rw [sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    add_comm (∑ m ∈ Finset.range n, (-((A⁻¹ : Kˣ) : K) ^ 3 * twistWeight A m) • Y (m + 1))]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm => ?_)
    (Finset.sum_congr rfl fun m hm => ?_) <;>
    obtain ⟨t₁, t₂⟩ := ht m (Finset.mem_range.1 hm)
  · rw [t₁, ← neg_smul]; ring_nf
  · rw [t₂, ← neg_smul]; ring_nf

end Slide

end Canon.StrandShift

end
