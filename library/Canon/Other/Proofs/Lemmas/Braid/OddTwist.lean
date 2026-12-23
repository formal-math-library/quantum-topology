import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.Braid.Word.NatGenerator
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Group

/-!
# Knots as closed braids up to full twists on three and on five strands

Modulo the full twists on three and on five neighbouring strands the fourth power of each
generator is trivial, so the squared last generator normalises the braids on the other strands. A
braid with a single cycle is therefore conjugate to one that destabilises, and the unknot is
reached by conjugations, stabilisations and these twists.

## Main results

* `Canon.BraidGroup.oddTwist_induction`: a property of braids kept by these moves and holding of
  a braid with a single cycle holds of the braid on one strand.
-/

open Subgroup

namespace Canon

namespace BraidGroup.OddTwist

variable {G : Type*} [Group G] {s : ℕ → G} {M : ℕ}

/-- The relations of a braid group on `M + 1` strands in which the full twists on three and five
strands are trivial. -/
private structure IsTwistFree (s : ℕ → G) (M : ℕ) : Prop where
  comm : ∀ i j, i + 2 ≤ j → Commute (s i) (s j)
  braid : ∀ i, i + 1 < M → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)
  three : (s 0 * s 1) ^ 3 = 1
  five : (s 0 * s 1 * s 2 * s 3) ^ 5 = 1
  le : 4 ≤ M

/-- Two braided elements with `(x y) ^ 3 = 1`: the product `y x² y` is `x⁻²`. -/
private lemma sandwich {x y : G} (hb : x * y * x = y * x * y) (h : (x * y) ^ 3 = 1) :
    y * (x * x) * y = (x * x)⁻¹ ∧ x * (y * y) * x = (y * y)⁻¹ := by
  have h' : x * y * x * (y * x * y) = 1 := by simpa [pow_succ, mul_assoc] using h
  constructor
  · rw [← hb] at h'
    calc y * (x * x) * y = x⁻¹ * (x * y * x * (x * y * x)) * x⁻¹ := by group
      _ = (x * x)⁻¹ := by rw [h']; group
  · rw [hb] at h'
    calc x * (y * y) * x = y⁻¹ * (y * x * y * (y * x * y)) * y⁻¹ := by group
      _ = (y * y)⁻¹ := by rw [h']; group

namespace IsTwistFree

variable (hs : IsTwistFree s M)
include hs

/-- Every pair of neighbours has trivial full twist: the pairs are conjugate. -/
private lemma three_at : ∀ i, i + 1 < M → (s i * s (i + 1)) ^ 3 = 1
  | 0, _ => hs.three
  | i + 1, h => by
    have ih := three_at i (by omega)
    set a := s i
    set b := s (i + 1) with hb
    set c := s (i + 1 + 1) with hc
    have hab : a * b * a = b * a * b := hs.braid i (by omega)
    have hbc : b * c * b = c * b * c := hs.braid (i + 1) h
    have hac : a * c = c * a := (hs.comm i _ (by omega)).eq
    have h1 : a * b * c * a * (a * b * c)⁻¹ = b := by
      calc a * b * c * a * (a * b * c)⁻¹ = a * b * (c * a) * (a * b * c)⁻¹ := by group
        _ = a * b * (a * c) * (a * b * c)⁻¹ := by rw [hac]
        _ = a * b * a * b⁻¹ * a⁻¹ := by group
        _ = b := by rw [hab]; group
    have h2 : a * b * c * b * (a * b * c)⁻¹ = c := by
      calc a * b * c * b * (a * b * c)⁻¹ = a * (b * c * b) * (a * b * c)⁻¹ := by group
        _ = a * c * a⁻¹ := by rw [hbc]; group
        _ = c := by rw [hac]; group
    have key : a * b * c * (a * b) * (a * b * c)⁻¹ = b * c := by
      calc _ = a * b * c * a * (a * b * c)⁻¹ * (a * b * c * b * (a * b * c)⁻¹) := by group
        _ = b * c := by rw [h1, h2]
    rw [← key, conj_pow, ih]
    group

private lemma four_zero : s 0 * s 0 * (s 0 * s 0) = 1 := by
  have hM := hs.le
  set a := s 0
  set b := s 1
  set c := s 2
  set d := s 3
  have hab : a * b * a = b * a * b := hs.braid 0 (by omega)
  have hbc : b * c * b = c * b * c := hs.braid 1 (by omega)
  have hcd : c * d * c = d * c * d := hs.braid 2 (by omega)
  have hac : c * a = a * c := (hs.comm 0 2 (by omega)).eq.symm
  have had : d * a = a * d := (hs.comm 0 3 (by omega)).eq.symm
  have hbd : d * b = b * d := (hs.comm 1 3 (by omega)).eq.symm
  have hac' : ∀ x, c * (a * x) = a * (c * x) := fun x => by rw [← mul_assoc, hac, mul_assoc]
  have had' : ∀ x, d * (a * x) = a * (d * x) := fun x => by rw [← mul_assoc, had, mul_assoc]
  have hbd' : ∀ x, d * (b * x) = b * (d * x) := fun x => by rw [← mul_assoc, hbd, mul_assoc]
  have hb2 : b * (a * a) * b = (a * a)⁻¹ := (sandwich hab hs.three).1
  have hd2 : d * (c * c) * d = (c * c)⁻¹ := (sandwich hcd (hs.three_at 2 (by omega))).1
  -- the twist on four strands
  have h4 : (a * b * c) ^ 4 = (a * b) ^ 3 * (c * b * a * (a * b * c)) := by
    calc (a * b * c) ^ 4 = a * b * (c * a) * b * c * (a * b * c) * (a * b * c) := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * b * a * (c * b * c) * (a * b * c) * (a * b * c) := by rw [hac]; simp only [mul_assoc]
      _ = a * b * a * b * (c * b) * (a * b * c) * (a * b * c) := by
        rw [← hbc]
        simp only [mul_assoc]
      _ = a * b * a * b * c * (b * a * b) * c * (a * b * c) := by simp only [mul_assoc]
      _ = a * b * a * b * (c * a) * b * (a * c) * (a * b * c) := by
        rw [← hab]
        simp only [mul_assoc]
      _ = a * b * a * b * a * (c * b * c) * a * (a * b * c) := by
        simp only [mul_assoc, hac', hac]
      _ = a * b * a * b * a * b * c * b * a * (a * b * c) := by rw [← hbc]; simp only [mul_assoc]
      _ = (a * b) ^ 3 * (c * b * a * (a * b * c)) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have h4' : (a * b * c) ^ 4 = (a * a)⁻¹ * (c * c) := by
    have hca : Commute c (a * a) := Commute.mul_right hac hac
    calc (a * b * c) ^ 4 = c * (b * (a * a) * b) * c := by
           rw [h4, hs.three]
           simp only [one_mul, mul_assoc]
      _ = c * (a * a)⁻¹ * c := by rw [hb2]
      _ = (a * a)⁻¹ * c * c := by rw [hca.inv_right.eq]
      _ = (a * a)⁻¹ * (c * c) := by simp only [mul_assoc]
  -- the twist on five strands
  have w2 : (a * b * c * d) ^ 2 = (a * b * c) ^ 2 * d * c := by
    calc (a * b * c * d) ^ 2 = a * b * c * (d * a) * b * c * d := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * b * c * a * (d * b) * c * d := by rw [had]; simp only [mul_assoc]
      _ = a * b * c * a * b * (d * c * d) := by rw [hbd]; simp only [mul_assoc]
      _ = a * b * c * a * b * (c * d * c) := by rw [hcd]
      _ = (a * b * c) ^ 2 * d * c := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have w3 : (a * b * c * d) ^ 3 = (a * b * c) ^ 3 * d * c * b := by
    calc (a * b * c * d) ^ 3 = (a * b * c * d) ^ 2 * (a * b * c * d) := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 2 * d * (c * a) * b * c * d := by
        rw [w2]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 2 * (d * a) * (c * b * c) * d := by
        rw [hac]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 2 * a * (d * b) * c * (b * d) := by
        rw [had, ← hbc]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 2 * a * b * (d * c * d) * b := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, hac', hac, hbd]
      _ = (a * b * c) ^ 2 * a * b * (c * d * c) * b := by rw [hcd]
      _ = (a * b * c) ^ 3 * d * c * b := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have w4 : (a * b * c * d) ^ 4 = (a * b * c) ^ 4 * d * c * b * a := by
    calc (a * b * c * d) ^ 4 = (a * b * c * d) ^ 3 * (a * b * c * d) := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * d * c * (b * a * b) * c * d := by
        rw [w3]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * d * (c * a) * b * (a * c) * d := by
        rw [← hab]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * (d * a) * (c * b * c) * a * d := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, hac', had', hac, had]
      _ = (a * b * c) ^ 3 * a * (d * b) * c * b * (a * d) := by
        rw [had, ← hbc]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * a * b * (d * c) * (b * d) * a := by
        rw [hbd, ← had]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * a * b * (d * c * d) * b * a := by
        rw [← hbd]
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * b * c) ^ 3 * a * b * (c * d * c) * b * a := by rw [hcd]
      _ = (a * b * c) ^ 4 * d * c * b * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hd : Commute d (a * a) := Commute.mul_right had had
  have hc : Commute c (a * a) := Commute.mul_right hac hac
  have h5 : (a * b * c * d) ^ 5 = (a * a)⁻¹ * (a * a)⁻¹ := by
    calc (a * b * c * d) ^ 5 = (a * b * c * d) ^ 4 * (a * b * c * d) := by
           simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (a * a)⁻¹ * (c * c) * (d * (c * (b * (a * a) * b) * c) * d) := by
        rw [w4, h4']; simp only [mul_assoc]
      _ = (a * a)⁻¹ * (c * c) * (d * ((a * a)⁻¹ * (c * c)) * d) := by
        rw [hb2, hc.inv_right.eq]; simp only [mul_assoc]
      _ = (a * a)⁻¹ * ((c * c) * (a * a)⁻¹) * (d * (c * c) * d) := by
        rw [← mul_assoc d, hd.inv_right.eq]; simp only [mul_assoc]
      _ = (a * a)⁻¹ * (a * a)⁻¹ := by
        rw [hd2, ((hc.mul_left hc).inv_right).eq]; group
  rw [hs.five] at h5
  rw [← mul_inv_rev] at h5
  exact inv_eq_one.1 h5.symm

/-- The fourth power of every generator is trivial. -/
private lemma four : ∀ i, i < M → s i * s i * (s i * s i) = 1
  | 0, _ => hs.four_zero
  | i + 1, h => by
    have ih := four i (by omega)
    have hb := hs.braid i h
    have key : s i * s (i + 1) * s i * (s i * s (i + 1))⁻¹ = s (i + 1) := by
      calc s i * s (i + 1) * s i * (s i * s (i + 1))⁻¹
          = s i * s (i + 1) * s i * (s (i + 1))⁻¹ * (s i)⁻¹ := by group
        _ = s (i + 1) := by rw [hb]; group
    rw [← key]
    calc _ = s i * s (i + 1) * (s i * s i * (s i * s i)) * (s i * s (i + 1))⁻¹ := by group
      _ = 1 := by rw [ih]; group

private lemma inv_sq (i : ℕ) (hi : i < M) : (s i * s i)⁻¹ = s i * s i :=
  inv_eq_of_mul_eq_one_right (hs.four i hi)

end IsTwistFree

/-- The subgroup of the generators below `k`. -/
private abbrev lower (s : ℕ → G) (k : ℕ) : Subgroup G := closure (s '' Set.Iio k)

/-- The element is, up to the squared generator `k`, a product of lower generators. -/
private def InStab (s : ℕ → G) (k : ℕ) (q : G) : Prop :=
  q ∈ lower s k ∨ q * (s k * s k) ∈ lower s k

private lemma lower_mono {j k : ℕ} (h : j ≤ k) : lower s j ≤ lower s k :=
  closure_mono (Set.image_mono (Set.Iio_subset_Iio h))

private lemma gen_mem {i k : ℕ} (h : i < k) : s i ∈ lower s k :=
  subset_closure ⟨i, h, rfl⟩

private lemma lower_zero {x : G} (hx : x ∈ lower s 0) : x = 1 := by
  simpa [lower, closure_empty] using hx

namespace IsTwistFree

variable (hs : IsTwistFree s M) {k : ℕ}
include hs

private lemma commute_lower {j : ℕ} (h : j + 1 ≤ k) {x : G} (hx : x ∈ lower s j) :
    Commute x (s k) := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    exact hs.comm i k (by simp only [Set.mem_Iio] at hi; omega)
  | one => exact Commute.one_left _
  | mul y z _ _ hy hz => exact hy.mul_left hz
  | inv y _ hy => exact hy.inv_left

/-- The square of a generator normalises the lower generators. -/
private lemma conj_sq_mem (hk : k < M) {x : G} (hx : x ∈ lower s k) :
    s k * s k * x * (s k * s k) ∈ lower s k := by
  have ha : s k * s k * (s k * s k) = 1 := hs.four k hk
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    simp only [Set.mem_Iio] at hi
    rcases Nat.lt_or_ge (i + 1) k with h | h
    · have hc : Commute (s k * s k) (s i) :=
        ((hs.comm i k (by omega)).symm).mul_left (hs.comm i k (by omega)).symm
      rw [hc.eq, mul_assoc, ha, mul_one]
      exact gen_mem hi
    · obtain rfl : k = i + 1 := by omega
      have h2 := (sandwich (hs.braid i hk) (hs.three_at i hk)).2
      rw [hs.inv_sq _ hk] at h2
      have : s (i + 1) * s (i + 1) * s i * (s (i + 1) * s (i + 1)) = (s i)⁻¹ := by
        calc _ = s (i + 1) * s (i + 1) * (s i * (s (i + 1) * s (i + 1)) * s i) * (s i)⁻¹ := by
               group
          _ = (s i)⁻¹ := by rw [h2, ha, one_mul]
      rw [this]
      exact inv_mem (gen_mem hi)
  | one => rw [mul_one, ha]; exact one_mem _
  | mul y z _ _ hy hz =>
    have : s k * s k * (y * z) * (s k * s k) =
        (s k * s k * y * (s k * s k)) * (s k * s k * z * (s k * s k)) := by
      calc _ = s k * s k * y * 1 * z * (s k * s k) := by group
        _ = _ := by rw [← ha]; group
    rw [this]
    exact mul_mem hy hz
  | inv y _ hy =>
    have : s k * s k * y⁻¹ * (s k * s k) = (s k * s k * y * (s k * s k))⁻¹ := by
      calc _ = (s k * s k)⁻¹ * y⁻¹ * (s k * s k)⁻¹ := by rw [hs.inv_sq k hk]
        _ = _ := by group
    rw [this]
    exact inv_mem hy

private lemma inStab_mul (hk : k < M) {p q : G} (hp : InStab s k p) (hq : InStab s k q) :
    InStab s k (p * q) := by
  have ha : s k * s k * (s k * s k) = 1 := hs.four k hk
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact .inl (mul_mem hp hq)
  · exact .inr (by rw [mul_assoc]; exact mul_mem hp hq)
  · refine .inr ?_
    rw [show p * q * (s k * s k) = p * 1 * q * (s k * s k) by group, ← ha,
      show p * (s k * s k * (s k * s k)) * q * (s k * s k) =
        p * (s k * s k) * (s k * s k * q * (s k * s k)) by group]
    exact mul_mem hp (hs.conj_sq_mem hk hq)
  · refine .inl ?_
    have : p * q = p * (s k * s k) * (s k * s k * (q * (s k * s k)) * (s k * s k)) := by
      calc p * q = p * 1 * q * 1 := by group
        _ = _ := by rw [← ha]; group
    rw [this]
    exact mul_mem hp (hs.conj_sq_mem hk hq)

/-- The next generator conjugates the stabiliser one level below into the stabiliser. -/
private lemma inStab_conj (hk : k + 1 < M) {h : G} (hh : InStab s k h) :
    InStab s (k + 1) (s (k + 1) * h * (s (k + 1))⁻¹) := by
  rcases hh with hh | hh
  · left
    rw [← (hs.commute_lower le_rfl hh).eq, mul_inv_cancel_right]
    exact lower_mono (Nat.le_succ k) hh
  · right
    have hc := hs.commute_lower (k := k + 1) le_rfl hh
    have h1 := (sandwich (hs.braid k hk) (hs.three_at k hk)).1
    rw [hs.inv_sq k (by omega)] at h1
    have ha := hs.inv_sq k (by omega)
    have : s (k + 1) * h * (s (k + 1))⁻¹ * (s (k + 1) * s (k + 1)) =
        h * (s k * s k) * (s k * s k) := by
      calc _ = s (k + 1) * (h * (s k * s k)) * (s k * s k)⁻¹ * s (k + 1) := by group
        _ = h * (s k * s k) * (s (k + 1) * (s k * s k) * s (k + 1)) := by
          rw [← hc.eq, ha]; group
        _ = _ := by rw [h1]
    rw [this]
    exact mul_mem (lower_mono (Nat.le_succ k) hh) (mul_mem (gen_mem (by omega))
      (gen_mem (by omega)))

/-- Right multiplication by a power `±1` of the generator `k` keeps the two double cosets. -/
private lemma mem_cosets_mul (hk : k < M) {q e : G}
    (ih : ∀ j, j + 1 = k → ∀ b ∈ lower s k,
      InStab s j b ∨ ∃ h c, InStab s j h ∧ c ∈ lower s j ∧ b = h * s j * c)
    (hq : InStab s k q ∨ ∃ h b, InStab s k h ∧ b ∈ lower s k ∧ q = h * s k * b)
    (he : e = s k ∨ e = (s k)⁻¹) :
    InStab s k (q * e) ∨ ∃ h b, InStab s k h ∧ b ∈ lower s k ∧ q * e = h * s k * b := by
  have ha : s k * s k * (s k * s k) = 1 := hs.four k hk
  have hsq : InStab s k (s k * s k) := .inr (by rw [ha]; exact one_mem _)
  have hone : InStab s k 1 := .inl (one_mem _)
  have hse : InStab s k (s k * e) := by
    rcases he with rfl | rfl
    · exact hsq
    · rw [mul_inv_cancel]; exact hone
  rcases hq with hq | ⟨h, b, hh, hb, rfl⟩
  · right
    rcases he with rfl | rfl
    · exact ⟨q, 1, hq, one_mem _, by group⟩
    · refine ⟨q * (s k * s k), 1, hs.inStab_mul hk hq hsq, one_mem _, ?_⟩
      calc q * (s k)⁻¹ = q * 1 * (s k)⁻¹ := by group
        _ = q * (s k * s k * (s k * s k)) * (s k)⁻¹ := by rw [ha]
        _ = q * (s k * s k) * s k * 1 := by group
  cases k with
  | zero =>
    left
    rw [lower_zero hb, mul_one, mul_assoc]
    exact hs.inStab_mul hk hh hse
  | succ j =>
    rcases ih j rfl b hb with hb' | ⟨h', c, hh', hc, rfl⟩
    · left
      rw [show h * s (j + 1) * b * e =
        h * (s (j + 1) * b * (s (j + 1))⁻¹) * (s (j + 1) * e) by group]
      exact hs.inStab_mul hk (hs.inStab_mul hk hh (hs.inStab_conj hk hb')) hse
    · right
      have hce : c * e = e * c := by
        have := hs.commute_lower (k := j + 1) le_rfl hc
        rcases he with rfl | rfl
        exacts [this.eq, this.inv_right.eq]
      obtain ⟨f, hf, heq⟩ :
          ∃ f ∈ lower s (j + 1), s (j + 1) * s j * e = f * s (j + 1) * s j := by
        have hb := hs.braid j hk
        rcases he with rfl | rfl
        · exact ⟨s j, gen_mem (Nat.lt_succ_self j), hb.symm⟩
        · refine ⟨(s j)⁻¹, inv_mem (gen_mem (Nat.lt_succ_self j)), ?_⟩
          calc s (j + 1) * s j * (s (j + 1))⁻¹
              = (s j)⁻¹ * (s j * s (j + 1) * s j) * (s (j + 1))⁻¹ := by group
            _ = (s j)⁻¹ * s (j + 1) * s j := by rw [hb]; group
      refine ⟨h * (s (j + 1) * h' * (s (j + 1))⁻¹) * f, s j * c,
        hs.inStab_mul hk (hs.inStab_mul hk hh (hs.inStab_conj hk hh')) (.inl hf),
        mul_mem (gen_mem (Nat.lt_succ_self j)) (lower_mono (Nat.le_succ j) hc), ?_⟩
      calc h * s (j + 1) * (h' * s j * c) * e
          = h * (s (j + 1) * h' * (s (j + 1))⁻¹) * s (j + 1) * s j * (c * e) := by group
        _ = h * (s (j + 1) * h' * (s (j + 1))⁻¹) * (s (j + 1) * s j * e) * c := by
          rw [hce]; group
        _ = _ := by rw [heq]; group

/-- A product of the generators up to `k` lies in the stabiliser or in the double coset of the
generator `k`. -/
private lemma mem_cosets : ∀ k, k < M → ∀ q ∈ lower s (k + 1),
    InStab s k q ∨ ∃ h b, InStab s k h ∧ b ∈ lower s k ∧ q = h * s k * b := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
    intro hk q hq
    have ih : ∀ j, j + 1 = k → ∀ b ∈ lower s k,
        InStab s j b ∨ ∃ h c, InStab s j h ∧ c ∈ lower s j ∧ b = h * s j * c := by
      rintro j rfl b hb
      exact ihk j (by omega) (by omega) b hb
    have low : ∀ x y, y ∈ lower s k →
        (InStab s k x ∨ ∃ h b, InStab s k h ∧ b ∈ lower s k ∧ x = h * s k * b) →
        InStab s k (x * y) ∨
          ∃ h b, InStab s k h ∧ b ∈ lower s k ∧ x * y = h * s k * b := by
      rintro x y hy (hx | ⟨h, b, hh, hb, rfl⟩)
      · exact .inl (hs.inStab_mul hk hx (.inl hy))
      · exact .inr ⟨h, b * y, hh, mul_mem hb hy, by group⟩
    induction hq using Subgroup.closure_induction_right with
    | one => exact .inl (.inl (one_mem _))
    | mul_right x _ y hy ihx =>
      obtain ⟨i, hi, rfl⟩ := hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      exacts [low x _ (gen_mem h) ihx, hs.mem_cosets_mul hk ih ihx (.inl rfl)]
    | mul_inv_cancel x _ y hy ihx =>
      obtain ⟨i, hi, rfl⟩ := hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with h | rfl
      exacts [low x _ (inv_mem (gen_mem h)) ihx, hs.mem_cosets_mul hk ih ihx (.inr rfl)]

end IsTwistFree

end BraidGroup.OddTwist

namespace BraidGroup

open OddTwist

/-- A permutation with a single orbit: every two positions lie in one cycle. -/
private def IsTransitive {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop := ∀ i j, π.SameCycle i j

/-- The permutations keeping the set of positions up to `k`. -/
private def keep (N k : ℕ) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {π | ∀ p : Fin N, (π p : ℕ) ≤ k ↔ (p : ℕ) ≤ k}
  one_mem' _ := Iff.rfl
  mul_mem' ha hb p := (ha _).trans (hb p)
  inv_mem' {π} ha p := by simpa using (ha (π⁻¹ p)).symm

private lemma swap_mem_keep {N k i : ℕ} (h : i < N - 1) (hik : i ≠ k) :
    Equiv.swap (left ⟨i, h⟩) (right ⟨i, h⟩) ∈ keep N k := fun p => by
  simp only [Equiv.swap_apply_def, left, right, Fin.ext_iff]
  split_ifs <;> simp only [] <;> omega

private lemma toPerm_natGen_mem_keep {N k i : ℕ} (hik : i ≠ k) :
    toPerm (natGen N i) ∈ keep N k := by
  unfold natGen
  split_ifs with h
  · rw [toPerm_σ]
    exact swap_mem_keep h hik
  · rw [map_one]
    exact one_mem _

private lemma isTransitive_stabilization {n : ℕ} (hn : 0 < n) {β : BraidGroup n}
    (hβ : IsTransitive (toPerm β)) :
    IsTransitive (toPerm (stabilization hn β true)) := by
  set π := toPerm (stabilization hn β true) with hπ
  have happ : ∀ p, π p = toPerm (inclusion n.le_succ β)
      (Equiv.swap (⟨n - 1, by omega⟩ : Fin (n + 1)) ⟨n, by omega⟩ p) := fun p => by
    rw [hπ, stabilization, cond_true, map_mul, toPerm_σ, Equiv.Perm.mul_apply]
    congr 3
    ext
    simp [right]
    omega
  have hlast : π ⟨n - 1, by omega⟩ = ⟨n, by omega⟩ := by
    rw [happ, Equiv.swap_apply_left]
    exact (toPerm_inclusion_apply _ β).2 _ le_rfl
  have step : ∀ p : Fin n, π.SameCycle p.castSucc (toPerm β p).castSucc := fun p => by
    by_cases hp : (p : ℕ) = n - 1
    · have h1 : p.castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) := Fin.ext hp
      have h2 : π ⟨n, by omega⟩ = (toPerm β p).castSucc := by
        rw [happ, Equiv.swap_apply_right, ← h1]
        exact (toPerm_inclusion_apply n.le_succ β).1 p
      refine ⟨2, ?_⟩
      rw [zpow_two, Equiv.Perm.mul_apply, h1, hlast, h2]
    · refine ⟨1, ?_⟩
      rw [zpow_one, happ, Equiv.swap_apply_of_ne_of_ne (fun h => hp (congrArg Fin.val h))
        (fun h => p.2.ne (congrArg Fin.val h))]
      exact (toPerm_inclusion_apply n.le_succ β).1 p
  have key : ∀ p q : Fin n, π.SameCycle p.castSucc q.castSucc := fun p q => by
    obtain ⟨i, rfl⟩ := (hβ p q).exists_nat_pow_eq
    induction i with
    | zero => exact .refl _ _
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (step _)
  have base : ∀ i, π.SameCycle (⟨n - 1, by omega⟩ : Fin (n + 1)) i := fun i => by
    refine Fin.lastCases ?_ (fun p => key ⟨n - 1, by omega⟩ p) i
    exact ⟨1, by rw [zpow_one, hlast]; rfl⟩
  exact fun i j => (base i).symm.trans (base j)

private lemma toPerm_twist_three : toPerm ((natGen 3 0 * natGen 3 1) ^ 3) = 1 := by
  rw [natGen_of_lt (show 0 < 3 - 1 by omega), natGen_of_lt (show 1 < 3 - 1 by omega), map_pow,
    map_mul, toPerm_σ, toPerm_σ]
  decide

private lemma toPerm_twist_five :
    toPerm ((natGen 5 0 * natGen 5 1 * natGen 5 2 * natGen 5 3) ^ 5) = 1 := by
  rw [natGen_of_lt (show 0 < 5 - 1 by omega), natGen_of_lt (show 1 < 5 - 1 by omega),
    natGen_of_lt (show 2 < 5 - 1 by omega), natGen_of_lt (show 3 < 5 - 1 by omega), map_pow,
    map_mul, map_mul, map_mul, toPerm_σ, toPerm_σ, toPerm_σ, toPerm_σ]
  decide

section Induction

variable (P : ∀ n, BraidGroup n → Prop)

/-- The pure braids whose right multiplication keeps the property. -/
private def keepers (N : ℕ) : Subgroup (BraidGroup N) where
  carrier := {g | toPerm g = 1 ∧ ∀ β, P N (β * g) ↔ P N β}
  one_mem' := ⟨map_one _, fun β => by rw [mul_one]⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul, ha.1, hb.1, one_mul], fun β => by
    rw [← mul_assoc, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, ha.1, inv_one], fun β => by
    rw [← ha.2 (β * a⁻¹), inv_mul_cancel_right]⟩

variable {P} (hconj : ∀ n (α β : BraidGroup n), P n β → P n (α⁻¹ * β * α))

include hconj in
private lemma keepers_normal (N : ℕ) : (keepers P N).Normal where
  conj_mem g hg a := ⟨by rw [map_mul, map_mul, hg.1, map_inv, mul_one, mul_inv_cancel],
    fun β => by
    have hiff : ∀ α γ : BraidGroup N, P N (α⁻¹ * γ * α) ↔ P N γ := fun α γ =>
      ⟨fun h => by simpa [mul_assoc] using hconj N α⁻¹ _ h, hconj N α γ⟩
    rw [← hiff a (β * (a * g * a⁻¹)), ← hiff a β,
      show a⁻¹ * (β * (a * g * a⁻¹)) * a = a⁻¹ * β * a * g by group]
    exact hg.2 _⟩

/-- A product of the generators `k, …, M - 1`, each to the power `±1`, in increasing order. -/
private inductive IsTail {G : Type*} [Group G] (s : ℕ → G) (M : ℕ) : ℕ → G → Prop
  | nil : IsTail s M M 1
  | cons {k : ℕ} {t : G} (b : Bool) : k < M → IsTail s M (k + 1) t →
      IsTail s M k (cond b (s k) (s k)⁻¹ * t)

variable (hstab : ∀ n (hn : 0 < n) β b, P (n + 1) (stabilization hn β b) ↔ P n β)
  (hthree : ∀ n (h : 3 ≤ n) (β : BraidGroup n),
    P n (β * inclusion h ((natGen 3 0 * natGen 3 1) ^ 3)) ↔ P n β)
  (hfive : ∀ n (h : 5 ≤ n) (β : BraidGroup n),
    P n (β * inclusion h ((natGen 5 0 * natGen 5 1 * natGen 5 2 * natGen 5 3) ^ 5)) ↔ P n β)
include hconj hstab hthree hfive

/-- A property of braids kept by conjugation, by stabilisation and by full twists on the first
three and on the first five strands holds of the braid on one strand when it holds of a braid
whose permutation has a single cycle. -/
theorem oddTwist_induction {n : ℕ} (hn : 0 < n) (β : BraidGroup n)
    (hβ : ∀ i j, (toPerm β).SameCycle i j) (hP : P n β) : P 1 1 := by
  have grow : ∀ j, ∃ γ : BraidGroup (n + j), IsTransitive (toPerm γ) ∧ P (n + j) γ :=
      fun j => by
    induction j with
    | zero => exact ⟨β, hβ, hP⟩
    | succ j ih =>
      obtain ⟨γ, hγ, hPγ⟩ := ih
      exact ⟨_, isTransitive_stabilization (Nat.lt_of_lt_of_le hn (Nat.le_add_right n j)) hγ,
        (hstab _ _ γ true).2 hPγ⟩
  obtain ⟨N, hN, γ, hγ, hPγ⟩ :
      ∃ N, 5 ≤ N ∧ ∃ γ : BraidGroup N, IsTransitive (toPerm γ) ∧ P N γ :=
    ⟨n + 5, by omega, grow 5⟩
  have := keepers_normal hconj N
  let mk := QuotientGroup.mk' (keepers P N)
  let perm : BraidGroup N ⧸ keepers P N →* Equiv.Perm (Fin N) :=
    QuotientGroup.lift _ toPerm fun g hg => hg.1
  let s : ℕ → BraidGroup N ⧸ keepers P N := fun i => mk (natGen N i)
  let PQ := fun q => ∃ α, mk α = q ∧ P N α
  have hPQ : ∀ α, PQ (mk α) ↔ P N α := fun α => by
    refine ⟨fun ⟨α', h, h'⟩ => ?_, fun h => ⟨α, rfl, h⟩⟩
    have := (QuotientGroup.eq.1 h).2 α'
    rw [mul_inv_cancel_left] at this
    exact this.2 h'
  have hPQconj : ∀ a q, PQ q → PQ (a * q * a⁻¹) := by
    intro a q ⟨α, hα, hPα⟩
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective _ a
    exact ⟨(c⁻¹)⁻¹ * α * c⁻¹, by simp [← hα, mk], hconj _ _ _ hPα⟩
  have hle : ∀ {m i : ℕ} (h : m ≤ N), i + 1 < m →
      inclusion h (natGen m i) = natGen N i := by
    intro m i h hi
    rw [natGen_of_lt (show i < m - 1 by omega), inclusion_σ,
      natGen_of_lt (show i < N - 1 by omega)]
  have hs : IsTwistFree s (N - 1) :=
    { comm := fun i j h => (commute_natGen (Or.inl h)).map mk
      braid := fun i h => by
        simp only [s, ← map_mul]
        exact congrArg mk (natGen_braid (by omega))
      three := by
        have h : inclusion (show 3 ≤ N by omega) ((natGen 3 0 * natGen 3 1) ^ 3) ∈
            keepers P N :=
          ⟨toPerm_inclusion _ _ toPerm_twist_three, hthree N _⟩
        simpa [s, mk, hle] using (QuotientGroup.eq_one_iff _).2 h
      five := by
        have h : inclusion (show 5 ≤ N by omega)
            ((natGen 5 0 * natGen 5 1 * natGen 5 2 * natGen 5 3) ^ 5) ∈ keepers P N :=
          ⟨toPerm_inclusion _ _ toPerm_twist_five, hfive N _⟩
        simpa [s, mk, hle] using (QuotientGroup.eq_one_iff _).2 h
      le := by omega }
  have hperm_mk : ∀ α, perm (mk α) = toPerm α := fun α => rfl
  have hperm : ∀ i k, i ≠ k → perm (s i) ∈ keep N k := fun i k h => by
    rw [hperm_mk]
    exact toPerm_natGen_mem_keep h
  have tail_keep : ∀ {k t}, IsTail s (N - 1) k t → ∀ j, j < k → perm t ∈ keep N j := by
    intro k t ht
    induction ht with
    | nil => exact fun j _ => by rw [map_one]; exact one_mem _
    | @cons k t b hk _ ih =>
      intro j hj
      rw [map_mul]
      refine mul_mem ?_ (ih j (by omega))
      cases b
      · rw [cond_false, map_inv]
        exact inv_mem (hperm k j (by omega))
      · exact hperm k j (by omega)
  have tail_comm : ∀ {k t}, IsTail s (N - 1) k t → ∀ j, j + 1 ≤ k → ∀ x ∈ lower s j,
      Commute x t := by
    intro k t ht
    induction ht with
    | nil => exact fun j _ x _ => Commute.one_right x
    | @cons k t b _ _ ih =>
      intro j hj x hx
      have hc := hs.commute_lower hj hx
      cases b
      · exact hc.inv_right.mul_right (ih j (by omega) x hx)
      · exact hc.mul_right (ih j (by omega) x hx)
  -- conjugate until only a tail is left
  have reduce : ∀ k, k ≤ N - 1 → ∀ x ∈ lower s k, ∀ t, IsTail s (N - 1) k t →
      IsTransitive (perm (x * t)) → PQ (x * t) →
        ∃ t₀, IsTail s (N - 1) 0 t₀ ∧ PQ t₀ := by
    intro k
    induction k with
    | zero =>
      intro _ x hx t ht _ hq
      rw [lower_zero hx, one_mul] at hq
      exact ⟨t, ht, hq⟩
    | succ k ih =>
      intro hk x hx t ht htr hq
      have low_keep : ∀ y ∈ lower s k, perm y ∈ keep N k := fun y hy => by
        refine Subgroup.closure_induction (fun z hz => ?_) (by rw [map_one]; exact one_mem _)
          (fun a b _ _ ha hb => by rw [map_mul]; exact mul_mem ha hb)
          (fun a _ ha => by rw [map_inv]; exact inv_mem ha) hy
        obtain ⟨i, hi, rfl⟩ := hz
        exact hperm i k (Set.mem_Iio.1 hi).ne
      rcases hs.mem_cosets k (by omega) x hx with hx' | ⟨h, b, hh, hb, rfl⟩
      · exfalso
        have hxk : perm x ∈ keep N k := by
          rcases hx' with hx' | hx'
          · exact low_keep x hx'
          · have hsq : perm (s k * s k) = 1 := by
              rw [map_mul, hperm_mk, natGen_of_lt (show k < N - 1 by omega), toPerm_σ,
                Equiv.swap_mul_self]
            have := low_keep _ hx'
            rwa [map_mul, hsq, mul_one] at this
        have hxt : perm (x * t) ∈ keep N k := by
          rw [map_mul]; exact mul_mem hxk (tail_keep ht k (by omega))
        obtain ⟨i, hi⟩ := htr ⟨0, by omega⟩ ⟨k + 1, by omega⟩
        have h1 := zpow_mem hxt i ⟨0, by omega⟩
        rw [hi] at h1
        simp at h1
      · have hsplit : b * (h * s k * b * t) * b⁻¹ = b * h * s k * t := by
          have := (tail_comm ht k le_rfl b hb).eq
          calc _ = b * h * s k * (b * t) * b⁻¹ := by group
            _ = b * h * s k * t := by rw [this]; group
        have htr' : IsTransitive (perm (b * h * s k * t)) := fun i j => by
          rw [← hsplit, map_mul, map_mul, map_inv]
          exact Equiv.Perm.sameCycle_conj.2 (htr _ _)
        have hq' : PQ (b * h * s k * t) := hsplit ▸ hPQconj b _ hq
        rcases hs.inStab_mul (k := k) (by omega) (.inl hb) hh with hbh | hbh
        · refine ih (by omega) _ hbh (s k * t) (.cons true (by omega) ht) ?_ ?_
          · rwa [← mul_assoc]
          · rwa [← mul_assoc]
        · have he : b * h * s k * t = b * h * (s k * s k) * ((s k)⁻¹ * t) := by group
          refine ih (by omega) _ hbh ((s k)⁻¹ * t) (.cons false (by omega) ht) ?_ ?_
          · rwa [← he]
          · rwa [← he]
  -- a tail is a repeated stabilisation
  have shrink : ∀ {k t}, IsTail s (N - 1) k t → ∀ (h : k + 1 ≤ N) (α : BraidGroup (k + 1)),
      PQ (mk (inclusion h α) * t) → P (k + 1) α := by
    intro k t ht
    induction ht with
    | nil =>
      intro h α hα
      rw [mul_one, hPQ] at hα
      have key : ∀ m (hm : m = N) (h : m ≤ N) (α : BraidGroup m),
          P N (inclusion h α) → P m α := by
        rintro m rfl h α hα
        rwa [show inclusion h α = α from DFunLike.congr_fun
          (hom_ext (φ := inclusion h) (ψ := MonoidHom.id _) fun i => by simp) α] at hα
      exact key _ (by omega) h α hα
    | @cons k t b hk _ ih =>
      intro h α hα
      refine (hstab _ k.succ_pos α b).1 (ih (by omega) _ ?_)
      convert hα using 1
      rw [← mul_assoc]
      congr 1
      have hincl : ∀ a, inclusion (show k + 1 + 1 ≤ N by omega) (inclusion (k + 1).le_succ a) =
          inclusion h a := fun a => DFunLike.congr_fun (hom_ext
        (φ := (inclusion (show k + 1 + 1 ≤ N by omega)).comp (inclusion (k + 1).le_succ))
        (ψ := inclusion h) fun i => by simp) a
      cases b <;>
        simp [stabilization, hincl, s, mk, natGen_of_lt hk, Nat.succ_eq_add_one]
  have hγ' : mk γ ∈ lower s (N - 1) := by
    refine BraidGroup.induction_on (C := fun α => mk α ∈ lower s (N - 1)) γ
      (by rw [map_one]; exact one_mem _) (fun i α h => ?_) (fun i α h => ?_)
    · rw [← natGen_val i, map_mul]
      exact mul_mem (gen_mem i.2) h
    · rw [← natGen_val i, map_mul, map_inv]
      exact mul_mem (inv_mem (gen_mem i.2)) h
  obtain ⟨t₀, ht₀, hq₀⟩ := reduce (N - 1) le_rfl _ hγ' 1 .nil
    (by rw [mul_one, hperm_mk]; exact hγ)
    (by rw [mul_one]; exact (hPQ γ).2 hPγ)
  exact shrink ht₀ (by omega) 1 (by simpa using hq₀)

end Induction

end BraidGroup

end Canon
