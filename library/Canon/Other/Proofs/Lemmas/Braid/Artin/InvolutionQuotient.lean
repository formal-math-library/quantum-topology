import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Canon.Other.Proofs.Braid.Basic

/-!
# Homomorphisms of braid groups sending the generators to involutions

Such a homomorphism has finite image: the image is a quotient of a symmetric group. The proof
writes the subgroup of the first `m + 1` generators as finitely many cosets of that of the
first `m`.
-/

namespace Canon.BraidGroup

section
variable {G : Type*} [Group G] (s : ℕ → G)

/-- `s (m + 1 - d) * ... * s m`. -/
private def descent (m : ℕ) : ℕ → G
  | 0 => 1
  | d + 1 => s (m - d) * descent m d

variable {s} (hs : ∀ i, s i * s i = 1) (hc : ∀ i j, i + 2 ≤ j → s i * s j = s j * s i)
include hc

private theorem commute_descent {i m : ℕ} : ∀ {d : ℕ}, d ≤ m + 1 → i + d < m →
    s i * descent s m d = descent s m d * s i
  | 0, _, _ => by simp [descent]
  | d + 1, h, h' => by
    rw [descent, ← mul_assoc, hc i (m - d) (by omega), mul_assoc,
        commute_descent (by omega) (by omega),
      mul_assoc]

private theorem descent_shift {m : ℕ}
    (hb : ∀ i, i + 1 ≤ m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    : ∀ {d i : ℕ}, d ≤ m + 1 → i ≤ m → m + 1 < i + d →
    s i * descent s m d = descent s m d * s (i - 1)
  | 0, _, _, h, h' => by omega
  | 1, _, _, h, h' => by omega
  | d + 2, i, h, hi, h' => by
    rcases Nat.lt_or_ge (m - d) i with hlt | hge
    · rw [descent, ← mul_assoc, ← hc (m - (d + 1)) i (by omega), mul_assoc,
        descent_shift hb (d := d + 1) (by omega) hi (by omega), mul_assoc]
    · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      have ha : a + (d + 1) = m := by omega
      rw [descent, descent, show m - (d + 1) = a by omega, show m - d = a + 1 by omega,
        Nat.add_sub_cancel]
      rw [← mul_assoc, ← mul_assoc, ← hb a (by omega), mul_assoc,
        commute_descent hc (by omega) (by omega)]
      simp only [mul_assoc]

include hs
private theorem finite_closure (N : ℕ)
    (hb : ∀ i, i + 1 < N → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1)) :
    ∀ m ≤ N, (Subgroup.closure (s '' Set.Iio m) : Set G).Finite
  | 0, _ => by simp
  | m + 1, hm => by
    set H := Subgroup.closure (s '' Set.Iio m)
    have hH : (H : Set G).Finite := finite_closure N hb m (by omega)
    have mem : ∀ i, i < m → s i ∈ H := fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩
    refine ((Set.finite_Iic (m + 1)).image2 (fun d h => descent s m d * h) hH).subset fun g hg => ?_
    have key : ∀ i, i ≤ m → ∀ g ∈ Set.image2 (fun d h => descent s m d * h) (Set.Iic (m + 1)) H,
        s i * g ∈ Set.image2 (fun d h => descent s m d * h) (Set.Iic (m + 1)) (H : Set G) := by
      rintro i hi _ ⟨d, hd, h, hh, rfl⟩
      replace hd : d ≤ m + 1 := hd
      rcases lt_trichotomy (i + d) m with hlt | heq | hgt
      · exact ⟨d, hd, s i * h, H.mul_mem (mem i (by omega)) hh, by
          simp only [← mul_assoc, commute_descent hc hd hlt]⟩
      · refine ⟨d + 1, Set.mem_Iic.2 (by omega), h, hh, ?_⟩
        simp only [descent, show m - d = i by omega, mul_assoc]
      · rcases Nat.eq_or_lt_of_le hgt with heq | hgt'
        · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
          refine ⟨e, Set.mem_Iic.2 (by omega), h, hh, ?_⟩
          simp only [descent, show m - e = i by omega, ← mul_assoc, hs, one_mul]
        · exact ⟨d, hd, s (i - 1) * h, H.mul_mem (mem _ (by omega)) hh, by
            simp only [← mul_assoc,
                descent_shift hc (fun j hj => hb j (by omega)) hd hi (by omega)]⟩
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp, 1, H.one_mem, by simp [descent]⟩
    | mul_left x hx y _ ih =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact key i (Nat.lt_succ_iff.1 hi) y ih
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [inv_eq_of_mul_eq_one_right (hs i)]
      exact key i (Nat.lt_succ_iff.1 hi) y ih

end

/-- A homomorphism that sends every generator to an involution has finite image. -/
theorem finite_range_of_map_σ_mul_self {G : Type*} [Group G] {n : ℕ} (φ : BraidGroup n →* G)
    (h : ∀ i, φ (σ i) * φ (σ i) = 1) : Finite φ.range := by
  let s : ℕ → G := fun i => if hi : i < n - 1 then φ (σ ⟨i, hi⟩) else 1
  have hσ : ∀ i : Fin (n - 1), φ (σ i) = s i := fun i => by simp [s, i.2]
  have hfin := finite_closure (s := s)
    (fun i => by simp only [s]; split <;> simp [h])
    (fun i j hij => by
      rcases Nat.lt_or_ge j (n - 1) with hj | hj
      · simp only [s, dif_pos hj, dif_pos (show i < n - 1 by omega), ← map_mul]
        rw [σ_comm (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩) hij]
      · simp [s, Nat.not_lt.2 hj])
    (n - 1) (fun i hi => by
      simp only [s, dif_pos hi, dif_pos (show i < n - 1 by omega), ← map_mul]
      rw [σ_braid (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl]) (n - 1) le_rfl
  refine Set.Finite.to_subtype (hfin.subset ?_)
  rintro _ ⟨β, rfl⟩
  induction β using induction_on with
  | one => simp
  | σ_mul i β ih =>
    rw [map_mul]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, i.2, (hσ i).symm⟩) ih
  | inv_σ_mul i β ih =>
    rw [map_mul, map_inv]
    exact Subgroup.mul_mem _
      (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, i.2, (hσ i).symm⟩)) ih

end Canon.BraidGroup
