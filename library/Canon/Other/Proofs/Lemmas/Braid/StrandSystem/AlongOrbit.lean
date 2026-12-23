import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Changing a strand system along one strand

A displacement given along the strand that starts at one point, zero outside two units of time,
is carried to all points of a strand system by the permutation. If the displaced points stay
distinct all the way, the displacement does not change the link.

## Main definitions

* `Canon.StrandSystem.alongOrbit`: the displacement of each point.

## Main results

* `Canon.StrandSystem.exists_isIsotopicMatching_displaced`: displacing does not change the link.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.StrandSystem

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} {a : Fin n} {G : ℝ → ℝ × ℝ}

/-- The displacement `G` along the strand that starts at `a`, carried by `σ`. -/
def alongOrbit (σ : Equiv.Perm (Fin n)) (a : Fin n) (G : ℝ → ℝ × ℝ) (p : Fin n) (t : ℝ) : ℝ × ℝ :=
  ∑ k ∈ Finset.Icc (⌊t⌋ - 1) ⌊t⌋, if (σ ^ k) p = a then G (t - k) else 0

/-- Only the terms with `t - k` between `0` and `2` count. -/
lemma alongOrbit_eq_sum (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0) (p : Fin n) {t : ℝ} {s : Finset ℤ}
    (hs : ∀ k : ℤ, k ∉ s → G (t - k) = 0) :
    alongOrbit σ a G p t = ∑ k ∈ s, if (σ ^ k) p = a then G (t - k) else 0 := by
  refine (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) fun k _ hk => ?_).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := Finset.Icc (⌊t⌋ - 1) ⌊t⌋))
      fun k _ hk => by simp [hs k hk]).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have : G (t - k) = 0 := by
    rcases hk with hk | hk
    · have : (k : ℝ) + 2 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ ⌊t⌋)
      exact hG _ (.inr (by linarith [Int.floor_le t]))
    · have : (⌊t⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : ⌊t⌋ + 1 ≤ k)
      exact hG _ (.inl (by linarith [Int.lt_floor_add_one t]))
  simp [this]

/-- The displacement is smooth. -/
lemma contDiff_alongOrbit (hGs : ContDiff ℝ ∞ G) (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0)
    (p : Fin n) : ContDiff ℝ ∞ (alongOrbit σ a G p) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  refine ContDiffAt.congr_of_eventuallyEq (f := fun x => ∑ k ∈ Finset.Icc (⌊t⌋ - 3) (⌊t⌋ + 2),
    if (σ ^ k) p = a then G (x - k) else 0) ?_ ?_
  · refine (ContDiff.sum fun k _ => ?_).contDiffAt
    split_ifs
    exacts [hGs.comp (contDiff_id.sub contDiff_const), contDiff_const]
  · filter_upwards [Ioo_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)]
      with x hx
    refine alongOrbit_eq_sum hG p fun k hk => ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rcases hk with hk | hk
    · have : (k : ℝ) + 4 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast (by omega : k + 4 ≤ ⌊t⌋)
      exact hG _ (.inr (by linarith [Int.floor_le t, hx.1]))
    · have : (⌊t⌋ : ℝ) + 3 ≤ k := by exact_mod_cast (by omega : ⌊t⌋ + 3 ≤ k)
      exact hG _ (.inl (by linarith [Int.lt_floor_add_one t, hx.2]))

/-- The displacement after one unit of time. -/
lemma alongOrbit_add_one (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0) (p : Fin n) (t : ℝ) :
    alongOrbit σ a G p (t + 1) = alongOrbit σ a G (σ p) t := by
  rw [alongOrbit_eq_sum hG p (s := (Finset.Icc (⌊t⌋ - 1) ⌊t⌋).map (addRightEmbedding 1))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [addRightEmbedding, zpow_add_one, Equiv.Perm.mul_apply]
  · intro k hk
    simp only [Finset.map_add_right_Icc, Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk | hk
    · have : (k : ℝ) + 1 ≤ (⌊t⌋ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ ⌊t⌋)
      exact hG _ (.inr (by linarith [Int.floor_le t]))
    · have : (⌊t⌋ : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : ⌊t⌋ + 2 ≤ k)
      exact hG _ (.inl (by linarith [Int.lt_floor_add_one t]))

/-- During the first unit of time the points starting at `a` and at `σ a` move. -/
lemma alongOrbit_of_mem (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0) (p : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    alongOrbit σ a G p t = (if p = a then G t else 0) + if p = σ a then G (t + 1) else 0 := by
  rw [alongOrbit_eq_sum hG p (s := {0, -1})]
  · rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [Equiv.symm_apply_eq]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases lt_or_ge k 0 with h | h
    · have : (k : ℝ) + 2 ≤ 0 := by exact_mod_cast (by omega : k + 2 ≤ 0)
      exact hG _ (.inr (by linarith [ht.1]))
    · have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact hG _ (.inl (by linarith [ht.2]))

/-- Along the displaced strand itself. -/
lemma alongOrbit_self (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2)
    (h : t ≤ 1 ∨ σ a ≠ a) (h' : σ a = a → ∀ x, 1 ≤ x → G x = 0) :
    alongOrbit σ a G a t = G t := by
  rcases le_or_gt t 1 with h1 | h1
  · rw [alongOrbit_of_mem hG a ⟨ht.1, h1⟩, if_pos rfl]
    rcases eq_or_ne (σ a) a with e | e
    · simp [e, h' e (t + 1) (by linarith [ht.1])]
    · simp [e.symm]
  · have hne : σ a ≠ a := h.resolve_left h1.not_ge
    rw [show t = t - 1 + 1 by ring, alongOrbit_add_one hG,
      alongOrbit_of_mem hG _ ⟨by linarith, by linarith [ht.2]⟩]
    simp [hne]

/-- If the points stay distinct while they are displaced, the displaced system has an isotopic
link, the component through each point kept. -/
theorem exists_isIsotopicMatching_displaced (P : StrandSystem n) (hGs : ContDiff ℝ ∞ G)
    (hG : ∀ x, x ≤ 0 ∨ 2 ≤ x → G x = 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      Injective fun p => P.point p t + u • alongOrbit P.perm a G p t) :
    ∃ Q : StrandSystem n, Q.perm = P.perm ∧
      (∀ p t, Q.point p t = P.point p t + alongOrbit P.perm a G p t) ∧
      P.toLink.IsIsotopicMatching Q.toLink P.componentOf Q.componentOf := by
  have hnext : ∀ (u : ℝ) p t, P.point p (t + 1) + u • alongOrbit P.perm a G p (t + 1) =
      P.point (P.perm p) t + u • alongOrbit P.perm a G (P.perm p) t := fun u p t => by
    rw [P.point_add_one, alongOrbit_add_one hG]
  have hshift : ∀ (u : ℝ) (k : ℕ) p t,
      P.point p (t + k) + u • alongOrbit P.perm a G p (t + k) =
        P.point ((P.perm ^ k) p) t + u • alongOrbit P.perm a G ((P.perm ^ k) p) t := fun u k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro p t
      rw [Nat.cast_succ, ← add_assoc, hnext, ih, pow_succ, Equiv.Perm.mul_apply]
  have hinj' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      Injective fun p => P.point p t + u • alongOrbit P.perm a G p t := by
    intro u hu t p q h
    obtain ⟨k, hk | hk⟩ := ⌊t⌋.eq_nat_or_neg
    · have e : t = Int.fract t + k := by simp [Int.fract, hk]
      have hf : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
      generalize Int.fract t = f at e hf
      subst e
      simp only [hshift] at h
      exact (P.perm ^ k).injective (hinj u hu _ hf h)
    · have e : t + k = Int.fract t := by simp [Int.fract, hk]
      obtain ⟨p, rfl⟩ := (P.perm ^ k).surjective p
      obtain ⟨q, rfl⟩ := (P.perm ^ k).surjective q
      simp only [← hshift, e] at h
      rw [hinj u hu _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ h]
  let Q : StrandSystem n :=
    ⟨P.perm, fun p t => P.point p t + alongOrbit P.perm a G p t,
      fun p => (P.contDiff p).add (contDiff_alongOrbit hGs hG p),
      fun p t => by simpa using hnext 1 p t,
      fun t => by simpa using hinj' 1 ⟨zero_le_one, le_rfl⟩ t⟩
  refine ⟨Q, rfl, fun _ _ => rfl, isIsotopicMatching_of_family
    (H := fun u p t => P.point p t + u • alongOrbit P.perm a G p t)
    (fun p => ((P.contDiff p).comp contDiff_snd).add
      (contDiff_fst.smul ((contDiff_alongOrbit hGs hG p).comp contDiff_snd)))
    (fun u _ => hnext u) hinj' (fun p t => by simp) (fun p t => by simp [Q]) rfl⟩

end Canon.StrandSystem
