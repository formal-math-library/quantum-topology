/-
Local nilpotency of the zero modes of the lowering operators on the simple module.
-/
import Canon.Lemmas.YangianWord.Relations
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Local nilpotency of the zero modes

If a power of `qlower i 0` kills the highest vector, some power of it kills every vector: the
operators preserving this set include `x` as soon as they include `⁅qlower i 0, x⁆`, and the
quadratic and Serre relations start this induction for every lowering operator.

## Main declarations

* `YangianWord.maxGenEigenspace_qlower_eq_top`: the local nilpotency.
-/

noncomputable section

namespace YangianWord

section General

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (F : Module.End K V)

/-- The generalised eigenspace for the eigenvalue zero consists of the vectors killed by a power. -/
theorem mem_maxGenEigenspace_zero {v : V} : v ∈ F.maxGenEigenspace 0 ↔ ∃ p, (F ^ p) v = 0 := by
  simp [Module.End.mem_maxGenEigenspace]

/-- An operator preserves the vectors killed by powers when its bracket does. -/
theorem mapsTo_maxGenEigenspace_zero_of_lie {x : Module.End K V}
    (h : ∀ v ∈ F.maxGenEigenspace 0, ⁅F, x⁆ v ∈ F.maxGenEigenspace 0) :
    ∀ v ∈ F.maxGenEigenspace 0, x v ∈ F.maxGenEigenspace 0 := by
  intro v hv
  obtain ⟨p, hp⟩ := (mem_maxGenEigenspace_zero F).1 hv
  induction p generalizing v with
  | zero => simp_all
  | succ p ih =>
    have hFv : F v ∈ F.maxGenEigenspace 0 :=
      (mem_maxGenEigenspace_zero F).2 ⟨p, by rwa [← Module.End.mul_apply, ← pow_succ]⟩
    have h1 : F (x v) = x (F v) + ⁅F, x⁆ v := by
      simp [Ring.lie_def]
    obtain ⟨q, hq⟩ := (mem_maxGenEigenspace_zero F).1 (add_mem (ih (F v) hFv
      (by rwa [← Module.End.mul_apply, ← pow_succ])) (h v hv))
    exact (mem_maxGenEigenspace_zero F).2 ⟨q + 1, by rw [pow_succ, Module.End.mul_apply, h1, hq]⟩

/-- With equal indices the sum over orders is a factorial times an iterated bracket. -/
theorem serreSum_const {α : Type*} [DecidableEq α] (g x : Module.End K V) (n : ℕ) (s : Finset α)
    (hs : s.card = n) :
    serreSum (fun _ : α => g) x n s = n.factorial • (fun y => ⁅g, y⁆)^[n] x := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [serreSum_succ, Finset.sum_congr rfl fun a ha => by
      rw [ih (s.erase a) (by rw [Finset.card_erase_of_mem ha, hs]; omega)], Finset.sum_const, hs,
      Function.iterate_succ_apply', Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_smul, ← Nat.factorial_succ]

end General

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K)
  (δ : ι → ℕ → K)

omit [CharZero K] in
/-- The bracket of the zero mode with a mode, through products of lower modes. -/
theorem two_smul_lie_qlower_self (hB : ∀ i j, B i j = B j i) (i : ι) (D : ℕ) :
    (2 : K) • ⁅qlower B δ i 0, qlower B δ i D⁆ = B i i • ∑ p ∈ Finset.range D,
      (qlower B δ i p * qlower B δ i (D - 1 - p) + qlower B δ i (D - 1 - p) * qlower B δ i p) := by
  have h : ∀ p ∈ Finset.range D,
      B i i • (qlower B δ i p * qlower B δ i (D - 1 - p)
          + qlower B δ i (D - 1 - p) * qlower B δ i p)
        = ⁅qlower B δ i p, qlower B δ i (D - p)⁆
          - ⁅qlower B δ i (p + 1), qlower B δ i (D - (p + 1))⁆ := by
    intro p hp
    have h := qlower_quadratic B δ hB i i p (D - 1 - p)
    rw [Finset.mem_range] at hp
    rw [show D - 1 - p + 1 = D - p by omega] at h
    rw [show D - (p + 1) = D - 1 - p by omega, Ring.lie_def, Ring.lie_def]
    linear_combination (norm := module) h
  rw [Finset.smul_sum, Finset.sum_congr rfl h,
    Finset.sum_range_sub' (fun p => ⁅qlower B δ i p, qlower B δ i (D - p)⁆), Nat.sub_zero,
    Nat.sub_self, Ring.lie_def, Ring.lie_def]
  module

/-- **Local nilpotency.** -/
theorem maxGenEigenspace_qlower_eq_top (hB : ∀ i j, B i j = B j i) (i : ι) (hd : B i i ≠ 0)
    (m : ι → ℕ) (hm : ∀ j, j ≠ i → 0 < m j ∧ ((m j : K) - 1) * B i i + 2 * B i j = 0)
    (hi : highest B δ ∈ (qlower B δ i 0).maxGenEigenspace 0) :
    (qlower B δ i 0).maxGenEigenspace 0 = ⊤ := by
  set F := qlower B δ i 0
  set S := F.maxGenEigenspace 0
  have hgood : ∀ j r, ∀ v ∈ S, qlower B δ j r v ∈ S := by
    intro j r
    by_cases hji : j = i
    · subst hji
      induction r using Nat.strong_induction_on with
      | _ D ih =>
        refine mapsTo_maxGenEigenspace_zero_of_lie F fun v hv => ?_
        have h := LinearMap.congr_fun (two_smul_lie_qlower_self B δ hB j D) v
        rw [LinearMap.smul_apply, LinearMap.smul_apply] at h
        refine (Submodule.smul_mem_iff _ (two_ne_zero (α := K))).1 (h ▸ ?_)
        refine Submodule.smul_mem _ _ ?_
        rw [LinearMap.sum_apply]
        refine sum_mem fun p hp => ?_
        rw [Finset.mem_range] at hp
        exact add_mem (ih p hp _ (ih _ (by omega) v hv)) (ih _ (by omega) _ (ih p hp v hv))
    · obtain ⟨hm0, hm1⟩ := hm j hji
      have h0 : (fun y => ⁅F, y⁆)^[m j] (qlower B δ j r) = 0 := by
        have h := qlower_serre B δ hB i j hd hm0 hm1 (fun _ => 0) r
        rw [serreSum_const _ _ _ _ (Finset.card_range _), ← Nat.cast_smul_eq_nsmul K] at h
        exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      have hdown : ∀ k, k ≤ m j →
          ∀ v ∈ S, (fun y => ⁅F, y⁆)^[m j - k] (qlower B δ j r) v ∈ S := by
        intro k
        induction k with
        | zero => intro _ v _; simp [h0]
        | succ k ih =>
          intro hk
          refine mapsTo_maxGenEigenspace_zero_of_lie F fun v hv => ?_
          have h := ih (by omega) v hv
          rwa [show m j - k = (m j - (k + 1)) + 1 by omega, Function.iterate_succ_apply'] at h
      simpa using hdown (m j) le_rfl
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single w c =>
    rw [← Finsupp.smul_single_one, map_smul]
    refine Submodule.smul_mem _ c ?_
    induction w with
    | nil => exact hi
    | cons a w ih => rw [← lower_single, ← qlower_mk]; exact hgood a.1 a.2 _ ih

end YangianWord
