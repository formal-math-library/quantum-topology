/-
Chains of echelon frames with one coordinate gained at every step.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.Echelon
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Echelon chains

In a chain of spaces with echelon frames whose coordinate sets grow by one coordinate at every
step, every step has a vector, the frame vector of the new coordinate, and a functional, the new
coordinate of the residual at the level below.  They are dual to each other; with the first space
and the coordinates outside the last set they expand vectors and functionals.

## Main definitions and results

* `HodgeRiemann.IsEchelonChain`, `HodgeRiemann.IsEchelonChain.gain`
* `HodgeRiemann.IsEchelonChain.stepVec`, `HodgeRiemann.IsEchelonChain.stepForm`
* `HodgeRiemann.IsEchelonChain.stepForm_stepVec`: they are dual.
* `HodgeRiemann.IsEchelonChain.sub_sum_mem`: the expansion of vectors.
* `HodgeRiemann.IsEchelonChain.eq_sum_stepForm`: the expansion of functionals.
-/

open Finset

noncomputable section

namespace HodgeRiemann

variable {X : Type*} [DecidableEq X] {K : Finset X} {g : X → X → ℂ} {n : ℕ}

omit [DecidableEq X] in
/-- The residual of a vector that vanishes on the coordinates of the frame is the vector. -/
theorem residual_eq_self {y : X → ℂ} (h : ∀ a ∈ K, y a = 0) : residual K g y = y := by
  rw [residual_apply, sum_eq_zero fun a ha => by rw [h a ha, zero_smul], sub_zero]

omit [DecidableEq X] in
/-- A vector less its residual lies in every space with the frame vectors. -/
theorem sub_residual_mem {S : Submodule ℂ (X → ℂ)} (h : ∀ a ∈ K, g a ∈ S) (y : X → ℂ) :
    y - residual K g y ∈ S := by
  rw [residual_apply, sub_sub_cancel]
  exact S.sum_mem fun a ha => S.smul_mem _ (h a ha)

/-- Echelon frames of increasing spaces whose sets grow by one coordinate at every step. -/
structure IsEchelonChain (K : Fin (n + 1) → Finset X) (g : Fin (n + 1) → X → X → ℂ) : Prop where
  echelon : ∀ r, IsEchelon (K r) (g r)
  subset : ∀ r : Fin n, K r.castSucc ⊆ K r.succ
  card : ∀ r : Fin n, #(K r.castSucc) + 1 = #(K r.succ)
  space_le : ∀ r : Fin n,
    echelonSpace (K r.castSucc) (g r.castSucc) ≤ echelonSpace (K r.succ) (g r.succ)

namespace IsEchelonChain

variable {K : Fin (n + 1) → Finset X} {g : Fin (n + 1) → X → X → ℂ} (h : IsEchelonChain K g)

include h in
theorem exists_gain (r : Fin n) :
    ∃ b, b ∉ K r.castSucc ∧ insert b (K r.castSucc) = K r.succ := by
  obtain ⟨b, hb, hbK⟩ := exists_mem_notMem_of_card_lt_card
    (show #(K r.castSucc) < #(K r.succ) by have := h.card r; omega)
  refine ⟨b, hbK, eq_of_subset_of_card_le (insert_subset hb (h.subset r)) ?_⟩
  rw [card_insert_of_notMem hbK, h.card r]

/-- The coordinate gained at a step. -/
def gain (r : Fin n) : X := (h.exists_gain r).choose

theorem gain_notMem (r : Fin n) : h.gain r ∉ K r.castSucc := (h.exists_gain r).choose_spec.1

theorem insert_gain (r : Fin n) : insert (h.gain r) (K r.castSucc) = K r.succ :=
  (h.exists_gain r).choose_spec.2

theorem gain_mem (r : Fin n) : h.gain r ∈ K r.succ :=
  h.insert_gain r ▸ mem_insert_self _ _

include h in
theorem monotone : Monotone K :=
  Fin.monotone_iff_le_succ.2 h.subset

include h in
theorem monotone_space : Monotone fun r => echelonSpace (K r) (g r) :=
  Fin.monotone_iff_le_succ.2 h.space_le

/-- The frame vector of the coordinate gained at a step. -/
def stepVec (r : Fin n) : X → ℂ := g r.succ (h.gain r)

/-- The coordinate gained at a step of the residual at the level below. -/
def stepForm (r : Fin n) : (X → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.proj (h.gain r) ∘ₗ residual (K r.castSucc) (g r.castSucc)

theorem stepVec_mem (r : Fin n) : h.stepVec r ∈ echelonSpace (K r.succ) (g r.succ) :=
  (h.echelon r.succ).mem (h.gain_mem r)

theorem stepVec_apply {r : Fin n} {a : X} (ha : a ∈ K r.castSucc) : h.stepVec r a = 0 := by
  rw [stepVec, h.echelon r.succ _ (h.gain_mem r) a (h.subset r ha), Pi.single_eq_of_ne]
  exact fun e => h.gain_notMem r (e ▸ ha)

theorem stepForm_eq_zero_of_mem {r : Fin n} {t : Fin (n + 1)} (ht : t ≤ r.castSucc) {y : X → ℂ}
    (hy : y ∈ echelonSpace (K t) (g t)) : h.stepForm r y = 0 := by
  change residual (K r.castSucc) (g r.castSucc) y (h.gain r) = 0
  rw [LinearMap.mem_ker.1 (h.monotone_space ht hy), Pi.zero_apply]

theorem stepForm_eq_zero_of_vanish {r : Fin n} {y : X → ℂ}
    (hy : ∀ a ∈ K (Fin.last n), y a = 0) : h.stepForm r y = 0 := by
  change residual (K r.castSucc) (g r.castSucc) y (h.gain r) = 0
  rw [residual_eq_self fun a ha => hy a (h.monotone (Fin.le_last _) ha)]
  exact hy _ (h.monotone (Fin.le_last _) (h.gain_mem r))

/-- **The vectors and the functionals of the steps are dual.** -/
theorem stepForm_stepVec (r s : Fin n) :
    h.stepForm r (h.stepVec s) = if r = s then 1 else 0 := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [if_neg hrs.ne]
    change residual (K r.castSucc) (g r.castSucc) (h.stepVec s) (h.gain r) = 0
    have hle : r.succ ≤ s.castSucc := Fin.succ_le_castSucc_iff.2 hrs
    rw [residual_eq_self fun a ha => h.stepVec_apply (h.monotone hle (h.subset r ha))]
    exact h.stepVec_apply (h.monotone hle (h.gain_mem r))
  · rw [if_pos rfl]
    change residual (K r.castSucc) (g r.castSucc) (h.stepVec r) (h.gain r) = 1
    rw [residual_eq_self fun a ha => h.stepVec_apply ha]
    exact (h.echelon r.succ _ (h.gain_mem r) _ (h.gain_mem r)).trans (Pi.single_eq_same _ _)
  · rw [if_neg hrs.ne']
    exact h.stepForm_eq_zero_of_mem (Fin.succ_le_castSucc_iff.2 hrs) (h.stepVec_mem s)

/-- A vector of a level is one of the level below plus a multiple of the step vector. -/
theorem sub_smul_mem {r : Fin n} {y : X → ℂ} (hy : y ∈ echelonSpace (K r.succ) (g r.succ)) :
    y - h.stepForm r y • h.stepVec r ∈ echelonSpace (K r.castSucc) (g r.castSucc) := by
  have hK := h.echelon r.castSucc
  have hmem : residual (K r.castSucc) (g r.castSucc) y ∈ echelonSpace (K r.succ) (g r.succ) := by
    rw [← sub_sub_cancel y (residual (K r.castSucc) (g r.castSucc) y)]
    exact sub_mem hy (h.space_le r (sub_residual_mem (fun a ha => hK.mem ha) y))
  have heq : residual (K r.castSucc) (g r.castSucc) y = h.stepForm r y • h.stepVec r := by
    refine IsEchelon.eq_of_mem hmem (Submodule.smul_mem _ _ (h.stepVec_mem r)) fun a ha => ?_
    rw [← h.insert_gain r, mem_insert] at ha
    rcases ha with rfl | ha
    · rw [Pi.smul_apply, stepVec, h.echelon r.succ _ (h.gain_mem r) _ (h.gain_mem r),
        Pi.single_eq_same, smul_eq_mul, mul_one]
      rfl
    · rw [Pi.smul_apply, h.stepVec_apply ha, smul_zero, hK.residual_apply_mem y ha]
  rw [← heq]
  exact sub_residual_mem (fun a ha => hK.mem ha) y

/-- **A vector of a level less its expansion in the step vectors lies in the first space.** -/
theorem sub_sum_mem (t : Fin (n + 1)) {y : X → ℂ} (hy : y ∈ echelonSpace (K t) (g t)) :
    y - ∑ r, h.stepForm r y • h.stepVec r ∈ echelonSpace (K 0) (g 0) := by
  induction t using Fin.induction generalizing y with
  | zero =>
    rwa [sum_eq_zero fun r _ => by rw [h.stepForm_eq_zero_of_mem (Fin.zero_le _) hy, zero_smul],
      sub_zero]
  | succ t ih =>
    have h' := ih (h.sub_smul_mem hy)
    convert h' using 1
    simp only [map_sub, map_smul, h.stepForm_stepVec, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
    abel

/-- **The expansion of a functional** that vanishes on the first space and on the vectors that
vanish on the last set. -/
theorem eq_sum_stepForm {ψ : (X → ℂ) →ₗ[ℂ] ℂ}
    (h0 : ∀ y ∈ echelonSpace (K 0) (g 0), ψ y = 0)
    (hout : ∀ y : X → ℂ, (∀ a ∈ K (Fin.last n), y a = 0) → ψ y = 0) :
    ψ = ∑ r, ψ (h.stepVec r) • h.stepForm r := by
  refine LinearMap.ext fun y => ?_
  set y' := residual (K (Fin.last n)) (g (Fin.last n)) y
  have hy' : ∀ a ∈ K (Fin.last n), y' a = 0 := fun a ha =>
    (h.echelon _).residual_apply_mem y ha
  have hsub : y - y' ∈ echelonSpace (K (Fin.last n)) (g (Fin.last n)) :=
    sub_residual_mem (fun a ha => (h.echelon _).mem ha) y
  have h2 := h0 _ (h.sub_sum_mem (Fin.last n) hsub)
  simp only [map_sub, map_sum, map_smul, hout y' hy', sub_zero, smul_eq_mul,
    h.stepForm_eq_zero_of_vanish hy', sub_eq_zero] at h2
  simp only [h2, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => mul_comm _ _

end IsEchelonChain

end HodgeRiemann
