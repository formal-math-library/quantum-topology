import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Labelling
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simplicity of `V(λ)`

The polarisation of `V(λ)` has no isotropic vector, as the module is spanned by a family that is
orthonormal modulo `q`. So a vector killed by every `E_i` is a multiple of `v_λ`, and `V(λ)` is a
simple module, for every Cartan datum.

## Main statements

* `Canon.QuantumGroup.polarisation_self_eq_zero`
* `Canon.QuantumGroup.mem_span_highestWeightVector`
* `Canon.QuantumGroup.isSimpleModule_highestWeightModule`
-/

noncomputable section

open Finsupp (single linearCombination)

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

/-- The polarisation has no isotropic vector. -/
lemma polarisation_self_eq_zero {v : HighestWeightModule D n}
    (h : polarisation D n v v = 0) : v = 0 := by
  set C := crystalLabelling D
  have H := crystalLabelling_isCompatible D
  obtain ⟨x, rfl⟩ := projHighestWeight_surjective (D := D) (n := n) v
  have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range (C.globalVec H)) := by
    rw [C.span_globalVec_eq_top H]; trivial
  have hs : projHighestWeight D n x ∈ Submodule.span (RatFunc ℚ)
      (Set.range fun b : C.surviving n => projHighestWeight D n (C.globalVec H b)) := by
    have h' := Submodule.mem_map_of_mem (f := projHighestWeight D n) hx
    rw [Submodule.map_span] at h'
    refine Submodule.span_le.2 ?_ h'
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    by_cases hb : b ∈ C.surviving n
    · exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
    · rw [C.projHighestWeight_globalVec H hb]
      exact zero_mem _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hs
  rw [← hc, ← Finsupp.linearCombination_apply] at h
  have h0 := (C.isNearlyOrthonormal_projHighestWeight_globalVec H n).coeff_eq_zero h
  rw [← hc, h0, Finsupp.sum_zero_index]

/-- A vector killed by every `E i` is a multiple of `v_λ`. -/
lemma mem_span_highestWeightVector {v : HighestWeightModule D n}
    (h : ∀ i, (E i : QuantumGroup D.rootLattice qVar) • v = 0) :
    v ∈ Submodule.span (RatFunc ℚ) {highestWeightVector D n} := by
  obtain ⟨x, rfl⟩ := projHighestWeight_surjective (D := D) (n := n) v
  set T : Submodule (RatFunc ℚ) (HighestWeightModule D n) :=
    Submodule.span (RatFunc ℚ) {z | ∃ i w, (F i : QuantumGroup D.rootLattice qVar) • w = z}
  have hdec : ∀ y : NegativeHalf D, ∃ c : RatFunc ℚ,
      projHighestWeight D n y - c • highestWeightVector D n ∈ T := fun y => by
    induction y using NegativeHalf.induction_left with
    | one => exact ⟨1, by simp⟩
    | theta l y _ =>
      exact ⟨0, Submodule.subset_span
        ⟨l, projHighestWeight D n y, by rw [zero_smul, sub_zero, projHighestWeight_theta_mul]⟩⟩
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, add_smul, add_sub_add_comm]; exact add_mem hc hd⟩
    | smul a b hb =>
      obtain ⟨c, hc⟩ := hb
      exact ⟨a * c, by rw [map_smul, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hc⟩
  obtain ⟨c, hc⟩ := hdec x
  refine Submodule.mem_span_singleton.2 ⟨c, (sub_eq_zero.1 ?_).symm⟩
  set w := projHighestWeight D n x - c • highestWeightVector D n
  have hw : ∀ i, (E i : QuantumGroup D.rootLattice qVar) • w = 0 := fun i => by
    rw [smul_sub, h i, smul_comm, E_smul_highestWeightVector, smul_zero, sub_zero]
  have hadj : ∀ i, adjointF D i • w = 0 := fun i => by
    have e : (Ki i : QuantumGroup D.rootLattice qVar) •
        ((E i : QuantumGroup D.rootLattice qVar) • w) = 0 := by rw [hw i, smul_zero]
    rw [← mul_smul, Ki_mul_E, smul_assoc, smul_eq_zero] at e
    rw [adjointF, smul_assoc, e.resolve_left (Units.ne_zero _), smul_zero]
  refine polarisation_self_eq_zero ?_
  suffices key : ∀ z ∈ T, polarisation D n z w = 0 from key w hc
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, u, rfl⟩ := hz
    rw [polarisation_F_smul, hadj, map_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a b _ hb => rw [map_smul, LinearMap.smul_apply, hb, smul_zero]

/-- The part of degree at most `m`. -/
private def filtration (D : CartanDatum I) (n : I → ℕ) (m : ℕ) :
    Submodule (RatFunc ℚ) (HighestWeightModule D n) :=
  ⨆ (ν : I →₀ ℕ) (_ : (ν.sum fun _ a => a) ≤ m), degreeSpace D n ν

private lemma E_smul_mem_filtration (i : I) {m : ℕ} {v : HighestWeightModule D n}
    (hv : v ∈ filtration D n m) :
    (E i : QuantumGroup D.rootLattice qVar) • v ∈
      ⨆ (ν : I →₀ ℕ) (_ : (ν.sum fun _ a => a) < m), degreeSpace D n ν := by
  refine Submodule.iSup_induction' _ (motive := fun z _ =>
    (E i : QuantumGroup D.rootLattice qVar) • z ∈
      ⨆ (ν : I →₀ ℕ) (_ : (ν.sum fun _ a => a) < m), degreeSpace D n ν)
    (fun ν z hz => ?_) (by simp) (fun a b _ _ ha hb => by rw [smul_add]; exact add_mem ha hb) hv
  by_cases hν : (ν.sum fun _ a => a) ≤ m
  · rw [iSup_pos hν] at hz
    refine SetLike.le_def.1 (iSup₂_le fun μ hμ => ?_) (E_smul_mem_iSup i hz)
    refine le_iSup₂_of_le μ ?_ le_rfl
    classical
    rw [← hμ, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at hν
    omega
  · rw [iSup_neg hν, Submodule.mem_bot] at hz
    simp [hz]

variable (D n) in
/-- For every Cartan datum `V(λ)` is a simple module. -/
theorem isSimpleModule_highestWeightModule :
    IsSimpleModule (QuantumGroup D.rootLattice qVar) (HighestWeightModule D n) := by
  have hv0 : highestWeightVector D n ≠ 0 := fun h => by
    simpa [h] using polarisation_highestWeightVector (D := D) (n := n)
  have : Nontrivial (HighestWeightModule D n) := ⟨⟨_, 0, hv0⟩⟩
  refine { eq_bot_or_eq_top := fun N => or_iff_not_imp_left.2 fun hN => ?_ }
  obtain ⟨v, hvN, hv⟩ := (Submodule.ne_bot_iff N).1 hN
  suffices key : ∀ (m : ℕ) (w : HighestWeightModule D n), w ∈ filtration D n m → w ∈ N → w ≠ 0 →
      highestWeightVector D n ∈ N by
    obtain ⟨m, hm⟩ : ∃ m, v ∈ filtration D n m := by
      have hv' : v ∈ ⨆ ν, degreeSpace D n ν := by rw [iSup_degreeSpace]; trivial
      refine Submodule.iSup_induction _ (motive := fun z => ∃ m, z ∈ filtration D n m) hv'
        (fun ν z hz => ⟨_, Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem le_rfl hz)⟩)
        ⟨0, zero_mem _⟩ fun a b ⟨m, ha⟩ ⟨k, hb⟩ => ⟨max m k, add_mem ?_ ?_⟩
      · exact SetLike.le_def.1
          (iSup₂_le fun ν hν => le_iSup₂_of_le ν (le_trans hν (le_max_left m k)) le_rfl) ha
      · exact SetLike.le_def.1
          (iSup₂_le fun ν hν => le_iSup₂_of_le ν (le_trans hν (le_max_right m k)) le_rfl) hb
    have hmem := key m v hm hvN hv
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨a, rfl⟩ := HighestWeightModule.mk_surjective u
    rw [HighestWeightModule.mk_eq_smul]
    exact N.smul_mem _ hmem
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw hwN hw0
    by_cases hall : ∀ i, (E i : QuantumGroup D.rootLattice qVar) • w = 0
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_highestWeightVector hall)
      have hc : c ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
      rw [← inv_smul_smul₀ hc (highestWeightVector D n)]
      exact Submodule.smul_of_tower_mem N c⁻¹ hwN
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have hmem := E_smul_mem_filtration i hw
      obtain _ | k := m
      · simp at hmem
        exact absurd hmem hi
      refine ih k k.lt_succ_self _ ?_ (N.smul_mem _ hwN) hi
      exact SetLike.le_def.1
        (iSup₂_le fun ν hν => le_iSup₂_of_le ν (Nat.lt_succ_iff.1 hν) le_rfl) hmem

end Canon.QuantumGroup

end
