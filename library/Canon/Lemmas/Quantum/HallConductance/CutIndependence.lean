/-
The expectation of the commutator of two currents does not depend on the cuts.
-/
import Canon.Lemmas.Quantum.HallConductance.EdgeUnitary
import Canon.Lemmas.Quantum.HallConductance.TorusCuts

/-!
# Independence of the cuts

The averaged current across the near boundary of a cut almost commutes in the ground state with
every charge: a charge near the boundary commutes with the far current, which differs from the near
one by the charge of the positive side, and a charge away from it commutes with the near current.
Moving a cut by one changes its near current by the averaged derivative of the charge of the sites
in between, which acts on the ground vector as that charge.  So the expectation of the commutator
of two near currents changes little when a cut moves.

* `LatticeDynamics.HallSystem.nearCurrent`: the averaged current across the near boundary.
* `LatticeDynamics.HallSystem.IsHallEstimate.norm_expectation_commutator_nearCurrent_le`: charges.
* `LatticeDynamics.HallSystem.IsHallEstimate.norm_expectation_nearCurrent_shift_le`: moving a cut.
* `LatticeDynamics.HallSystem.torusCurrentPair`: the expectation for two cuts of a torus.
* `LatticeDynamics.HallSystem.IsHallEstimate.norm_torusCurrentPair_sub_le`: all cuts of a torus.
-/

open Finset MeasureTheory
open scoped InnerProductSpace

namespace LatticeDynamics

/-- The averaged evolution of a difference. -/
theorem smearedEvolution_sub_eq {A : Type*} [CStarAlgebra A] {W : ℝ → ℝ} (hW : Integrable W) {H : A}
    (hH : IsSelfAdjoint H) (a b : A) :
    smearedEvolution W H (a - b) = smearedEvolution W H a - smearedEvolution W H b := by
  have h := smearedEvolution_sum (univ : Finset (Fin 2)) hW hH ![a - b, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

namespace HallSystem

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  (d : HallSystem V (E →L[ℂ] E) ι)

/-- The averaged evolution of the currents of the terms centred near the near boundary of a cut. -/
noncomputable def nearCurrent (W : ℝ → ℝ) (u : V → ℤ) : E →L[ℂ] E :=
  smearedEvolution W d.hamiltonian
    (∑ i ∈ univ.filter (fun i => d.anchor i ∈ nearCut u (3 * d.range)), d.cutCurrent u i)

variable {d} {W : ℝ → ℝ} {L ℓ : ℕ} {ψ : E} {e Δ B ε η : ℝ}
  (hd : d.IsHallEstimate W L ℓ ψ e Δ B ε η)

omit [FiniteDimensional ℂ E] in
/-- Averaged currents are self-adjoint. -/
theorem isSelfAdjoint_smearedEvolution_sum (s : Finset ι) (u : V → ℤ) :
    IsSelfAdjoint (smearedEvolution W d.hamiltonian (∑ i ∈ s, d.cutCurrent u i)) :=
  isSelfAdjoint_smearedEvolution W d.isSelfAdjoint_hamiltonian
    (isSelfAdjoint_sum s fun i _ => d.isSelfAdjoint_cutCurrent u i)

omit [FiniteDimensional ℂ E] in
/-- An expectation of a commutator only sees the orthogonal part of the first entry. -/
theorem expectation_commutator_eq_of_orthPart {φ : E} (hφ : ‖φ‖ = 1) {X Y Z : E →L[ℂ] E}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z)
    (h : orthPart φ (X φ) = orthPart φ (Y φ)) :
    expectation φ (X * Z - Z * X) = expectation φ (Y * Z - Z * Y) := by
  have h0 := norm_expectation_commutator_le hφ (hX.sub hY) hZ
  rw [sub_apply, orthPart_sub, h, sub_self, norm_zero, mul_zero, zero_mul, norm_le_zero_iff] at h0
  rw [← sub_eq_zero, ← h0]
  simp only [expectation, sub_apply, mul_apply_eq_comp, map_sub, inner_sub_right]
  ring

omit [FiniteDimensional ℂ E] in
/-- An expectation of a commutator is small when the first entry is near one commuting with the
second. -/
theorem norm_expectation_commutator_le_of_near {φ : E} (hφ : ‖φ‖ = 1) {X Y Z : E →L[ℂ] E}
    (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) (hZ : IsSelfAdjoint Z) (h : Commute Y Z) {δ b : ℝ}
    (hδ : ‖X - Y‖ ≤ δ) (hb : ‖Z‖ ≤ b) : ‖expectation φ (X * Z - Z * X)‖ ≤ 2 * δ * b := by
  have h0 : expectation φ (X * Z - Z * X) = expectation φ ((X - Y) * Z - Z * (X - Y)) := by
    congr 1
    rw [sub_mul, mul_sub, h.eq]
    abel
  rw [h0]
  refine (norm_expectation_commutator_le hφ (hX.sub hY) hZ).trans ?_
  gcongr
  · linarith [norm_nonneg (X - Y)]
  refine (norm_orthPart_le hφ _ 0).trans ?_
  rw [zero_smul, sub_zero]
  exact (((X - Y).le_opNorm φ).trans_eq (by rw [hφ, mul_one])).trans hδ

namespace IsHallEstimate

include hd

/-- **Near currents almost commute with charges in the ground state.** -/
theorem norm_expectation_commutator_nearCurrent_le {u : V → ℤ} (hu : IsCut d.G L u) (T : Finset V) :
    ‖expectation ψ (d.nearCurrent W u * d.chargeOn T - d.chargeOn T * d.nearCurrent W u)‖ ≤
      4 * ε * B := by
  have hR := hd.range_le
  have hL := hd.size
  have hl := hd.pos
  have hψ := hd.gapped.norm_eq_one
  set T₁ := T ∩ nearCut u (8 * ℓ)
  set T₂ := T \ nearCut u (8 * ℓ)
  set r := d.range + ℓ
  set N := nearCut u (3 * d.range)
  set F : E →L[ℂ] E := smearedEvolution W d.hamiltonian
    (∑ i ∈ univ.filter (fun i => d.anchor i ∈ univ \ N), d.cutCurrent u i)
  set P := d.chargeOn (posCut u)
  have hsplit : d.chargeOn T = d.chargeOn T₁ + d.chargeOn T₂ :=
    (sum_inter_add_sum_sdiff _ _ d.q).symm
  have hn := isSelfAdjoint_smearedEvolution_sum (W := W) (d := d)
    (univ.filter fun i => d.anchor i ∈ N) u
  have hf := isSelfAdjoint_smearedEvolution_sum (W := W) (d := d)
    (univ.filter fun i => d.anchor i ∈ univ \ N) u
  -- away from the boundary the local near current commutes with the charge
  have h₂ : ‖expectation ψ (d.nearCurrent W u * d.chargeOn T₂ - d.chargeOn T₂ *
      d.nearCurrent W u)‖ ≤ 2 * ε * B := by
    refine norm_expectation_commutator_le_of_near hψ hn (d.isSelfAdjoint_currentSum W r u N)
      (d.isSelfAdjoint_chargeOn T₂) ?_ (hd.current_approx u N) (hd.norm_chargeOn_le T₂)
    refine (d.commute_chargeOn_currentSum hd.integrable (Nat.le_add_right _ _) hu
      fun a ha _ => .inr (disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 ?_)).symm
    exact hu.ball_subset_nearCut ha (by omega) hx
  classical
  -- near the boundary the near current is a charge less the far current
  have h₁ : ‖expectation ψ (d.nearCurrent W u * d.chargeOn T₁ - d.chargeOn T₁ *
      d.nearCurrent W u)‖ ≤ 2 * ε * B := by
    have hsum : d.nearCurrent W u + F = smearedEvolution W d.hamiltonian
        (Complex.I • (d.hamiltonian * P - P * d.hamiltonian)) := by
      rw [← d.sum_cutCurrent u]
      simp only [nearCurrent, F,
        smearedEvolution_sum _ hd.integrable d.isSelfAdjoint_hamiltonian]
      rw [← sum_union (disjoint_filter.2 fun i _ h1 h2 => (Finset.mem_sdiff.1 h2).2 h1)]
      refine sum_congr ?_ fun _ _ => rfl
      ext i
      simp [N, le_or_gt]
    have horth : orthPart ψ ((d.nearCurrent W u + F) ψ) = orthPart ψ (P ψ) := by
      rw [hsum]
      exact hd.gapped.orthPart_smearedEvolution hd.gap_pos (half_le_self hd.gap_pos.le)
        hd.integrable hd.fourier P
    have h0 := expectation_commutator_eq_of_orthPart hψ (hn.add hf) (d.isSelfAdjoint_chargeOn _)
      (d.isSelfAdjoint_chargeOn T₁) horth
    rw [(d.commute_chargeOn_chargeOn (posCut u) T₁).eq, sub_self] at h0
    have hnF : expectation ψ (d.nearCurrent W u * d.chargeOn T₁ - d.chargeOn T₁ *
        d.nearCurrent W u) = -expectation ψ (F * d.chargeOn T₁ - d.chargeOn T₁ * F) := by
      have hz : expectation ψ (0 : E →L[ℂ] E) = 0 := by simp [expectation]
      rw [hz] at h0
      rw [eq_neg_iff_add_eq_zero, ← h0]
      simp only [expectation, sub_apply, add_apply, mul_apply_eq_comp, map_add, inner_sub_right,
        inner_add_right, nearCurrent, N, F]
      ring
    rw [hnF, norm_neg]
    refine norm_expectation_commutator_le_of_near hψ hf (d.isSelfAdjoint_currentSum W r u _)
      (d.isSelfAdjoint_chargeOn T₁) ?_ (hd.current_approx u _) (hd.norm_chargeOn_le T₁)
    refine (d.commute_chargeOn_currentSum hd.integrable (Nat.le_add_right _ _) hu
      fun a ha hb => .inr ?_).symm
    rcases mem_union.1 hb with hb | hb
    · exact absurd hb (Finset.mem_sdiff.1 ha).2
    · exact ((disjoint_nearCut_farCut (w := 8 * ℓ) (by omega)).symm.mono
        (hu.ball_subset_farCut (w' := 5 * ℓ) hb (by omega)) inter_subset_right)
  have hadd : expectation ψ (d.nearCurrent W u * d.chargeOn T - d.chargeOn T * d.nearCurrent W u) =
      expectation ψ (d.nearCurrent W u * d.chargeOn T₁ - d.chargeOn T₁ * d.nearCurrent W u) +
      expectation ψ (d.nearCurrent W u * d.chargeOn T₂ - d.chargeOn T₂ * d.nearCurrent W u) := by
    rw [hsplit]
    simp only [expectation, sub_apply, add_apply, mul_apply_eq_comp, map_add, inner_sub_right,
      inner_add_right]
    ring
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- Cuts whose near currents differ by the derivative of a charge give almost the same expectation
of the commutator with a near current. -/
theorem norm_expectation_nearCurrent_shift_le {u v v' : V → ℤ} (hu : IsCut d.G L u) (T : Finset V)
    (h : ∀ i, (if d.anchor i ∈ nearCut v (3 * d.range) then d.cutCurrent v i else 0) -
        (if d.anchor i ∈ nearCut v' (3 * d.range) then d.cutCurrent v' i else 0) =
      Complex.I • (d.h i * d.chargeOn T - d.chargeOn T * d.h i)) :
    ‖expectation ψ (d.nearCurrent W u * d.nearCurrent W v - d.nearCurrent W v * d.nearCurrent W u) -
      expectation ψ
        (d.nearCurrent W u * d.nearCurrent W v' - d.nearCurrent W v' * d.nearCurrent W u)‖ ≤
      4 * ε * B := by
  set Q := d.chargeOn T
  have hsum : d.nearCurrent W v - d.nearCurrent W v' = smearedEvolution W d.hamiltonian
      (Complex.I • (d.hamiltonian * Q - Q * d.hamiltonian)) := by
    have h1 : Complex.I • (d.hamiltonian * Q - Q * d.hamiltonian) =
        ∑ i, Complex.I • (d.h i * Q - Q * d.h i) := by
      rw [hamiltonian, ← smul_sum, sum_sub_distrib, sum_mul, mul_sum]
    rw [h1, ← sum_congr rfl fun i _ => h i, sum_sub_distrib, ← sum_filter, ← sum_filter,
      smearedEvolution_sub_eq hd.integrable d.isSelfAdjoint_hamiltonian]
    rfl
  have hsa : ∀ w : V → ℤ, IsSelfAdjoint (d.nearCurrent W w) := fun w =>
    isSelfAdjoint_smearedEvolution_sum _ w
  have horth : orthPart ψ ((d.nearCurrent W v - d.nearCurrent W v') ψ) = orthPart ψ (Q ψ) := by
    rw [hsum]
    exact hd.gapped.orthPart_smearedEvolution hd.gap_pos (half_le_self hd.gap_pos.le) hd.integrable
      hd.fourier Q
  have h0 := expectation_commutator_eq_of_orthPart hd.gapped.norm_eq_one ((hsa v).sub (hsa v'))
    (d.isSelfAdjoint_chargeOn T) (hsa u) horth
  refine le_trans (le_of_eq ?_) (hd.norm_expectation_commutator_nearCurrent_le hu T)
  congr 1
  simp only [expectation, sub_apply, mul_apply_eq_comp, map_sub, inner_sub_right] at h0 ⊢
  linear_combination -h0

end IsHallEstimate

section Torus

variable {N : ℕ} [NeZero N] {ι' : Type*} [Fintype ι']
  (t : HallSystem (Fin 2 → ZMod N) (E →L[ℂ] E) ι')

omit [Fintype ι'] [FiniteDimensional ℂ E] in
/-- The currents at the near boundaries of neighbouring cuts differ by the row between them. -/
theorem cutCurrent_torusCut_sub (hG : t.G = torusGeometry 2 N) (hN : 24 * t.range + 8 < N)
    (k : Fin 2) (c : ZMod N) (i : ι') :
    (if t.anchor i ∈ nearCut (torusCut k c) (3 * t.range) then t.cutCurrent (torusCut k c) i
      else 0) -
      (if t.anchor i ∈ nearCut (torusCut k (c + 1)) (3 * t.range) then
        t.cutCurrent (torusCut k (c + 1)) i else 0) =
      Complex.I • (t.h i * t.chargeOn (univ.filter fun x => x k = c) -
        t.chargeOn (univ.filter fun x => x k = c) * t.h i) := by
  set T : Finset (Fin 2 → ZMod N) := univ.filter fun x => x k = c
  obtain ⟨a, ha⟩ : ∃ a, torusCut k c (t.anchor i) = a := ⟨_, rfl⟩
  have hloc : ∀ U : Finset (Fin 2 → ZMod N), t.h i * t.chargeOn U - t.chargeOn U * t.h i =
      t.h i * t.chargeOn (U ∩ t.S i) - t.chargeOn (U ∩ t.S i) * t.h i := by
    intro U
    have hsplit : t.chargeOn U = t.chargeOn (U ∩ t.S i) + t.chargeOn (U \ t.S i) :=
      (sum_inter_add_sum_sdiff _ _ t.q).symm
    have hc : Commute (t.chargeOn (U \ t.S i)) (t.h i) :=
      t.commute_chargeOn (t.term_mem i) (.inr disjoint_sdiff)
    rw [hsplit, add_mul, mul_add, hc.eq, add_sub_add_right_eq_sub]
  have hd : ∀ x ∈ t.S i, ∃ δ : ℤ, δ.natAbs ≤ t.range ∧ x k = t.anchor i k + (δ : ZMod N) := by
    intro x hx
    refine ⟨(x k - t.anchor i k).valMinAbs, ?_, by simp⟩
    have h := (t.G.mem_ball _ _ _).1 (t.subset_ball i hx)
    rw [t.G.dist_comm, hG] at h
    exact ((torusDist_le_iff _ _ _).1 h) k
  have hstep : ∀ y : Fin 2 → ZMod N, 2 * (torusCut k c y).natAbs + 4 ≤ N →
      torusCut k (c + 1) y = torusCut k c y - 1 := fun y hy => by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
    simp only [torusCut, Int.cast_sub, Int.cast_one, ZMod.coe_valMinAbs]
    ring
  have hstep' : ∀ y : Fin 2 → ZMod N, 2 * (torusCut k (c + 1) y).natAbs + 4 ≤ N →
      torusCut k c y = torusCut k (c + 1) y + 1 := fun y hy => by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
    simp only [torusCut, Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs]
    ring
  have hpoint : ∀ x ∈ t.S i, a.natAbs ≤ 3 * t.range + 1 → ∃ δ : ℤ, δ.natAbs ≤ t.range ∧
      torusCut k c x = a + δ ∧ torusCut k (c + 1) x = a + δ - 1 ∧ (x ∈ T ↔ a + δ = 0) := by
    intro x hx hle
    obtain ⟨δ, hδ, hxk⟩ := hd x hx
    have h1 : torusCut k c x = a + δ := by
      rw [torusCut_add (w := 3 * t.range + 1) (δ := δ) (by omega) (by omega) hxk (by rwa [ha]), ha]
    have h2 : torusCut k (c + 1) x = a + δ - 1 := by rw [hstep x (by rw [h1]; omega), h1]
    refine ⟨δ, hδ, h1, h2, ?_⟩
    rw [← h1, torusCut, ZMod.valMinAbs_eq_zero, sub_eq_zero]
    simp [T]
  have hnear : t.anchor i ∈ nearCut (torusCut k c) (3 * t.range) ↔ a.natAbs ≤ 3 * t.range := by
    rw [mem_nearCut, ha]
  have hnear' : t.anchor i ∈ nearCut (torusCut k (c + 1)) (3 * t.range) ↔
      (a - 1).natAbs ≤ 3 * t.range := by
    rw [mem_nearCut]
    constructor
    · intro h
      have := hstep' (t.anchor i) (by omega)
      omega
    · intro h
      rw [hstep (t.anchor i) (by rw [ha]; omega), ha]
      exact h
  have hempty : ∀ U : Finset (Fin 2 → ZMod N), (∀ x ∈ t.S i, x ∉ U) →
      t.h i * t.chargeOn U - t.chargeOn U * t.h i = 0 := fun U hU => by
    rw [(t.commute_chargeOn (t.term_mem i) (.inr (disjoint_left.2 hU))).eq, sub_self]
  have hfull : ∀ U : Finset (Fin 2 → ZMod N), t.S i ⊆ U →
      t.h i * t.chargeOn U - t.chargeOn U * t.h i = 0 := fun U hU => by
    rw [(t.commute_chargeOn (t.term_mem i) (.inl hU)).eq, sub_self]
  by_cases h1 : a.natAbs ≤ 3 * t.range <;> by_cases h2 : (a - 1).natAbs ≤ 3 * t.range <;>
    simp only [hnear, hnear', h1, h2, if_true, if_false, cutCurrent, sub_zero, zero_sub]
  · rw [← smul_sub, hloc (posCut (torusCut k c)), hloc (posCut (torusCut k (c + 1))), hloc T]
    congr 1
    have hsum : t.chargeOn (posCut (torusCut k c) ∩ t.S i) =
        t.chargeOn (T ∩ t.S i) + t.chargeOn (posCut (torusCut k (c + 1)) ∩ t.S i) := by
      simp only [chargeOn]
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [mem_union, mem_inter, mem_posCut]
        by_cases hx : x ∈ t.S i
        · obtain ⟨δ, hδ, e1, e2, e3⟩ := hpoint x hx (by omega)
          simp only [hx, and_true, e1, e2, e3]
          omega
        · simp [hx]
      · rw [disjoint_left]
        intro x hx hx'
        simp only [mem_inter, mem_posCut] at hx hx'
        obtain ⟨δ, hδ, e1, e2, e3⟩ := hpoint x hx.2 (by omega)
        rw [e3] at hx
        rw [e2] at hx'
        omega
    rw [hsum]
    noncomm_ring
  · -- only the first cut: the term is on the negative side of it
    have hneg : t.range ≠ 0 → ∀ x ∈ t.S i, x ∉ T ∧ x ∉ posCut (torusCut k c) := fun hR x hx => by
      obtain ⟨δ, hδ, e1, e2, e3⟩ := hpoint x hx (by omega)
      rw [mem_posCut, e1, e3]
      omega
    by_cases hR : t.range = 0
    · have hone : ∀ U : Finset (Fin 2 → ZMod N),
          t.h i * t.chargeOn U - t.chargeOn U * t.h i = 0 := by
        intro U
        have hS : ∀ x ∈ t.S i, x = t.anchor i := fun x hx => by
          have h := (t.G.mem_ball _ _ _).1 (t.subset_ball i hx)
          rw [hR, t.G.dist_comm, hG] at h
          funext j
          have := (torusDist_le_iff _ _ _).1 h j
          exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 (Int.natAbs_eq_zero.1 (by omega)))
        by_cases hU : t.anchor i ∈ U
        · exact hfull U fun x hx => (hS x hx).symm ▸ hU
        · exact hempty U fun x hx => (hS x hx).symm ▸ hU
      simp [hone]
    · rw [hempty _ fun x hx => (hneg hR x hx).2, hempty T fun x hx => (hneg hR x hx).1]
  · -- only the second cut: the term is on the positive side of it
    have hpos : ∀ x ∈ t.S i, x ∈ posCut (torusCut k (c + 1)) ∧ x ∉ T := fun x hx => by
      obtain ⟨δ, hδ, e1, e2, e3⟩ := hpoint x hx (by omega)
      rw [mem_posCut, e2, e3]
      omega
    rw [hfull _ fun x hx => (hpos x hx).1, hempty T fun x hx => (hpos x hx).2]
    simp
  · have hout : ∀ x ∈ t.S i, x ∉ T := by
      intro x hx hxT
      obtain ⟨δ, hδ, hxk⟩ := hd x hx
      simp only [T, mem_filter, mem_univ, true_and] at hxT
      have : a = -δ := by
        rw [← ha]
        refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, by constructor <;> omega⟩
        rw [← hxT, hxk, Int.cast_neg]
        ring
      omega
    simp [hempty T hout]

/-- The expectation of the commutator of the near currents of two cuts of a torus. -/
noncomputable def torusCurrentPair (W : ℝ → ℝ) (ψ : E) (p : ZMod N × ZMod N) : ℂ :=
  expectation ψ (t.nearCurrent W (torusCut 0 p.1) * t.nearCurrent W (torusCut 1 p.2) -
    t.nearCurrent W (torusCut 1 p.2) * t.nearCurrent W (torusCut 0 p.1))

variable {t}

/-- **Independence of the cuts.**  The expectations of the commutators of near currents for all
pairs of cuts of a torus are near each other. -/
theorem IsHallEstimate.norm_torusCurrentPair_sub_le (hG : t.G = torusGeometry 2 N)
    (ht : t.IsHallEstimate W N ℓ ψ e Δ B ε η) (p q : ZMod N × ZMod N) :
    ‖t.torusCurrentPair W ψ p - t.torusCurrentPair W ψ q‖ ≤ 8 * N * ε * B := by
  have hN : 24 * t.range + 8 < N := by have := ht.range_le; have := ht.size; have := ht.pos; omega
  have hcut : ∀ k c, IsCut t.G N (torusCut k c) := fun k c => hG ▸ isCut_torusCut k c
  have hεB : 0 ≤ 4 * ε * B :=
    mul_nonneg (mul_nonneg (by norm_num) ht.eps_nonneg) (zero_le_one.trans ht.one_le)
  have hiter : ∀ f : ZMod N → ℂ, (∀ c, ‖f c - f (c + 1)‖ ≤ 4 * ε * B) →
      ∀ c c', ‖f c - f c'‖ ≤ N * (4 * ε * B) := by
    intro f hf c c'
    have hn : ∀ n : ℕ, ‖f c - f (c + n)‖ ≤ n * (4 * ε * B) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, ← add_assoc]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (f (c + (n : ℕ))) _).trans ?_
        push_cast
        linarith [hf (c + n)]
    have h := hn (c' - c).val
    rw [ZMod.natCast_val, ZMod.cast_id', id_eq, add_sub_cancel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ZMod.val_le _)) hεB)
  have hstep2 : ∀ a c, ‖t.torusCurrentPair W ψ (a, c) - t.torusCurrentPair W ψ (a, c + 1)‖ ≤
      4 * ε * B := fun a c =>
    ht.norm_expectation_nearCurrent_shift_le (hcut 0 a) _ (t.cutCurrent_torusCut_sub hG hN 1 c)
  have hstep1 : ∀ a c, ‖t.torusCurrentPair W ψ (a, c) - t.torusCurrentPair W ψ (a + 1, c)‖ ≤
      4 * ε * B := fun a c => by
    refine le_trans (le_of_eq ?_) (ht.norm_expectation_nearCurrent_shift_le (hcut 1 c) _
      (t.cutCurrent_torusCut_sub hG hN 0 a))
    rw [← norm_neg]
    congr 1
    simp only [torusCurrentPair, expectation, sub_apply, inner_sub_right]
    ring
  obtain ⟨a, c⟩ := p
  obtain ⟨a', c'⟩ := q
  refine (norm_sub_le_norm_sub_add_norm_sub _ (t.torusCurrentPair W ψ (a, c')) _).trans ?_
  have h1 := hiter (fun x => t.torusCurrentPair W ψ (a, x)) (hstep2 a) c c'
  have h2 := hiter (fun x => t.torusCurrentPair W ψ (x, c')) (fun x => hstep1 x c') a a'
  linarith

end Torus

end HallSystem

end LatticeDynamics
