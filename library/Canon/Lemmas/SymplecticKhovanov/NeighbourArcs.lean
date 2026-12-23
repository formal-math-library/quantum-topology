/-
The matching of neighbours, and the half turn of the first two points.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.HalfPlaneBraids

/-!
# The matching of neighbours

Segments join the first of increasing points to the second, the third to the fourth, and so on.
When the first two points turn about their midpoint, so does their segment, and the others rest.
So the half turn keeps the Lagrangian of this matching, up to a Hamiltonian isotopy.

## Main definitions and results

* `SymplecticKhovanov.neighbourArcs μ`: the segments.
* `SymplecticKhovanov.isMatchingLagrangian_reverse`: the first arc may be run backwards.
* `SymplecticKhovanov.areHamiltonianIsotopic_turn_neighbours`
-/

open EmbeddedKahler Function Set SeidelSmith FurtherTheory.SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The segments between the points `0` and `1`, `2` and `3`, and so on. -/
def neighbourArcs (μ : Fin (2 * n) → ℂ) (k : Fin n) (s : ℝ) : ℂ :=
  μ ⟨2 * k.val, by omega⟩ + s * (μ ⟨2 * k.val + 1, by omega⟩ - μ ⟨2 * k.val, by omega⟩)

/-- Their endpoints are the points. -/
theorem endpoints_neighbourArcs (μ : Fin (2 * n) → ℂ) : endpoints (neighbourArcs μ) = μ := by
  funext j
  obtain h | h := Nat.mod_two_eq_zero_or_one j.val
  · have e : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp; omega)
    simp [endpoints, neighbourArcs, h, e]
  · have e : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin (2 * n)) = j := Fin.ext (by simp; omega)
    simp [endpoints, neighbourArcs, h, e]

/-- They are run with constant speed. -/
theorem neighbourArcs_eq (μ : Fin (2 * n) → ℂ) (k : Fin n) (s : ℝ) : neighbourArcs μ k s =
    neighbourArcs μ k (1 / 2) +
      (s - 1 / 2) * (μ ⟨2 * k.val + 1, by omega⟩ - μ ⟨2 * k.val, by omega⟩) := by
  simp only [neighbourArcs]
  push_cast
  ring

/-- Segments over disjoint intervals of the real line are a crossingless matching. -/
theorem isCrossinglessMatching_neighbourArcs {μ : Fin (2 * n) → ℂ} (hμ : Injective μ)
    {t : Fin (2 * n) → ℝ} (ht : StrictMono t) (h : ∀ (k : Fin n) (j : Fin (2 * n)), j.val / 2 = k →
      (μ j).re ∈ Icc (t ⟨2 * k.val, by omega⟩) (t ⟨2 * k.val + 1, by omega⟩)) :
    IsCrossinglessMatching (neighbourArcs μ) := by
  have hre : ∀ k : Fin n, ∀ s ∈ Icc (0 : ℝ) 1, (neighbourArcs μ k s).re ∈
      Icc (t ⟨2 * k.val, by omega⟩) (t ⟨2 * k.val + 1, by omega⟩) := fun k s hs => by
    have h1 := (convex_Icc (t ⟨2 * k.val, by omega⟩) (t ⟨2 * k.val + 1, by omega⟩)).add_smul_sub_mem
      (h k ⟨2 * k.val, by omega⟩ (by simp)) (h k ⟨2 * k.val + 1, by omega⟩ (by simp; omega)) hs
    simpa [neighbourArcs] using h1
  have hlt : ∀ k l : Fin n, k < l →
      Disjoint (neighbourArcs μ k '' Icc 0 1) (neighbourArcs μ l '' Icc 0 1) := fun k l hkl => by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h1⟩
    have h2 := (hre l y hy).1
    rw [h1] at h2
    exact (h2.trans (hre k x hx).2).not_gt (ht (Fin.lt_def.2 (by
      simp only; have := Fin.lt_def.1 hkl; omega)))
  refine ⟨fun k => ?_, fun k l hkl => hkl.lt_or_gt.elim (hlt k l) fun h => (hlt l k h).symm⟩
  have hv : μ ⟨2 * k.val + 1, by omega⟩ - μ ⟨2 * k.val, by omega⟩ ≠ 0 :=
    sub_ne_zero.2 (hμ.ne (by simp))
  refine ⟨contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const), fun x _ y _ h => ?_,
    fun s _ => ?_, _, .of_forall (neighbourArcs_eq μ k)⟩
  · exact Complex.ofReal_injective (mul_right_cancel₀ hv (add_left_cancel h))
  · have h1 : HasDerivAt (neighbourArcs μ k) _ s :=
      (Complex.ofRealCLM.hasDerivAt.mul_const _).const_add _
    rw [h1.deriv]
    simpa using hv

section Reverse

/-- The first two points exchanged. -/
theorem consPair_comp_swap (a b : ℂ) (ν : Fin (2 * n) → ℂ) :
    FurtherProofs.SeidelSmith.consPair a b ν ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ =
      FurtherProofs.SeidelSmith.consPair b a ν := by
  funext k
  obtain ⟨_ | _ | k, hk⟩ := k
  · exact congrArg (FurtherProofs.SeidelSmith.consPair a b ν) (Equiv.swap_apply_left _ _)
  · exact congrArg (FurtherProofs.SeidelSmith.consPair a b ν) (Equiv.swap_apply_right _ _)
  · exact congrArg (FurtherProofs.SeidelSmith.consPair a b ν) (Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne k.succ.succ_ne_zero) (Fin.ne_of_val_ne k.succ_succ_ne_one))

variable {δ δ' : Fin (n + 1) → ℝ → ℂ} {L : Set (Slice (n + 1))}

/-- An arc of a crossingless matching may be run backwards. -/
theorem isCrossinglessMatching_reverse (h0 : δ' 0 = fun s => δ 0 (1 - s))
    (h1 : ∀ k : Fin n, δ' k.succ = δ k.succ) (h : IsCrossinglessMatching δ) :
    IsCrossinglessMatching δ' := by
  have hI : (fun s : ℝ => 1 - s) '' Icc 0 1 = Icc 0 1 := by simp
  have hi : ∀ k, δ' k '' Icc 0 1 = δ k '' Icc 0 1 := Fin.cases
    (by rw [h0, ← image_image (δ 0) fun s => 1 - s, hI]) fun k => by rw [h1]
  refine ⟨Fin.cases ?_ fun k => h1 k ▸ h.1 k.succ, fun k l hkl => by
    simpa only [hi] using h.2 hkl⟩
  obtain ⟨hc, hj, hd, v, hv⟩ := h.1 0
  rw [h0]
  refine ⟨hc.comp (by fun_prop), hj.comp (sub_right_injective.injOn) fun s hs =>
    hI ▸ mem_image_of_mem _ hs, fun s hs => ?_, -v, ?_⟩
  · rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (hd _ (hI ▸ mem_image_of_mem _ hs))
  · have ht : Filter.Tendsto (fun s : ℝ => 1 - s) (nhds (1 / 2)) (nhds (1 / 2)) := by
      have := (continuous_const.sub continuous_id : Continuous fun s : ℝ => 1 - s).tendsto (1 / 2)
      norm_num at this ⊢
      exact this
    filter_upwards [ht.eventually hv] with s hs
    rw [hs]
    norm_num
    ring

/-- **The first arc may be run backwards**: the Lagrangians stay the same. -/
theorem isMatchingLagrangian_reverse (h0 : δ' 0 = fun s => δ 0 (1 - s))
    (h1 : ∀ k : Fin n, δ' k.succ = δ k.succ) (hL : IsMatchingLagrangian (n + 1) δ L) :
    IsMatchingLagrangian (n + 1) δ' L := by
  have e1 : (fun k : Fin n => δ' k.succ) = fun k => δ k.succ := funext h1
  have e2 : lociPath δ' = lociPath δ := funext fun s => by
    simp only [lociPath, e1, h0]
    norm_num
  have e3 : ∀ s, fibre (n + 1) (collision δ' s) = fibre (n + 1) (collision δ s) := fun s => by
    have h2 : collision δ' s = collision δ s ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [collision_eq δ s, consPair_comp_swap, collision_eq, e1]
      simp only [h0, sub_sub_cancel]
    rw [h2, fibre_comp_perm]
  obtain ⟨h, L', c, σ, U, s₀, V, c', σ', U', hL', hU, hc, hs, hV, hU', hc', rfl⟩ := hL
  refine ⟨isCrossinglessMatching_reverse h0 h1 h, L', c, σ, U, s₀, V, c', σ', U', ?_, ?_, hc, hs,
    ?_, ?_, hc', rfl⟩
  · rwa [e1]
  · rwa [e2]
  · simpa only [e3] using hV
  · simpa only [e3] using hU'

end Reverse

section Turn

variable {t : Fin (2 * (n + 1)) → ℝ} (ht : StrictMono t) {b : Bool}
include ht

/-- The segments during the half turn of the first two points. -/
theorem isMatchingFamily_turn : IsMatchingFamily 1 fun r =>
    neighbourArcs (turn t ⟨0, by omega⟩ ⟨1, by omega⟩ b r) := by
  have hc : ∀ j, ContDiff ℝ ∞ fun r => turn t ⟨0, by omega⟩ ⟨1, by omega⟩ b r j :=
    contDiff_pi.1 contDiff_turn
  refine ⟨fun k => ?_, fun r hr => isCrossinglessMatching_neighbourArcs
    (injective_of_mem_crossingTuples (turn_mem ht rfl hr)) ht fun k j hj => ?_, one_pos,
    fun r hr k => ⟨_, fun s _ => neighbourArcs_eq _ k s⟩⟩
  · exact ((hc _).comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (((hc _).comp contDiff_fst).sub ((hc _).comp contDiff_fst)))
  obtain h | h := Nat.eq_zero_or_pos k.val
  · have := re_turn_mem (b := b) (s := r) (ht (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩)
      Nat.zero_lt_one) (k := j) (by simp only [Fin.ext_iff]; omega)
    simpa only [h, mul_zero, zero_add, mem_Icc] using this
  · rw [turn_of_ne (by simp only [ne_eq, Fin.ext_iff]; omega)
      (by simp only [ne_eq, Fin.ext_iff]; omega), Complex.ofReal_re]
    exact ⟨ht.monotone (Fin.le_def.2 (by simp only; omega)),
      ht.monotone (Fin.le_def.2 (by simp only; omega))⟩

/-- **The half turn of the first two points** keeps the Lagrangian of the matching of neighbours, up
to a Hamiltonian isotopy. -/
theorem areHamiltonianIsotopic_turn_neighbours {L : Set (Slice (n + 1))}
    (hL : IsMatchingLagrangian (n + 1) (neighbourArcs fun k => (t k : ℂ)) L) {c τ : ℝ}
    {U : Slice (n + 1) → ℝ → Slice (n + 1)} (hU : IsRescaledTransport
      (fun s => fibre (n + 1) (turn t ⟨0, by omega⟩ ⟨1, by omega⟩ b s)) c τ U)
    (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) :
    AreHamiltonianIsotopic (fibre (n + 1) fun k => (t k : ℂ)) L
      ((fun y => U y (1 + τ)) '' L) := by
  have h01 : (⟨1, by omega⟩ : Fin (2 * (n + 1))) ≠ ⟨0, by omega⟩ := by simp
  have h := (isMatchingFamily_turn (b := b) ht).areHamiltonianIsotopic_transport n.succ_pos
    (L' := L) (by rwa [turn_zero h01]) (by simpa only [endpoints_neighbourArcs] using hU) hc
    (isMatchingLagrangian_reverse (funext fun s => ?_) (fun k => funext fun s => ?_) hL)
  · rw [endpoints_neighbourArcs, turn_one h01] at h
    rw [← fibre_comp_perm _ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)]
    exact h.symm
  · have e0 : Equiv.swap (⟨0, by omega⟩ : Fin (2 * (n + 1))) ⟨1, by omega⟩
      ⟨2 * (0 : Fin (n + 1)).val, by simp⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_left _ _
    have e1 : Equiv.swap (⟨0, by omega⟩ : Fin (2 * (n + 1))) ⟨1, by omega⟩
      ⟨2 * (0 : Fin (n + 1)).val + 1, by simp; omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
    simp only [neighbourArcs, turn_one h01, e0, e1]
    change (t ⟨1, by omega⟩ : ℂ) + s * (t ⟨0, by omega⟩ - t ⟨1, by omega⟩) =
      t ⟨0, by omega⟩ + (1 - s : ℝ) * (t ⟨1, by omega⟩ - t ⟨0, by omega⟩)
    push_cast
    ring
  · rw [turn_one h01]
    simp only [neighbourArcs]
    rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;>
      simp only [ne_eq, Fin.ext_iff, Fin.val_succ] <;> omega

end Turn

end SymplecticKhovanov
