/-
The matrix of a braid word as a sum over the states of the ends of its closed diagram.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.EdgeLevels
import Canon.YangBaxter.BraidWord
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over levels and sums over ends

An entry of the matrix of a word is a sum over sequences of labellings of the levels which change
only at the slots of the letters between them. If every slot has a crossing, such sequences with a
condition between the first and the last level are the same as states of the ends with that
condition along the edges that pass the level `0` and equality along the others.

## Main results

* `QuantumHyperbolic.BraidComplex.sum_wordMatrix`: the closed contraction of the matrix of a word.
-/

noncomputable section

open Finset
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

/-- An entry of a product of matrices is a sum over the sequences of indices. -/
theorem prod_ofFn_apply {k X : Type*} [CommSemiring k] [Fintype X] [DecidableEq X] :
    ∀ {L : ℕ} (M : Fin L → Matrix X X k) (b a : X), (List.ofFn M).prod b a =
      ∑ ψ : Fin (L + 1) → X, if ψ 0 = b ∧ ψ (Fin.last L) = a then
        ∏ c : Fin L, M c (ψ c.castSucc) (ψ c.succ) else 0
  | 0, M, b, a => by
    rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply,
      ← Equiv.sum_comp (Equiv.funUnique (Fin 1) X).symm]
    simp [Equiv.funUnique, Fin.last, eq_comm, ite_and]
  | L + 1, M, b, a => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (L + 2) => X), Fintype.sum_prod_type]
    simp only [prod_ofFn_apply (fun i => M i.succ), Fin.consEquiv_apply, Fin.cons_zero,
      ← Fin.succ_last, Fin.cons_succ, Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc,
      mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun ψ _ => ?_
    simp [ite_and, eq_comm]

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Labellings of the levels that change only at the letters between them. -/
def IsVertical {X : Type*} (w : List (Fin (n - 1) × Bool))
    (ψ : Fin (w.length + 1) → Fin n → X) : Prop :=
  ∀ c : Fin w.length, ∀ j : Fin n, j.val ≠ gen w c → j.val ≠ gen w c + 1 →
    ψ c.castSucc j = ψ c.succ j

/-- A slot without a crossing between two levels keeps its label. -/
theorem IsVertical.eq_of_forall_ne {X : Type*} {ψ : Fin (w.length + 1) → Fin n → X}
    (hψ : IsVertical w ψ) (j : Fin n) {t t' : Fin (w.length + 1)} (htt : t ≤ t')
    (h : ∀ e : End w, slot w e = j.val → t.val ≤ e.1.val → t'.val ≤ e.1.val) :
    ψ t j = ψ t' j := by
  obtain ⟨t', ht'⟩ := t'
  induction t' with
  | zero => rw [show t = ⟨0, ht'⟩ from le_antisymm htt (Fin.le_def.2 (Nat.zero_le _))]
  | succ m ih =>
    rcases (Fin.le_def.1 htt).eq_or_lt with he | hlt
    · rw [show t = ⟨m + 1, ht'⟩ from Fin.ext he]
    · rw [ih (by omega) (Fin.le_def.2 (Nat.lt_succ_iff.1 hlt))
        fun e he hte => (Nat.le_succ m).trans (h e he hte)]
      refine hψ ⟨m, by omega⟩ j (fun e => ?_) fun e => ?_
      · have := h (⟨m, by omega⟩, false, false) (by simp [slot, e]) (Nat.lt_succ_iff.1 hlt)
        simp at this
      · have := h (⟨m, by omega⟩, false, true) (by simp [slot, e]) (Nat.lt_succ_iff.1 hlt)
        simp at this

/-- The states of the ends read off from the labellings of the levels. -/
def endStates {X : Type*} (ψ : Fin (w.length + 1) → Fin n → X) (h : End w) : X :=
  ψ (if h.2.1 then h.1.succ else h.1.castSucc) ⟨slot w h, slot_lt h⟩

variable {X : Type*} {σ : X ≃ X}

/-- The conditions along the edges that the states of the ends satisfy. -/
theorem endStates_edge {ψ : Fin (w.length + 1) → Fin n → X} (hψ : IsVertical w ψ)
    (hσ : ∀ j : Fin n, j.val ≠ 0 → ψ (Fin.last _) j = σ (ψ 0 j)) (e : Edge w)
    (he : isCut w e = false) :
    endStates ψ (source w e) =
      if wraps w e then σ (endStates ψ (target w e)) else endStates ψ (target w e) := by
  have hj : (⟨slot w (target w e), slot_lt _⟩ : Fin n) = ⟨slot w (source w e), slot_lt _⟩ :=
    Fin.ext (slot_target w e)
  rw [show endStates ψ (source w e) = ψ e.1.succ ⟨slot w (source w e), slot_lt _⟩ from rfl,
    show endStates ψ (target w e) = ψ (target w e).1.castSucc ⟨slot w (source w e), slot_lt _⟩ from
      congrArg (ψ (target w e).1.castSucc) hj]
  cases hw : wraps w e <;> simp only [Bool.false_eq_true, if_false, if_true]
  · have := lt_target_of_not_wraps hw
    refine hψ.eq_of_forall_ne _ (Fin.le_def.2 (by simp; omega)) fun h hs hle => ?_
    have := offset_le_sub (e := e) hs (by simpa [source] using hle)
    have := target_val e
    simp [hw] at this
    simp at hle ⊢
    omega
  · rw [hψ.eq_of_forall_ne ⟨_, slot_lt (source w e)⟩ (Fin.le_last _) fun h hs hle => ?_,
      ← hψ.eq_of_forall_ne ⟨_, slot_lt (source w e)⟩ (t := 0) (t' := (target w e).1.castSucc)
        (Fin.le_def.2 (Nat.zero_le _)) fun h hs _ => by
          simpa using target_le_of_wraps hw hs]
    · refine hσ _ fun h0 => ?_
      simp [isCut, hw] at he
      exact he h0
    · exact absurd (wraps_iff.1 hw h hs) (by simp at hle; omega)

/-- The states of the ends determine the labellings. -/
theorem endStates_injective (hall : ∀ s < n, ∃ h : End w, slot w h = s)
    {ψ ψ' : Fin (w.length + 1) → Fin n → X} (hψ : IsVertical w ψ) (hψ' : IsVertical w ψ')
    (h : endStates ψ = endStates ψ') : ψ = ψ' := by
  funext t j
  by_cases hex : ∃ e : End w, slot w e = j.val ∧ t.val ≤ e.1.val
  · obtain ⟨e, he, hmin⟩ := exists_min_image
      (univ.filter fun e : End w => slot w e = j.val ∧ t.val ≤ e.1.val) (fun e => e.1.val)
      ⟨hex.choose, by simpa using hex.choose_spec⟩
    simp only [mem_filter, mem_univ, true_and] at he hmin
    have key : ∀ φ : Fin (w.length + 1) → Fin n → X, IsVertical w φ →
        φ t j = endStates φ (e.1, false, e.2.2) := fun φ hφ => by
      rw [hφ.eq_of_forall_ne j (t' := e.1.castSucc) (Fin.le_def.2 he.2)
        fun e' he' hle => hmin e' ⟨he', hle⟩]
      exact congrArg (φ e.1.castSucc) (Fin.ext he.1.symm)
    rw [key ψ hψ, key ψ' hψ', h]
  · obtain ⟨e, he, hmax⟩ := exists_max_image
      (univ.filter fun e : End w => slot w e = j.val) (fun e => e.1.val)
      ⟨(hall j.val j.isLt).choose, by simpa using (hall j.val j.isLt).choose_spec⟩
    simp only [mem_filter, mem_univ, true_and] at he hmax
    have hlt : e.1.val < t.val := not_le.1 fun hle => hex ⟨e, he, hle⟩
    have key : ∀ φ : Fin (w.length + 1) → Fin n → X, IsVertical w φ →
        φ t j = endStates φ (e.1, true, e.2.2) := fun φ hφ => by
      rw [← hφ.eq_of_forall_ne j (t := e.1.succ) (Fin.le_def.2 (by simpa using hlt))
        fun e' he' hle => absurd (hmax e' he') (by simp at hle; omega)]
      exact congrArg (φ e.1.succ) (Fin.ext he.symm)
    rw [key ψ hψ, key ψ' hψ', h]

/-- States with the conditions along the edges come from labellings of the levels. -/
theorem exists_endStates_eq (hall : ∀ s < n, ∃ h : End w, slot w h = s) {y : End w → X}
    (hy : ∀ e : Edge w, isCut w e = false →
      y (source w e) = if wraps w e then σ (y (target w e)) else y (target w e)) :
    ∃ ψ, IsVertical w ψ ∧ (∀ j : Fin n, j.val ≠ 0 → ψ (Fin.last _) j = σ (ψ 0 j)) ∧
      endStates ψ = y := by
  have hex : ∀ (t : Fin (w.length + 1)) (j : Fin n), ∃ v : X,
      (∀ h : End w, slot w h = j.val → h.2.1 = false → t.val ≤ h.1.val →
        (∀ h' : End w, slot w h' = j.val → t.val ≤ h'.1.val → h.1.val ≤ h'.1.val) → y h = v) ∧
      (∀ h : End w, slot w h = j.val → h.2.1 = true → h.1.val < t.val →
        (∀ h' : End w, slot w h' = j.val → h'.1.val < t.val → h'.1.val ≤ h.1.val) → y h = v) := by
    intro t j
    have huniq : ∀ b, ∀ h h' : End w, slot w h = j.val → slot w h' = j.val → h.2.1 = b →
        h'.2.1 = b → h.1.val = h'.1.val → h = h' := fun b h h' hs hs' hb hb' he =>
      end_ext w (Fin.ext he) (hb.trans hb'.symm) (hs.trans hs'.symm)
    by_cases hout : ∃ h : End w, slot w h = j.val ∧ h.1.val < t.val
    · obtain ⟨g, hg, hmax⟩ := exists_max_image
        (univ.filter fun h : End w => slot w h = j.val ∧ h.1.val < t.val) (fun h => h.1.val)
        ⟨hout.choose, by simpa using hout.choose_spec⟩
      simp only [mem_filter, mem_univ, true_and] at hg hmax
      set e : Edge w := (g.1, g.2.2)
      refine ⟨y (source w e), fun h hs hb hle hmin => ?_, fun h hs hb hlt hm => ?_⟩
      · have hse : slot w h = slot w (source w e) := hs.trans hg.1.symm
        have h1 := offset_le_sub hse (show e.1.val < h.1.val by simp [e]; omega)
        have hw : wraps w e = false := by
          have := h.1.isLt
          simp only [wraps, decide_eq_false_iff_not]
          omega
        have h2 := target_val e
        simp only [hw, Bool.false_eq_true, if_false, add_zero] at h2
        have hst : slot w (target w e) = j.val := (slot_target w e).trans hg.1
        have h3 : t.val ≤ (target w e).1.val := not_lt.1 fun hlt => by
          have h5 := hmax _ ⟨hst, hlt⟩
          have h6 : g.1.val < (target w e).1.val := lt_target_of_not_wraps hw
          omega
        have h4 := hmin _ hst h3
        rw [huniq false h (target w e) hs hst hb rfl (by omega),
          hy e (by simp [isCut, hw]), hw]
        simp
      · exact congrArg y (huniq true h _ hs hg.1 hb rfl
          (le_antisymm (hmax h ⟨hs, hlt⟩) (hm g hg.1 hg.2)))
    · obtain ⟨g, hg, hmin⟩ := exists_min_image
        (univ.filter fun h : End w => slot w h = j.val) (fun h => h.1.val)
        ⟨(hall j.val j.isLt).choose, by simpa using (hall j.val j.isLt).choose_spec⟩
      simp only [mem_filter, mem_univ, true_and] at hg hmin
      refine ⟨y (g.1, false, g.2.2), fun h hs hb hle hm => ?_,
        fun h hs hb hlt _ => absurd ⟨h, hs, hlt⟩ hout⟩
      exact congrArg y (huniq false h _ hs hg hb rfl (le_antisymm
        (hm g hg (not_lt.1 fun hlt => hout ⟨g, hg, hlt⟩)) (hmin h hs)))
  choose ψ h₁ h₂ using hex
  refine ⟨ψ, fun c j hj hj' => ?_, fun j hj => ?_, funext fun h => ?_⟩
  · have hne : ∀ h : End w, slot w h = j.val → h.1.val ≠ c.val := fun h hs e => by
      have hc : gen w h.1 = gen w c := by rw [Fin.ext e]
      have : h.2.2.toNat ≤ 1 := by cases h.2.2 <;> simp
      simp only [slot, hc] at hs
      omega
    by_cases hex : ∃ h : End w, slot w h = j.val ∧ c.val ≤ h.1.val
    · obtain ⟨g, hg, hmin⟩ := exists_min_image
        (univ.filter fun h : End w => slot w h = j.val ∧ c.val ≤ h.1.val) (fun h => h.1.val)
        ⟨hex.choose, by simpa using hex.choose_spec⟩
      simp only [mem_filter, mem_univ, true_and] at hg hmin
      have := hne g hg.1
      rw [← h₁ c.castSucc j (g.1, false, g.2.2) hg.1 rfl hg.2 fun h' hs hle => hmin h' ⟨hs, hle⟩,
        ← h₁ c.succ j (g.1, false, g.2.2) hg.1 rfl (by simp; omega)
          fun h' hs hle => hmin h' ⟨hs, by simp at hle; omega⟩]
    · obtain ⟨g, hg, hmax⟩ := exists_max_image
        (univ.filter fun h : End w => slot w h = j.val) (fun h => h.1.val)
        ⟨(hall j.val j.isLt).choose, by simpa using (hall j.val j.isLt).choose_spec⟩
      simp only [mem_filter, mem_univ, true_and] at hg hmax
      have hlt : g.1.val < c.val := not_le.1 fun hle => hex ⟨g, hg, hle⟩
      rw [← h₂ c.castSucc j (g.1, true, g.2.2) hg rfl hlt fun h' hs _ => hmax h' hs,
        ← h₂ c.succ j (g.1, true, g.2.2) hg rfl (by simp; omega) fun h' hs _ => hmax h' hs]
  · obtain ⟨g, hg, hmax⟩ := exists_max_image
      (univ.filter fun h : End w => slot w h = j.val) (fun h => h.1.val)
      ⟨(hall j.val j.isLt).choose, by simpa using (hall j.val j.isLt).choose_spec⟩
    simp only [mem_filter, mem_univ, true_and] at hg hmax
    set e : Edge w := (g.1, g.2.2)
    have hw : wraps w e = true := wraps_iff.2 fun h hs => hmax h (hs.trans hg)
    rw [← h₂ (Fin.last _) j (source w e) hg rfl e.1.isLt fun h' hs _ => hmax h' hs,
      ← h₁ 0 j (target w e) ((slot_target w e).trans hg) rfl (Nat.zero_le _)
        fun h' hs _ => target_le_of_wraps hw (hs.trans hg.symm),
      hy e (by simp only [isCut, hw, Bool.true_and, beq_eq_false_iff_ne]; exact hg ▸ hj), hw]
    rfl
  · obtain ⟨c, o, i⟩ := h
    cases o <;> simp only [endStates, Bool.false_eq_true, if_false, if_true]
    · exact (h₁ c.castSucc _ (c, false, i) rfl rfl le_rfl fun h' _ hle => hle).symm
    · exact (h₂ c.succ _ (c, true, i) rfl rfl (by simp)
        fun h' _ hlt => by simp at hlt ⊢; omega).symm

/-- **The closed contraction of the matrix of a word.** The sum of the entries of the matrix whose
indices agree up to `σ` off the slot `0`, weighted by `F` of those in the slot `0`, is a sum over
the states of the ends that agree along the edges, up to `σ` past the level `0`, weighted by `F`
of the ends of the cut edge. -/
theorem sum_wordMatrix {k : Type*} [CommSemiring k] {N : ℕ}
    (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k) (σ : Fin N ≃ Fin N)
    (F : Fin N → Fin N → k) (hall : ∀ s < n, ∃ h : End w, slot w h = s) (hn : 0 < n)
    {e₀ : Edge w} (he₀ : isCut w e₀ = true) :
    (∑ b : Fin n → Fin N, ∑ a : Fin n → Fin N,
      if ∀ j : Fin n, j.val ≠ 0 → a j = σ (b j) then
        F (b ⟨0, hn⟩) (a ⟨0, hn⟩) * YangBaxter.wordMatrix R R' n w b a else 0) =
      ∑ y : End w → Fin N,
        if ∀ e : Edge w, isCut w e = false →
          y (source w e) = if wraps w e then σ (y (target w e)) else y (target w e) then
          F (y (target w e₀)) (y (source w e₀)) * ∏ c : Fin w.length,
            (bif sgn w c then R else R') (y (c, false, false), y (c, false, true))
              (y (c, true, false), y (c, true, true))
        else 0 := by
  set M := fun c : Fin w.length => YangBaxter.letterMatrix R R' n (w.get c)
  have hW : YangBaxter.wordMatrix R R' n w = (List.ofFn M).prod := by
    rw [YangBaxter.wordMatrix]
    conv_lhs => rw [← List.ofFn_get w, List.map_ofFn]
    rfl
  calc _ = ∑ ψ : Fin (w.length + 1) → Fin n → Fin N,
        if ∀ j : Fin n, j.val ≠ 0 → ψ (Fin.last _) j = σ (ψ 0 j) then
          F (ψ 0 ⟨0, hn⟩) (ψ (Fin.last _) ⟨0, hn⟩) *
            ∏ c : Fin w.length, M c (ψ c.castSucc) (ψ c.succ) else 0 := by
        have key : ∀ G : (Fin n → Fin N) → (Fin n → Fin N) → k,
            ∑ b, ∑ a, G b a * (List.ofFn M).prod b a =
              ∑ ψ : Fin (w.length + 1) → Fin n → Fin N,
                G (ψ 0) (ψ (Fin.last _)) * ∏ c, M c (ψ c.castSucc) (ψ c.succ) := fun G => by
          calc _ = ∑ b, ∑ a, ∑ ψ : Fin (w.length + 1) → Fin n → Fin N, G b a *
                if ψ 0 = b ∧ ψ (Fin.last _) = a then ∏ c, M c (ψ c.castSucc) (ψ c.succ) else 0 := by
                refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
                rw [prod_ofFn_apply, mul_sum]
            _ = _ := ?_
          rw [sum_comm_cycle]
          simp [ite_and]
        have h := key fun b a => if ∀ j : Fin n, j.val ≠ 0 → a j = σ (b j) then
          F (b ⟨0, hn⟩) (a ⟨0, hn⟩) else 0
        simp only [ite_mul, zero_mul] at h
        rw [hW, h]
    _ = ∑ ψ ∈ univ.filter fun ψ : Fin (w.length + 1) → Fin n → Fin N =>
          IsVertical w ψ ∧ ∀ j : Fin n, j.val ≠ 0 → ψ (Fin.last _) j = σ (ψ 0 j),
        F (endStates ψ (target w e₀)) (endStates ψ (source w e₀)) * ∏ c : Fin w.length,
          (bif sgn w c then R else R') (endStates ψ (c, false, false), endStates ψ (c, false, true))
            (endStates ψ (c, true, false), endStates ψ (c, true, true)) := by
        rw [sum_filter]
        refine sum_congr rfl fun ψ _ => ?_
        by_cases hb : ∀ j : Fin n, j.val ≠ 0 → ψ (Fin.last _) j = σ (ψ 0 j)
        swap
        · rw [if_neg hb, if_neg fun h => hb h.2]
        rw [if_pos hb]
        simp only [M, YangBaxter.letterMatrix, prod_ite_zero, mul_ite, mul_zero]
        refine ite_congr (propext ⟨fun h => ⟨fun c j h1 h2 => h c (mem_univ c) j h1 h2, hb⟩,
          fun h c _ j h1 h2 => h.1 c j h1 h2⟩) (fun h => ?_) fun _ => rfl
        have hw := (Bool.and_eq_true _ _ ▸ he₀ : wraps w e₀ = true ∧ _)
        have hs0 : slot w (source w e₀) = 0 := by simpa using hw.2
        have hsrc : endStates ψ (source w e₀) = ψ (Fin.last _) ⟨0, hn⟩ := by
          refine (h.1.eq_of_forall_ne _ (Fin.le_last _) fun g hg hle => ?_).trans
            (congrArg (ψ _) (Fin.ext hs0))
          have := wraps_iff.1 hw.1 g hg
          simp [source] at hle
          omega
        have htgt : endStates ψ (target w e₀) = ψ 0 ⟨0, hn⟩ := by
          refine (h.1.eq_of_forall_ne _ (Fin.le_def.2 (Nat.zero_le _)) fun g hg _ => ?_).symm.trans
            (congrArg (ψ 0) (Fin.ext ((slot_target w e₀).trans hs0)))
          simpa using target_le_of_wraps hw.1 (hg.trans (slot_target w e₀))
        rw [hsrc, htgt]
        rfl
    _ = _ := by
        rw [← sum_filter]
        refine sum_bij (fun ψ _ => endStates ψ) (fun ψ hψ => ?_) (fun ψ hψ ψ' hψ' h => ?_)
          (fun y hy => ?_) fun ψ _ => rfl
        · simp only [mem_filter, mem_univ, true_and] at hψ ⊢
          exact endStates_edge hψ.1 hψ.2
        · exact endStates_injective hall (mem_filter.1 hψ).2.1 (mem_filter.1 hψ').2.1 h
        · obtain ⟨ψ, h1, h2, h3⟩ := exists_endStates_eq hall (mem_filter.1 hy).2
          exact ⟨ψ, mem_filter.2 ⟨mem_univ _, h1, h2⟩, h3⟩

end QuantumHyperbolic.BraidComplex

end
