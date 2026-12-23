/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.LinkPoly.PeriodicWinding

/-!
# The circles of the lifted states of a cyclic covering of any order

Let sheets in `ZMod q` number the lifts of the darts of a cyclic covering of order `q`, changed
along an arc by the signed crossings of a cut from the axis to infinity.  A circle of a state below
crosses the cut at most once in all.  If once, it lifts to one circle, which the symmetry keeps; if
not, to `q` circles, none of which a power of the symmetry below the `q`th keeps.

## Main results

* `StandardForms.PeriodicCongruence.natCard_quotient_add_fixed`: the count for orbits of one or
  `q` circles.
* `StandardForms.PeriodicCongruence.numCircles_add_fixedCircles_of_sheets`: the count for a
  covering with sheets, and the parity of the number of invariant circles.
-/

open Diagram

namespace StandardForms.PeriodicCongruence

/-- Where every closed curve above is kept by the symmetry or by none of its powers below the
`q`th, the closed curves, with `q - 1` times those kept, are `q` times those below. -/
theorem natCard_quotient_add_fixed {H H' : Type*} [Finite H] [Finite H'] {α τ : H → H}
    {α' τ' : H' → H'} {σ : H → H} {π : H → H'} {q : ℕ} (hq : 0 < q)
    (hσα : ∀ d, σ (α d) = α (σ d)) (hστ : ∀ d, σ (τ d) = τ (σ d)) (hσq : ∀ d, σ^[q] d = d)
    (hπα : ∀ d, π (α d) = α' (π d)) (hπτ : ∀ d, π (τ d) = τ' (π d))
    (hsurj : Function.Surjective π) (hπσ : ∀ d, π (σ d) = π d)
    (hfib : ∀ d e, π d = π e → ∃ k, σ^[k] d = e)
    (horb : ∀ d k, StateCircles.circleSetoid α τ (σ^[k] d) d →
      StateCircles.circleSetoid α τ (σ d) d ∨ q ∣ k) :
    StateCircles.numCircles α τ + (q - 1) *
        Nat.card {c : Quotient (StateCircles.circleSetoid α τ) // ∃ d, ⟦d⟧ = c ∧ ⟦σ d⟧ = c} =
      q * StateCircles.numCircles α' τ' := by
  classical
  let S := StateCircles.circleSetoid α τ
  let S' := StateCircles.circleSetoid α' τ'
  have hlift : ∀ x y, S' x y → ∀ e, π e = y → ∃ d, π d = x ∧ S d e := by
    intro x y h
    have key : (∀ e, π e = y → ∃ d, π d = x ∧ S d e) ∧
        ∀ e, π e = x → ∃ d, π d = y ∧ S e d := by
      induction h with
      | rel x y h =>
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · obtain ⟨d₀, rfl⟩ := hsurj x
          rcases h with rfl | rfl
          · obtain ⟨k, rfl⟩ := hfib (α d₀) e ((hπα d₀).trans he.symm)
            refine ⟨σ^[k] d₀, StateCircles.apply_iterate hπσ k d₀, ?_⟩
            rw [(Function.Commute.iterate_left (f := σ) (g := α) hσα k) d₀]
            exact .rel _ _ (.inl rfl)
          · obtain ⟨k, rfl⟩ := hfib (τ d₀) e ((hπτ d₀).trans he.symm)
            refine ⟨σ^[k] d₀, StateCircles.apply_iterate hπσ k d₀, ?_⟩
            rw [(Function.Commute.iterate_left (f := σ) (g := τ) hστ k) d₀]
            exact .rel _ _ (.inr rfl)
        · subst he
          rcases h with rfl | rfl
          · exact ⟨α e, hπα e, .rel _ _ (.inl rfl)⟩
          · exact ⟨τ e, hπτ e, .rel _ _ (.inr rfl)⟩
      | refl x => exact ⟨fun e he => ⟨e, he, S.refl' _⟩, fun e he => ⟨e, he, S.refl' _⟩⟩
      | symm x y _ ih =>
        exact ⟨fun e he => (ih.2 e he).imp fun d h => ⟨h.1, S.symm' h.2⟩,
          fun e he => (ih.1 e he).imp fun d h => ⟨h.1, S.symm' h.2⟩⟩
      | trans x y z _ _ ih ih' =>
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · obtain ⟨d, hd, hde⟩ := ih'.1 e he
          obtain ⟨c, hc, hcd⟩ := ih.1 d hd
          exact ⟨c, hc, S.trans' hcd hde⟩
        · obtain ⟨d, hd, hde⟩ := ih.2 e he
          obtain ⟨c, hc, hcd⟩ := ih'.2 d hd
          exact ⟨c, hc, S.trans' hde hcd⟩
    exact key.1
  let t : Quotient S → Quotient S :=
    Quotient.map σ fun _ _ h => StateCircles.circleSetoid_map σ hσα hστ h
  let f : Quotient S → Quotient S' :=
    Quotient.map π fun _ _ h => StateCircles.circleSetoid_map π hπα hπτ h
  have htk : ∀ (k : ℕ) (d : H), t^[k] ⟦d⟧ = ⟦σ^[k] d⟧ := fun k d =>
    (Function.Semiconj.iterate_right (f := Quotient.mk S) (ga := σ) (gb := t) (fun _ => rfl) k
      d).symm
  let Fix := {c : Quotient S // t c = c}
  have hFix : Nat.card {c : Quotient S // ∃ d, ⟦d⟧ = c ∧ ⟦σ d⟧ = c} = Nat.card Fix := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    constructor
    · rintro ⟨d, rfl, h⟩
      exact h
    · intro h
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective c
      exact ⟨d, rfl, h⟩
  rw [hFix]
  have := Fintype.ofFinite (Quotient S)
  have := Fintype.ofFinite (Quotient S')
  have hfibre : ∀ d₀, (Finset.univ.filter fun c => f c = ⟦π d₀⟧) =
      (Finset.range (Function.minimalPeriod t ⟦d₀⟧)).image fun k => t^[k] ⟦d₀⟧ := by
    intro d₀
    have hper : Function.IsPeriodicPt t q ⟦d₀⟧ := (htk q d₀).trans (by rw [hσq])
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hc
      obtain ⟨d, rfl⟩ := Quotient.mk_surjective c
      obtain ⟨e, he, hes⟩ := hlift (π d₀) (π d) (Quotient.exact hc.symm) d rfl
      obtain ⟨k, rfl⟩ := hfib d₀ e he.symm
      refine ⟨k % Function.minimalPeriod t ⟦d₀⟧,
        Nat.mod_lt _ (hper.minimalPeriod_pos hq), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq, htk]
      exact Quotient.sound hes
    · rintro ⟨k, -, rfl⟩
      rw [htk]
      exact congrArg (Quotient.mk S') (StateCircles.apply_iterate hπσ k d₀)
  have hsum : ∀ c' : Quotient S', (Finset.univ.filter fun c => f c = c').card +
      (q - 1) * (Finset.univ.filter fun c => f c = c' ∧ t c = c).card = q := by
    intro c'
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c'
    obtain ⟨d₀, rfl⟩ := hsurj x
    have hper : Function.IsPeriodicPt t q ⟦d₀⟧ := (htk q d₀).trans (by rw [hσq])
    set m := Function.minimalPeriod t ⟦d₀⟧ with hmdef
    have hSm : S (σ^[m] d₀) d₀ :=
      Quotient.exact ((htk m d₀).symm.trans (Function.iterate_minimalPeriod))
    rw [← Finset.filter_filter, hfibre, Finset.card_image_of_injOn]
    · by_cases hfix : t ⟦d₀⟧ = ⟦d₀⟧
      · rw [← hmdef, show m = 1 from Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix,
          Finset.range_one, Finset.image_singleton, Finset.filter_singleton, if_pos (by exact hfix),
          Finset.card_singleton, Finset.card_singleton]
        omega
      have hm : m = q := Nat.dvd_antisymm hper.minimalPeriod_dvd
        ((horb d₀ m hSm).resolve_left fun h => hfix (Quotient.sound h))
      rw [Finset.filter_eq_empty_iff.2, Finset.card_empty, Finset.card_range, ← hmdef, hm,
        mul_zero, add_zero]
      intro c hc hc'
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
      rw [← hmdef, hm, Finset.mem_range] at hk
      refine hfix ?_
      have hback : t^[q - k] (t^[k] ⟦d₀⟧) = ⟦d₀⟧ := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.le]
        exact hper
      conv_lhs => rw [← hback]
      rw [← Function.iterate_succ_apply' t, Function.iterate_succ_apply, hc', hback]
    · exact fun a ha b hb hab => Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha)
        (Finset.mem_range.1 hb) hab
  have h1 : StateCircles.numCircles α τ =
      ∑ c' : Quotient S', (Finset.univ.filter fun c => f c = c').card := by
    rw [StateCircles.numCircles, Nat.card_eq_fintype_card]
    exact Finset.card_eq_sum_card_fiberwise fun c _ => Finset.mem_univ (f c)
  have h2 : Nat.card Fix =
      ∑ c' : Quotient S', (Finset.univ.filter fun c => f c = c' ∧ t c = c).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := f) fun c _ => Finset.mem_univ (f c)]
    simp only [Finset.filter_filter, and_comm]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun c _ => hsum c,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, StateCircles.numCircles,
    Nat.card_eq_fintype_card]

variable {D D' : PD} {q : ℕ} (C : PD.CyclicCover D D' q)

/-- With sheets, the circles of a lifted state with `q - 1` times the invariant ones are `q` times
the circles of the state, and the invariant ones are as many modulo two as the crossings with the
cut and the invariant components without crossings together. -/
theorem numCircles_add_fixedCircles_of_sheets (hq : 1 < q) (sheet : D.Dart → ZMod q)
    (hdeck : ∀ d, sheet (C.deck d) = sheet d + 1) (hrot : ∀ d, sheet (D.rot d) = sheet d)
    {χ : D'.Dart → Bool} (h1 : ∀ d, χ (D'.rot (D'.edge d)) = χ d)
    (h2 : ∀ d, χ (D'.edge d) = !χ d) (u : D'.Dart → ℤ)
    (hsheet : ∀ d, sheet (D.edge d) = sheet d + (u (C.proj d) : ZMod q))
    (hle : ∀ (s : D'.State) (C' : D'.Circle s), |D'.crossingNumber χ u s C'| ≤ 1) (s : D'.State) :
    D.numCircles (s ∘ C.crossing) + (q - 1) * C.fixedCircles s = q * D'.numCircles s ∧
      (C.fixedCircles s : ZMod 2) =
        (((∑ d, if χ d = true then u d else 0) + C.fixedLoops : ℤ) : ZMod 2) := by
  classical
  let S := StateCircles.circleSetoid D.edge (D.smooth (s ∘ C.crossing))
  let S' := StateCircles.circleSetoid D'.edge (D'.smooth s)
  let Q : Equiv.Perm D.Dart := D.smoothPerm (s ∘ C.crossing) * D.edgePerm
  let P : Equiv.Perm D'.Dart := D'.smoothPerm s * D'.edgePerm
  have hproj : ∀ x, C.proj (Q x) = P (C.proj x) := fun x => by
    show C.proj (D.smooth _ (D.edge x)) = D'.smooth s (D'.edge (C.proj x))
    rw [C.proj_smooth, C.proj_edge]
  have hχP : ∀ d, χ (P d) = χ d := fun d => by
    show χ (D'.smooth s (D'.edge d)) = χ d
    rw [D'.checkerboard_smooth h1 h2, h2, Bool.not_not]
  have hQsheet : ∀ x, sheet (Q x) = sheet x + (u (C.proj x) : ZMod q) := fun x => by
    show sheet (D.smooth _ (D.edge x)) = _
    rw [← hsheet]
    rcases D.smooth_eq_rot_or (s ∘ C.crossing) (D.edge x) with h | h
    · rw [h, hrot]
    · rw [← hrot, h]
  have hk : ∀ (j : ℕ) x, sheet (C.deck^[j] x) = sheet x + j := fun j x => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hdeck, ih]; push_cast; ring
  have hfree : ∀ (j : ℕ) x, C.deck^[j] x = x → q ∣ j := fun j x h => by
    have h' := hk j x
    rw [h, eq_comm, add_eq_left] at h'
    exact (ZMod.natCast_eq_zero_iff j q).1 h'
  have hinj : ∀ x y, C.proj x = C.proj y → sheet x = sheet y → x = y := by
    intro x y h hs
    obtain ⟨k, rfl⟩ := C.exists_iterate x y h
    rw [hk, eq_comm, add_eq_left] at hs
    obtain ⟨j, rfl⟩ := (ZMod.natCast_eq_zero_iff k q).1 hs
    rw [Function.iterate_mul]
    exact (Function.iterate_fixed (C.deck_iterate x) j).symm
  have hiter : ∀ (k : ℕ) x, C.proj ((Q ^ k) x) = (P ^ k) (C.proj x) ∧
      sheet ((Q ^ k) x) =
        sheet x + ((∑ i ∈ Finset.range k, u ((P ^ i) (C.proj x)) : ℤ) : ZMod q) := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      show C.proj (Q ((Q ^ k) x)) = P ((P ^ k) (C.proj x)) ∧ sheet (Q ((Q ^ k) x)) = _
      rw [hproj, hQsheet, ih.1, ih.2, Finset.sum_range_succ]
      exact ⟨rfl, by push_cast; ring⟩
  have hrel : ∀ x y, S x y ↔ Q.SameCycle x y ∨ Q.SameCycle (D.edge x) y := fun x y =>
    StateCircles.circleSetoid_iff_sameCycle (α := D.edgePerm) (τ := D.smoothPerm (s ∘ C.crossing))
      D.edge_edge (D.smooth_involutive _) x y
  have hrel' : ∀ x y, S' x y ↔ P.SameCycle x y ∨ P.SameCycle (D'.edge x) y := fun x y =>
    StateCircles.circleSetoid_iff_sameCycle (α := D'.edgePerm) (τ := D'.smoothPerm s)
      D'.edge_edge (D'.smooth_involutive _) x y
  have hsame : ∀ {a b}, P.SameCycle a b → χ b = χ a := by
    intro a b h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (hχP ((P ^ k) a)).trans ih
  let n : D'.Dart → ℤ := fun a => ∑ b, if S' a b ∧ χ b = true then u b else 0
  have hperiod : ∀ a, χ a = true →
      n a = ∑ i ∈ Finset.range (Function.minimalPeriod P a), u ((P ^ i) a) := by
    intro a ha
    show (∑ b, if S' a b ∧ χ b = true then u b else 0) = _
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun b => S' a b ∧ χ b = true) =
        (Finset.range (Function.minimalPeriod P a)).image fun i => (P ^ i) a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hab, hb⟩
        rcases (hrel' a b).1 hab with h | h
        · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
          have hper : Function.IsPeriodicPt P (orderOf P) a := by
            show (⇑P)^[orderOf P] a = a
            rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]
          refine ⟨k % Function.minimalPeriod P a,
            Nat.mod_lt _ (hper.minimalPeriod_pos (orderOf_pos P)), ?_⟩
          rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
            Equiv.Perm.iterate_eq_pow]
        · rw [hsame h, h2, ha] at hb
          exact absurd hb (by decide)
      · rintro ⟨i, -, rfl⟩
        exact ⟨(hrel' _ _).2 (.inl ⟨i, by rw [zpow_natCast]⟩),
          (hsame ⟨i, by rw [zpow_natCast]⟩).trans ha⟩
    rw [he, Finset.sum_image]
    intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi)
      (Finset.mem_range.1 hj) (by simpa [Equiv.Perm.iterate_eq_pow] using hij)
  have hbound : ∀ a, |n a| ≤ 1 := fun a => by
    refine (le_of_eq (congrArg abs ?_)).trans (hle s (D'.dartCircle s a))
    refine Finset.sum_congr rfl fun b _ => if_congr (and_congr_left fun _ => ?_) rfl rfl
    rw [D'.dartCircle_eq_iff_circleSetoid]
    exact ⟨fun h => S'.symm' h, fun h => S'.symm' h⟩
  have horbit : ∀ x, χ (C.proj x) = true →
      (Odd (n (C.proj x)) → S x (C.deck x)) ∧
        ∀ j, S x (C.deck^[j] x) → Odd (n (C.proj x)) ∨ q ∣ j := by
    intro x hx
    set m := Function.minimalPeriod P (C.proj x)
    have hm : (P ^ m) (C.proj x) = C.proj x := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Function.isPeriodicPt_minimalPeriod _ _
    have hQm := hiter m x
    rw [hm, ← hperiod _ hx] at hQm
    have hcases : n (C.proj x) = 0 ∨ n (C.proj x) = 1 ∨ n (C.proj x) = -1 := by
      have := abs_le.1 (hbound (C.proj x))
      omega
    refine ⟨fun h => ?_, fun j h => ?_⟩
    · rcases hcases with h0 | h0 | h0
      · rw [h0] at h
        exact absurd h (by decide)
      · refine (hrel _ _).2 (.inl ⟨m, ?_⟩)
        rw [zpow_natCast]
        exact hinj _ _ (hQm.1.trans (C.proj_deck x).symm) (by rw [hQm.2, h0, hdeck]; simp)
      · refine S.symm' ((hrel _ _).2 (.inl ⟨m, ?_⟩))
        have hQm' := hiter m (C.deck x)
        rw [C.proj_deck, hm, ← hperiod _ hx] at hQm'
        rw [zpow_natCast]
        exact hinj _ _ hQm'.1 (by rw [hQm'.2, h0, hdeck]; simp)
    · rcases (hrel _ _).1 h with h | h
      · obtain ⟨k, hk'⟩ := h.exists_nat_pow_eq
        rcases hcases with h0 | h0 | h0
        · have hQmx : (Q ^ m) x = x := hinj _ _ hQm.1 (by rw [hQm.2, h0]; simp)
          have hkP : (P ^ k) (C.proj x) = C.proj x := by
            rw [← (hiter k x).1, hk', StateCircles.apply_iterate C.proj_deck]
          obtain ⟨l, rfl⟩ : m ∣ k := by
            rw [← Equiv.Perm.iterate_eq_pow] at hkP
            exact Function.IsPeriodicPt.minimalPeriod_dvd hkP
          rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mul, Function.iterate_fixed
            (show (⇑Q)^[m] x = x by rw [Equiv.Perm.iterate_eq_pow, hQmx]) l] at hk'
          exact .inr (hfree j x hk'.symm)
        · exact .inl (h0 ▸ odd_one)
        · exact .inl (h0 ▸ odd_one.neg)
      · exfalso
        obtain ⟨k, hk'⟩ := h.exists_nat_pow_eq
        have := hsame (a := D'.edge (C.proj x)) (b := C.proj x) ⟨k, by
          rw [zpow_natCast, ← C.proj_edge, ← (hiter k (D.edge x)).1, hk',
            StateCircles.apply_iterate C.proj_deck]⟩
        rw [h2, hx] at this
        exact absurd this (by decide)
  have hfix : ∀ x, χ (C.proj x) = true → (S x (C.deck x) ↔ Odd (n (C.proj x))) := fun x hx =>
    ⟨fun h => ((horbit x hx).2 1 h).resolve_right fun h => hq.ne' (Nat.dvd_one.1 h),
      (horbit x hx).1⟩
  let N : Quotient S' → ℤ := Quotient.lift n fun a b hab =>
    Finset.sum_congr rfl fun c _ => if_congr (and_congr_left fun _ =>
      ⟨fun h => S'.trans' (S'.symm' hab) h, fun h => S'.trans' hab h⟩) rfl rfl
  have hcolour : ∀ c : Quotient S, ∃ x, ⟦x⟧ = c ∧ χ (C.proj x) = true := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective c
    by_cases hx : χ (C.proj x) = true
    · exact ⟨x, rfl, hx⟩
    · exact ⟨D.edge x, Quotient.sound (S.symm' (.rel _ _ (.inl rfl))),
        by rw [C.proj_edge, h2]; simpa using hx⟩
  have hπS : ∀ a b, S a b → S' (C.proj a) (C.proj b) := fun _ _ h =>
    StateCircles.circleSetoid_map C.proj C.proj_edge (C.proj_smooth s) h
  have hdeckS : ∀ (j : ℕ) a b, S a b → S (C.deck^[j] a) (C.deck^[j] b) := fun j => by
    induction j with
    | zero => exact fun a b h => h
    | succ j ih =>
      intro a b h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact StateCircles.circleSetoid_map C.deck C.deck_edge (C.deck_smooth s) (ih a b h)
  have hfixq : ∀ x, χ (C.proj x) = true →
      ((∃ d, (⟦d⟧ : Quotient S) = ⟦x⟧ ∧ (⟦C.deck d⟧ : Quotient S) = ⟦x⟧) ↔
        Odd (n (C.proj x))) := by
    intro x hx
    rw [← hfix x hx]
    constructor
    · rintro ⟨d, hd, hd'⟩
      exact S.trans' (S.symm' (Quotient.exact hd')) (hdeckS 1 _ _ (Quotient.exact hd))
    · exact fun h => ⟨x, rfl, Quotient.sound (S.symm' h)⟩
  refine ⟨?_, ?_⟩
  · have horb : ∀ d j, S (C.deck^[j] d) d → S (C.deck d) d ∨ q ∣ j := fun d j h => by
      obtain ⟨x, hxd, hx⟩ := hcolour ⟦d⟧
      have hxd : S x d := Quotient.exact hxd
      refine ((horbit x hx).2 j ?_).imp_left fun ho => ?_
      · exact S.trans' hxd (S.trans' (S.symm' h) (hdeckS j _ _ (S.symm' hxd)))
      · exact S.trans' (hdeckS 1 _ _ (S.symm' hxd))
          (S.trans' (S.symm' ((horbit x hx).1 ho)) hxd)
    have h := natCard_quotient_add_fixed (zero_lt_one.trans hq) C.deck_edge (C.deck_smooth s)
      C.deck_iterate C.proj_edge (C.proj_smooth s) C.proj_surjective C.proj_deck C.exists_iterate
      horb
    rw [PD.numCircles_eq, PD.numCircles_eq, PD.CyclicCover.fixedCircles, mul_add, mul_add, ← h,
      ← C.loops_add]
    ring
  let f : {c : Quotient S // ∃ d, ⟦d⟧ = c ∧ ⟦C.deck d⟧ = c} → {c : Quotient S' // Odd (N c)} :=
    fun c => ⟨Quotient.map C.proj hπS c.1, by
      obtain ⟨x, hx, hχ⟩ := hcolour c.1
      rw [← hx]
      exact (hfixq x hχ).1 (hx ▸ c.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
      obtain ⟨x, rfl, hx⟩ := hcolour c
      obtain ⟨y, rfl, hy⟩ := hcolour c'
      have h' : S' (C.proj x) (C.proj y) := Quotient.exact (congrArg Subtype.val h)
      rcases (hrel' _ _).1 h' with hcy | hcy
      swap
      · have := hsame hcy
        rw [h2, hx, hy] at this
        exact absurd this (by decide)
      obtain ⟨k, hk'⟩ := hcy.exists_nat_pow_eq
      obtain ⟨j, hj⟩ := C.exists_iterate ((Q ^ k) x) y ((hiter k x).1.trans hk')
      have hxx : S x ((Q ^ k) x) := (hrel _ _).2 (.inl ⟨k, by rw [zpow_natCast]⟩)
      have hstep : ∀ j z, S x z → S x (C.deck^[j] z) := fun j => by
        induction j with
        | zero => exact fun z hz => hz
        | succ j ih =>
          intro z hz
          refine ih (C.deck z) (S.trans' ((hfix x hx).2 ?_) (hdeckS 1 _ _ hz))
          exact (hfixq x hx).1 hc
      exact Subtype.ext (Quotient.sound (hj ▸ hstep j _ hxx))
    · rintro ⟨c, hc⟩
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
      obtain ⟨x₀, rfl⟩ := C.proj_surjective a
      obtain ⟨x, hxq, hx⟩ := hcolour ⟦x₀⟧
      have hS' : S' (C.proj x) (C.proj x₀) := hπS _ _ (Quotient.exact hxq)
      exact ⟨⟨⟦x⟧, (hfixq x hx).2 (by
        rw [show n (C.proj x) = N ⟦C.proj x₀⟧ from congrArg N (Quotient.sound hS')]
        exact hc)⟩, Subtype.ext (Quotient.sound hS')⟩
  have := Fintype.ofFinite (Quotient S')
  rw [PD.CyclicCover.fixedCircles, Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  have htot : (∑ d, if χ d = true then u d else 0) = ∑ c : Quotient S', N c := by
    rw [← Finset.sum_fiberwise (g := Quotient.mk S')]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective c
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← ite_and]
    exact if_congr (and_congr_left fun _ =>
      ⟨fun h => S'.symm' (Quotient.exact h), fun h => Quotient.sound (S'.symm' h)⟩) rfl rfl
  have key : ((Finset.univ.filter fun c : Quotient S' => Odd (N c)).card : ZMod 2) =
      ∑ c : Quotient S', (N c : ZMod 2) := by
    rw [Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases Int.even_or_odd (N c) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [if_neg (by rw [hj, Int.not_odd_iff_even]; exact ⟨j, rfl⟩), hj]
      push_cast
      exact (CharTwo.add_self_eq_zero _).symm
    · rw [if_pos ⟨j, hj⟩, hj]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [htot]
  push_cast
  rw [key]

end StandardForms.PeriodicCongruence
