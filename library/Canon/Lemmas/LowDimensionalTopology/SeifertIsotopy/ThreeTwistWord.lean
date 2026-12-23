/-
The words of three floors in turned blocks, and of the short loops that give them.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TurnedWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.ThreeFloors

/-!
# The words of three floors

In blocks turned by the levels of three floors all steps of a period are zero but three. So the
word of the polygon is a short word followed by a power of `S`. The switch of the bottom with the
end of multiplicity three makes, up to conjugation, the small circle at a spot and this word out
of two loops over six strips that the twist exchanges.

## Main results

* `Manifold3.SeifertIsotopy.IsThreeFloors.exists_turn`
* `Manifold3.SeifertIsotopy.isConj_threeFloorsWord`
* `Manifold3.SeifertIsotopy.isConj_switchWord_one`,
  `Manifold3.SeifertIsotopy.isConj_switchWord_two`
* `Manifold3.SeifertIsotopy.exists_sixHeights`
-/

open Set Function

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {G H : Type*} [Group G] [Group H]

private theorem not_dvd_of_lt {a b : ℤ} (hb : 0 < b) (hba : b < a) : ¬a ∣ b := fun h =>
  (Int.le_of_dvd hb h).not_gt hba

/-- Periodic factors multiplied over a period from any place give conjugate products. -/
theorem isConj_prod_range_add {f : ℤ → G} {P : ℕ} (hf : ∀ l, f (l + P) = f l) (k : ℤ) :
    IsConj ((List.range P).map fun l : ℕ => f l).prod
      ((List.range P).map fun l : ℕ => f (k + l)).prod := by
  set F : ℤ → G := fun k => ((List.range P).map fun l : ℕ => f (k + l)).prod with hF
  have step : ∀ k, IsConj (F k) (F (k + 1)) := fun k => by
    refine isConj_iff.2 ⟨(f k)⁻¹, ?_⟩
    have h1 : ((List.range (P + 1)).map fun l : ℕ => f (k + l)).prod = F k * f k := by
      simp [List.range_succ, hF, hf]
    have h2 : ((List.range (P + 1)).map fun l : ℕ => f (k + l)).prod = f k * F (k + 1) := by
      simp [List.range_succ_eq_map, hF, List.map_map, Function.comp_def, add_comm, add_left_comm]
    rw [inv_inv, mul_assoc, h1.symm.trans h2, inv_mul_cancel_left]
  show IsConj _ (F k)
  induction k using Int.induction_on with
  | zero => simp only [hF, zero_add]; exact IsConj.refl _
  | succ i hi => exact hi.trans (step i)
  | pred i hi =>
    refine hi.trans (IsConj.symm ?_)
    simpa using step (-(i : ℤ) - 1)

/-- A product over a period with two factors out of line. -/
theorem isConj_prod_range_two {f : ℤ → G} {P : ℕ} (hf : ∀ l, f (l + P) = f l) (hP : 2 ≤ P)
    (k : ℤ) {s : G}
    (hs : ∀ l, ¬(P : ℤ) ∣ l - k → ¬(P : ℤ) ∣ l - (k + 1) → f l = s) :
    IsConj ((List.range P).map fun l : ℕ => f l).prod (f k * f (k + 1) * s ^ ((P : ℤ) - 2)) := by
  refine (isConj_prod_range_add hf k).trans (Eq.subst ?_ (IsConj.refl _))
  obtain ⟨n, rfl⟩ : ∃ n, P = n + 2 := ⟨P - 2, by omega⟩
  rw [show ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) by push_cast; ring, zpow_natCast]
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.prod_cons,
    Function.comp_def, Nat.cast_zero, add_zero, Nat.succ_eq_add_one, zero_add, Nat.cast_one]
  rw [List.prod_eq_pow_card _ s, List.length_map, List.length_range, mul_assoc]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rw [List.mem_range] at hi
  refine hs _ ?_ ?_ <;> push_cast
  · rw [show k + ((i : ℤ) + 1 + 1) - k = i + 2 by ring]
    exact not_dvd_of_lt (by omega) (by omega)
  · rw [show k + ((i : ℤ) + 1 + 1) - (k + 1) = i + 1 by ring]
    exact not_dvd_of_lt (by omega) (by omega)

/-- Three floors in blocks turned by their levels: the data are units, and all steps of a period
are zero but three. -/
theorem IsThreeFloors.exists_turn {α : Fin 3 → ℤ} {P : ℕ} (hP : 2 ≤ P) {q r : Fin 3} (hq : q ≠ 0)
    (hr : r ≠ 0) (hqr : q ≠ r) {h : ℤ → ℝ} {Q : ℤ}
    (hh : ∀ m, h (m + 2 * (P : ℤ)) = h m + Q)
    (ht : IsThreeFloors α P q r fun m => ⌊h m⌋) :
    ∃ (σ m₀ : ℤ) (t : Fin 3 → ℤ), (σ = 1 ∨ σ = -1) ∧ stripPart m₀ = r ∧
      α q + 2 * t q = -σ ∧ α r + 3 * t r = σ ∧ Q = P * (t 1 + t 2) + σ ∧
      ∀ j, turnedStep t h j = if 2 * (P : ℤ) ∣ j - m₀ then -σ
        else if 2 * (P : ℤ) ∣ j - m₀ - 1 ∨ 2 * (P : ℤ) ∣ j - m₀ + 1 then σ else 0 := by
  obtain ⟨σ, l, m₀, hσ, hl, hm₀, hstep, hrest, hqs⟩ := ht
  beta_reduce at hstep hrest hqs
  set n : ℤ → ℤ := fun m => ⌊h m⌋ with hn
  have hper : ∀ m, n (m + 2 * (P : ℤ)) = n m + Q := fun m => by simp [hn, hh]
  have hperk : ∀ m d : ℤ, n (m + 2 * P * d) = n m + Q * d := fun m d => by
    induction d using Int.induction_on with
    | zero => simp
    | succ i hi =>
      rw [show m + 2 * (P : ℤ) * (i + 1) = m + 2 * P * i + 2 * P by ring, hper, hi]; ring
    | pred i hi =>
      have := hper (m + 2 * (P : ℤ) * (-i - 1))
      rw [show m + 2 * (P : ℤ) * (-i - 1) + 2 * P = m + 2 * P * -i by ring, hi] at this
      linarith
  have hpart : ∀ j, stripPart j = r → stripPart (j + 1) = q ∧ stripPart (j - 1) = q :=
    fun j hj => by
    have e : ∀ i : ℤ, stripPart (i + 1) ≠ stripPart i := fun i => by
      simp only [stripPart, Int.even_add_one]; split_ifs <;> decide
    have h0 : ∀ i : ℤ, stripPart i ≠ 0 := fun i => by
      simp only [stripPart]; split_ifs <;> decide
    have h1 := e j
    have h2 := e (j - 1)
    rw [sub_add_cancel] at h2
    rw [hj] at h1 h2
    have h3 := h0 (j + 1)
    have h4 := h0 (j - 1)
    generalize stripPart (j + 1) = x, stripPart (j - 1) = y at *
    revert h1 h2 h3 h4
    fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢ <;> fin_cases x <;> fin_cases y <;> simp
  have hqr' : ∀ j, stripPart j = q ∨ stripPart j = r := fun j => by
    have h0 : stripPart j ≠ 0 := by simp only [stripPart]; split_ifs <;> decide
    generalize stripPart j = x at *
    revert h0
    fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢ <;> fin_cases x <;> simp
  have hodd : ¬2 * (P : ℤ) ∣ 1 := not_dvd_of_lt (by omega) (by omega)
  obtain ⟨e, he⟩ : ∃ e, α q + 2 * e = -σ := by
    have := hqs (m₀ + 1) (hpart _ hm₀).1
    rw [if_pos (Or.inl (by simp))] at this
    exact ⟨n (m₀ + 1 + 1) - n (m₀ + 1) - σ, by simp only [hn] at this ⊢; linarith⟩
  have hr' : ∀ j, stripPart j = r → n (j + 1) - n j = l + if 2 * (P : ℤ) ∣ j - m₀ then -σ else 0 :=
    fun j hj => by
      split_ifs with hd
      · obtain ⟨d, hd⟩ := hd
        rw [show j = m₀ + 2 * P * d by linarith,
          show m₀ + 2 * (P : ℤ) * d + 1 = m₀ + 1 + 2 * P * d by ring, hperk, hperk]
        simp only [hn, hstep]; ring
      · simp only [hn, hrest j hj hd]; ring
  have hq' : ∀ j, stripPart j = q → n (j + 1) - n j =
      e + if 2 * (P : ℤ) ∣ j - m₀ - 1 ∨ 2 * (P : ℤ) ∣ j - m₀ + 1 then σ else 0 := fun j hj => by
    have := hqs j hj
    split_ifs at this ⊢ <;> simp only [hn] <;> linarith
  refine ⟨σ, m₀, fun i => if i = q then e else l, hσ, hm₀, by simpa using he,
    by simpa [hqr.symm] using hl, ?_, fun j => ?_⟩
  · have hsum := Finset.sum_range_sub (fun i : ℕ => n (m₀ - 1 + 2 * i)) P
    have hterm : ∀ i ∈ Finset.range P, n (m₀ - 1 + 2 * ((i + 1 : ℕ) : ℤ)) - n (m₀ - 1 + 2 * i) =
        e + l + if i = 1 then σ else 0 := fun i hi => by
      rw [Finset.mem_range] at hi
      have hs : stripPart (m₀ + 2 * i) = r := by
        rw [← hm₀]; simp [stripPart, Int.even_add]
      have h1 := hq' _ (hpart _ hs).2
      have h2 := hr' _ hs
      rw [show m₀ + 2 * (i : ℤ) - 1 + 1 = m₀ + 2 * i by ring,
        show m₀ + 2 * (i : ℤ) - 1 - m₀ - 1 = 2 * ((i : ℤ) - 1) by ring,
        show m₀ + 2 * (i : ℤ) - 1 - m₀ + 1 = 2 * (i : ℤ) by ring] at h1
      rw [show m₀ + 2 * (i : ℤ) - m₀ = 2 * i by ring] at h2
      simp only [mul_dvd_mul_iff_left (two_ne_zero (α := ℤ))] at h1 h2
      rw [show m₀ - 1 + 2 * ((i + 1 : ℕ) : ℤ) = m₀ + 2 * i + 1 by push_cast; ring,
        show m₀ - 1 + 2 * (i : ℤ) = m₀ + 2 * i - 1 by ring]
      have hd : ∀ x : ℤ, -(P : ℤ) < x → x < P → ((P : ℤ) ∣ x ↔ x = 0) := fun x h₁ h₂ =>
        ⟨fun h => Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h₁, h₂⟩), fun h => h ▸ dvd_zero _⟩
      simp only [hd ((i : ℤ) - 1) (by omega) (by omega), hd (i : ℤ) (by omega) (by omega)] at h1 h2
      split_ifs at h1 h2 ⊢ <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      Finset.sum_ite_eq' (Finset.range P) 1 (fun _ => σ),
      if_pos (Finset.mem_range.2 (by omega)), nsmul_eq_mul, Nat.cast_zero, mul_zero, add_zero,
      hper] at hsum
    have h12 : (if (1 : Fin 3) = q then e else l) + (if (2 : Fin 3) = q then e else l) = e + l := by
      fin_cases q <;> simp [add_comm] at hq ⊢
    rw [h12]
    linarith
  · have hno : ∀ x : ℤ, 2 * (P : ℤ) ∣ x → Even x := fun x hx =>
      even_iff_two_dvd.2 ((dvd_mul_right 2 _).trans hx)
    have hev : (2 * (P : ℤ) ∣ j - m₀ → stripPart j = r) ∧
        (2 * (P : ℤ) ∣ j - m₀ - 1 ∨ 2 * (P : ℤ) ∣ j - m₀ + 1 → stripPart j ≠ r) := by
      rw [← hm₀]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := hno _ h
        simp only [stripPart, Int.even_sub] at this ⊢
        rw [if_congr this rfl rfl]
      · rcases h with h | h <;> have := hno _ h <;>
          simp only [stripPart, Int.even_sub, Int.even_add, Int.not_even_one, iff_false]
            at this ⊢ <;>
          split_ifs <;> simp_all
    rcases hqr' j with hj | hj
    · rw [turnedStep, hj, if_pos rfl, if_neg fun h => hqr (hj.symm.trans (hev.1 h))]
      have := hq' j hj
      simp only [hn] at this
      linarith
    · rw [turnedStep, hj, if_neg hqr.symm]
      have := hr' j hj
      simp only [hn] at this
      have hnq := fun h => hev.2 h hj
      split_ifs at this ⊢ <;> linarith

/-- The word of three floors in turned blocks, from the exceptional strip. -/
theorem isConj_threeFloorsWord (U V S : G) {P : ℕ} (hP : 2 ≤ P) {σ m₀ : ℤ} {δ : ℤ → ℤ}
    (hδ : ∀ j, δ j = if 2 * (P : ℤ) ∣ j - m₀ then -σ
      else if 2 * (P : ℤ) ∣ j - m₀ - 1 ∨ 2 * (P : ℤ) ∣ j - m₀ + 1 then σ else 0) :
    IsConj ((List.range P).map fun l : ℕ => U⁻¹ ^ δ (2 * l) * S * V⁻¹ ^ δ (2 * l + 1)).prod
      (if Even m₀ then U ^ σ * S * V ^ (-σ) * S ^ ((P : ℤ) - 1) * V ^ (-σ)
        else U ^ (-σ) * S * V ^ σ * U ^ (-σ) * S ^ ((P : ℤ) - 1)) := by
  set f : ℤ → G := fun l => U⁻¹ ^ δ (2 * l) * S * V⁻¹ ^ δ (2 * l + 1) with hf
  have hper : ∀ l, f (l + P) = f l := fun l => by
    simp only [hf, hδ, mul_add, add_sub_right_comm,
      add_right_comm _ (2 * (P : ℤ)), dvd_add_self_right]
  have hodd : ∀ x : ℤ, ¬2 * (P : ℤ) ∣ 2 * x + 1 := fun x hx => by
    have : (2 : ℤ) ∣ 2 * x + 1 := (dvd_mul_right 2 _).trans hx
    omega
  have heven : ∀ x : ℤ, 2 * (P : ℤ) ∣ 2 * x ↔ (P : ℤ) ∣ x := fun x =>
    mul_dvd_mul_iff_left two_ne_zero
  have hone : ¬(P : ℤ) ∣ 1 := not_dvd_of_lt (by omega) (by omega)
  -- all steps, by the distance of the strip from the exceptional one
  have he : ∀ x, δ (m₀ + 2 * x) = if (P : ℤ) ∣ x then -σ else 0 := fun x => by
    rw [hδ, show m₀ + 2 * x - m₀ = 2 * x by ring, if_congr (heven x) rfl rfl,
      show 2 * x - 1 = 2 * (x - 1) + 1 by ring, if_neg (not_or.2 ⟨hodd _, hodd _⟩)]
  have ho : ∀ x, δ (m₀ + 2 * x + 1) = if (P : ℤ) ∣ x ∨ (P : ℤ) ∣ x + 1 then σ else 0 := fun x => by
    rw [hδ, show m₀ + 2 * x + 1 - m₀ = 2 * x + 1 by ring, if_neg (hodd _),
      show 2 * x + 1 - 1 = 2 * x by ring, show 2 * x + 1 + 1 = 2 * (x + 1) by ring,
      if_congr (or_congr (heven _) (heven _)) rfl rfl]
  have hinv : ∀ (g : G) (x : ℤ), g⁻¹ ^ x = g ^ (-x) := fun g x => inv_zpow' g x
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m₀
  · rw [if_pos (even_two_mul k)]
    have hl : ∀ l, f l = U⁻¹ ^ (if (P : ℤ) ∣ l - k then -σ else 0) * S *
        V⁻¹ ^ (if (P : ℤ) ∣ l - k ∨ (P : ℤ) ∣ l - (k - 1) then σ else 0) := fun l => by
      rw [← show l - k + 1 = l - (k - 1) by ring, ← he, ← ho]
      simp only [hf, show 2 * k + 2 * (l - k) = 2 * l by ring]
    refine (isConj_prod_range_two hper hP (k - 1) (s := S) fun l h1 h2 => ?_).trans ?_
    · rw [sub_add_cancel] at h2
      simp [hl, h1, h2]
    · rw [hl, hl, sub_add_cancel, show k - 1 - k = -1 by ring, sub_self,
        show k - (k - 1) = 1 by ring, sub_self]
      simp only [Int.dvd_neg, hone, dvd_zero, or_true, true_or, if_true, if_false,
        hinv, neg_neg]
      refine isConj_iff.2 ⟨(S * V ^ (-σ))⁻¹, ?_⟩
      rw [show ((P : ℤ) - 1) = ((P : ℤ) - 2) + 1 by ring, zpow_add_one]
      group
  · rw [if_neg (by simp)]
    have hl : ∀ l, f l = U⁻¹ ^ (if (P : ℤ) ∣ l - k ∨ (P : ℤ) ∣ l - (k + 1) then σ else 0) * S *
        V⁻¹ ^ (if (P : ℤ) ∣ l - k then -σ else 0) := fun l => by
      have h1 := ho (l - (k + 1))
      have h2 := he (l - k)
      rw [show 2 * k + 1 + 2 * (l - (k + 1)) + 1 = 2 * l by ring,
        show l - (k + 1) + 1 = l - k by ring] at h1
      rw [show 2 * k + 1 + 2 * (l - k) = 2 * l + 1 by ring] at h2
      simp only [hf, h1, h2, or_comm]
    refine (isConj_prod_range_two hper hP k (s := S) fun l h1 h2 => by simp [hl, h1, h2]).trans
      (Eq.subst ?_ (IsConj.refl _))
    rw [hl, hl, sub_self, show k - (k + 1) = -1 by ring, show k + 1 - k = 1 by ring, sub_self]
    simp only [Int.dvd_neg, hone, dvd_zero, or_true, true_or, if_true, if_false,
      hinv, neg_neg]
    rw [show ((P : ℤ) - 1) = 1 + ((P : ℤ) - 2) by ring, zpow_one_add]
    group

/-- **The substitution of the switch** with the second end, on the two short loops. -/
theorem isConj_switchWord_two (φ : G →* H) {U V S : G} {u v s n K : H}
    (hrel : s * v * s⁻¹ * n * v⁻¹ * u * n⁻¹ * u⁻¹ = 1) {σ P : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hU : φ U = K * ((s⁻¹ * n) ^ (3 * σ) * v⁻¹ * u) * K⁻¹)
    (hV : φ V = K * ((s⁻¹ * n)⁻¹ * (s⁻¹ * n) ^ (3 * σ) * v⁻¹ * s ^ (σ * P) * (s⁻¹ * n)) * K⁻¹)
    (hS : φ S = K * (s⁻¹ * n) * K⁻¹) :
    IsConj (φ (U ^ (-σ) * S * S * S)) ((v * u⁻¹) ^ σ) ∧
      IsConj (φ (S * (U ^ (-σ) * S * V ^ σ) * (U ^ (-σ) * S)))
        (u ^ (-σ) * s * v ^ σ * u ^ (-σ) * s ^ (P - 1)) := by
  set w := s⁻¹ * n with hw
  have key : w * (v⁻¹ * u) * w⁻¹ = v⁻¹ * s⁻¹ * u * s := by
    calc w * (v⁻¹ * u) * w⁻¹ = v⁻¹ * s⁻¹ *
          (s * v * s⁻¹ * n * v⁻¹ * u * n⁻¹ * u⁻¹) * u * s := by rw [hw]; group
      _ = _ := by rw [hrel, mul_one]
  have key' : w * u⁻¹ * v * w⁻¹ = s⁻¹ * u⁻¹ * s * v := by
    calc w * u⁻¹ * v * w⁻¹ = (w * (v⁻¹ * u) * w⁻¹)⁻¹ := by group
      _ = _ := by rw [key]; group
  rcases hσ with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, neg_neg, mul_one, mul_neg, zpow_one, zpow_neg_one] at hU hV ⊢
  · constructor
    · refine isConj_iff.2 ⟨u * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hU, hS]
      group
    · refine isConj_iff.2 ⟨u⁻¹ * s * v * w⁻¹ * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hU, hV, hS]
      calc _ = u⁻¹ * s * v * u⁻¹ * s ^ P * (w * u⁻¹ * v * w⁻¹) * v⁻¹ * s⁻¹ * u := by group
        _ = _ := by rw [key', zpow_sub_one]; group
  · constructor
    · refine isConj_iff.2 ⟨v * w ^ (3 : ℤ) * K⁻¹, ?_⟩
      simp only [map_mul, hU, hS]
      group
    · refine isConj_iff.2 ⟨u * s * w ^ (2 : ℤ) * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hU, hV, hS]
      calc _ = u * s * v⁻¹ * u * s ^ P * v * (w * (v⁻¹ * u) * w⁻¹) * s⁻¹ * u⁻¹ := by group
        _ = _ := by rw [key, zpow_sub_one]; group

/-- **The substitution of the switch** with the first end, on the two short loops. -/
theorem isConj_switchWord_one (φ : G →* H) {U V S : G} {u v s n K : H}
    (hrel : s * v * s⁻¹ * n * v⁻¹ * u * n⁻¹ * u⁻¹ = 1) {σ P : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hU : φ U = K * (n ^ (-(3 * σ)) * u⁻¹ * s ^ (σ * P)) * K⁻¹)
    (hV : φ V = K * (n ^ (-(3 * σ)) * u⁻¹ * s * v * s⁻¹) * K⁻¹)
    (hS : φ S = K * n⁻¹ * K⁻¹) :
    IsConj (φ (S * V ^ (-σ) * S * S)) ((v * u⁻¹) ^ (-σ)) ∧
      IsConj (φ (S * (S * V ^ (-σ)) * (U ^ σ * S * V ^ (-σ))))
        (u ^ σ * s * v ^ (-σ) * s ^ (P - 1) * v ^ (-σ)) := by
  have key : s * v⁻¹ * s⁻¹ * u = n * v⁻¹ * u * n⁻¹ := by
    calc s * v⁻¹ * s⁻¹ * u =
          s * v⁻¹ * s⁻¹ * (s * v * s⁻¹ * n * v⁻¹ * u * n⁻¹ * u⁻¹) * u := by rw [hrel, mul_one]
      _ = _ := by group
  have key' : u⁻¹ * s * v * s⁻¹ = n * u⁻¹ * v * n⁻¹ := by
    calc u⁻¹ * s * v * s⁻¹ = (s * v⁻¹ * s⁻¹ * u)⁻¹ := by group
      _ = _ := by rw [key]; group
  rcases hσ with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, neg_neg, mul_one, mul_neg, zpow_one, zpow_neg_one] at hU hV ⊢
  · constructor
    · refine isConj_iff.2 ⟨u * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hV, hS]
      calc _ = u * n⁻¹ * (s * v⁻¹ * s⁻¹ * u) * n * u⁻¹ := by group
        _ = _ := by rw [key]; group
    · refine isConj_iff.2 ⟨u * n ^ (2 : ℤ) * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hU, hV, hS]
      calc _ = u * s * v⁻¹ * s ^ P * s⁻¹ * n⁻¹ * (s * v⁻¹ * s⁻¹ * u) * n * u⁻¹ := by group
        _ = _ := by rw [key, zpow_sub_one]; group
  · constructor
    · refine isConj_iff.2 ⟨u * n ^ (-3 : ℤ) * K⁻¹, ?_⟩
      simp only [map_mul, hV, hS]
      calc _ = u * n⁻¹ * (u⁻¹ * s * v * s⁻¹) * n * u⁻¹ := by group
        _ = _ := by rw [key']; group
    · refine isConj_iff.2 ⟨n⁻¹ * K⁻¹, ?_⟩
      simp only [map_mul, map_inv, hU, hV, hS]
      calc _ = u⁻¹ * (s * v * s⁻¹ * s ^ P * u) * n⁻¹ * (u⁻¹ * s * v * s⁻¹) * n := by group
        _ = _ := by rw [key', zpow_sub_one]; group

/-- **Heights over six strips.** The twist exchanges two polygons of period `3 + σ I` that the
switch sends to the small circle at a spot, in one of its directions, and to three floors. -/
theorem exists_sixHeights (φ : G →* H) {U V S : G} {u v s n K : H}
    (hrel : s * v * s⁻¹ * n * v⁻¹ * u * n⁻¹ * u⁻¹ = 1) {q r : Fin 3} (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q ≠ r) {σ d : ℤ} (hσ : σ = 1 ∨ σ = -1) (hd : 2 * d = 1 + σ) {P : ℕ} (hP : 2 ≤ P)
    {m₀ : ℤ} (hm₀ : stripPart m₀ = r) {δ : ℤ → ℤ}
    (hδ : ∀ j, δ j = if 2 * (P : ℤ) ∣ j - m₀ then -σ
      else if 2 * (P : ℤ) ∣ j - m₀ - 1 ∨ 2 * (P : ℤ) ∣ j - m₀ + 1 then σ else 0)
    (h₂ : r = 2 → φ U = K * ((s⁻¹ * n) ^ (3 * σ) * v⁻¹ * u) * K⁻¹ ∧
      φ V = K * ((s⁻¹ * n)⁻¹ * (s⁻¹ * n) ^ (3 * σ) * v⁻¹ * s ^ (σ * P) * (s⁻¹ * n)) * K⁻¹ ∧
      φ S = K * (s⁻¹ * n) * K⁻¹)
    (h₁ : r = 1 → φ U = K * (n ^ (-(3 * σ)) * u⁻¹ * s ^ (σ * P)) * K⁻¹ ∧
      φ V = K * (n ^ (-(3 * σ)) * u⁻¹ * s * v * s⁻¹) * K⁻¹ ∧ φ S = K * n⁻¹ * K⁻¹) :
    ∃ (h h' : ℤ → ℝ) (τ : ℤ), (∀ j, h (j + 2 * 3) = h j + σ) ∧ (∀ j, ∀ z : ℤ, h j ≠ z) ∧
      (∀ j, h' (j + 2 * 3) = h' j + σ) ∧ (∀ j, ∀ z : ℤ, h' j ≠ z) ∧
      (∀ j, stripPart j = q → ⌊h (j + 1)⌋ = ⌊h j⌋ + (d - 1) ∨ ⌊h (j + 1)⌋ = ⌊h j⌋ + d) ∧
      (∀ j, ⌊h' j⌋ = if stripPart j = q then ⌊h (j + 1)⌋ - (d - 1) else ⌊h (j - 1)⌋ + d) ∧
      (τ = 1 ∨ τ = -1) ∧
      IsConj (φ ((List.range 3).map fun l : ℕ => U⁻¹ ^ turnedStep 0 h (2 * l) * S *
        V⁻¹ ^ turnedStep 0 h (2 * l + 1)).prod) ((v * u⁻¹) ^ τ) ∧
      IsConj (φ ((List.range 3).map fun l : ℕ => U⁻¹ ^ turnedStep 0 h' (2 * l) * S *
        V⁻¹ ^ turnedStep 0 h' (2 * l + 1)).prod)
        ((List.range P).map fun l : ℕ => u⁻¹ ^ δ (2 * l) * s * v⁻¹ ^ δ (2 * l + 1)).prod := by
  set c : ℤ := if q = 1 then 5 else 4 with hc
  set h : ℤ → ℝ := fun j => 1 / 2 + ((σ * ((j + c) / 6) : ℤ) : ℝ) with hh
  set h' : ℤ → ℝ := fun j => if stripPart j = q then h (j + 1) - ((d - 1 : ℤ) : ℝ)
    else h (j - 1) + (d : ℝ) with hh'
  have hhalf : ⌊(1 / 2 : ℝ)⌋ = 0 := by norm_num
  have hfl : ∀ j, ⌊h j⌋ = σ * ((j + c) / 6) := fun j => by
    simp only [hh, Int.floor_add_intCast, hhalf, zero_add]
  have hfl' : ∀ j, ⌊h' j⌋ = if stripPart j = q then ⌊h (j + 1)⌋ - (d - 1)
      else ⌊h (j - 1)⌋ + d := fun j => by
    simp only [hh']
    split_ifs
    · rw [Int.floor_sub_intCast]
    · rw [Int.floor_add_intCast]
  have hne : ∀ j, ∀ z : ℤ, h j ≠ z := fun j z hz => by
    have h1 := hfl j
    rw [hz, Int.floor_intCast] at h1
    simp only [hh, h1] at hz
    norm_num at hz
  have hne' : ∀ j, ∀ z : ℤ, h' j ≠ z := fun j z hz => by
    simp only [hh'] at hz
    split_ifs at hz
    · exact hne (j + 1) (z + (d - 1)) (by push_cast at hz ⊢; linarith)
    · exact hne (j - 1) (z - d) (by push_cast at hz ⊢; linarith)
  have hper : ∀ j, h (j + 2 * 3) = h j + σ := fun j => by
    simp only [hh]
    rw [show (j + 2 * 3 + c) / 6 = (j + c) / 6 + 1 by omega]
    push_cast
    ring
  refine ⟨h, h', if q = 1 then σ else -σ, hper, hne, fun j => ?_, hne', fun j _ => ?_, hfl', ?_,
    ?_⟩
  · have hs : stripPart (j + 2 * 3) = stripPart j := by
      simp [stripPart, Int.even_add, show Even (6 : ℤ) by decide]
    simp only [hh', hs]
    split_ifs
    · rw [add_right_comm, hper]; ring
    · rw [← sub_add_eq_add_sub, hper]; ring
  · rw [hfl, hfl]
    rcases hσ with rfl | rfl <;> omega
  · split_ifs <;> omega
  rcases (show q = 1 ∧ r = 2 ∨ q = 2 ∧ r = 1 by
    fin_cases q <;> fin_cases r <;> simp at hq hr hqr ⊢) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hU, hV, hS⟩ := h₂ rfl
    obtain ⟨hb, ht⟩ := isConj_switchWord_two φ hrel hσ hU hV hS
    have hodd : ¬Even m₀ := fun he => by simp [stripPart, he] at hm₀
    refine ⟨?_, ?_⟩
    · rw [if_pos rfl]
      convert hb using 2
      rcases hσ with rfl | rfl <;> simp [List.range_succ, turnedStep, hfl, hc] <;> group
    · refine ((Eq.subst ?_ (IsConj.refl _)).trans ht).trans ?_
      · congr 1
        rcases hσ with rfl | rfl <;>
          · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> norm_num at hd
            simp [List.range_succ, turnedStep, hfl', hfl, hc, stripPart, Int.even_iff, mul_assoc]
      · simpa [hodd] using (isConj_threeFloorsWord u v s hP hδ).symm
  · obtain ⟨hU, hV, hS⟩ := h₁ rfl
    obtain ⟨hb, ht⟩ := isConj_switchWord_one φ hrel hσ hU hV hS
    have hev : Even m₀ := by by_contra he; simp [stripPart, he] at hm₀
    refine ⟨?_, ?_⟩
    · rw [if_neg (by decide)]
      convert hb using 2
      rcases hσ with rfl | rfl <;> simp [List.range_succ, turnedStep, hfl, hc] <;> group
    · refine ((Eq.subst ?_ (IsConj.refl _)).trans ht).trans ?_
      · congr 1
        rcases hσ with rfl | rfl <;>
          · rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> norm_num at hd
            simp [List.range_succ, turnedStep, hfl', hfl, hc, stripPart, Int.even_iff, mul_assoc]
      · simpa [hev] using (isConj_threeFloorsWord u v s hP hδ).symm

end Manifold3.SeifertIsotopy

end
