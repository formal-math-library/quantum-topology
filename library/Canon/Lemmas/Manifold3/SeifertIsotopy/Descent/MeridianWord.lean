/-
A meridian of the bottom side with a word in the orbit is level beside a residue that is no unit.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.TwoGaps

/-!
# The word of a meridian

A closed curve on a middle level takes steps across the two parts in turn. A step has a direction
`1`, `0` or `-1` and a shift, and winds `a * dir + β * shift` about the core of its part, so the
curve spells a word in the two generators of the top side. Suppose this word lies in the orbit of
`x ^ A * y ^ B`, the second part has residue no unit and the period crosses each part twice or
more. Then the curve crosses the first part in one direction with one shift and winds once in each
crossing: the gaps between letters `x` cannot be units, so all signs agree; at most one step winds
twice, as gaps `0` and `2` do not both occur twice; then returns and crossings of the second part
cannot both occur.

## Main definitions

* `Manifold3.SeifertIsotopy.stepWinding`, `Manifold3.SeifertIsotopy.stepWord`

## Main results

* `Manifold3.SeifertIsotopy.exists_shift_of_isConj`

This file contains lemmas and auxiliary definitions only.
-/

open List

namespace Manifold3.SeifertIsotopy

open FreeGroup (of syllableVal syllableProd IsTight GapShape IsSpread)

/-- The winding of a step of direction `p.1` and shift `p.2` in a part with row `(a, β)`. -/
def stepWinding (a β : ℤ) (p : ℤ × ℤ) : ℤ :=
  a * p.1 + β * p.2

/-- The word of a closed curve given by its steps in the two parts in turn. -/
def stepWord (a β a' β' : ℤ) (w : List ((ℤ × ℤ) × (ℤ × ℤ))) : FreeGroup (Fin 2) :=
  (w.map fun p => of 0 ^ stepWinding a β p.1 * of 1 ^ stepWinding a' β' p.2).prod

/-- Directions at most one, with sum the length, are all one. -/
theorem eq_one_of_sum_eq_length {α : Type*} (f : α → ℤ) : ∀ {l : List α},
    (∀ x ∈ l, f x ≤ 1) → (l.map f).sum = l.length → ∀ x ∈ l, f x = 1
  | [], _, _, _, hx => absurd hx (by simp)
  | a :: l, hl, hs, x, hx => by
    have hle : (l.map f).sum ≤ l.length := by
      simpa using sum_le_card_nsmul (l.map f) 1 (by simpa using fun y hy => hl y (by simp [hy]))
    have ha := hl a (by simp)
    simp only [map_cons, sum_cons, length_cons, Nat.cast_add, Nat.cast_one] at hs
    rcases mem_cons.1 hx with rfl | hx
    · omega
    · exact eq_one_of_sum_eq_length f (fun y hy => hl y (by simp [hy])) (by omega) x hx

/-- Directions equal to one value on the entries of `p`, and zero elsewhere, count them. -/
theorem sum_map_eq_countP_mul {α : Type*} (f : α → ℤ) (p : α → Bool) (u : ℤ) :
    ∀ {l : List α}, (∀ x ∈ l, f x = bif p x then u else 0) →
      (l.map f).sum = (l.countP p : ℤ) * u
  | [], _ => by simp
  | a :: l, h => by
    have ih := sum_map_eq_countP_mul f p u fun y hy => h y (mem_cons_of_mem _ hy)
    have ha := h a (by simp)
    cases hp : p a <;> simp [hp] at ha <;> simp [ha, ih, hp]
    ring

/-- A sum of directions has the parity of the number of those that are not zero. -/
theorem two_dvd_sum_sub_countP {α : Type*} (f : α → ℤ) (p : α → Bool) : ∀ {l : List α},
    (∀ x ∈ l, |f x| ≤ 1 ∧ (p x = true ↔ f x ≠ 0)) → (2 : ℤ) ∣ (l.map f).sum - l.countP p
  | [], _ => by simp
  | a :: l, h => by
    obtain ⟨c, hc⟩ := two_dvd_sum_sub_countP f p fun y hy => h y (mem_cons_of_mem _ hy)
    obtain ⟨ha, hp⟩ := h a (by simp)
    rw [abs_le] at ha
    simp only [map_cons, sum_cons, countP_cons]
    cases hpa : p a <;> simp [hpa] at hp ⊢ <;> omega

/-- The product of syllables with a winding of the letter `x` is spelled by empty gaps. -/
theorem syllableVal_replicate (k g : ℤ) (hk : k ≠ 0) :
    syllableProd (replicate (k.natAbs - 1) (decide (0 < k), 0) ++ [(decide (0 < k), g)]) =
      of 0 ^ k * of 1 ^ g := by
  have hval : ∀ e : Bool, ∀ m : ℤ, syllableVal (e, m) =
      (of 0 : FreeGroup (Fin 2)) ^ (bif e then 1 else -1 : ℤ) * of 1 ^ m := by
    intro e m
    cases e <;> simp [syllableVal] <;> rfl
  simp only [syllableProd, map_append, map_replicate, map_cons, map_nil, prod_append,
    prod_replicate, prod_cons, prod_nil, mul_one, hval, zpow_zero, ← zpow_natCast, ← zpow_mul,
    ← mul_assoc, ← zpow_add]
  congr 2
  rcases lt_or_gt_of_ne hk with h | h
  · simp only [show ¬0 < k by omega, decide_false, cond_false]
    omega
  · simp only [h, decide_true, cond_true]
    omega

/-- A list of blocks of empty gaps of one sign, each ended by a gap that is not empty, is tight. -/
theorem eq_of_succPairs_blocks {α : Type*} (σ : α → Bool) (m : α → ℕ) (g : α → ℤ) :
    ∀ {l : List α} {r : Bool × ℤ}, (∀ p ∈ l, g p ≠ 0) →
      ∀ q ∈ (l.flatMap fun p => replicate (m p) (σ p, 0) ++ [(σ p, g p)]).succPairs r,
        q.1.2 = 0 → q.1.1 = q.2.1
  | [], _, _, q, hq, _ => by simp [succPairs] at hq
  | a :: l, r, hg, q, hq, h0 => by
    have hblock : ∀ (j : ℕ) (r : Bool × ℤ),
        ∀ q ∈ (replicate j (σ a, (0 : ℤ)) ++ [(σ a, g a)]).succPairs r,
          q.1.2 = 0 → q.1.1 = q.2.1 := by
      intro j r
      induction j with
      | zero =>
        intro q hq h0
        simp [succPairs] at hq
        subst hq
        exact absurd h0 (hg a (by simp))
      | succ j ih =>
        intro q hq h0
        rw [replicate_succ, cons_append] at hq
        rcases j with - | j
        · simp [succPairs] at hq
          rcases hq with rfl | rfl
          · rfl
          · exact absurd h0 (hg a (by simp))
        · rw [replicate_succ, cons_append, succPairs, mem_cons] at hq
          rcases hq with rfl | hq
          · rfl
          · exact ih q (by rwa [replicate_succ, cons_append]) h0
    simp only [flatMap_cons] at hq
    rcases hl : l.flatMap (fun p => replicate (m p) (σ p, 0) ++ [(σ p, g p)]) with - | ⟨b, l'⟩
    · rw [hl, append_nil] at hq
      exact hblock _ _ q hq h0
    · rw [hl, succPairs_append, mem_append] at hq
      rcases hq with hq | hq
      · exact hblock _ _ q hq h0
      · exact eq_of_succPairs_blocks σ m g (fun p hp => hg p (by simp [hp])) q (hl ▸ hq) h0

/-- **One double winding at most.** In a word of the orbit with two or more gaps, none of them
`0`, `1` or `-1`, the windings of the letter `x` exceed one by one in all. -/
theorem sum_natAbs_sub_one_le {α : Type*} (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ)
    (k g : α → ℤ) {w : List α} (hk : ∀ p ∈ w, k p ≠ 0) (hg : ∀ p ∈ w, g p ≠ 0 ∧ (g p).natAbs ≠ 1)
    (hn : 2 ≤ w.length)
    (h : IsConj ((w.map fun p => of 0 ^ k p * of 1 ^ g p).prod) (φ (of 0 ^ A * of 1 ^ B))) :
    (w.map fun p => (k p).natAbs - 1).sum ≤ 1 := by
  by_contra hlt
  set σ := fun p => decide (0 < k p)
  set s := w.flatMap fun p => replicate ((k p).natAbs - 1) (σ p, 0) ++ [(σ p, g p)] with hs
  have hprod : syllableProd s = (w.map fun p => of 0 ^ k p * of 1 ^ g p).prod := by
    rw [FreeGroup.syllableProd_flatMap]
    exact congrArg List.prod (map_congr_left fun p hp => syllableVal_replicate _ _ (hk p hp))
  have htight : IsTight s := by
    intro q hq h0
    rcases hl : s with - | ⟨b, l⟩
    · simp [hl, cyclicPairs] at hq
    · rw [hl, cyclicPairs, ← hl] at hq
      exact eq_of_succPairs_blocks σ _ g (fun p hp => (hg p hp).1) q hq h0
  have hshape : GapShape s := FreeGroup.gapShape_of_isConj φ A B htight (hprod ▸ h)
  have hmem : ∀ q ∈ s, q.2 = 0 ∨ q.2 ≠ 0 ∧ q.2.natAbs ≠ 1 := by
    intro q hq
    simp only [hs, mem_flatMap, mem_append, mem_replicate, mem_singleton] at hq
    obtain ⟨p, hp, ⟨-, rfl⟩ | rfl⟩ := hq
    exacts [.inl rfl, .inr (hg p hp)]
  have hsign := FreeGroup.sign_eq_of_gapShape hshape fun q hq =>
    (hmem q hq).elim (fun e => by simp [e]) And.right
  have hcount : ∀ l : List α, (∀ p ∈ l, p ∈ w) →
      ((l.flatMap fun p => replicate ((k p).natAbs - 1) (σ p, (0 : ℤ)) ++ [(σ p, g p)]).map
          Prod.snd).countP (· == 0) = (l.map fun p => (k p).natAbs - 1).sum ∧
        ((l.flatMap fun p => replicate ((k p).natAbs - 1) (σ p, (0 : ℤ)) ++ [(σ p, g p)]).map
          Prod.snd).countP (fun z => !(z == 0)) = l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨i1, i2⟩ := ih fun q hq => hl q (mem_cons_of_mem _ hq)
      simp only [flatMap_cons, map_append, countP_append, map_replicate, countP_replicate, map_cons,
        map_nil, countP_cons, countP_nil, i1, i2, sum_cons, length_cons]
      simp [(hg p (hl p (by simp))).1]
      omega
  obtain ⟨hc0, hc1⟩ := hcount w fun _ => id
  have hrange : ∀ a ∈ s.map Prod.snd, ∀ b ∈ s.map Prod.snd, a ≤ b + 2 :=
    (hshape.spread hsign).le_add_two (· == 0) (by rw [hc0]; omega) (by rw [hc1]; omega)
  obtain ⟨q₀, hq₀, hz⟩ : ∃ q ∈ s, q.2 = 0 := by
    obtain ⟨z, hz, hz'⟩ := countP_pos_iff.1
      (show 0 < (s.map Prod.snd).countP (· == 0) by rw [hc0]; omega)
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hz
    exact ⟨q, hq, by simpa using hz'⟩
  obtain ⟨q₁, hq₁, hnz⟩ : ∃ q ∈ s, q.2 ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := countP_pos_iff.1
      (show 0 < (s.map Prod.snd).countP (fun z => !(z == 0)) by rw [hc1]; omega)
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hz
    exact ⟨q, hq, by simpa using hz'⟩
  have htwo : ∀ q ∈ s, q.2 = 0 ∨ q.2 = q₁.2 ∧ (q.2 = 2 ∨ q.2 = -2) := by
    intro q hq
    refine (hmem q hq).imp_right fun ⟨h0, h1⟩ => ?_
    have := hrange _ (mem_map_of_mem hq) _ (mem_map_of_mem hq₀)
    have := hrange _ (mem_map_of_mem hq₀) _ (mem_map_of_mem hq)
    have := hrange _ (mem_map_of_mem hq₁) _ (mem_map_of_mem hq₀)
    have := hrange _ (mem_map_of_mem hq₀) _ (mem_map_of_mem hq₁)
    have := hrange _ (mem_map_of_mem hq₁) _ (mem_map_of_mem hq)
    have := hrange _ (mem_map_of_mem hq) _ (mem_map_of_mem hq₁)
    have := (hmem q₁ hq₁).resolve_left hnz
    omega
  obtain ⟨ψ, hψ⟩ := FreeGroup.exists_mulAut_shift q₀.1 (decide (0 < q₁.2)) 0
  set l := s.map fun q => !(q.2 == 0) with hl
  refine FreeGroup.not_isConj_of_two_gaps (ψ * φ) A B l ?_ ?_ ?_
  · rw [countP_map] at hc1 ⊢
    exact le_of_le_of_eq hn (hc1.symm.trans (countP_congr fun q _ => by simp))
  · rw [countP_map] at hc0 ⊢
    exact le_of_le_of_eq (by omega) (hc0.symm.trans (countP_congr fun q _ => by simp))
  · refine IsConj.trans ?_ (ψ.toMonoidHom.map_isConj (hprod ▸ h))
    refine (congrArg List.prod ?_).trans (map_list_prod ψ.toMonoidHom _).symm ▸ IsConj.refl _
    rw [hl, map_map, map_map, map_map]
    refine map_congr_left fun q hq => ?_
    show syllableVal _ = ψ (syllableVal q)
    rw [show q = (q₀.1, q.2) from Prod.ext (hsign q hq q₀ hq₀) rfl, hψ]
    rcases htwo q hq with e | ⟨e, e'⟩
    · simp [e]
    · rcases e' with e' | e' <;> simp [e', ← e]

/-- **The meridian is level.** Beside a part of residue no unit, a meridian whose word lies in
the orbit of `x ^ A * y ^ B` crosses the first part in one direction with one shift, winding
once. -/
theorem exists_shift_of_isConj (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ)
    {w : List ((ℤ × ℤ) × (ℤ × ℤ))} {a β a' β' P : ℤ}
    (hβ : 2 ≤ β) (ha : IsCoprime a β) (hβ' : 2 ≤ β') (ha' : IsCoprime a' β')
    (hres : ¬β' ∣ a' - 1) (hres' : ¬β' ∣ a' + 1)
    (hw : ∀ p ∈ w, |p.1.1| ≤ 1 ∧ |p.2.1| ≤ 1 ∧ (p.1.1 = 0 → p.1.2 ≠ 0) ∧ (p.2.1 = 0 → p.2.2 ≠ 0))
    (hlink : ∀ p ∈ w, p.1.1 = 0 ∨ p.2.1 = 0 ∨ p.1.1 = p.2.1)
    (hlink' : ∀ q ∈ w.cyclicPairs, q.1.2.1 = 0 ∨ q.2.1.1 = 0 ∨ q.1.2.1 = q.2.1.1)
    (hP : 2 ≤ P)
    (hdir : (w.map fun p => p.1.1).sum = P) (hdir' : (w.map fun p => p.2.1).sum = P)
    (h : IsConj (stepWord a β a' β' w) (φ (of 0 ^ A * of 1 ^ B))) :
    ∃ d, |a + β * d| = 1 ∧ ∀ p ∈ w, p.1 = (1, d) := by
  set k := fun p : (ℤ × ℤ) × (ℤ × ℤ) => stepWinding a β p.1 with hk
  set g := fun p : (ℤ × ℤ) × (ℤ × ℤ) => stepWinding a' β' p.2 with hg
  have hnd : ∀ c : ℤ, 2 ≤ c → c ∣ β' → ¬c ∣ a' := fun c hc h1 h2 => by
    obtain ⟨u, v, huv⟩ := ha'
    have := Int.le_of_dvd one_pos
      (huv ▸ dvd_add (dvd_mul_of_dvd_right h2 u) (dvd_mul_of_dvd_right h1 v))
    omega
  have h5 : 5 ≤ β' := by
    by_contra hlt
    have h2 := hnd 2 le_rfl
    have h3 := hnd 3 (by norm_num)
    interval_cases β'
    · have := h2 (by norm_num); omega
    · have := h3 (by norm_num)
      clear * - this hres hres'
      omega
    · have := h2 (by norm_num); omega
  have hdir1 : ∀ p ∈ w, (p.1.1 = -1 ∨ p.1.1 = 0 ∨ p.1.1 = 1) ∧
      (p.2.1 = -1 ∨ p.2.1 = 0 ∨ p.2.1 = 1) := fun p hp => by
    have h1 := abs_le.1 (hw p hp).1
    have h2 := abs_le.1 (hw p hp).2.1
    omega
  -- windings of the second part are neither zero nor units
  have hg1 : ∀ p ∈ w, g p ≠ 0 ∧ (g p).natAbs ≠ 1 := by
    intro p hp
    rcases (hdir1 p hp).2 with hd | hd | hd <;> simp only [hg, stepWinding, hd]
    · refine ⟨fun h0 => hnd β' hβ' dvd_rfl ⟨p.2.2, by linarith⟩, fun h1 => ?_⟩
      rcases Int.natAbs_eq_iff.1 h1 with h1 | h1
      · exact hres' ⟨p.2.2, by push_cast at h1; linarith⟩
      · exact hres ⟨p.2.2, by push_cast at h1; linarith⟩
    · have := (hw p hp).2.2.2 hd
      rcases lt_or_gt_of_ne this with h' | h'
      · have : β' * p.2.2 ≤ -5 := by nlinarith
        omega
      · have : 5 ≤ β' * p.2.2 := by nlinarith
        omega
    · refine ⟨fun h0 => hnd β' hβ' dvd_rfl ⟨-p.2.2, by linarith⟩, fun h1 => ?_⟩
      rcases Int.natAbs_eq_iff.1 h1 with h1 | h1
      · exact hres ⟨-p.2.2, by push_cast at h1; linarith⟩
      · exact hres' ⟨-p.2.2, by push_cast at h1; linarith⟩
  have hk0 : ∀ p ∈ w, k p ≠ 0 := by
    intro p hp h0
    have hna : ¬β ∣ a := fun hd => by
      obtain ⟨u, v, huv⟩ := ha
      have := Int.le_of_dvd one_pos
        (huv ▸ dvd_add (dvd_mul_of_dvd_right hd u) (dvd_mul_left β v))
      omega
    simp only [hk, stepWinding] at h0
    rcases (hdir1 p hp).1 with hd | hd | hd <;> rw [hd] at h0
    · exact hna ⟨p.1.2, by linarith⟩
    · exact (hw p hp).2.2.1 hd (by nlinarith)
    · exact hna ⟨-p.1.2, by linarith⟩
  -- at most one step winds twice
  have hlong : 2 ≤ w.length := by
    have hsum := sum_le_card_nsmul (w.map fun p => p.1.1) 1
      (by simpa using fun p hp => (abs_le.1 (hw p hp).1).2)
    simp [hdir] at hsum
    omega
  have hexcess := sum_natAbs_sub_one_le φ A B k g hk0 hg1 hlong h
  have hle : ∀ p ∈ w, |stepWinding a β p.1| ≤ 2 := fun p hp => by
    have := (List.le_sum_of_mem (mem_map_of_mem (f := fun p => (k p).natAbs - 1) hp)).trans hexcess
    simp only [hk] at this
    rw [Int.abs_eq_natAbs]
    omega
  have hone : (w.countP fun p => decide (|stepWinding a β p.1| = 2)) ≤ 1 := by
    refine le_trans ?_ hexcess
    clear * - hk
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [countP_cons, map_cons, sum_cons, hk] at ih ⊢
      by_cases c : |stepWinding a β p.1| = 2
      · simp only [c, decide_true, if_true]
        rw [Int.abs_eq_natAbs] at c
        omega
      · simp only [c, decide_false, Bool.false_eq_true, if_false]
        omega
  -- equal windings of crossings of the second part have equal directions
  have hgdir : ∀ p ∈ w, ∀ q ∈ w, g p = g q → p.2.1 = q.2.1 := by
    intro p hp q hq e
    simp only [hg, stepWinding] at e
    have h1 : ¬β' ∣ a' := hnd β' hβ' dvd_rfl
    have h2 : ¬β' ∣ 2 * a' := fun hd => by
      have := Int.le_of_dvd two_pos (ha'.symm.dvd_of_dvd_mul_right hd)
      omega
    rcases (hdir1 p hp).2 with c | c | c <;> rcases (hdir1 q hq).2 with c' | c' | c' <;>
      rw [c, c'] at e <;> rw [c, c'] <;> exfalso <;>
      first
        | exact h1 ⟨p.2.2 - q.2.2, by linarith⟩
        | exact h1 ⟨q.2.2 - p.2.2, by linarith⟩
        | exact h2 ⟨p.2.2 - q.2.2, by linarith⟩
        | exact h2 ⟨q.2.2 - p.2.2, by linarith⟩
  have hval : ∀ e : Bool, ∀ m : ℤ, syllableVal (e, m) =
      (of 0 : FreeGroup (Fin 2)) ^ (bif e then 1 else -1 : ℤ) * of 1 ^ m := by
    intro e m
    cases e <;> simp [syllableVal] <;> rfl
  set σ := fun p => decide (0 < k p) with hσ
  by_cases htwo : ∃ p ∈ w, |k p| = 2
  · -- one step winds twice
    exfalso
    obtain ⟨p₀, hp₀, hk₀⟩ := htwo
    obtain ⟨u, t, rfl⟩ := append_of_mem hp₀
    have hmem : ∀ p, p ∈ t ++ u → p ∈ u ++ p₀ :: t := fun p => by simp; tauto
    have hthin : ∀ p ∈ t ++ u, |k p| = 1 := fun p hp => by
      have h1 := abs_le.1 (hle p (hmem p hp))
      have h2 := hk0 p (hmem p hp)
      rw [countP_append, countP_cons] at hone
      simp only [hk] at hk₀ h2 ⊢
      simp only [hk₀, decide_true, if_pos] at hone
      have h3 : ¬|stepWinding a β p.1| = 2 := fun h4 => by
        rcases mem_append.1 hp with h5 | h5 <;>
        · have := (countP_pos_iff
            (p := fun q : (ℤ × ℤ) × (ℤ × ℤ) => decide (|stepWinding a β q.1| = 2))).2
              ⟨p, h5, decide_eq_true h4⟩
          omega
      rcases abs_cases (stepWinding a β p.1) with h6 | h6 <;> omega
    let s : List (Bool × ℤ) := (σ p₀, 0) :: (σ p₀, g p₀) :: (t ++ u).map fun p => (σ p, g p)
    have hsw : ∀ q ∈ (σ p₀, g p₀) :: (t ++ u).map fun p => (σ p, g p),
        q.2 ≠ 0 ∧ q.2.natAbs ≠ 1 := by
      intro q hq
      rcases mem_cons.1 hq with rfl | hq
      · exact hg1 p₀ hp₀
      · obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
        exact hg1 p (hmem p hp)
    have htight : IsTight s := by
      intro q hq h0
      simp only [s, cyclicPairs, succPairs, mem_cons] at hq
      rcases hq with rfl | hq
      · rfl
      · exact absurd h0 (hsw _ (mem_of_mem_succPairs hq).1).1
    have hconj : IsConj (syllableProd s) (stepWord a β a' β' (u ++ p₀ :: t)) := by
      have hf : syllableProd ((t ++ u).map fun p => (σ p, g p)) =
          ((t ++ u).map fun p => of 0 ^ k p * of 1 ^ g p).prod := by
        rw [syllableProd, map_map]
        refine congrArg List.prod (map_congr_left fun p hp => ?_)
        rw [Function.comp_apply, hval]
        congr 2
        have := hthin p hp
        rcases abs_cases (k p) with h6 | h6 <;> simp only [hσ] <;>
          by_cases h7 : 0 < k p <;> simp [h7] <;> omega
      refine isConj_iff.2 ⟨(u.map fun p => of 0 ^ k p * of 1 ^ g p).prod, ?_⟩
      simp only [s, FreeGroup.syllableProd_cons, hval, zpow_zero, mul_one]
      rw [hf]
      simp only [stepWord, map_append, map_cons, prod_append, prod_cons, hg, hk]
      rcases abs_cases (k p₀) with h6 | h6
      · simp only [hσ, show 0 < k p₀ by omega, decide_true, cond_true, zpow_one]
        rw [show stepWinding a β p₀.1 = 2 by simp only [hk] at h6 hk₀; omega, zpow_two]
        group
      · simp only [hσ, show ¬0 < k p₀ by omega, decide_false, cond_false]
        rw [show stepWinding a β p₀.1 = -2 by simp only [hk] at h6 hk₀; omega]
        group
    have hshape : GapShape s := FreeGroup.gapShape_of_isConj φ A B htight (hconj.trans h)
    have hsign := FreeGroup.sign_eq_of_gapShape hshape fun q hq => by
      rcases mem_cons.1 hq with rfl | hq
      · simp
      · exact (hsw q hq).2
    have hspread := hshape.spread hsign
    -- all windings of the second part are equal
    have hG : ∀ p ∈ u ++ p₀ :: t, g p ∈ g p₀ :: (t ++ u).map g := fun p hp => by
      have : p = p₀ ∨ p ∈ t ++ u := by simp at hp ⊢; tauto
      rcases this with rfl | h'
      · simp
      · exact mem_cons_of_mem _ (mem_map_of_mem h')
    have hs' : s.map Prod.snd = 0 :: g p₀ :: (t ++ u).map g := by
      simp [s, Function.comp_def]
    rw [hs'] at hspread
    have heq : ∀ p ∈ u ++ p₀ :: t, g p = g p₀ := by
      intro p hp
      obtain ⟨h0, h1⟩ := hg1 p hp
      obtain ⟨h0', h1'⟩ := hg1 p₀ hp₀
      rcases hspread with hr | ⟨n, x, y, hperm⟩
      · have e1 := hr _ (mem_cons_of_mem _ (hG p hp)) 0 (by simp)
        have e2 := hr 0 (by simp) _ (mem_cons_of_mem _ (hG p hp))
        have e3 := hr (g p₀) (by simp) 0 (by simp)
        have e4 := hr 0 (by simp) (g p₀) (by simp)
        have e5 := hr _ (mem_cons_of_mem _ (hG p hp)) (g p₀) (by simp)
        have e6 := hr (g p₀) (by simp) _ (mem_cons_of_mem _ (hG p hp))
        omega
      · have hmemG : ∀ z ∈ g p₀ :: (t ++ u).map g, z = y ∨ z = x := fun z hz => by
          have := hperm.mem_iff.1 (mem_cons_of_mem 0 hz)
          simp at this
          tauto
        by_cases hy : y = 0
        · rcases hmemG _ (hG p hp) with e | e
          · exact absurd (e.trans hy) h0
          · rcases hmemG (g p₀) (by simp) with e' | e'
            · exact absurd (e'.trans hy) h0'
            · exact e.trans e'.symm
        · have hx : x = 0 := by
            have := hperm.mem_iff.1 (mem_cons_self (a := (0 : ℤ)))
            simp at this
            omega
          rcases hmemG _ (hG p hp) with e | e
          · rcases hmemG (g p₀) (by simp) with e' | e'
            · exact e.trans e'.symm
            · exact absurd (e'.trans hx) h0'
          · exact absurd (e.trans hx) h0
    have hu : ∀ p ∈ u ++ p₀ :: t, p.2.1 = p₀.2.1 := fun p hp => hgdir p hp p₀ hp₀ (heq p hp)
    have hlen : P = (u ++ p₀ :: t).length * p₀.2.1 := by
      rw [← hdir', ← countP_true,
        sum_map_eq_countP_mul (fun p => p.2.1) (fun _ => true) p₀.2.1 fun p hp => hu p hp]
    have hnn : (1 : ℤ) ≤ (u ++ p₀ :: t).length := by simp; omega
    have hu0 : p₀.2.1 = 1 := by rcases (hdir1 p₀ hp₀).2 with c | c | c <;> rw [c] at hlen <;> omega
    rw [hu0, mul_one] at hlen
    have hall := eq_one_of_sum_eq_length (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1)
      (fun p hp => (abs_le.1 (hw p hp).1).2) (hdir.trans hlen)
    obtain ⟨p, hp⟩ : ∃ p, p ∈ t ++ u := by
      rcases h' : t ++ u with - | ⟨p, l⟩
      · obtain ⟨rfl, rfl⟩ := append_eq_nil_iff.1 h'
        simp at hlen
        omega
      · exact ⟨p, by simp⟩
    have hsame : σ p = σ p₀ := hsign (σ p, g p)
      (mem_cons_of_mem _ (mem_cons_of_mem _ (mem_map.2 ⟨p, hp, rfl⟩))) (σ p₀, 0) mem_cons_self
    have e : k p₀ - k p = β * (p₀.1.2 - p.1.2) := by
      simp only [hk, stepWinding, hall p₀ hp₀, hall p (hmem p hp)]
      ring
    have h1 := hthin p hp
    have hdvd : β ∣ k p₀ - k p := ⟨_, e⟩
    simp only [hσ, decide_eq_decide] at hsame
    have : (k p₀ - k p).natAbs = 1 := by
      rcases abs_cases (k p₀) with h6 | h6 <;> rcases abs_cases (k p) with h7 | h7 <;> omega
    have := Int.le_of_dvd (by omega) (Int.natCast_one ▸ this ▸ Int.dvd_natAbs.2 hdvd)
    omega
  · -- all steps wind once
    push Not at htwo
    have hthin : ∀ p ∈ w, |k p| = 1 := fun p hp => by
      have h1 := hle p hp
      have h2 := hk0 p hp
      have h3 := htwo p hp
      simp only [hk] at h2 h3 ⊢
      rcases abs_cases (stepWinding a β p.1) with h6 | h6 <;> omega
    have hsyl : syllableProd (w.map fun p => (σ p, g p)) = stepWord a β a' β' w := by
      rw [syllableProd, map_map, stepWord]
      refine congrArg List.prod (map_congr_left fun p hp => ?_)
      rw [Function.comp_apply, hval]
      congr 2
      have := hthin p hp
      simp only [hσ, hk] at this ⊢
      rcases abs_cases (stepWinding a β p.1) with h6 | h6 <;>
        by_cases h7 : 0 < stepWinding a β p.1 <;> simp [h7] <;> omega
    have htight : IsTight (w.map fun p => (σ p, g p)) := fun q hq h0 => by
      obtain ⟨p, hp, e⟩ := mem_map.1 (mem_of_mem_cyclicPairs hq).1
      exact absurd (show g p = 0 by rw [← h0, ← e]) (hg1 p hp).1
    have hshape := FreeGroup.gapShape_of_isConj φ A B htight (hsyl ▸ h)
    have hsign := FreeGroup.sign_eq_of_gapShape hshape fun q hq => by
      obtain ⟨p, hp, rfl⟩ := mem_map.1 hq
      exact (hg1 p hp).2
    obtain ⟨p₁, hp₁⟩ : ∃ p, p ∈ w := by
      rcases w with - | ⟨p, w⟩
      · simp at hdir; omega
      · exact ⟨p, by simp⟩
    have hkk : ∀ p ∈ w, k p = k p₁ := fun p hp => by
      have e : σ p = σ p₁ := hsign (σ p, g p) (mem_map.2 ⟨p, hp, rfl⟩) (σ p₁, g p₁)
        (mem_map.2 ⟨p₁, hp₁, rfl⟩)
      simp only [hσ, decide_eq_decide] at e
      have h1 := hthin p hp
      have h2 := hthin p₁ hp₁
      rcases abs_cases (k p) with h6 | h6 <;> rcases abs_cases (k p₁) with h7 | h7 <;> omega
    have hq0 : ∀ p ∈ w, p.1.1 = 1 ∨ p.1.1 = -1 := fun p hp => by
      rcases (hdir1 p hp).1 with c | c | c
      · exact .inr c
      · have h1 := hthin p hp
        simp only [hk, stepWinding, c, mul_zero, zero_add, abs_mul] at h1
        have := Int.eq_one_of_mul_eq_one_right (abs_nonneg β) h1
        rw [abs_of_pos (by omega)] at this
        omega
      · exact .inl c
    by_cases hdirs : ∀ p ∈ w, p.1.1 = 1
    · refine ⟨p₁.1.2, by simpa [hk, stepWinding, hdirs p₁ hp₁] using hthin p₁ hp₁,
        fun p hp => Prod.ext (hdirs p hp) ?_⟩
      have e := hkk p hp
      simp only [hk, stepWinding, hdirs p hp, hdirs p₁ hp₁] at e
      exact mul_left_cancel₀ (show β ≠ 0 by omega) (by linarith)
    exfalso
    push Not at hdirs
    obtain ⟨pm, hpm, hm⟩ := hdirs
    have hm' : pm.1.1 = -1 := (hq0 pm hpm).resolve_left hm
    obtain ⟨pp, hpp, hp'⟩ : ∃ p ∈ w, p.1.1 = 1 := by
      by_contra hno
      push Not at hno
      have := sum_map_eq_countP_mul (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1) (fun _ => true) (-1)
        (l := w) fun p hp => (hq0 p hp).resolve_left (hno p hp)
      rw [hdir] at this
      omega
    have hβ2 : β = 2 := by
      have e : k pp = k pm := (hkk pp hpp).trans (hkk pm hpm).symm
      simp only [hk, stepWinding, hp', hm'] at e
      have hd : β ∣ a * 2 := ⟨pm.1.2 - pp.1.2, by linarith⟩
      have := Int.le_of_dvd two_pos (ha.symm.dvd_of_dvd_mul_left hd)
      omega
    set cr := fun p : (ℤ × ℤ) × (ℤ × ℤ) => decide (p.2.1 ≠ 0) with hcr
    -- crossings and returns of the second part
    have hsplit : (w.countP cr : ℤ) + w.countP (fun p => !cr p) = w.length := by
      have := w.length_eq_countP_add_countP cr
      have hnot : (fun p => decide ¬cr p = true) = fun p => !cr p := by
        funext p; cases cr p <;> rfl
      rw [hnot] at this
      omega
    have heven : (2 : ℤ) ∣ w.countP fun p => !cr p := by
      obtain ⟨c₁, e₁⟩ := two_dvd_sum_sub_countP (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.1.1)
        (fun _ => true) (l := w) fun p hp => ⟨(hw p hp).1, by
          rcases hq0 p hp with c | c <;> simp [c]⟩
      obtain ⟨c₂, e₂⟩ := two_dvd_sum_sub_countP (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1) cr
        (l := w) fun p hp => ⟨(hw p hp).2.1, by simp [hcr]⟩
      rw [hdir, countP_true] at e₁
      rw [hdir'] at e₂
      exact ⟨c₂ - c₁, by omega⟩
    have hret : 2 ≤ w.countP fun p => !cr p := by
      by_contra hlt
      have h0 : w.countP (fun p => !cr p) = 0 := by omega
      rw [countP_eq_zero] at h0
      have hcross : ∀ p ∈ w, p.2.1 ≠ 0 := fun p hp => by simpa [hcr] using h0 p hp
      rcases w with - | ⟨p₂, w⟩
      · simp at hp₁
      have key : ∀ p ∈ p₂ :: w, p.1.1 = p₂.1.1 := eq_of_succPairs fun q hq => by
        have hq1 : q.1 ∈ p₂ :: w := (mem_of_mem_succPairs hq).1
        have hq2 : q.2 ∈ p₂ :: w := (mem_of_mem_cyclicPairs (l := p₂ :: w) hq).2
        have := hcross _ hq1
        rcases hlink _ hq1 with c | c | c
        · rcases hq0 _ hq1 with e | e <;> omega
        · omega
        · rcases hlink' q hq with c' | c' | c'
          · omega
          · rcases hq0 _ hq2 with e | e <;> omega
          · omega
      have := (key pp hpp).trans (key pm hpm).symm
      omega
    have hcrP : 2 ≤ w.countP cr := by
      by_contra hlt
      have hb : ∀ l : List ((ℤ × ℤ) × (ℤ × ℤ)), (∀ p ∈ l, |p.2.1| ≤ 1) →
          (l.map fun p => p.2.1).sum ≤ l.countP cr := by
        intro l hl
        induction l with
        | nil => simp
        | cons p l ih =>
          have i := ih fun q hq => hl q (mem_cons_of_mem _ hq)
          have h1 := (abs_le.1 (hl p (by simp))).2
          simp only [map_cons, sum_cons, countP_cons]
          by_cases hc : p.2.1 = 0 <;> simp [hcr, hc] at i ⊢ <;> omega
      have := hb w fun p hp => (hw p hp).2.1
      omega
    have hmult : ∀ p ∈ w, (β' ∣ g p ↔ cr p = false) := fun p hp => by
      simp only [hg, hcr, stepWinding, decide_eq_false_iff_not, not_not]
      refine ⟨fun hd => ?_, fun c => ⟨p.2.2, by rw [c]; ring⟩⟩
      rcases (hdir1 p hp).2 with c | c | c
      · exact absurd ((dvd_add_left (dvd_mul_right β' p.2.2)).1 hd) (by
          rw [c, mul_neg_one, dvd_neg]; exact hnd β' hβ' dvd_rfl)
      · exact c
      · exact absurd ((dvd_add_left (dvd_mul_right β' p.2.2)).1 hd) (by
          rw [c, mul_one]; exact hnd β' hβ' dvd_rfl)
    have hrange : ∀ p ∈ w, ∀ q ∈ w, g p ≤ g q + 2 := by
      have hs := hshape.spread hsign
      rw [map_map] at hs
      have hfn : (Prod.snd ∘ fun p : (ℤ × ℤ) × (ℤ × ℤ) => (σ p, g p)) = g := rfl
      rw [hfn] at hs
      intro p hp q hq
      refine hs.le_add_two (fun z => decide (β' ∣ z)) ?_ ?_ _ (mem_map_of_mem hp) _
        (mem_map_of_mem hq) <;> rw [countP_map]
      · refine hret.trans (countP_congr fun x hx => ?_).le
        simp [hmult x hx]
      · refine hcrP.trans (countP_congr fun x hx => ?_).le
        simp [hmult x hx]
    -- one winding of returns and one of crossings, two apart
    obtain ⟨r₀, hr₀, hr₀'⟩ := countP_pos_iff.1
      (show 0 < w.countP (fun p => !cr p) by omega)
    obtain ⟨c₀, hc₀, hc₀'⟩ := countP_pos_iff.1 (show 0 < w.countP cr by omega)
    have hr₀0 : r₀.2.1 = 0 := by simpa [hcr] using hr₀'
    have hc₀0 : c₀.2.1 ≠ 0 := by simpa [hcr] using hc₀'
    have hrets : ∀ p ∈ w, p.2.1 = 0 → p.2.2 = r₀.2.2 := fun p hp c => by
      have e1 := hrange p hp r₀ hr₀
      have e2 := hrange r₀ hr₀ p hp
      simp only [hg, stepWinding, c, hr₀0] at e1 e2
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · nlinarith
      · nlinarith
    have hfar : ∀ p ∈ w, p.2.1 ≠ 0 → g p - g r₀ = 2 ∨ g p - g r₀ = -2 := fun p hp c => by
      have e1 := hrange p hp r₀ hr₀
      have e2 := hrange r₀ hr₀ p hp
      have hno : ∀ z : ℤ, z.natAbs ≤ 1 → g p - g r₀ ≠ z := by
        intro z hz e
        simp only [hg, stepWinding, hr₀0, mul_zero, zero_add] at e
        have hd : β' ∣ a' * p.2.1 - z := ⟨r₀.2.2 - p.2.2, by linarith⟩
        rcases (hdir1 p hp).2 with c' | c' | c'
        · rw [c'] at hd
          obtain ⟨c₁, hc₁⟩ := hd
          rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl
          · exact hres ⟨-c₁, by linarith⟩
          · exact hnd β' hβ' dvd_rfl ⟨-c₁, by linarith⟩
          · exact hres' ⟨-c₁, by linarith⟩
        · exact c c'
        · rw [c', mul_one] at hd
          rcases (show z = -1 ∨ z = 0 ∨ z = 1 by omega) with rfl | rfl | rfl
          · exact hres' (by simpa using hd)
          · exact hnd β' hβ' dvd_rfl (by simpa using hd)
          · exact hres hd
      have := hno (g p - g r₀)
      omega
    have hcrs : ∀ p ∈ w, p.2.1 ≠ 0 → g p = g c₀ := fun p hp c => by
      have e1 := hrange p hp c₀ hc₀
      have e2 := hrange c₀ hc₀ p hp
      have e3 := hfar p hp c
      have e4 := hfar c₀ hc₀ hc₀0
      omega
    have hgr : ∀ p ∈ w, p.2.1 = 0 → g p = g r₀ := fun p hp c => by
      simp only [hg, stepWinding, c, hr₀0, hrets p hp c]
    obtain ⟨ψ, hψ⟩ := FreeGroup.exists_mulAut_shift (σ p₁) (decide (g c₀ - g r₀ = 2)) (g r₀)
    have hl : syllableProd ((w.map cr).map fun b => (true, (bif b then 2 else 0 : ℤ))) =
        ψ (stepWord a β a' β' w) := by
      rw [← hsyl, syllableProd, syllableProd, map_map, map_map, map_list_prod, map_map, map_map]
      refine congrArg List.prod (map_congr_left fun p hp => ?_)
      have e : σ p = σ p₁ := hsign (σ p, g p) (mem_map.2 ⟨p, hp, rfl⟩) (σ p₁, g p₁)
        (mem_map.2 ⟨p₁, hp₁, rfl⟩)
      simp only [Function.comp_apply, e, hψ]
      by_cases c : p.2.1 = 0
      · rw [show cr p = false by simp [hcr, c], hgr p hp c]
        cases decide (g c₀ - g r₀ = 2) <;> simp
      · rw [show cr p = true by simp [hcr, c], hcrs p hp c]
        rcases hfar c₀ hc₀ hc₀0 with e' | e' <;> simp [e']
        congr 2
        omega
    exact FreeGroup.not_isConj_of_two_gaps (ψ * φ) A B (w.map cr)
      (by rw [countP_map]; exact hcrP) (by rw [countP_map]; exact hret)
      (hl ▸ ψ.toMonoidHom.map_isConj h)

end Manifold3.SeifertIsotopy
