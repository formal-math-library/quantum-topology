import Canon.Lemmas.Subfactor.ADE.ArmGraph
import Canon.Lemmas.Subfactor.ADE.CupInsertion

/-!
# The cap-free eigenfunction of a fork

On the fork with a path of `p` edges and two tips at height `k = p + 1`, `k` even, give a visit of
a tip at the place `t` the phase `t + 2 u` modulo `4`, where `u` tells the two tips apart. The
function that is `i ^ (∑ heights + phase)` on the closed walks of length `2 k` whose visits all
have the same phase, with at least one visit, and `0` elsewhere, is killed by every cap and has
eigenvalue `-i` under rotation. It comes from the signed lifts to the path with `2 k + 1` vertices.

## Main definitions

* `Subfactor.Fork.field`: the function.
-/

open Finset

namespace Subfactor

namespace Fork

variable {p : ℕ}

/-- The height of a vertex of the fork. -/
def ht (v : Fin (p + 1 + 1 + 1)) : ℕ := armHeight p 1 v.val

/-- The two tips are told apart by `0` and `2`. -/
def colour (v : Fin (p + 1 + 1 + 1)) : ZMod 4 := if v.val = p + 2 then 2 else 0

/-- The phase of a visit. -/
def phase (h4 : 4 ∣ 2 * (p + 1)) (v : Fin (p + 1 + 1 + 1)) (t : ZMod (2 * (p + 1))) : ZMod 4 :=
  ZMod.castHom h4 (ZMod 4) t + colour v

/-- Adjacency of the fork. -/
abbrev Adj (a b : Fin (p + 1 + 1 + 1)) : Prop := ArmRel p 1 a.val b.val

/-- All visits of tips have the phase `c`. -/
def Consistent (h4 : 4 ∣ 2 * (p + 1)) (l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1))
    (c : ZMod 4) : Prop :=
  ∀ t, ht (l t) = p + 1 → phase h4 (l t) t = c

/-- The value at the walk for the common phase `c` of its visits. -/
noncomputable def value (l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)) (c : ZMod 4) : ℂ :=
  Complex.I ^ (((∑ t, ht (l t) : ℕ) : ZMod 4) + c).val

/-- **The function.** -/
noncomputable def field (h4 : 4 ∣ 2 * (p + 1)) (l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)) : ℂ :=
  open Classical in
  if h : CupInsertion.IsClosedWalk Adj l ∧
      ∃ s, ht (l s) = p + 1 ∧ Consistent h4 l (phase h4 (l s) s) then
    value l (phase h4 (l h.2.choose) h.2.choose)
  else 0

/-- On a closed walk whose visits of tips all have the phase `c` the function has the value for
`c`. -/
theorem field_of_visit (h4 : 4 ∣ 2 * (p + 1)) {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)}
    (hl : CupInsertion.IsClosedWalk Adj l) {s : ZMod (2 * (p + 1))} {c : ZMod 4}
    (hs : ht (l s) = p + 1) (hc : Consistent h4 l c) : field h4 l = value l c := by
  have h : CupInsertion.IsClosedWalk Adj l ∧
      ∃ s, ht (l s) = p + 1 ∧ Consistent h4 l (phase h4 (l s) s) :=
    ⟨hl, s, hs, by rwa [hc s hs]⟩
  rw [field, dif_pos h, hc _ h.2.choose_spec.1]

/-- The function vanishes on a walk without a common phase of its visits. -/
theorem field_eq_zero (h4 : 4 ∣ 2 * (p + 1)) {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)}
    (h : ∀ s, ht (l s) = p + 1 → ¬ Consistent h4 l (phase h4 (l s) s)) : field h4 l = 0 :=
  dif_neg fun hh => h hh.2.choose hh.2.choose_spec.1 hh.2.choose_spec.2

/-- Where the function is not zero there is a closed walk with a visit of a common phase. -/
theorem exists_of_field_ne_zero (h4 : 4 ∣ 2 * (p + 1))
    {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)} (h : field h4 l ≠ 0) :
    CupInsertion.IsClosedWalk Adj l ∧
      ∃ s, ht (l s) = p + 1 ∧ Consistent h4 l (phase h4 (l s) s) := by
  by_contra hn
  exact h (dif_neg hn)

/-- Along a closed walk the height changes by at most one at each step. -/
theorem ht_add_le {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)}
    (hl : CupInsertion.IsClosedWalk Adj l) (a : ZMod (2 * (p + 1))) :
    ∀ d : ℕ, ht (l (a + d)) ≤ ht (l a) + d ∧ ht (l a) ≤ ht (l (a + d)) + d
  | 0 => by simp
  | d + 1 => by
    obtain ⟨h1, h2⟩ := ht_add_le hl a d
    have hs : ht (l (a + (d + 1 : ℕ))) = ht (l (a + d)) + 1 ∨
        ht (l (a + d)) = ht (l (a + (d + 1 : ℕ))) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact (hl _).step
    omega

/-- The heights are at most that of the tips. -/
theorem ht_le (v : Fin (p + 1 + 1 + 1)) : ht v ≤ p + 1 := by
  have := v.isLt
  unfold ht armHeight
  split_ifs <;> omega

/-- Two vertices of the fork are adjacent exactly when their heights differ by one. -/
theorem adj_iff (a b : Fin (p + 1 + 1 + 1)) :
    Adj a b ↔ (ht b = ht a + 1 ∨ ht a = ht b + 1) := by
  have := a.isLt
  have := b.isLt
  simp only [Adj, ht, armHeight, ArmRel]
  split_ifs <;> omega

/-- Below the tips a height determines the vertex. -/
theorem eq_of_ht_eq {a b : Fin (p + 1 + 1 + 1)} (h : ht a = ht b) (ha : ht a ≤ p) : a = b := by
  have := a.isLt
  have := b.isLt
  refine Fin.ext ?_
  unfold ht armHeight at h ha
  split_ifs at h ha <;> omega

/-- The vertex of height `i ≤ p`. -/
def low (p : ℕ) (i : ℕ) : Fin (p + 1 + 1 + 1) := if h : i ≤ p then ⟨i, by omega⟩ else 0

/-- The vertex of height `i` has the height `i`. -/
theorem ht_low {i : ℕ} (h : i ≤ p) : ht (low p i) = i := by
  simp [low, h, ht, armHeight]
  omega

/-- The two tips. -/
def tip (p : ℕ) (u : Bool) : Fin (p + 1 + 1 + 1) :=
  if u then ⟨p + 2, by omega⟩ else ⟨p + 1, by omega⟩

/-- A tip has the height `p + 1`. -/
theorem ht_tip (u : Bool) : ht (tip p u) = p + 1 := by
  cases u <;> simp [tip, ht, armHeight]

/-- The vertices at the top height are the two tips. -/
theorem eq_tip {v : Fin (p + 1 + 1 + 1)} (h : ht v = p + 1) :
    v = tip p false ∨ v = tip p true := by
  have := v.isLt
  simp only [tip, Fin.ext_iff, Bool.false_eq_true, if_false, if_true]
  unfold ht armHeight at h
  split_ifs at h <;> omega

/-- The colours of the tips are `0` and `2`. -/
theorem colour_tip (u : Bool) : colour (tip p u) = if u then 2 else 0 := by
  cases u <;> simp [tip, colour]

/-- Powers of `i` with exponents modulo `4`. -/
theorem I_pow_val_add (a b : ZMod 4) :
    Complex.I ^ (a + b).val = Complex.I ^ a.val * Complex.I ^ b.val := by
  rw [ZMod.val_add, ← Complex.I_pow_eq_pow_mod, pow_add]

/-- Adding two to the exponent changes the sign. -/
theorem I_pow_add_two (z : ZMod 4) :
    Complex.I ^ z.val + Complex.I ^ (z + 2).val = 0 := by
  rw [I_pow_val_add, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
  ring

/-- Raising one height by two changes the sign of the value. -/
theorem value_update_add {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)}
    {t : ZMod (2 * (p + 1))} {b b' : Fin (p + 1 + 1 + 1)} (h : ht b' = ht b + 2) (c : ZMod 4) :
    value (Function.update l t b) c + value (Function.update l t b') c = 0 := by
  have hsum : ∀ e, (∑ s, ht (Function.update l t e s) : ℕ) =
      ht e + ∑ s ∈ univ.erase t, ht (l s) := by
    intro e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  simp only [value, hsum, h]
  push_cast
  refine Eq.trans ?_ (I_pow_add_two ((ht b : ZMod 4) + (∑ s ∈ univ.erase t, (ht (l s) :
      ZMod 4)) + c))
  congr 3
  ring

/-- **Every cap kills the function.** -/
theorem field_cap (h4 : 4 ∣ 2 * (p + 1)) (l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1))
    (t : ZMod (2 * (p + 1))) (hl : l (t - 1) = l (t + 1)) :
    ∑ b, field h4 (Function.update l t b) = 0 := by
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · norm_num at h4
    · exact h
  have : Fact (1 < 2 * (p + 1)) := ⟨by omega⟩
  have hm : t - 1 ≠ t := fun h => one_ne_zero (sub_eq_self.mp h)
  have hp' : t + 1 ≠ t := fun h => one_ne_zero (add_eq_left.mp h)
  by_cases hall : ∀ b, field h4 (Function.update l t b) = 0
  · exact Finset.sum_eq_zero fun b _ => hall b
  push Not at hall
  obtain ⟨b₀, hb₀⟩ := hall
  obtain ⟨hw₀, s₀, hs₀, hc₀⟩ := exists_of_field_ne_zero h4 hb₀
  set c := l (t + 1) with hc
  have hupd : ∀ b s, s ≠ t → Function.update l t b s = l s := fun b s h =>
    Function.update_of_ne h _ _
  have hwb : ∀ b, CupInsertion.IsClosedWalk Adj (Function.update l t b) ↔ Adj b c := by
    intro b
    refine ⟨fun h => ?_, fun h i => ?_⟩
    · simpa [hupd _ _ hp', hc] using h t
    · by_cases hi : i = t
      · subst hi
        rw [Function.update_self, hupd _ _ hp']
        exact h
      · by_cases hi' : i + 1 = t
        · rw [hupd _ _ hi, hi', Function.update_self, show i = t - 1 from eq_sub_of_add_eq hi', hl]
          exact h.symm
        · have := hw₀ i
          rw [hupd _ _ hi, hupd _ _ hi'] at this ⊢
          exact this
  have hb₀c : Adj b₀ c := (hwb b₀).mp hw₀
  -- a vertex of height zero and a tip cannot both be neighbours of the cap
  have hctip : ht c ≠ p + 1 := by
    intro h
    have e1 := hc₀ (t - 1) (by rw [hupd _ _ hm, hl]; exact h)
    have e2 := hc₀ (t + 1) (by rw [hupd _ _ hp']; exact h)
    rw [hupd _ _ hm, hl] at e1
    rw [hupd _ _ hp'] at e2
    have := e2.trans e1.symm
    simp only [phase, map_add, map_sub, map_one] at this
    have h20 : (2 : ZMod 4) = 0 := by linear_combination this
    exact absurd h20 (by decide)
  have hczero : ht c ≠ 0 := by
    intro h
    set W := Function.update l t b₀ with hW
    have hW1 : ht (W (t + 1)) = 0 := by rw [hW, hupd _ _ hp']; exact h
    have hW2 : ht (W (t - 1)) = 0 := by rw [hW, hupd _ _ hm, hl]; exact h
    have hs1 : (t + 1) + ((s₀ - (t + 1)).val : ZMod (2 * (p + 1))) = s₀ := by
      rw [ZMod.natCast_zmod_val]; ring
    have hd1 := (ht_add_le hw₀ (t + 1) (s₀ - (t + 1)).val).1
    rw [hs1, hs₀, hW1] at hd1
    have hlt := ZMod.val_lt (s₀ - (t + 1))
    have hne : (s₀ - (t + 1)).val ≠ 2 * (p + 1) - 1 := by
      intro he
      have : s₀ = t := by
        rw [← hs1, he, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
        ring
      rw [this, hW, Function.update_self] at hs₀
      have := (adj_iff b₀ c).mp hb₀c
      omega
    have hd2 := (ht_add_le hw₀ s₀ (2 * (p + 1) - 2 - (s₀ - (t + 1)).val)).2
    have hs2 : s₀ + ((2 * (p + 1) - 2 - (s₀ - (t + 1)).val : ℕ) : ZMod (2 * (p + 1))) = t - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_zmod_val,
        ZMod.natCast_self]
      push_cast
      ring
    rw [hs2, hs₀, hW2] at hd2
    omega
  have hcle : ht c ≤ p := by have := ht_le c; omega
  by_cases hbranch : ht c = p
  · -- the cap is at the branch
    have hnb : ∀ b, Adj b c ↔ b = low p (p - 1) ∨ b = tip p false ∨ b = tip p true := by
      intro b
      rw [adj_iff, hbranch]
      constructor
      · rintro (h | h)
        · exact .inl (eq_of_ht_eq (by rw [ht_low (by omega)]; omega) (by omega))
        · exact .inr (eq_tip h)
      · rintro (rfl | rfl | rfl)
        · rw [ht_low (by omega)]; omega
        · rw [ht_tip]; omega
        · rw [ht_tip]; omega
    have hd1 : low p (p - 1) ≠ tip p false := fun h => by
      have := congrArg ht h; rw [ht_low (by omega), ht_tip] at this; omega
    have hd2 : low p (p - 1) ≠ tip p true := fun h => by
      have := congrArg ht h; rw [ht_low (by omega), ht_tip] at this; omega
    have hd3 : tip p false ≠ tip p true := by simp [tip, Fin.ext_iff]
    rw [← Finset.sum_subset (Finset.subset_univ {low p (p - 1), tip p false, tip p true})
      (fun b _ hb => by
        by_contra h
        have := (hnb b).mp ((hwb b).mp (exists_of_field_ne_zero h4 h).1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        exact hb this),
      Finset.sum_insert (by simp [hd1, hd2]), Finset.sum_insert (by simp [hd3]),
      Finset.sum_singleton]
    have hwlow := (hwb (low p (p - 1))).mpr ((hnb _).mpr (.inl rfl))
    have hwtip : ∀ u, CupInsertion.IsClosedWalk Adj (Function.update l t (tip p u)) := fun u =>
      (hwb _).mpr ((hnb _).mpr (by cases u <;> simp))
    have hphase : phase h4 (tip p true) t = phase h4 (tip p false) t + 2 := by
      simp [phase, colour_tip]
    by_cases hoth : ∃ s, s ≠ t ∧ ht (l s) = p + 1
    · obtain ⟨s, hst, hs⟩ := hoth
      set ph := phase h4 (l s) s with hph
      by_cases hcons : ∀ s', s' ≠ t → ht (l s') = p + 1 → phase h4 (l s') s' = ph
      · have hlowc : Consistent h4 (Function.update l t (low p (p - 1))) ph := by
          intro s' hs'
          by_cases he : s' = t
          · rw [he, Function.update_self, ht_low (by omega)] at hs'; omega
          · rw [hupd _ _ he] at hs' ⊢; exact hcons s' he hs'
        have htipc : ∀ u, phase h4 (tip p u) t = ph →
            Consistent h4 (Function.update l t (tip p u)) ph := by
          intro u hu s' hs'
          by_cases he : s' = t
          · subst he; rwa [Function.update_self]
          · rw [hupd _ _ he] at hs' ⊢; exact hcons s' he hs'
        have htip0 : ∀ u, phase h4 (tip p u) t ≠ ph →
            field h4 (Function.update l t (tip p u)) = 0 := by
          intro u hu
          refine field_eq_zero h4 fun s' hs' hcs => hu ?_
          have e1 := hcs t (by rw [Function.update_self]; exact ht_tip u)
          have e2 := hcs s (by rw [hupd _ _ hst]; exact hs)
          rw [Function.update_self] at e1
          rw [hupd _ _ hst] at e2
          rw [e1, ← e2]
        rw [field_of_visit h4 hwlow (s := s) (by rw [hupd _ _ hst]; exact hs) hlowc]
        obtain ⟨u, hu, hu'⟩ : ∃ u, phase h4 (tip p u) t = ph ∧ phase h4 (tip p (!u)) t ≠ ph := by
          have hb : ∀ u, phase h4 (tip p u) t + 2 = phase h4 (tip p (!u)) t := by
            intro u
            cases u
            · exact hphase.symm
            · rw [hphase, add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]; rfl
          have hne2 : ∀ z : ZMod 4, z + 2 ≠ z := by decide
          have hpar : phase h4 (tip p false) t = ph ∨ phase h4 (tip p true) t = ph := by
            -- the parities of the times of two visits agree
            have hbit : ∀ z w : ZMod 4, z.val % 2 = w.val % 2 → z = w ∨ z + 2 = w := by decide
            rw [hphase]
            refine hbit _ _ ?_
            have hb0 : b₀ = low p (p - 1) ∨ b₀ = tip p false ∨ b₀ = tip p true := (hnb _).mp hb₀c
            have hW := ht_add_le hw₀
            have hpar' : ∀ (a : ZMod (2 * (p + 1))) (d : ℕ),
                (ht (Function.update l t b₀ (a + d)) + ht (Function.update l t b₀ a) + d) % 2 = 0 :=
                    by
              intro a d
              induction d with
              | zero => simp; omega
              | succ d ih =>
                have hs : ht (Function.update l t b₀ (a + (d + 1 : ℕ))) =
                      ht (Function.update l t b₀ (a + d)) + 1 ∨
                    ht (Function.update l t b₀ (a + d)) =
                      ht (Function.update l t b₀ (a + (d + 1 : ℕ))) + 1 := by
                  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
                  exact (hw₀ _).step
                omega
            have h1 := hpar' (t + 1) (s - (t + 1)).val
            rw [ZMod.natCast_zmod_val, show t + 1 + (s - (t + 1)) = s by ring, hupd _ _ hst,
              hupd _ _ hp', hs, ← hc, hbranch] at h1
            have hd : ((s - (t + 1)).val) % 2 = 1 := by omega
            have hcast : ∀ a : ZMod (2 * (p + 1)), (ZMod.castHom h4
                (ZMod 4) a).val % 2 = a.val % 2 := by
              intro a
              rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
                Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 4)]
            have hval : ∀ a b : ZMod 4, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
            have hcol : ∀ v : Fin (p + 1 + 1 + 1), (colour v).val % 2 = 0 := by
              intro v; unfold colour; split_ifs <;> rfl
            have hsum : ((s - (t + 1)).val + (t.val + 1)) % 2 = s.val % 2 := by
              have e : ((((s - (t + 1)).val + (t.val + 1)) : ℕ) : ZMod (2 * (p + 1))) = s := by
                push_cast
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
                ring
              have e' := congrArg ZMod.val e
              rw [ZMod.val_natCast] at e'
              rw [← e', Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (p + 1))]
            rw [hph, phase, phase, hval, hval]
            have := hcast t
            have := hcast s
            have := hcol (tip p false)
            have := hcol (l s)
            omega
          rcases hpar with h | h
          · exact ⟨false, h, fun h' => hne2 _ ((hb false).trans (h'.trans h.symm))⟩
          · exact ⟨true, h, fun h' => hne2 _ ((hb true).trans (h'.trans h.symm))⟩
        have hflip := value_update_add (l := l) (t := t) (b := low p (p - 1)) (b' := tip p u)
          (by rw [ht_tip, ht_low (by omega)]; omega) ph
        cases u
        · rw [htip0 true hu', add_zero, field_of_visit h4 (hwtip false) (s := s)
            (by rw [hupd _ _ hst]; exact hs) (htipc false hu), hflip]
        · rw [htip0 false hu', zero_add, field_of_visit h4 (hwtip true) (s := s)
            (by rw [hupd _ _ hst]; exact hs) (htipc true hu), hflip]
      · push Not at hcons
        obtain ⟨s', hs't, hs', hne⟩ := hcons
        have hz : ∀ b, field h4 (Function.update l t b) = 0 := fun b =>
          field_eq_zero h4 fun s'' _ hcs => hne (by
            have e1 := hcs s' (by rw [hupd _ _ hs't]; exact hs')
            have e2 := hcs s (by rw [hupd _ _ hst]; exact hs)
            rw [hupd _ _ hs't] at e1
            rw [hupd _ _ hst] at e2
            rw [e1, hph, e2])
        rw [hz, hz, hz]; simp
    · push Not at hoth
      have hzero : field h4 (Function.update l t (low p (p - 1))) = 0 :=
        field_eq_zero h4 fun s hs => absurd hs (by
          by_cases he : s = t
          · rw [he, Function.update_self, ht_low (by omega)]; omega
          · rw [hupd _ _ he]; exact hoth s he)
      have hcons : ∀ u, Consistent h4 (Function.update l t (tip p u)) (phase h4 (tip p u) t) := by
        intro u s hs
        by_cases he : s = t
        · subst he; rw [Function.update_self]
        · rw [hupd _ _ he] at hs; exact absurd hs (hoth s he)
      rw [hzero, zero_add, field_of_visit h4 (hwtip false) (s := t)
          (by rw [Function.update_self]; exact ht_tip false) (hcons false),
        field_of_visit h4 (hwtip true) (s := t)
          (by rw [Function.update_self]; exact ht_tip true) (hcons true), hphase]
      have hsum : ∀ u, (∑ s, ht (Function.update l t (tip p u) s) : ℕ) =
          (p + 1) + ∑ s ∈ univ.erase t, ht (l s) := by
        intro u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self, ht_tip]
        congr 1
        exact Finset.sum_congr rfl fun s hs => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      simp only [value, hsum, ← add_assoc]
      exact I_pow_add_two _
  · -- away from the branch
    have hnb : ∀ b, Adj b c ↔ b = low p (ht c - 1) ∨ b = low p (ht c + 1) := by
      intro b
      rw [adj_iff]
      constructor
      · rintro (h | h)
        · exact .inl (eq_of_ht_eq (by rw [ht_low (by omega)]; omega) (by omega))
        · exact .inr (eq_of_ht_eq (by rw [ht_low (by omega)]; omega) (by omega))
      · rintro (rfl | rfl) <;> rw [ht_low (by omega)] <;> omega
    have hd : low p (ht c - 1) ≠ low p (ht c + 1) := fun h => by
      have := congrArg ht h; rw [ht_low (by omega), ht_low (by omega)] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ {low p (ht c - 1), low p (ht c + 1)})
      (fun b _ hb => by
        by_contra h
        have := (hnb b).mp ((hwb b).mp (exists_of_field_ne_zero h4 h).1)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        exact hb this),
      Finset.sum_pair hd]
    have hlow : ∀ b, Adj b c → ht b < p + 1 := by
      intro b hb
      rcases (hnb b).mp hb with rfl | rfl <;> rw [ht_low (by omega)] <;> omega
    have hs₀t : s₀ ≠ t := by
      intro h
      rw [h, Function.update_self] at hs₀
      have := hlow b₀ hb₀c
      omega
    have hval : ∀ b, Adj b c → field h4 (Function.update l t b) =
        value (Function.update l t b) (phase h4 (Function.update l t b₀ s₀) s₀) := by
      intro b hb
      refine field_of_visit h4 ((hwb b).mpr hb) (s := s₀) ?_ fun s hs => ?_
      · rw [hupd _ _ hs₀t]
        rwa [hupd _ _ hs₀t] at hs₀
      · have hst : s ≠ t := by
          intro h
          rw [h, Function.update_self] at hs
          have := hlow b hb
          omega
        rw [hupd _ _ hst] at hs ⊢
        have := hc₀ s (by rw [hupd _ _ hst]; exact hs)
        rwa [hupd b₀ _ hst] at this
    rw [hval _ ((hnb _).mpr (.inl rfl)), hval _ ((hnb _).mpr (.inr rfl))]
    exact value_update_add (by rw [ht_low (by omega), ht_low (by omega)]; omega) _

/-- **The function is cap-free with eigenvalue `-i`.** -/
theorem isCapFree_field (h4 : 4 ∣ 2 * (p + 1)) :
    CupInsertion.IsCapFree Adj (field h4) (-Complex.I) where
  supp l hl := (exists_of_field_ne_zero h4 hl).1
  cap l t h := field_cap h4 l t h
  rot l := by
    have hw : ∀ {l : ZMod (2 * (p + 1)) → Fin (p + 1 + 1 + 1)},
        CupInsertion.IsClosedWalk Adj (fun j => l (j + 1)) ↔ CupInsertion.IsClosedWalk Adj l := by
      intro l
      exact ⟨fun h i => by simpa using h (i - 1), fun h i => h (i + 1)⟩
    have hph : ∀ v s, phase h4 v (s - 1) = phase h4 v s - 1 := fun v s => by
      simp only [phase, map_sub, map_one]; ring
    have hI : ∀ z : ZMod 4, Complex.I ^ (z - 1).val = -Complex.I * Complex.I ^ z.val := by
      intro z
      rw [show z - 1 = z + 3 by rw [sub_eq_add_neg]; rfl, I_pow_val_add,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ, Complex.I_sq]
      ring
    by_cases h : CupInsertion.IsClosedWalk Adj l ∧
        ∃ s, ht (l s) = p + 1 ∧ Consistent h4 l (phase h4 (l s) s)
    · obtain ⟨hl, s, hs, hc⟩ := h
      have hc' : Consistent h4 (fun j => l (j + 1)) (phase h4 (l s) s - 1) := by
        intro t ht'
        have := hc (t + 1) ht'
        rw [← this, ← hph, add_sub_cancel_right]
      rw [field_of_visit h4 hl hs hc,
        field_of_visit h4 (hw.mpr hl) (s := s - 1) (by simpa using hs) hc']
      have hsum : (∑ t, ht (l (t + 1)) : ℕ) = ∑ t, ht (l t) :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * (p + 1)))) fun t => ht (l t)
      rw [value, value, hsum, ← add_sub_assoc]
      exact hI _
    · rw [show field h4 l = 0 from dif_neg h, mul_zero]
      refine dif_neg fun ⟨hl, s, hs, hc⟩ => h ⟨hw.mp hl, s + 1, hs, fun t ht' => ?_⟩
      have := hc (t - 1) (by simpa using ht')
      simp only [sub_add_cancel] at this
      rw [hph] at this
      have e := hph (l (s + 1)) (s + 1)
      rw [add_sub_cancel_right] at e
      rw [e] at this
      simpa using this

/-- The walk that climbs to a tip and comes back. -/
def climbTo (p : ℕ) (u : Bool) (i : ZMod (2 * (p + 1))) : Fin (p + 1 + 1 + 1) :=
  if i.val = p + 1 then tip p u else low p (min i.val (2 * (p + 1) - i.val))

/-- **The values at the two climbs** are opposite and not zero. -/
theorem field_climbTo (h4 : 4 ∣ 2 * (p + 1)) :
    field h4 (climbTo p false) ≠ 0 ∧
      field h4 (climbTo p true) = -field h4 (climbTo p false) := by
  have : Fact (1 < 2 * (p + 1)) := ⟨by omega⟩
  have hht : ∀ u i, ht (climbTo p u i) = min i.val (2 * (p + 1) - i.val) := by
    intro u i
    unfold climbTo
    split_ifs with h
    · rw [ht_tip, h]; omega
    · rw [ht_low (by omega)]
  have hwalk : ∀ u, CupInsertion.IsClosedWalk Adj (climbTo p u) := by
    intro u i
    rw [adj_iff, hht, hht, ZMod.val_add, ZMod.val_one]
    have := ZMod.val_lt i
    rcases Nat.lt_or_ge (i.val + 1) (2 * (p + 1)) with h | h
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [show i.val + 1 = 2 * (p + 1) by omega, Nat.mod_self]; omega
  set s : ZMod (2 * (p + 1)) := ((p + 1 : ℕ) : ZMod (2 * (p + 1)))
  have hs : s.val = p + 1 := ZMod.val_natCast_of_lt (by omega)
  have hval : ∀ u, field h4 (climbTo p u) = value (climbTo p u) (phase h4 (tip p u) s) := by
    intro u
    refine field_of_visit h4 (hwalk u) (s := s) (by rw [hht, hs]; omega) fun t ht' => ?_
    rw [hht] at ht'
    have := ZMod.val_lt t
    have ht0 : t = s := ZMod.val_injective _ (by rw [hs]; omega)
    rw [ht0, climbTo, if_pos hs]
  have h2 : phase h4 (tip p true) s = phase h4 (tip p false) s + 2 := by
    simp [phase, colour_tip]
  rw [hval, hval, h2, value, value, show (∑ i, ht (climbTo p true i)) = ∑ i, ht (climbTo p false i)
    from Finset.sum_congr rfl fun i _ => by rw [hht, hht], ← add_assoc]
  exact ⟨pow_ne_zero _ Complex.I_ne_zero, eq_neg_of_add_eq_zero_right (I_pow_add_two _)⟩

end Fork

end Subfactor
