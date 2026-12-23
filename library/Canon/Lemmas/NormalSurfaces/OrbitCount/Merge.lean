/-
Counting the orbits of interval pairings: merging two translations.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Moves

/-!
# Merging two periods

Two translations whose spans overlap in at least the sum of their lengths give, with parities, the
same orbits as the translation by the greatest common divisor on the union of the spans, or, when
the parities disagree, make every orbit there odd.
-/

namespace NormalSurfaces.OrbitCount

open Relation

/-- The relation joins every point of `[lo, hi)` with the one `d` higher, with the parity `e`. -/
def HasPeriod (G : ℕ × Bool → ℕ × Bool → Prop) (lo hi d : ℕ) (e : Bool) : Prop :=
  ∀ i, lo ≤ i → i + d < hi → ∀ s, EqvGen G (i, s) (i + d, Bool.xor s e)

/-- The relation joins the two lifts of every point of `[lo, hi)`. -/
def IsOdd (G : ℕ × Bool → ℕ × Bool → Prop) (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ s, EqvGen G (i, s) (i, !s)

namespace HasPeriod

variable {G : ℕ × Bool → ℕ × Bool → Prop} {lo hi d d' : ℕ} {e e' : Bool}

/-- A period may be used several times. -/
theorem mul (h : HasPeriod G lo hi d e) : ∀ n, HasPeriod G lo hi (n * d) ((n % 2 == 1) && e)
  | 0 => fun i _ _ s => by simpa using EqvGen.refl _
  | n + 1 => fun i hlo hhi s => by
    rw [Nat.add_mul, Nat.one_mul] at hhi
    refine .trans _ _ _ (h.mul n i hlo (by omega) s) ?_
    have := h (i + n * d) (by omega) (by omega) (Bool.xor s ((n % 2 == 1) && e))
    convert this using 2
    · rw [Nat.add_mul, Nat.one_mul]; omega
    · rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
        cases e <;> cases s <;> simp [hn, Nat.add_mod]

/-- Going down by a period. -/
theorem down (h : HasPeriod G lo hi d e) {i : ℕ} (hlo : lo + d ≤ i) (hhi : i < hi) (s : Bool) :
    EqvGen G (i, s) (i - d, Bool.xor s e) := by
  have := h (i - d) (by omega) (by omega) (Bool.xor s e)
  rw [Nat.sub_add_cancel (by omega)] at this
  refine .symm _ _ ?_
  convert this using 2
  cases e <;> cases s <;> rfl

/-- The difference of two periods is a period when the interval has their total length. -/
theorem sub (h : HasPeriod G lo hi d e) (h' : HasPeriod G lo hi d' e') (hd : d ≤ d')
    (hlen : lo + (d + d') ≤ hi) : HasPeriod G lo hi (d' - d) (Bool.xor e e') := by
  intro i hlo hhi s
  by_cases hup : i + d' < hi
  · refine .trans _ _ _ (h' i hlo hup s) ?_
    have := h.down (i := i + d') (by omega) hup (Bool.xor s e')
    convert this using 2
    · omega
    · cases e <;> cases e' <;> cases s <;> rfl
  · refine .trans _ _ _ (h.down (i := i) (by omega) (by omega) s) ?_
    have := h' (i - d) (by omega) (by omega) (Bool.xor s e)
    convert this using 2
    · omega
    · cases e <;> cases e' <;> cases s <;> rfl

/-- With two periods and enough room, the greatest common divisor is a period, and the parities
agree or every point is odd. -/
theorem euclid : ∀ {d d' : ℕ}, 0 < d → 0 < d' → ∀ {e e' : Bool},
    HasPeriod G lo hi d e → HasPeriod G lo hi d' e' → lo + (d + d') ≤ hi →
    ∃ c, HasPeriod G lo hi (d.gcd d') c ∧
      ((((d / d.gcd d') % 2 == 1) && c) = e ∧ (((d' / d.gcd d') % 2 == 1) && c) = e' ∨
        IsOdd G lo hi) := by
  suffices main : ∀ n d d' : ℕ, d + d' = n → 0 < d → 0 < d' → d ≤ d' → ∀ e e' : Bool,
      HasPeriod G lo hi d e → HasPeriod G lo hi d' e' → lo + (d + d') ≤ hi →
      ∃ c, HasPeriod G lo hi (d.gcd d') c ∧
        ((((d / d.gcd d') % 2 == 1) && c) = e ∧ (((d' / d.gcd d') % 2 == 1) && c) = e' ∨
          IsOdd G lo hi) by
    intro d d' hd hd' e e' h h' hlen
    rcases le_total d d' with hle | hle
    · exact main _ d d' rfl hd hd' hle e e' h h' hlen
    · obtain ⟨c, hc, hcase⟩ := main _ d' d rfl hd' hd hle e' e h' h (by omega)
      rw [Nat.gcd_comm]
      exact ⟨c, hc, hcase.imp_left And.symm⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro d d' hn hd hd' hle e e' h h' hlen
    rcases hle.eq_or_lt with rfl | hlt
    · refine ⟨e, by simpa using h, ?_⟩
      by_cases hee : e = e'
      · left
        simp [Nat.div_self hd, hee]
      · right
        intro i hlo hhi s
        by_cases hup : i + d < hi
        · refine .trans _ _ _ (h i hlo hup s) ?_
          have := h'.down (i := i + d) (by omega) hup (Bool.xor s e)
          convert this using 2
          · omega
          · cases e <;> cases e' <;> cases s <;> simp_all
        · refine .trans _ _ _ (h.down (i := i) (by omega) hhi s) ?_
          have := h' (i - d) (by omega) (by omega) (Bool.xor s e)
          convert this using 2
          · omega
          · cases e <;> cases e' <;> cases s <;> simp_all
    · have hsub := h.sub h' hle hlen
      have key : ∃ c, HasPeriod G lo hi (d.gcd (d' - d)) c ∧
          ((((d / d.gcd (d' - d)) % 2 == 1) && c) = e ∧
              ((((d' - d) / d.gcd (d' - d)) % 2 == 1) && c) = Bool.xor e e' ∨
            IsOdd G lo hi) := by
        rcases le_total d (d' - d) with hle' | hle'
        · exact ih _ (by omega) d (d' - d) rfl hd (by omega) hle' e _ h hsub (by omega)
        · obtain ⟨c, hc, hcase⟩ :=
            ih _ (by omega) (d' - d) d rfl (by omega) hd hle' _ e hsub h (by omega)
          rw [Nat.gcd_comm]
          exact ⟨c, hc, hcase.imp_left And.symm⟩
      obtain ⟨c, hc, hcase⟩ := key
      have hg : d.gcd (d' - d) = d.gcd d' := Nat.gcd_sub_self_right hle
      rw [hg] at hc hcase
      refine ⟨c, hc, hcase.imp_left ?_⟩
      rintro ⟨h₁, h₂⟩
      refine ⟨h₁, ?_⟩
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d d'
      obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right d d'
      have hgpos := Nat.gcd_pos_of_pos_left d' hd
      generalize d.gcd d' = q at hk hk' hgpos h₁ h₂ ⊢
      subst hk hk'
      rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ hgpos] at h₂
      rw [Nat.mul_div_cancel_left _ hgpos] at h₁ ⊢
      have hkk : k ≤ k' := Nat.le_of_mul_le_mul_left hle hgpos
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkk
      rw [Nat.add_sub_cancel_left] at h₂
      subst h₁
      clear * - h₂
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
          cases e' <;> cases c <;> simp [hk, hm, Nat.add_mod] at h₂ ⊢

/-- A period of an interval that meets the span of another in the total of both lengths holds on
the union. -/
theorem extend {lo' hi' : ℕ} (h : HasPeriod G lo hi d e) (h' : HasPeriod G lo' hi' d' e')
    (hd' : 0 < d') (hlen : max lo lo' + (d + d') ≤ min hi hi') :
    HasPeriod G (min lo lo') (max hi hi') d e := by
  intro i hlo hhi s
  by_cases hin : lo ≤ i ∧ i + d < hi
  · exact h i hin.1 hin.2 s
  by_cases hbelow : i < lo
  · -- move up by the second period into the overlap
    obtain ⟨n, h₁, h₂⟩ : ∃ n, lo ≤ i + n * d' ∧ i + n * d' < lo + d' := by
      refine ⟨(lo - i + d' - 1) / d', ?_⟩
      have h₁ := Nat.div_mul_le_self (lo - i + d' - 1) d'
      have h₂ : lo - i + d' - 1 < ((lo - i + d' - 1) / d' + 1) * d' :=
        Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd'
      rw [Nat.add_mul, Nat.one_mul] at h₂
      omega
    refine .trans _ _ _ (h'.mul n i (by omega) (by omega) s) ?_
    refine .trans _ _ _ (h _ (by omega) (by omega) _) (.symm _ _ ?_)
    have := h'.mul n (i + d) (by omega) (by omega) (Bool.xor s e)
    convert this using 2
    · omega
    · cases e <;> cases s <;> cases ((n % 2 == 1) && e') <;> rfl
  · -- move down by the second period into the overlap
    set n := (i + d - hi) / d' + 1
    have h₁ := Nat.div_mul_le_self (i + d - hi) d'
    have h₂ : i + d - hi < n * d' := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hd'
    have h₃ : n * d' = (i + d - hi) / d' * d' + d' := by rw [Nat.add_mul, Nat.one_mul]
    refine .trans _ _ _ ((h'.mul n).down (i := i) (by omega) (by omega) s) ?_
    refine .trans _ _ _ (h _ (by omega) (by omega) _) (.symm _ _ ?_)
    have := (h'.mul n).down (i := i + d) (by omega) (by omega) (Bool.xor s e)
    convert this using 2
    · omega
    · cases e <;> cases s <;> cases ((n % 2 == 1) && e') <;> rfl

/-- A multiple of a period is a period, with the matching parity, or with any parity when every
point is odd. -/
theorem of_dvd (h : HasPeriod G lo hi d e) (hd : 0 < d) {t : ℕ} (hdt : d ∣ t) {o : Bool}
    (ho : ((t / d) % 2 == 1 && e) = o ∨ IsOdd G lo hi) : HasPeriod G lo hi t o := by
  intro i hlo hhi s
  obtain ⟨k, rfl⟩ := hdt
  rw [Nat.mul_div_cancel_left k hd] at ho
  have hk := h.mul k i hlo (by rw [Nat.mul_comm]; exact hhi) s
  rw [Nat.mul_comm k d] at hk
  by_cases heq : ((k % 2 == 1) && e) = o
  · rw [heq] at hk; exact hk
  · refine .trans _ _ _ hk ?_
    convert (ho.resolve_left heq) (i + d * k) (by omega) hhi
      (Bool.xor s ((k % 2 == 1) && e)) using 2
    revert heq
    cases ((k % 2 == 1) && e) <;> cases o <;> cases s <;> simp

end HasPeriod

namespace Pairing

variable {p q : Pairing}

/-- A translation is a period of its span. -/
theorem hasPeriod (hp : p.rev = false) (hlt : p.low < p.high)
    {G : ℕ × Bool → ℕ × Bool → Prop} (hG : ∀ u v, p.Edge u v → EqvGen G u v) :
    HasPeriod G p.low p.top p.shift p.odd := by
  intro i hlo hhi s
  refine hG _ _ ⟨i - p.low, ?_, ?_, ?_, rfl⟩
  · simp only [shift, top] at hhi ⊢; omega
  · simp only; omega
  · simp only [image, hp, shift, Bool.false_eq_true, if_false] at hhi ⊢; omega

/-- What can be merged. -/
theorem canMerge_iff : p.canMerge q = true ↔
    p.rev = false ∧ q.rev = false ∧ max p.low q.low + (p.shift + q.shift) ≤ min p.top q.top := by
  simp [canMerge, and_assoc]

/-- The merged pairing lies in the union of the spans. -/
theorem merge_valid (hp : p.IsNormal) (hq : q.IsNormal) (h : p.canMerge q = true) :
    (merge p q).1.IsNormal ∧ (merge p q).1.top = max p.top q.top ∧
      ∀ l ∈ (merge p q).2, l.1 ≤ l.2 ∧ l.2 ≤ max p.top q.top := by
  obtain ⟨hpr, hqr, hle⟩ := canMerge_iff.1 h
  have h₁ := hp.low_lt_high
  have h₂ := hq.low_lt_high
  have hps : p.shift = p.high - p.low := rfl
  have hqs : q.shift = q.high - q.low := rfl
  have hd := Nat.gcd_pos_of_pos_left q.shift (show 0 < p.shift by omega)
  have hd' := Nat.gcd_le_left q.shift (show 0 < p.shift by omega)
  simp only [top] at hle
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [merge, top]; omega
  · simp only [merge, Bool.false_eq_true, if_false]; omega
  · simp only [merge, top]; omega
  · intro l hl
    simp only [merge] at hl
    split at hl
    · simp at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      simp only [top]; omega

/-- At most one parity of the greatest common divisor agrees with both periods, as one of the two
quotients is odd. -/
private theorem parity_unique {a b : ℕ} (hd : 0 < a.gcd b) {o o' x y : Bool}
    (hx : ((a / a.gcd b) % 2 == 1 && x) = o ∧ ((b / a.gcd b) % 2 == 1 && x) = o')
    (hy : ((a / a.gcd b) % 2 == 1 && y) = o ∧ ((b / a.gcd b) % 2 == 1 && y) = o') : x = y := by
  have hodd : (a / a.gcd b) % 2 = 1 ∨ (b / a.gcd b) % 2 = 1 := by
    by_contra hcon
    push Not at hcon
    have h2 : 2 ∣ Nat.gcd (a / a.gcd b) (b / a.gcd b) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))
    rw [Nat.gcd_div (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _), Nat.div_self hd] at h2
    exact absurd (Nat.le_of_dvd Nat.one_pos h2) (by decide)
  rcases hodd with ho | ho
  · simpa [ho] using hx.1.trans hy.1.symm
  · simpa [ho] using hx.2.trans hy.2.symm

/-- Merging keeps the orbits. -/
theorem merge_eqv (hp : p.IsNormal) (hq : q.IsNormal) (h : p.canMerge q = true)
    (u v : ℕ × Bool) :
    EqvGen (ListEdge [p, q] []) u v ↔ EqvGen (ListEdge [(merge p q).1] (merge p q).2) u v := by
  obtain ⟨hpr, hqr, hle⟩ := canMerge_iff.1 h
  have hpl := hp.low_lt_high
  have hql := hq.low_lt_high
  have hps : p.shift = p.high - p.low := rfl
  have hqs : q.shift = q.high - q.low := rfl
  set d := p.shift.gcd q.shift
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  set G := ListEdge [p, q] []
  set lo := min p.low q.low
  set hi := max p.top q.top
  obtain ⟨ok, hok⟩ : ∃ ok : Bool → Bool, ∀ x, ok x =
      ((((p.shift / d) % 2 == 1) && x) == p.odd && ((((q.shift / d) % 2 == 1) && x) == q.odd)) :=
    ⟨_, fun _ => rfl⟩
  have hok' : ∀ x, ok x = true ↔ (((p.shift / d) % 2 == 1) && x) = p.odd ∧
      (((q.shift / d) % 2 == 1) && x) = q.odd := fun x => by
    rw [hok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  have hm : merge p q = (⟨lo, lo + d, hi - lo - d, false, ok true⟩,
      if ok true || ok false then [] else [(lo, hi)]) := by
    simp only [merge, hok]
    rfl
  have hP : HasPeriod G p.low p.top p.shift p.odd :=
    hasPeriod hpr hpl fun a b hab => .rel _ _ (.inl ⟨p, by simp, hab⟩)
  have hQ : HasPeriod G q.low q.top q.shift q.odd :=
    hasPeriod hqr hql fun a b hab => .rel _ _ (.inl ⟨q, by simp, hab⟩)
  have hP' := hP.extend hQ (by omega) hle
  have hQ' := hQ.extend hP (by omega) (by omega)
  rw [min_comm q.low, max_comm q.top] at hQ'
  obtain ⟨c, hc, hcase⟩ :=
    hP'.euclid (by omega) (by omega) hQ' (by simp only [lo, hi, top] at *; omega)
  -- the new edges follow from the old
  have hnewodd : (ok true || ok false) = false → IsOdd G lo hi := by
    intro hno
    rcases hcase with ⟨h₁, h₂⟩ | h₁
    · have hokc : ok c = true := (hok' c).2 ⟨h₁, h₂⟩
      simp only [Bool.or_eq_false_iff] at hno
      cases c <;> simp [hno] at hokc
    · exact h₁
  have hper : HasPeriod G lo hi d (ok true) := by
    refine hc.of_dvd hd0 dvd_rfl (hcase.imp_left fun ⟨h₁, h₂⟩ => ?_)
    have hokc : ok c = true := (hok' c).2 ⟨h₁, h₂⟩
    rw [Nat.div_self hd0]
    cases c
    · exact (Bool.eq_false_iff.2 fun ht =>
        absurd (parity_unique hd0 ((hok' _).1 ht) ⟨h₁, h₂⟩) (by simp)).symm
    · exact hokc.symm
  rw [hm]
  refine eqvGen_congr ?_ ?_ u v
  · set H := ListEdge [(⟨lo, lo + d, hi - lo - d, false, ok true⟩ : Pairing)]
      (if ok true || ok false then [] else [(lo, hi)])
    have hD : HasPeriod H lo hi d (ok true) := by
      intro i hlo hhi s
      refine .rel _ _ (.inl ⟨_, List.mem_singleton_self _, i - lo, ?_, ?_, ?_, rfl⟩)
      all_goals simp [image]; omega
    -- each old translation follows from the new one
    have old : ∀ t o, d ∣ t → ((ok true || ok false) = true →
        ((t / d) % 2 == 1 && ok true) = o) → HasPeriod H lo hi t o := by
      refine fun t o hdt hcons => hD.of_dvd hd0 hdt ?_
      by_cases hh : (ok true || ok false) = true
      · exact .inl (hcons hh)
      · refine .inr fun i hlo hhi s => .rel _ _ (.inr ⟨(lo, hi), ?_, hlo, hhi, rfl, rfl⟩)
        rw [if_neg hh]; exact List.mem_singleton_self _
    have hsel : (ok true || ok false) = true →
        ((p.shift / d) % 2 == 1 && ok true) = p.odd ∧
          ((q.shift / d) % 2 == 1 && ok true) = q.odd := by
      intro hh
      cases ht : ok true
      · exact (hok' false).1 (by simpa [ht] using hh)
      · exact (hok' true).1 ht
    rintro ⟨i, s⟩ ⟨j, t⟩ (⟨r, hr, x, hx, h₁, h₂, h₃⟩ | ⟨l, hl, -⟩)
    · simp only at h₁ h₂ h₃
      subst h₁ h₂ h₃
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := old _ _ (Nat.gcd_dvd_left _ _) (fun hh => (hsel hh).1) (r.low + x)
          (by simp only [lo]; omega) (by simp only [hi, top]; omega) s
        convert this using 2
        simp only [image, hpr, Bool.false_eq_true, if_false]; omega
      · have := old _ _ (Nat.gcd_dvd_right _ _) (fun hh => (hsel hh).2) (r.low + x)
          (by simp only [lo]; omega) (by simp only [hi, top]; omega) s
        convert this using 2
        simp only [image, hqr, Bool.false_eq_true, if_false]; omega
    · simp at hl
  · rintro ⟨i, s⟩ ⟨j, t⟩ (⟨r, hr, x, hx, h₁, h₂, h₃⟩ | ⟨l, hl, h₁, h₂, h₃, h₄⟩)
    · simp only [List.mem_singleton] at hr
      subst hr
      simp only [image, Bool.false_eq_true, if_false] at hx h₁ h₂ h₃
      subst h₁ h₂ h₃
      have := hper (lo + x) (by omega) (by omega) s
      convert this using 2
      omega
    · simp only at h₁ h₂ h₃ h₄
      split at hl
      · simp at hl
      · rename_i hno
        simp only [List.mem_singleton] at hl
        subst hl h₃ h₄
        exact hnewodd (by simpa using hno) _ h₁ h₂ s

end Pairing

end NormalSurfaces.OrbitCount
