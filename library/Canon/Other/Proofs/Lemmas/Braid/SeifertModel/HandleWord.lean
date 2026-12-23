import Canon.Other.Proofs.Lemmas.Braid.SeifertModel
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel.BandSchedule

/-!
# A schedule for the commutators of the handles

Of the two strands of a handle only the inner one moves. In twelve phases it passes under the
other, loops round the strand at zero, passes back, loops the other way and returns; this reads
the commutator of the two squared bands. The schedule records where the mover is in each phase.

## Main definitions

* `Canon.BraidSchedule.handleState`: the state of rest;
* `Canon.BraidSchedule.handleRegion`: the places of a mover in each phase;
* `Canon.BraidSchedule.HandleTrack`: the condition on the whole schedule.

## Main results

* `Canon.BraidSchedule.exists_handles_schedule`.
-/

noncomputable section

open Function Set Canon.BraidGroup

namespace Canon

/-- The commutator of the two squared bands from a strand to two neighbours is a loop round it
between two crossings of the neighbours, followed by a loop the other way. -/
theorem BraidGroup.commutator_natBand {n r a : ℕ} (hra : r < a) (ha : a + 1 < n) :
    (natGen n a)⁻¹ * natBand n r a ^ 2 * natGen n a * (natBand n r (a + 1) ^ 2)⁻¹ =
      natBand n r a ^ 2 * natBand n r (a + 1) ^ 2 * (natBand n r a ^ 2)⁻¹ *
        (natBand n r (a + 1) ^ 2)⁻¹ := by
  have hb := natBand_braid hra ha
  rw [natBand_succ hra]
  set σ := natGen n a
  set b := natBand n r a
  have key : b ^ 2 * σ * b ^ 2 * σ = σ * b ^ 2 * σ * b ^ 2 := by
    simp only [pow_two]
    calc b * b * σ * (b * b) * σ = b * (b * σ * b) * (b * σ) := by group
      _ = b * (σ * b * σ) * (b * σ) := by rw [hb]
      _ = (b * σ * b) * (σ * b * σ) := by group
      _ = (σ * b * σ) * (b * σ * b) := by rw [hb]
      _ = σ * b * (σ * b * σ) * b := by group
      _ = σ * b * (b * σ * b) * b := by rw [hb]
      _ = σ * (b * b) * σ * (b * b) := by group
  have e : b ^ 2 * σ * b ^ 2 * σ⁻¹ * (b ^ 2)⁻¹ = σ⁻¹ * b ^ 2 * σ := by
    calc b ^ 2 * σ * b ^ 2 * σ⁻¹ * (b ^ 2)⁻¹
        = σ⁻¹ * (σ * b ^ 2 * σ * b ^ 2) * σ⁻¹ * (b ^ 2)⁻¹ := by group
      _ = σ⁻¹ * (b ^ 2 * σ * b ^ 2 * σ) * σ⁻¹ * (b ^ 2)⁻¹ := by rw [key]
      _ = σ⁻¹ * b ^ 2 * σ := by group
  rw [← e, conj_pow]
  group

namespace BraidSchedule

variable {m : ℕ} {Q Q' Q'' : ℝ → Fin m → ℝ × ℝ → Prop} {a b c : ℝ} {x y z : Fin m → ℝ × ℝ}
  {ms ms' : List (BraidMove m)} {w w' : List (ℕ × Bool)}

lemma IsStretch.mono (h : IsStretch Q a b x y ms w)
    (hQ : ∀ t ∈ Icc a b, ∀ i p, Q t i p → Q' t i p) : IsStretch Q' a b x y ms w where
  le := h.le
  final_eq := h.final_eq
  valid := h.valid
  levels_eq := h.levels_eq
  path_mem hr t ht i := hQ t ht i _ (h.path_mem hr t ht i)
  path_of_ge := h.path_of_ge

/-- Two stretches with conditions of their own. -/
lemma IsStretch.glue (h : IsStretch Q a b x y ms w) (h' : IsStretch Q' b c y z ms' w') :
    IsStretch (fun t i p => (t ∈ Icc a b → Q t i p) ∧ (t ∈ Icc b c → Q' t i p)) a c x z
      (ms ++ ms') (w ++ w') := by
  have h0 := (h.mono (Q' := fun _ _ _ => True) fun _ _ _ _ _ => trivial).trans
    (h'.mono fun _ _ _ _ _ => trivial)
  refine ⟨h0.le, h0.final_eq, h0.valid, h0.levels_eq, fun {rest} hr t _ i => ?_, h0.path_of_ge⟩
  rw [List.append_assoc]
  refine ⟨fun ht' => h.path_mem (h'.valid hr) t ht' i, fun ht' => ?_⟩
  rw [h.path_of_ge (h'.valid hr) t ht'.1]
  exact h'.path_mem hr t ht' i

/-- A stretch of rest. -/
lemma isStretch_rest (hab : a ≤ b) (h : ∀ t ∈ Icc a b, ∀ i, Q t i (x i)) :
    IsStretch Q a b x x [] [] where
  le := hab
  final_eq := rfl
  valid hr := valid_mono hab hr
  levels_eq _ := rfl
  path_mem {rest} hr t ht i := by
    show Q t i (path x rest t i)
    rw [path_of_le hr ht.2]
    exact h t ht i
  path_of_ge _ _ _ := rfl

/-- Stretches over consecutive intervals, each with its condition. -/
lemma exists_isStretch_range (T : ℕ → ℝ) (f : ℕ → Fin m → ℝ × ℝ)
    (Q : ℕ → ℝ → Fin m → ℝ × ℝ → Prop) (w : ℕ → List (ℕ × Bool)) :
    ∀ n, (∀ k < n, ∃ ms, IsStretch (Q k) (T k) (T (k + 1)) (f k) (f (k + 1)) ms (w k)) →
      ∃ ms, IsStretch (fun t i p => ∀ k < n, t ∈ Icc (T k) (T (k + 1)) → Q k t i p) (T 0) (T n)
        (f 0) (f n) ms ((List.range n).flatMap w)
  | 0, _ => ⟨[], isStretch_rest le_rfl fun _ _ _ k hk => absurd hk k.not_lt_zero⟩
  | n + 1, h => by
    obtain ⟨ms, hms⟩ := exists_isStretch_range T f Q w n fun k hk => h k (by omega)
    obtain ⟨ms', hms'⟩ := h n n.lt_succ_self
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨_, (hms.glue hms').mono fun t ht i p hp k hk hkt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · refine hp.1 ⟨ht.1, ?_⟩ k hk hkt
      refine hkt.2.trans ?_
      clear hkt hp ht hms hms' ms ms'
      have hle : ∀ l, k + 1 ≤ l → l ≤ n → T (k + 1) ≤ T l := by
        intro l hl
        induction l, hl using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ l _ ih =>
          intro hl'
          obtain ⟨_, hs⟩ := h l (by omega)
          exact (ih (by omega)).trans hs.le
      exact hle n hk le_rfl
    · exact hp.2 hkt

/-- A time between the first and the last of finitely many knots is between two neighbours. -/
lemma exists_mem_Icc_knot {T : ℕ → ℝ} {u : ℝ} (h0 : T 0 ≤ u) :
    ∀ n, 0 < n → u ≤ T n → ∃ k < n, u ∈ Icc (T k) (T (k + 1))
  | 0, h, _ => absurd h (lt_irrefl 0)
  | n + 1, _, hn => by
    rcases le_or_gt (T n) u with e | e
    · exact ⟨n, n.lt_succ_self, e, hn⟩
    rcases n.eq_zero_or_pos with rfl | hn'
    · exact absurd e (not_lt.2 h0)
    · obtain ⟨k, hk, hku⟩ := exists_mem_Icc_knot h0 n hn' e.le
      exact ⟨k, hk.trans n.lt_succ_self, hku⟩

/-- Where a mover of a handle is in each of its twelve phases, given the radius `r` and the depth
`L` of the strand that rests. -/
def handleRegion (r L : ℝ) : ℕ → Set (ℝ × ℝ)
  | 1 | 5 => {p | p.2 = -(L + 1 / 2) ∧ p.1 ∈ Icc (r / 4) (2 * r)}
  | 2 | 10 => {p | p.1 ∈ Icc (2 * r) 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) 1 ∧ (p.2 = 0 → p.1 < 1) ∧
      (p.1 = 2 → 0 < p.2) ∧ (p.1 < 1 / 2 → p.2 ≤ -(L - 1))}
  | 3 | 9 => {p | p.1 = 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) 1}
  | 4 | 8 => {p | p.1 ∈ Icc (2 * r) 2 ∧ p.2 ∈ Icc (-(L + 1 / 2)) 1 ∧ p.2 < 0 ∧
      (p.1 < 1 / 2 → p.2 ≤ -(L - 1))}
  | 7 | 11 => {p | p.2 = -(L - 1) ∧ p.1 ∈ Icc (r / 4) (1 / 2)}
  | _ => {p | p.1 = r / 4 ∧ p.2 ∈ Icc (-(L + 1 / 2)) (-(L - 1))}

/-- The phases of the block `i` of `N`: twelve of equal length in the middle of its interval. -/
def handleKnot (N i k : ℕ) : ℝ := (i + (12 + k) / 36) / N

/-- The state of rest: the centre at radius one and height zero, the others close to the axis and
below, the deeper the further out. -/
def handleState (δ : ℝ) (h : ℕ) (q : Fin (2 * h + 1)) : ℝ × ℝ :=
  if (q : ℕ) = 0 then (1, 0) else (δ / 4 ^ (q : ℕ), -(2 * h + 1 - (q : ℕ) : ℝ))

/-- The strand that rests in the handle `j`. -/
def restStrand {h : ℕ} (j : Fin h) : Fin (2 * h + 1) := ⟨2 * j + 1, by omega⟩

/-- The mover of the handle `j`. -/
def moveStrand {h : ℕ} (j : Fin h) : Fin (2 * h + 1) := ⟨2 * j + 2, by omega⟩

/-- All strands but the movers rest; a mover stands near the axis outside the middle of its
interval and is in the region of each phase during that phase. -/
def HandleTrack (δ : ℝ) (N s : ℕ) {h : ℕ} (t : ℝ) (q : Fin (2 * h + 1)) (p : ℝ × ℝ) : Prop :=
  ((∀ j, q ≠ moveStrand j) → p = handleState δ h q) ∧
    ∀ j, q = moveStrand j →
      ((t ≤ handleKnot N (s + j) 0 ∨ handleKnot N (s + j) 12 ≤ t) →
        p = handleState δ h q) ∧
      ∀ k < 12, t ∈ Icc (handleKnot N (s + j) k) (handleKnot N (s + j) (k + 1)) →
        p ∈ handleRegion (handleState δ h (restStrand j)).1 (-(handleState δ h (restStrand j)).2) k

variable {δ : ℝ} {h : ℕ}

lemma handleState_zero : handleState δ h 0 = (1, 0) := by simp [handleState]

lemma handleState_of_pos {q : Fin (2 * h + 1)} (hq : 0 < (q : ℕ)) :
    handleState δ h q = (δ / 4 ^ (q : ℕ), -(2 * h + 1 - (q : ℕ) : ℝ)) := if_neg hq.ne'

lemma spaced_handleState (hδ : 0 < δ) (hδ' : δ ≤ 1) : Spaced (handleState δ h) where
  pos q := by unfold handleState; split_ifs <;> positivity
  mul_le p q hpq := by
    have hq : 0 < (q : ℕ) := (Nat.zero_le _).trans_lt hpq
    rw [handleState_of_pos hq]
    rcases (p : ℕ).eq_zero_or_pos with hp | hp
    · rw [show p = 0 from Fin.ext hp, handleState_zero]
      show 4 * (δ / 4 ^ (q : ℕ)) ≤ 1
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact le_trans (by linarith) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 4) hq.ne')
    · rw [handleState_of_pos hp]
      show 4 * (δ / 4 ^ (q : ℕ)) ≤ δ / 4 ^ (p : ℕ)
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (4 : ℝ) * 4 ^ (p : ℕ) ≤ 4 ^ (q : ℕ) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) hpq
      nlinarith

lemma handleState_moveStrand (j : Fin h) : handleState δ h (moveStrand j) =
    ((handleState δ h (restStrand j)).1 / 4, (handleState δ h (restStrand j)).2 + 1) := by
  rw [handleState_of_pos (Nat.succ_pos _), handleState_of_pos (Nat.succ_pos _)]
  simp [restStrand, moveStrand, pow_succ]
  constructor <;> ring

lemma two_le_depth (j : Fin h) : 2 ≤ -(handleState δ h (restStrand j)).2 := by
  rw [handleState_of_pos (Nat.succ_pos _)]
  simp [restStrand]
  have : (j : ℝ) + 1 ≤ h := by exact_mod_cast j.isLt
  linarith

/-- The phases of one handle. -/
lemma exists_isStretch_handle {N i : ℕ} (hN : 0 < N) (hδ : 0 < δ) (hδ' : δ ≤ 1) (j : Fin h) :
    ∃ ms w, IsStretch (fun t q p => (q ≠ moveStrand j → p = handleState δ h q) ∧
        (q = moveStrand j → ∀ k < 12, t ∈ Icc (handleKnot N i k) (handleKnot N i (k + 1)) →
          p ∈ handleRegion (handleState δ h (restStrand j)).1
            (-(handleState δ h (restStrand j)).2) k))
        (handleKnot N i 0) (handleKnot N i 12) (handleState δ h) (handleState δ h) ms w ∧
      (∀ g ∈ w, g.1 + 1 < 2 * h + 1) ∧
      levelProd (2 * h + 1) w = natBand _ 0 (2 * (j : ℕ) + 1) ^ 2 *
        natBand _ 0 (2 * (j : ℕ) + 2) ^ 2 * (natBand _ 0 (2 * (j : ℕ) + 1) ^ 2)⁻¹ *
        (natBand _ 0 (2 * (j : ℕ) + 2) ^ 2)⁻¹ := by
  set x := handleState δ h with hx
  set t := moveStrand j
  set q := restStrand j
  have hsp : Spaced x := spaced_handleState hδ hδ'
  set r := (x q).1 with hr
  set L := -(x q).2 with hL
  have hL2 : 2 ≤ L := two_le_depth j
  have hxt : x t = (r / 4, -(L - 1)) := by
    rw [hx, handleState_moveStrand]; simp [r, L, x, q]; ring
  have hx0 : x 0 = (1, 0) := handleState_zero
  have hr0 : 0 < r := hsp.pos q
  have hr4 : 4 * r ≤ 1 := by
    have := hsp.mul_le 0 q (by simp [q, restStrand, Fin.lt_def])
    rwa [hx0] at this
  have hqt : (q : ℕ) + 1 = t := rfl
  have hne : q ≠ t := fun e => by simp [Fin.ext_iff, ← hqt] at e
  have g0 : InGap x t (r / 4) t := by simpa [hxt] using hsp.inGap_self t
  have g1 : InGap x t (2 * r) q := hsp.inGap_two_mul t q
  have g2 : InGap x t (1 / 2) 1 := by simpa [hx0] using hsp.inGap_div t 0 one_lt_two (by norm_num)
  have g3 : InGap x t 2 0 := by simpa [hx0] using hsp.inGap_two_mul t 0
  have hinj : ∀ u v, u ≠ t → v ≠ t → (x u).1 = (x v).1 → u = v :=
    fun u v _ _ e => hsp.injective e
  have hpos : ∀ v, v ≠ t → 0 < (x v).1 := fun v _ => hsp.pos v
  have hgp : ∀ {k}, k ≤ (t : ℕ) → gapPosition t k = k := fun hk => if_pos hk
  have htm := t.isLt
  -- the strands between the centre and a gap are deeper than the mover
  have hdeep : ∀ v : Fin (2 * h + 1), 0 < (v : ℕ) → (v : ℕ) ≤ q → (x v).2 < -(L - 1) := by
    intro v hv hvq
    have e := handleState_of_pos (δ := δ) hv
    have e' := handleState_of_pos (δ := δ) (h := h) (q := q) (Nat.succ_pos _)
    have : ((v : ℕ) : ℝ) ≤ (q : ℕ) := by exact_mod_cast hvq
    simp only [hx, hL, e, e']
    linarith
  let Qk : ℕ → ℝ → Fin (2 * h + 1) → ℝ × ℝ → Prop := fun k _ v p =>
    (v ≠ t → p = x v) ∧ (v = t → p ∈ handleRegion r L k)
  have hseg : ∀ {p q u : ℝ}, u ∈ Icc (0 : ℝ) 1 → p + u * (q - p) ∈ uIcc p q :=
    fun {p q u} hu => by
      rcases le_total p q with h | h
      · rw [uIcc_of_le h]; constructor <;> nlinarith [hu.1, hu.2]
      · rw [uIcc_of_ge h]; constructor <;> nlinarith [hu.1, hu.2]
  have lift : ∀ {a b ρ h₁ h₂ : ℝ} {k g : ℕ}, InGap x t ρ g →
      (∀ z ∈ uIcc h₁ h₂, (ρ, z) ∈ handleRegion r L k) →
      IsSteps (Qk k) a b (update x t (ρ, h₁)) (update x t (ρ, h₂)) [(t, (ρ, h₂))] [] :=
    fun hg hz => isSteps_lift hg hinj hpos (fun u _ v hv => ⟨fun _ => rfl, fun e => absurd e hv⟩)
      fun u _ v hv => ⟨fun e => absurd rfl e, fun _ => hz _ (hseg hv)⟩
  have slide : ∀ {a b ρ ρ' z : ℝ} {k g g' : ℕ} (ov : Bool), InGap x t ρ g → InGap x t ρ' g' →
      g ≤ t → g' ≤ t →
      (∀ v : Fin (2 * h + 1), v ≠ t → min g g' ≤ (v : ℕ) → (v : ℕ) < max g g' →
        if ov then (x v).2 < z else z < (x v).2) →
      (∀ ρ'' ∈ uIcc ρ ρ', (ρ'', z) ∈ handleRegion r L k) →
      IsSteps (Qk k) a b (update x t (ρ, z)) (update x t (ρ', z)) [(t, (ρ', z))]
        (slideLevels g g' ov) := fun {a b ρ ρ' z k g g'} ov hg hg' hgt hgt' hz hQ => by
    have := isSteps_slide (Q := Qk k) (a := a) (b := b) ov hg hg' (by omega) (by omega) hinj hpos
      hz (fun u _ v hv => ⟨fun _ => rfl, fun e => absurd e hv⟩)
      fun u _ v hv => ⟨fun e => absurd rfl e, fun _ => hQ _ (hseg hv)⟩
    rwa [hgp hgt, hgp hgt'] at this
  have hbet : ∀ v : Fin (2 * h + 1), v ≠ t → ∀ g g' : ℕ, g ≤ t → g' ≤ t →
      min g g' ≤ (v : ℕ) → (v : ℕ) < max g g' → 1 ≤ min g g' → (x v).2 < -(L - 1) :=
    fun v _ g g' _ _ h1 h2 h3 => hdeep v (by omega) (by omega)
  have hzero : ∀ v : Fin (2 * h + 1), min 1 0 ≤ (v : ℕ) → (v : ℕ) < max 1 0 → x v = (1, 0) :=
    fun v _ h2 => (show v = 0 from Fin.ext (by simpa using h2)) ▸ hx0
  set lo := -(L + 1 / 2) with hlo
  set zb := -(L - 1) with hzb
  let st : ℕ → Fin (2 * h + 1) → ℝ × ℝ
    | 1 => update x t (r / 4, lo)
    | 2 => update x t (2 * r, lo)
    | 3 => update x t (2, 1)
    | 4 => update x t (2, -1 / 2)
    | 5 => update x t (2 * r, lo)
    | 6 => update x t (r / 4, lo)
    | 7 => update x t (r / 4, zb)
    | 8 => update x t (1 / 2, zb)
    | 9 => update x t (2, -1 / 2)
    | 10 => update x t (2, 1)
    | 11 => update x t (1 / 2, zb)
    | _ => update x t (r / 4, zb)
  let wd : ℕ → List (ℕ × Bool)
    | 1 => slideLevels t q false
    | 2 => [] ++ (slideLevels q 1 true ++ ([] ++ slideLevels 1 0 true))
    | 4 => slideLevels 0 1 false ++ ([] ++ (slideLevels 1 q true ++ []))
    | 5 => slideLevels q t false
    | 7 => slideLevels t 1 true
    | 8 => [] ++ slideLevels 1 0 false
    | 10 => slideLevels 0 1 true ++ []
    | 11 => slideLevels 1 t true
    | _ => []
  have hq1 : 1 ≤ (q : ℕ) := Nat.succ_pos _
  have hmono : ∀ k, handleKnot N i k < handleKnot N i (k + 1) := fun k => by
    unfold handleKnot; gcongr; simp
  have main : ∀ k < 12, ∃ ms, IsStretch (Qk k) (handleKnot N i k) (handleKnot N i (k + 1))
      (st k) (st (k + 1)) ms (wd k) := by
    intro k hk
    suffices ∃ l, IsSteps (Qk k) (handleKnot N i k) (handleKnot N i (k + 1)) (st k) (st (k + 1))
        l (wd k) from this.elim fun l hl => ⟨_, hl.isStretch_spread (hmono k)⟩
    have hU : ∀ {ρ z : ℝ}, ρ ∈ Icc (2 * r) 2 → z ∈ Icc lo 1 → z < 0 → (ρ < 1 / 2 → z ≤ zb) →
        (ρ, z) ∈ handleRegion r L 4 := fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
    interval_cases k
    · exact ⟨_, lift g0 fun z hz => by
        rw [uIcc_of_ge (by simp only [zb]; linarith)] at hz; exact ⟨rfl, hz⟩⟩
    · exact ⟨_, slide false g0 g1 le_rfl (by omega) (fun v _ h1 h2 => by
          obtain rfl : v = q := Fin.ext (by omega)
          simp only [Bool.false_eq_true, if_false, lo, L]; linarith)
        fun ρ hρ => by rw [uIcc_of_le (by linarith)] at hρ; exact ⟨rfl, hρ⟩⟩
    · refine ⟨_, (lift g1 fun z hz => ?_).append ((slide true g1 g2 (by omega) (by omega)
        (fun v hv h1 h2 => by simpa using hbet v hv _ _ (by omega) (by omega) h1 h2 (by omega))
        fun ρ hρ => ?_).append ((lift (h₂ := 1) g2 fun z hz => ?_).append (slide true g2 g3
          (by omega) (by omega) (fun v _ h1 h2 => by simp [hzero v h1 h2]) fun ρ hρ => ?_)))⟩
      · rw [uIcc_of_le (by simp only [zb]; linarith)] at hz
        exact ⟨⟨le_rfl, by linarith⟩, ⟨hz.1, by simp only [zb] at hz; linarith [hz.2]⟩,
          fun _ => by linarith, fun e => by linarith, fun _ => hz.2⟩
      · rw [uIcc_of_le (by linarith)] at hρ
        exact ⟨⟨hρ.1, by linarith [hρ.2]⟩, ⟨by simp only [zb]; linarith,
          by simp only [zb]; linarith⟩, fun _ => by linarith [hρ.2],
          fun e => by linarith [hρ.2], fun _ => le_rfl⟩
      · rw [uIcc_of_le (by simp only [zb]; linarith)] at hz
        exact ⟨⟨by linarith, by norm_num⟩, ⟨by simp only [zb] at hz ⊢; linarith [hz.1], hz.2⟩,
          fun _ => by norm_num, fun e => by norm_num at e, fun e => absurd e (lt_irrefl _)⟩
      · rw [uIcc_of_le (by norm_num)] at hρ
        exact ⟨⟨by linarith [hρ.1], hρ.2⟩, ⟨by linarith, le_rfl⟩,
          fun e => absurd e one_ne_zero, fun _ => zero_lt_one,
          fun e => absurd e (not_lt.2 hρ.1)⟩
    · exact ⟨_, lift g3 fun z hz => by
        rw [uIcc_of_ge (by norm_num)] at hz
        exact ⟨rfl, by linarith [hz.1], hz.2⟩⟩
    · refine ⟨_, (slide false g3 g2 (by omega) (by omega) (fun v _ h1 h2 => by
          simp [hzero v (by omega) (by omega)]; norm_num) fun ρ hρ => ?_).append
        ((lift (h₂ := zb) g2 fun z hz => ?_).append ((slide true g2 g1 (by omega) (by omega)
          (fun v hv h1 h2 => by simpa using hbet v hv _ _ (by omega) (by omega) h1 h2 (by omega))
          fun ρ hρ => ?_).append (lift (h₂ := lo) g1 fun z hz => ?_)))⟩
      · rw [uIcc_of_ge (by norm_num)] at hρ
        exact hU ⟨by linarith [hρ.1], hρ.2⟩ ⟨by linarith, by norm_num⟩
          (by norm_num) fun e => absurd e (not_lt.2 hρ.1)
      · rw [uIcc_of_ge (by simp only [zb]; linarith)] at hz
        exact hU ⟨by linarith, by norm_num⟩
          ⟨by simp only [zb] at hz ⊢; linarith [hz.1], by linarith [hz.2]⟩
          (by linarith [hz.2]) fun e => absurd e (lt_irrefl _)
      · rw [uIcc_of_ge (by linarith)] at hρ
        exact hU ⟨hρ.1, by linarith [hρ.2]⟩
          ⟨by simp only [zb]; linarith, by simp only [zb]; linarith⟩
          (by simp only [zb]; linarith) fun _ => le_rfl
      · rw [uIcc_of_ge (by simp only [zb]; linarith)] at hz
        simp only [zb] at hz
        exact hU ⟨le_rfl, by linarith⟩ ⟨hz.1, by linarith [hz.2]⟩ (by linarith [hz.2])
          fun _ => hz.2
    · exact ⟨_, slide false g1 g0 (by omega) le_rfl (fun v _ h1 h2 => by
          obtain rfl : v = q := Fin.ext (by omega)
          simp only [Bool.false_eq_true, if_false, lo, L]; linarith)
        fun ρ hρ => by rw [uIcc_of_ge (by linarith)] at hρ; exact ⟨rfl, hρ⟩⟩
    · exact ⟨_, lift g0 fun z hz => by
        rw [uIcc_of_le (by simp only [zb]; linarith)] at hz; exact ⟨rfl, hz⟩⟩
    · exact ⟨_, slide true g0 g2 le_rfl (by omega)
        (fun v hv h1 h2 => by
          simpa using hdeep v (by omega) (by simp only [← hqt] at h2 ⊢; omega))
        fun ρ hρ => by rw [uIcc_of_le (by linarith)] at hρ; exact ⟨rfl, hρ⟩⟩
    · refine ⟨_, (lift (h₂ := -1 / 2) g2 fun z hz => ?_).append (slide false g2 g3 (by omega)
        (by omega) (fun v _ h1 h2 => by simp [hzero v h1 h2]; norm_num) fun ρ hρ => ?_)⟩
      · rw [uIcc_of_le (by simp only [zb]; linarith)] at hz
        exact hU ⟨by linarith, by norm_num⟩
          ⟨by simp only [zb] at hz ⊢; linarith [hz.1], by linarith [hz.2]⟩
          (by linarith [hz.2]) fun e => absurd e (lt_irrefl _)
      · rw [uIcc_of_le (by norm_num)] at hρ
        exact hU ⟨by linarith [hρ.1], hρ.2⟩ ⟨by linarith, by norm_num⟩
          (by norm_num) fun e => absurd e (not_lt.2 hρ.1)
    · exact ⟨_, lift g3 fun z hz => by
        rw [uIcc_of_le (by norm_num)] at hz
        exact ⟨rfl, by linarith [hz.1], hz.2⟩⟩
    · refine ⟨_, (slide true g3 g2 (by omega) (by omega) (fun v _ h1 h2 => by
          simp [hzero v (by omega) (by omega)]) fun ρ hρ => ?_).append (lift g2 fun z hz => ?_)⟩
      · rw [uIcc_of_ge (by norm_num)] at hρ
        exact ⟨⟨by linarith [hρ.1], hρ.2⟩, ⟨by linarith, le_rfl⟩,
          fun e => absurd e one_ne_zero, fun _ => zero_lt_one,
          fun e => absurd e (not_lt.2 hρ.1)⟩
      · rw [uIcc_of_ge (by simp only [zb]; linarith)] at hz
        exact ⟨⟨by linarith, by norm_num⟩, ⟨by simp only [zb] at hz ⊢; linarith [hz.1], hz.2⟩,
          fun _ => by norm_num, fun e => by norm_num at e, fun e => absurd e (lt_irrefl _)⟩
    · exact ⟨_, slide true g2 g0 (by omega) le_rfl
        (fun v hv h1 h2 => by
          simpa using hdeep v (by omega) (by simp only [← hqt] at h2 ⊢; omega))
        fun ρ hρ => by rw [uIcc_of_ge (by linarith)] at hρ; exact ⟨rfl, hρ⟩⟩
  obtain ⟨ms, hms⟩ := exists_isStretch_range (handleKnot N i) st Qk wd 12 main
  have e0 : st 0 = x := (congrArg (update x t) hxt.symm).trans (update_eq_self t x)
  have e12 : st 12 = x := (congrArg (update x t) hxt.symm).trans (update_eq_self t x)
  rw [e0, e12] at hms
  refine ⟨ms, _, hms.mono fun u hu v p hp => ⟨fun hv => ?_, fun hv k hk hku => (hp k hk hku).2 hv⟩,
    ?_, ?_⟩
  · obtain ⟨k, hk, hku⟩ := exists_mem_Icc_knot hu.1 12 (by norm_num) hu.2
    exact (hp k hk hku).1 hv
  · have hb : ∀ g g' : ℕ, ∀ ov, ∀ e ∈ slideLevels g g' ov, e.1 + 1 ≤ max g g' := by
      intro g g' ov e he
      unfold slideLevels at he
      split_ifs at he <;> simp only [upRun, downRun, List.mem_map, List.mem_range] at he <;>
        obtain ⟨l, hl, rfl⟩ := he <;> simp only <;> omega
    intro g hg
    obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.1 hg
    rw [List.mem_range] at hk
    suffices g.1 + 1 ≤ (t : ℕ) by omega
    interval_cases k <;>
      simp only [wd, List.mem_append, List.not_mem_nil, or_false, false_or] at hgk <;>
      first
        | exact (hb _ _ _ g hgk).trans (by omega)
        | exact hgk.elim (fun e => (hb _ _ _ g e).trans (by omega))
            fun e => (hb _ _ _ g e).trans (by omega)
  · have hflat : (List.range 12).flatMap wd = slideLevels t q false ++
        ((slideLevels q 1 true ++ (slideLevels 1 0 true ++
          (slideLevels 0 1 false ++ slideLevels 1 q true))) ++ (slideLevels q t false ++
        (slideLevels t 1 true ++ (slideLevels 1 0 false ++
          (slideLevels 0 1 true ++ slideLevels 1 t true))))) := by
      simp [List.range_succ, wd]
    have hd : (q : ℕ) = 0 + 1 + 2 * (j : ℕ) := by simp [q, restStrand]; omega
    have hdown : slideLevels (t : ℕ) q false = [((q : ℕ), false)] := by
      simp [slideLevels, downRun, ← hqt]
    have hup : slideLevels (q : ℕ) t false = [((q : ℕ), true)] := by
      simp [slideLevels, upRun, ← hqt]
    have hA := levelProd_loop (m := 2 * h + 1) 0 (2 * (j : ℕ)) true
    have hB := levelProd_loop (m := 2 * h + 1) 0 (2 * (j : ℕ) + 1) false
    simp only [if_true, Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] at hA hB
    rw [show 0 + 1 + 2 * (j : ℕ) = (q : ℕ) by omega, zero_add] at hA
    rw [show 0 + 1 + (2 * (j : ℕ) + 1) = (q : ℕ) + 1 by omega, hqt, zero_add] at hB
    rw [hflat]
    simp only [levelProd_append] at hA hB ⊢
    rw [hA, hB, hdown, hup, levelProd_singleton, levelProd_singleton, if_pos rfl,
      if_neg Bool.false_ne_true, ← hqt, ← mul_assoc, ← mul_assoc,
      show (q : ℕ) = 2 * (j : ℕ) + 1 by omega]
    exact commutator_natBand (Nat.succ_pos _) (by omega)

/-- The schedule of all handles, in the intervals of the blocks after the first `s` of `N`. -/
theorem exists_handles_schedule {N s : ℕ} (hs : s + h < N) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ c < 1, ∃ ms w, IsStretch (HandleTrack δ N s) 0 c (handleState δ h) (handleState δ h) ms w ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q, HandleTrack δ N s t q (path (handleState δ h) ms t q)) ∧
      (∀ g ∈ w, g.1 + 1 < 2 * h + 1) ∧ levelProd (2 * h + 1) w = handlesBraid (2 * h + 1) h 0 := by
  set x := handleState δ h
  have hsp : Spaced x := spaced_handleState hδ hδ'
  have hN : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  choose msH wH hH hbH hpH using fun (j : Fin h) =>
    exists_isStretch_handle (i := s + j) hN hδ hδ' j
  let T : ℕ → ℝ := fun j => (s + j : ℕ) / N
  have hk0 : ∀ i : ℕ, (i : ℝ) / N ≤ handleKnot N i 0 := fun i => by
    unfold handleKnot; gcongr; norm_num
  have hk12 : ∀ i : ℕ, handleKnot N i 12 ≤ ((i + 1 : ℕ) : ℝ) / N := fun i => by
    unfold handleKnot; push_cast; gcongr; norm_num
  have hk' : ∀ i : ℕ, handleKnot N i 0 ≤ handleKnot N i 12 := fun i => by
    unfold handleKnot; gcongr; norm_num
  have hkm : ∀ i : ℕ, ∀ {k l : ℕ}, k ≤ l → handleKnot N i k ≤ handleKnot N i l :=
      fun i k l hkl => by
    unfold handleKnot; gcongr
  have hT : ∀ i j : ℕ, i ≤ j → (i : ℝ) / N ≤ (j : ℝ) / N := fun i j hij => by gcongr
  let wd : ℕ → List (ℕ × Bool) := fun j => if hj : j < h then wH ⟨j, hj⟩ else []
  let Qj : ℕ → ℝ → Fin (2 * h + 1) → ℝ × ℝ → Prop := fun j u v p =>
    ∀ (hj : j < h), (v ≠ moveStrand ⟨j, hj⟩ → p = x v) ∧ (v = moveStrand ⟨j, hj⟩ →
      ((u ≤ handleKnot N (s + j) 0 ∨ handleKnot N (s + j) 12 ≤ u) → p = x v) ∧
        ∀ k < 12, u ∈ Icc (handleKnot N (s + j) k) (handleKnot N (s + j) (k + 1)) →
          p ∈ handleRegion (x (restStrand ⟨j, hj⟩)).1 (-(x (restStrand ⟨j, hj⟩)).2) k)
  have hblock : ∀ j < h, ∃ ms, IsStretch (Qj j) (T j) (T (j + 1)) x x ms (wd j) := fun j hj => by
    have h1 := (isStretch_rest (Q := fun _ v p => p = x v) (hk0 (s + j)) fun _ _ _ => rfl).glue
      ((hH ⟨j, hj⟩).glue (isStretch_rest (Q := fun _ v p => p = x v) (hk12 (s + j))
        fun _ _ _ => rfl))
    simp only [wd, dif_pos hj]
    show ∃ ms, IsStretch (Qj j) (T j) (((s + j + 1 : ℕ) : ℝ) / N) x x ms _
    simp only [List.nil_append, List.append_nil] at h1
    refine ⟨_, h1.mono ?_⟩
    rintro u hu v p ⟨hp1, hp2⟩ _
    refine ⟨fun hv => ?_, fun hv => ⟨fun he => ?_, fun k hk hku => ?_⟩⟩
    · rcases le_or_gt u (handleKnot N (s + j) 0) with e | e
      · exact hp1 ⟨hu.1, e⟩
      · obtain ⟨hp3, hp4⟩ := hp2 ⟨e.le, hu.2⟩
        rcases le_or_gt u (handleKnot N (s + j) 12) with e' | e'
        · exact (hp3 ⟨e.le, e'⟩).1 hv
        · exact hp4 ⟨e'.le, hu.2⟩
    · rcases he with e | e
      · exact hp1 ⟨hu.1, e⟩
      · exact (hp2 ⟨(hk' _).trans e, hu.2⟩).2
          ⟨e, hu.2⟩
    · have e0 : handleKnot N (s + j) 0 ≤ u := hku.1.trans' (hkm _ (Nat.zero_le k))
      have e12 : u ≤ handleKnot N (s + j) 12 := hku.2.trans (hkm _ hk)
      exact ((hp2 ⟨e0, hu.2⟩).1 ⟨e0, e12⟩).2 hv k hk hku
  obtain ⟨ms, hms⟩ := exists_isStretch_range T (fun _ => x) Qj wd h hblock
  have h0 : (0 : ℝ) ≤ T 0 := by simp only [T]; positivity
  have hlt : T h < 1 := by
    simp only [T]; rw [div_lt_one hNR]; exact_mod_cast hs
  have hTm : ∀ {i l : ℕ}, i ≤ l → T i ≤ T l := fun hil => hT _ _ (by omega)
  have hall := (isStretch_rest (Q := fun _ v p => p = x v) h0 fun _ _ _ => rfl).glue hms
  simp only [List.nil_append] at hall
  suffices hst : IsStretch (HandleTrack δ N s) 0 (T h) x x ms ((List.range h).flatMap wd) by
    refine ⟨T h, hlt, ms, _, hst, fun t ht q => ?_, ?_, ?_⟩
    · have hv : Valid (T h) x [] := ⟨hlt, hsp.injective, hsp.pos⟩
      rcases le_or_gt t (T h) with e | e
      · simpa using hst.path_mem hv t ⟨ht.1, e⟩ q
      · have hp : path x ms t q = x q := by simpa [path] using congrFun (hst.path_of_ge hv t e.le) q
        rw [hp]
        refine ⟨fun _ => rfl, fun j _ => ⟨fun _ => rfl, fun k hk hku => absurd hku.2 ?_⟩⟩
        exact not_le.2 ((((hkm (s + j) hk).trans (hk12 (s + j))).trans
          (hT (s + j + 1) (s + h) (by omega))).trans_lt e)
    · intro g hg
      obtain ⟨k, hk, hgk⟩ := List.mem_flatMap.1 hg
      rw [List.mem_range] at hk
      simp only [wd, dif_pos hk] at hgk
      exact hbH _ g hgk
    · rw [levelProd_flatMap]
      have key : ∀ l o, ((List.range l).map fun i => natBand (2 * h + 1) 0 (o + 2 * i + 1) ^ 2 *
          natBand _ 0 (o + 2 * i + 2) ^ 2 * (natBand _ 0 (o + 2 * i + 1) ^ 2)⁻¹ *
          (natBand _ 0 (o + 2 * i + 2) ^ 2)⁻¹).prod = handlesBraid (2 * h + 1) l o := by
        intro l
        induction l with
        | zero => exact fun _ => rfl
        | succ l ih =>
          intro o
          rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, handlesBraid,
            ← ih (o + 2)]
          simp only [mul_zero, add_zero, Function.comp_def]
          congr 2
          exact List.map_congr_left fun i _ => by
            simp only [show o + 2 * (i + 1) = o + 2 + 2 * i by omega]
      rw [← key h 0]
      refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
      rw [List.mem_range] at hi
      simp only [wd, dif_pos hi, hpH, zero_add]
  refine hall.mono ?_
  · rintro u hu v p ⟨hp1, hp2⟩
    have hcases : p = x v ∨ ∃ k < h, u ∈ Icc (T k) (T (k + 1)) ∧ Qj k u v p := by
      rcases le_or_gt u (T 0) with e | e
      · exact .inl (hp1 ⟨hu.1, e⟩)
      · rcases h.eq_zero_or_pos with e0 | e0
        · exact absurd (e0 ▸ hu.2) (not_le.2 e)
        · obtain ⟨k, hk, hku⟩ := exists_mem_Icc_knot e.le h e0 hu.2
          exact .inr ⟨k, hk, hku, hp2 ⟨e.le, hu.2⟩ k hk hku⟩
    refine ⟨fun hv => ?_, fun j hv => ⟨fun he => ?_, fun k hk hku => ?_⟩⟩
    · rcases hcases with e | ⟨k, hk, -, hq⟩
      · exact e
      · exact (hq hk).1 (hv _)
    · rcases hcases with e | ⟨k, hk, -, hq⟩
      · exact e
      · rcases eq_or_ne k (j : ℕ) with rfl | hne
        · exact ((hq hk).2 hv).1 he
        · exact (hq hk).1 fun e => hne (by simpa [moveStrand, Fin.ext_iff] using e.symm.trans hv)
    · have hkm' : ∀ {l}, l ≤ 12 → (T j : ℝ) ≤ handleKnot N (s + j) l ∧
          handleKnot N (s + j) l ≤ T (j + 1) := fun {l} hl =>
        ⟨(hk0 _).trans (hkm _ (Nat.zero_le l)), (hkm _ hl).trans (hk12 _)⟩
      have huj : u ∈ Icc (T j) (T (j + 1)) :=
        ⟨(hkm' hk.le).1.trans hku.1, hku.2.trans (hkm' hk).2⟩
      exact ((hp2 ⟨(hTm (Nat.zero_le _)).trans huj.1, hu.2⟩ j j.isLt huj j.isLt).2 hv).2 k hk hku

end BraidSchedule

end Canon

end
