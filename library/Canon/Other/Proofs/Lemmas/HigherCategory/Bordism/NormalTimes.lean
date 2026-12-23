import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Squeezing the times towards those of a normal cell

A step towards a normal cell moves the times from a direction `m` on towards constants, as far as
weights of the time in that direction prescribe. With weights `1` in two bands such a step makes
times equal which the relation of the next step identifies, up to the relation of the step before.

## Main definitions

* `Canon.Bordism.StepRel`: the relation of the times at a step.
* `Canon.Bordism.bandWeight`: a weight which is `1` below `p` and `0` above `q`.
* `Canon.Bordism.squeezeTime`: the change of time of a step.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Canon.Bordism

variable {n : ℕ}

/-- Two times lie in the band below `q`, or in the band above `1 - q`. -/
def SameBand (q t u : ℝ) : Prop := t ≤ q ∧ u ≤ q ∨ 1 - q ≤ t ∧ 1 - q ≤ u

/-- Times in the unit cube which agree in the directions below `L`, except from a direction below
`m` in which they lie in the same band of width `q`. -/
def StepRel (q : ℝ) (m L : ℕ) (t u : Fin n → ℝ) : Prop :=
  (∀ i, t i ∈ Ioo (0 : ℝ) 1 ∧ u i ∈ Ioo (0 : ℝ) 1) ∧
    ∀ j : Fin n, t j = u j ∨ L ≤ (j : ℕ) ∨ ∃ i ≤ j, (i : ℕ) < m ∧ SameBand q (t i) (u i)

theorem SameBand.mono {p q t u : ℝ} (hpq : p ≤ q) (h : SameBand p t u) : SameBand q t u :=
  h.imp (fun h ↦ ⟨h.1.trans hpq, h.2.trans hpq⟩) fun h ↦
    ⟨le_trans (by linarith) h.1, le_trans (by linarith) h.2⟩

theorem NormalRel.stepRel {L : ℕ} {t u : Fin n → ℝ} (h : NormalRel L t u) :
    StepRel (1 / 3) L L t u := by
  refine ⟨h.1, fun j ↦ ?_⟩
  by_cases hj : L ≤ (j : ℕ)
  · exact Or.inr (Or.inl hj)
  · rcases h.2 j (not_le.1 hj) with he | ⟨i, hij, hi⟩
    · exact Or.inl he
    · refine Or.inr (Or.inr ⟨i, hij, lt_of_le_of_lt hij (not_le.1 hj), hi.imp id ?_⟩)
      rintro ⟨h₁, h₂⟩
      constructor <;> linarith

theorem StepRel.mono {p q : ℝ} (hpq : p ≤ q) {m L : ℕ} {t u : Fin n → ℝ}
    (h : StepRel p m L t u) : StepRel q m L t u :=
  ⟨h.1, fun j ↦ (h.2 j).imp id (Or.imp id fun ⟨i, hij, him, hi⟩ ↦ ⟨i, hij, him, hi.mono hpq⟩)⟩

theorem StepRel.symm {q : ℝ} {m L : ℕ} {t u : Fin n → ℝ} (h : StepRel q m L t u) :
    StepRel q m L u t :=
  ⟨fun i ↦ (h.1 i).symm, fun j ↦ (h.2 j).imp Eq.symm
    (Or.imp id fun ⟨i, hij, him, hi⟩ ↦ ⟨i, hij, him, hi.imp And.symm And.symm⟩)⟩

/-- Before the first step related times are equal. -/
theorem StepRel.eq_of_zero {q : ℝ} {L : ℕ} (hL : n ≤ L) {t u : Fin n → ℝ}
    (h : StepRel q 0 L t u) : t = u :=
  funext fun j ↦ (h.2 j).resolve_right <| by
    rintro (hj | ⟨i, -, hi, -⟩) <;> omega

/-- Past the last direction the relations agree. -/
theorem StepRel.of_le {q : ℝ} {L : ℕ} (hL : n ≤ L) {t u : Fin n → ℝ} (h : StepRel q L L t u) :
    StepRel q n n t u :=
  ⟨h.1, fun j ↦ (h.2 j).imp id fun h ↦ Or.inr <| (h.resolve_left (by omega)).imp
    fun i hi ↦ ⟨hi.1, i.2, hi.2.2⟩⟩

/-- Times related more closely stay related under small translations. -/
theorem StepRel.eventually_add {p q : ℝ} (hpq : p < q) {m L : ℕ} {t u : Fin n → ℝ}
    (h : StepRel p m L t u) : ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), StepRel q m L (t + w) (u + w) := by
  have hc : ∀ (t : Fin n → ℝ) i, ContinuousAt (fun w : Fin n → ℝ ↦ t i + w i) 0 := fun t i ↦
    (continuous_const.add (continuous_apply i)).continuousAt
  have hmem : ∀ (t : Fin n → ℝ) i, t i ∈ Ioo (0 : ℝ) 1 →
      ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), t i + w i ∈ Ioo (0 : ℝ) 1 := fun t i ht ↦
    (hc t i).eventually (isOpen_Ioo.mem_nhds (by simpa using ht))
  have hle : ∀ (t : Fin n → ℝ) i, t i ≤ p → ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), t i + w i ≤ q :=
    fun t i ht ↦ (hc t i).eventually (Iic_mem_nhds (by simpa using ht.trans_lt hpq))
  have hge : ∀ (t : Fin n → ℝ) i, 1 - p ≤ t i →
      ∀ᶠ w in 𝓝 (0 : Fin n → ℝ), 1 - q ≤ t i + w i :=
    fun t i ht ↦ (hc t i).eventually (Ici_mem_nhds (by simp only [Pi.zero_apply]; linarith))
  refine (eventually_all.2 fun i ↦ (hmem t i (h.1 i).1).and (hmem u i (h.1 i).2)).and
    (eventually_all.2 fun j ↦ ?_)
  rcases h.2 j with he | hj | ⟨i, hij, him, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact .of_forall fun w ↦ Or.inl (by simp [he])
  · exact .of_forall fun w ↦ Or.inr (Or.inl hj)
  · exact ((hle t i h₁).and (hle u i h₂)).mono fun w hw ↦
      Or.inr (Or.inr ⟨i, hij, him, Or.inl hw⟩)
  · exact ((hge t i h₁).and (hge u i h₂)).mono fun w hw ↦
      Or.inr (Or.inr ⟨i, hij, him, Or.inr hw⟩)

/-- A smooth weight which is `1` up to `p` and `0` from `q` on. -/
def bandWeight (p q t : ℝ) : ℝ := smoothTransition ((q - t) / (q - p))

theorem bandWeight_mem_Icc (p q t : ℝ) : bandWeight p q t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem bandWeight_eq_one {p q t : ℝ} (hpq : p < q) (h : t ≤ p) : bandWeight p q t = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hpq)).2 (by linarith))

theorem lt_of_bandWeight_ne_zero {p q t : ℝ} (hpq : p < q) (h : bandWeight p q t ≠ 0) : t < q :=
  not_le.1 fun ht ↦ h (smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 hpq).le))

theorem contDiff_bandWeight (p q : ℝ) : ContDiff ℝ ∞ (bandWeight p q) :=
  smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- The weights of the two bands: they are nonnegative, with sum at most one, they vanish outside
the bands of width `q`, and their sum is one in those of width `p`. -/
theorem bandWeight_spec {p q : ℝ} (hpq : p < q) (hq : q ≤ 1 / 2) (t : ℝ) :
    0 ≤ bandWeight p q t ∧ 0 ≤ bandWeight p q (1 - t) ∧
      bandWeight p q t + bandWeight p q (1 - t) ≤ 1 ∧
      (bandWeight p q t ≠ 0 → t < q ∧ bandWeight p q (1 - t) = 0) ∧
      (bandWeight p q (1 - t) ≠ 0 → 1 - q < t ∧ bandWeight p q t = 0) := by
  have h₁ : bandWeight p q t ≠ 0 → t < q ∧ bandWeight p q (1 - t) = 0 := fun h ↦ by
    refine ⟨lt_of_bandWeight_ne_zero hpq h, by_contra fun h' ↦ ?_⟩
    linarith [lt_of_bandWeight_ne_zero hpq h, lt_of_bandWeight_ne_zero hpq h']
  refine ⟨(bandWeight_mem_Icc p q t).1, (bandWeight_mem_Icc p q _).1, ?_, h₁, fun h ↦ ?_⟩
  · rcases eq_or_ne (bandWeight p q t) 0 with h | h
    · linarith [(bandWeight_mem_Icc p q (1 - t)).2]
    · linarith [(h₁ h).2, (bandWeight_mem_Icc p q t).2]
  · exact ⟨by linarith [lt_of_bandWeight_ne_zero hpq h], by_contra fun h' ↦ h (h₁ h').2⟩

/-- The weights are constant on each band of width `p`, with sum one. -/
theorem SameBand.bandWeight_eq {p q t u : ℝ} (hpq : p < q) (hq : q ≤ 1 / 2)
    (h : SameBand p t u) :
    bandWeight p q t = bandWeight p q u ∧ bandWeight p q (1 - t) = bandWeight p q (1 - u) ∧
      bandWeight p q t + bandWeight p q (1 - t) = 1 := by
  rcases h with ⟨ht, hu⟩ | ⟨ht, hu⟩
  · have h1 := bandWeight_eq_one hpq ht
    have h2 := bandWeight_eq_one hpq hu
    rw [((bandWeight_spec hpq hq t).2.2.2.1 (by rw [h1]; exact one_ne_zero)).2,
      ((bandWeight_spec hpq hq u).2.2.2.1 (by rw [h2]; exact one_ne_zero)).2, h1, h2]
    simp
  · have h1 : bandWeight p q (1 - t) = 1 := bandWeight_eq_one hpq (by linarith)
    have h2 : bandWeight p q (1 - u) = 1 := bandWeight_eq_one hpq (by linarith)
    rw [((bandWeight_spec hpq hq t).2.2.2.2 (by rw [h1]; exact one_ne_zero)).2,
      ((bandWeight_spec hpq hq u).2.2.2.2 (by rw [h2]; exact one_ne_zero)).2, h1, h2]
    simp

/-- The change of time which moves, by `v` and by the weights `a`, `b` of the `m`-th time, that
time towards `1 / 8`, `7 / 8` and the later ones towards `1 / 2`. -/
def squeezeTime (m : Fin n) (a b : ℝ → ℝ) (v : ℝ) (t : Fin n → ℝ) : Fin n → ℝ := fun j ↦
  if j < m then t j else (1 - v * (a (t m) + b (t m))) * t j +
    v * (a (t m) * (if j = m then 1 / 8 else 1 / 2) + b (t m) * (if j = m then 7 / 8 else 1 / 2))

variable {m : Fin n} {a b : ℝ → ℝ} {v : ℝ} {t : Fin n → ℝ}

theorem squeezeTime_of_lt {j : Fin n} (h : j < m) : squeezeTime m a b v t j = t j := if_pos h

theorem squeezeTime_zero : squeezeTime m a b 0 t = t := by
  funext j
  simp [squeezeTime]

theorem squeezeTime_of_weights_zero (ha : a (t m) = 0) (hb : b (t m) = 0) :
    squeezeTime m a b v t = t := by
  funext j
  simp [squeezeTime, ha, hb]

theorem squeezeTime_congr {u : Fin n → ℝ} (h : ∀ j, m ≤ j → t j = u j) {j : Fin n} (hj : m ≤ j) :
    squeezeTime m a b v t j = squeezeTime m a b v u j := by
  simp [squeezeTime, h m le_rfl, h j hj]

theorem squeezeTime_one_of_sum {u : Fin n → ℝ} (ha : a (t m) = a (u m)) (hb : b (t m) = b (u m))
    (h : a (t m) + b (t m) = 1) {j : Fin n} (hj : m ≤ j) :
    squeezeTime m a b 1 t j = squeezeTime m a b 1 u j := by
  simp [squeezeTime, if_neg (not_lt.2 hj), ← ha, ← hb, h]

/-- A squeeze keeps times in the unit cube. -/
theorem squeezeTime_mem_Ioo (hv : v ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a (t m)) (hb : 0 ≤ b (t m))
    (hab : a (t m) + b (t m) ≤ 1) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (j : Fin n) :
    squeezeTime m a b v t j ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := ht j
  have key : ∀ c d : ℝ, c ∈ Ioo (0 : ℝ) 1 → d ∈ Ioo (0 : ℝ) 1 →
      (1 - v * (a (t m) + b (t m))) * t j + v * (a (t m) * c + b (t m) * d) ∈ Ioo (0 : ℝ) 1 := by
    intro c d hc hd
    have hva : 0 ≤ v * a (t m) := mul_nonneg hv.1 ha
    have hvb : 0 ≤ v * b (t m) := mul_nonneg hv.1 hb
    have hs : v * (a (t m) + b (t m)) ≤ 1 := mul_le_one₀ hv.2 (add_nonneg ha hb) hab
    have hl := lt_min h₀ (lt_min hc.1 hd.1)
    have hr := max_lt h₁ (max_lt hc.2 hd.2)
    have hl₀ := min_le_left (t j) (min c d)
    have hlc := (min_le_right (t j) (min c d)).trans (min_le_left c d)
    have hld := (min_le_right (t j) (min c d)).trans (min_le_right c d)
    have hr₀ := le_max_left (t j) (max c d)
    have hrc := (le_max_left c d).trans (le_max_right (t j) (max c d))
    have hrd := (le_max_right c d).trans (le_max_right (t j) (max c d))
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl₀ (sub_nonneg.2 hs),
      mul_le_mul_of_nonneg_left hlc hva, mul_le_mul_of_nonneg_left hld hvb,
      mul_le_mul_of_nonneg_left hr₀ (sub_nonneg.2 hs), mul_le_mul_of_nonneg_left hrc hva,
      mul_le_mul_of_nonneg_left hrd hvb]
  unfold squeezeTime
  by_cases hjm : j < m
  · rw [if_pos hjm]
    exact ht j
  · rw [if_neg hjm]
    refine key _ _ ?_ ?_ <;> split_ifs <;> norm_num

/-- A squeeze by band weights keeps a time in its band. -/
theorem sameBand_squeezeTime {q : ℝ} (hq : 1 / 8 ≤ q) (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a (t m)) (hb : 0 ≤ b (t m)) (hab : a (t m) + b (t m) ≤ 1)
    (hlo : a (t m) ≠ 0 → t m ≤ q ∧ b (t m) = 0) (hhi : b (t m) ≠ 0 → 1 - q ≤ t m)
    (hne : a (t m) ≠ 0 ∨ b (t m) ≠ 0) : SameBand q (t m) (squeezeTime m a b v t m) := by
  have hx : squeezeTime m a b v t m = (1 - v * (a (t m) + b (t m))) * t m +
      v * (a (t m) * (1 / 8) + b (t m) * (7 / 8)) := by
    simp [squeezeTime]
  rcases eq_or_ne (a (t m)) 0 with h | h
  · have hb' := hhi (hne.resolve_left (not_not_intro h))
    refine Or.inr ⟨hb', hx ▸ ?_⟩
    rw [h] at hab ⊢
    have : 0 ≤ v * b (t m) := mul_nonneg hv.1 hb
    have : v * b (t m) ≤ 1 := mul_le_one₀ hv.2 hb (by linarith)
    nlinarith
  · obtain ⟨ht, hb'⟩ := hlo h
    refine Or.inl ⟨ht, hx ▸ ?_⟩
    rw [hb'] at hab ⊢
    have : 0 ≤ v * a (t m) := mul_nonneg hv.1 ha
    have : v * a (t m) ≤ 1 := mul_le_one₀ hv.2 ha (by linarith)
    nlinarith

/-- The squeeze of a step by band weights identifies the times which the next relation
identifies, up to the relation of the step. -/
theorem StepRel.squeezeTime_band {p q r : ℝ} (hrp : r ≤ p) (hpq : p < q) (hq : q ≤ 1 / 2)
    {t u : Fin n → ℝ} (h : StepRel r ((m : ℕ) + 1) n t u) :
    StepRel r (m : ℕ) n (squeezeTime m (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) 1 t)
      (squeezeTime m (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) 1 u) := by
  have hw := bandWeight_spec hpq hq
  refine ⟨fun i ↦ ⟨squeezeTime_mem_Ioo (right_mem_Icc.2 zero_le_one) (hw _).1 (hw _).2.1
    (hw _).2.2.1
    (fun i ↦ (h.1 i).1) i, squeezeTime_mem_Ioo (right_mem_Icc.2 zero_le_one) (hw _).1 (hw _).2.1
      (hw _).2.2.1 (fun i ↦ (h.1 i).2) i⟩, fun j ↦ ?_⟩
  have hn : ∀ j : Fin n, ¬n ≤ (j : ℕ) := fun j ↦ by omega
  have low : ∀ i ≤ j, (i : ℕ) < m → SameBand r (t i) (u i) →
      ∃ i ≤ j, (i : ℕ) < m ∧ SameBand r
        (squeezeTime m (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) 1 t i)
        (squeezeTime m (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) 1 u i) :=
    fun i hij him hi ↦ ⟨i, hij, him, by rwa [squeezeTime_of_lt him, squeezeTime_of_lt him]⟩
  rcases lt_or_ge j m with hjm | hmj
  · rw [squeezeTime_of_lt hjm, squeezeTime_of_lt hjm]
    rcases h.2 j with he | hj | ⟨i, hij, -, hi⟩
    · exact Or.inl he
    · exact absurd hj (hn j)
    · exact Or.inr (Or.inr (low i hij (lt_of_le_of_lt hij hjm) hi))
  · -- either an earlier direction separates, or the squeezed times are equal
    by_cases hlow : ∃ i ≤ j, (i : ℕ) < m ∧ SameBand r (t i) (u i)
    · obtain ⟨i, hij, him, hi⟩ := hlow
      exact Or.inr (Or.inr (low i hij him hi))
    push Not at hlow
    refine Or.inl ?_
    by_cases hband : SameBand r (t m) (u m)
    · obtain ⟨e₁, e₂, e₃⟩ := (hband.mono hrp).bandWeight_eq hpq hq
      exact squeezeTime_one_of_sum e₁ e₂ e₃ hmj
    · have key : ∀ i : Fin n, i ≤ j → t i = u i := fun i hij ↦ by
        rcases h.2 i with he | hi | ⟨i', hii', hi', hb⟩
        · exact he
        · exact absurd hi (hn i)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
          · exact absurd hb (hlow i' (hii'.trans hij) hlt)
          · exact absurd (Fin.ext heq ▸ hb) hband
      simp [squeezeTime, key m hmj, key j le_rfl]

/-- The squeeze collapsing the times from `L` on identifies the times of the relation of the last
step up to that of the step before. -/
theorem StepRel.squeezeTime_collapse {q : ℝ} {L : Fin n} {t u : Fin n → ℝ}
    (h : StepRel q (L : ℕ) (L : ℕ) t u) :
    StepRel q (L : ℕ) n (squeezeTime L 1 0 1 t) (squeezeTime L 1 0 1 u) := by
  refine ⟨fun i ↦ ⟨squeezeTime_mem_Ioo (right_mem_Icc.2 zero_le_one) (by simp) (by simp) (by simp)
    (fun i ↦ (h.1 i).1) i, squeezeTime_mem_Ioo (right_mem_Icc.2 zero_le_one) (by simp) (by simp)
      (by simp) (fun i ↦ (h.1 i).2) i⟩, fun j ↦ ?_⟩
  rcases lt_or_ge j L with hj | hj
  · rcases h.2 j with he | hj' | ⟨i, hij, hi, hb⟩
    · exact Or.inl (by rw [squeezeTime_of_lt hj, squeezeTime_of_lt hj, he])
    · exact absurd (Fin.lt_def.1 hj) (not_lt.2 hj')
    · refine Or.inr (Or.inr ⟨i, hij, hi, ?_⟩)
      rwa [squeezeTime_of_lt (show i < L from hi), squeezeTime_of_lt (show i < L from hi)]
  · exact Or.inl
      (squeezeTime_one_of_sum (a := 1) (b := 0) (t := t) (u := u) rfl rfl (add_zero 1) hj)

/-- A squeeze by band weights of width `q` moves times inside their class. -/
theorem stepRel_squeezeTime_self {p q : ℝ} {L : ℕ} (hpq : p < q) (hq₀ : 1 / 8 ≤ q) (hq : q ≤ 1 / 2)
    (hm : (m : ℕ) < L) (hv : v ∈ Icc (0 : ℝ) 1) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    StepRel q L L t (squeezeTime m (bandWeight p q) (fun x ↦ bandWeight p q (1 - x)) v t) := by
  obtain ⟨ha, hb, hab, hlo, hhi⟩ := bandWeight_spec hpq hq (t m)
  refine ⟨fun i ↦ ⟨ht i, squeezeTime_mem_Ioo hv ha hb hab ht i⟩, fun j ↦ ?_⟩
  rcases lt_or_ge j m with hj | hj
  · exact Or.inl (squeezeTime_of_lt hj).symm
  · by_cases h : bandWeight p q (t m) = 0 ∧ bandWeight p q (1 - t m) = 0
    · exact Or.inl (congrFun (squeezeTime_of_weights_zero h.1
        (b := fun x ↦ bandWeight p q (1 - x)) h.2) j).symm
    · exact Or.inr (Or.inr ⟨m, hj, hm, sameBand_squeezeTime hq₀ hv ha hb hab
        (fun h ↦ ⟨(hlo h).1.le, (hlo h).2⟩) (fun h ↦ (hhi h).1.le) (not_and_or.1 h)⟩)

/-- A squeeze collapsing the times from `L` on moves times inside their class. -/
theorem stepRel_collapse_self {q : ℝ} {k : ℕ} {L : Fin n} (hv : v ∈ Icc (0 : ℝ) 1)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) : StepRel q k (L : ℕ) t (squeezeTime L 1 0 v t) := by
  refine ⟨fun i ↦ ⟨ht i, squeezeTime_mem_Ioo hv (by simp) (by simp) (by simp) ht i⟩, fun j ↦ ?_⟩
  rcases lt_or_ge j L with hj | hj
  · exact Or.inl (squeezeTime_of_lt hj).symm
  · exact Or.inr (Or.inl (Fin.le_def.1 hj))

/-- Squeezes depend smoothly on the times and the amount. -/
theorem contDiff_squeezeTime (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ squeezeTime m a b x.2 x.1 := by
  refine contDiff_pi.2 fun j ↦ ?_
  have hm : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ x.1 m :=
    (contDiff_apply ℝ ℝ m).comp contDiff_fst
  have hj : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ x.1 j :=
    (contDiff_apply ℝ ℝ j).comp contDiff_fst
  have hA : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ a (x.1 m) := ha.comp hm
  have hB : ContDiff ℝ ∞ fun x : (Fin n → ℝ) × ℝ ↦ b (x.1 m) := hb.comp hm
  unfold squeezeTime
  by_cases h : j < m
  · simpa [h] using hj
  · simp only [if_neg h]
    exact ((contDiff_const.sub (contDiff_snd.mul (hA.add hB))).mul hj).add
      (contDiff_snd.mul ((hA.mul contDiff_const).add (hB.mul contDiff_const)))

end Canon.Bordism

end
