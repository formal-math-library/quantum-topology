import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.ArcRelink
import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Profile

/-!
# Arcs with fingers at the two sides

Graphs over the height on four more positions, two at each side, give arcs in the box: an outer
arc runs along one of them, turns down in a cap, runs along a second one, turns up in a cup and
leaves along a third. The positions are then squeezed into the box.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace Canon.BraidWord

open Finger

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The position `i` among the `m + 4` positions. -/
def Finger.col (m i : ℕ) : Fin (m + 4) := ⟨min i (m + 3), by omega⟩

lemma Finger.col_val {i : ℕ} (h : i ≤ m + 3) : (col m i : ℕ) = i := min_eq_left h

/-- Disjoint graphs over the height on the wider positions, straight above `2 / 3` and below
`1 / 3`, where they end in the positions given by the permutation. -/
structure IsWideStrands (S : Fin (m + 4) → ℝ → V) (π : Equiv.Perm (Fin (m + 4))) : Prop where
  height : ∀ j z, S j z 2 = z
  contDiff : ∀ j, ContDiff ℝ ∞ (S j)
  injective : ∀ i j z, S i z = S j z → i = j
  bounds : ∀ j z, S j z 0 ∈ Icc (1 : ℝ) (m + 4) ∧ |S j z 1| ≤ 1
  top : ∀ j z, 2 / 3 ≤ z → S j z = !₂[(j : ℝ) + 1, 0, z]
  bottom : ∀ j z, z ≤ 1 / 3 → S j z = !₂[(π j : ℝ) + 1, 0, z]

/-- A curve that, on the unit interval, follows the strands of a set of positions or runs in a
region that the other strands avoid. -/
structure IsComponent (S : Fin (m + 4) → ℝ → V) (own : Set (Fin (m + 4))) (U : Set V) (c : ℝ)
    (Q : ℝ → V) : Prop where
  contDiff : ContDiff ℝ ∞ Q
  deriv_ne_zero : ∀ t, deriv Q t ≠ 0
  straight : ∀ t ∉ Ioo (0 : ℝ) 1, Q t = !₂[c, 0, t]
  mem : ∀ t ∈ Icc (0 : ℝ) 1, Q t 2 ∈ Icc (0 : ℝ) 1 ∧ Q t 0 ∈ Icc (1 : ℝ) (m + 4) ∧
    |Q t 1| ≤ 1 ∧ (Q t 2 ∉ Icc (1 / 16 : ℝ) (15 / 16) → Q t 0 ∈ Icc (3 : ℝ) (m + 2))
  injective : InjOn Q (Icc 0 1)
  cert : ∀ t ∈ Icc (0 : ℝ) 1, (∃ j ∈ own, Q t = S j (Q t 2)) ∨ Q t ∈ U
  apart : ∀ j ∉ own, ∀ z, S j z ∉ U

/-! ### Squeezing into the box -/

/-- Squeezing the wider positions into the box: outside the middle heights a shift by two, in
between a scaling. -/
def narrow (m : ℕ) (v : V) : V :=
  !₂[(1 - plateau 0 (1 / 16) (v 2)) * (v 0 - 2) +
      plateau 0 (1 / 16) (v 2) * (v 0 * ((m + 1) / (m + 5))), v 1, v 2]

lemma contDiff_narrow (m : ℕ) : ContDiff ℝ ∞ (narrow m) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : V => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hχ : ContDiff ℝ ∞ fun v : V => plateau 0 (1 / 16) (v 2) :=
    (contDiff_plateau _ _).comp (hc 2)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [narrow]
  exacts [((contDiff_const.sub (by simpa using hχ)).mul ((hc 0).sub contDiff_const)).add
    ((by simpa using hχ : ContDiff ℝ ∞ fun v : V => plateau 0 16⁻¹ (v 2)).mul
      ((hc 0).mul contDiff_const)), hc 1, hc 2]

lemma narrow_injective (m : ℕ) : Injective (narrow m) := by
  intro v w e
  have e₀ := congrArg (fun u : V => u 0) e
  have e₁ := congrArg (fun u : V => u 1) e
  have e₂ := congrArg (fun u : V => u 2) e
  simp [narrow] at e₀ e₁ e₂
  rw [e₂] at e₀
  obtain ⟨h₀, h₁⟩ := plateau_mem 0 (16⁻¹) (w 2)
  have hκ : (0 : ℝ) < (m + 1) / (m + 5) := by positivity
  ext j
  fin_cases j
  · have hd : ((1 - plateau 0 16⁻¹ (w 2)) + plateau 0 16⁻¹ (w 2) * ((m + 1) / (m + 5))) *
        (v 0 - w 0) = 0 := by linear_combination e₀
    rcases mul_eq_zero.1 hd with h | h
    · exfalso
      rcases h₁.eq_or_lt with h' | h'
      · rw [h'] at h; linarith
      · nlinarith [mul_nonneg h₀ hκ.le]
    · exact sub_eq_zero.1 h
  exacts [e₁, e₂]

lemma narrow_of_mem (m : ℕ) {v : V} (h : v 2 ∈ Icc (1 / 16 : ℝ) (15 / 16)) :
    narrow m v = !₂[v 0 * ((m + 1) / (m + 5)), v 1, v 2] := by
  simp only [narrow, plateau_of_mem (by norm_num : (0 : ℝ) < 1 / 16)
    ⟨h.1, h.2.trans (by norm_num)⟩]
  simp

lemma narrow_straight (m : ℕ) {c t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) :
    narrow m !₂[c, 0, t] = !₂[c - 2, 0, t] := by
  have hp : plateau 0 (1 / 16) t = 0 :=
    plateau_of_notMem (by norm_num) (by simpa using h)
  simp [narrow]
  simp at hp
  simp [hp]

/-- Squeezing keeps a velocity from vanishing. -/
lemma deriv_narrow_comp_ne_zero (m : ℕ) {Q : ℝ → V} (hQ : ContDiff ℝ ∞ Q) {t : ℝ}
    (h : deriv Q t ≠ 0) : deriv (fun s => narrow m (Q s)) t ≠ 0 := by
  intro h0
  apply h
  have hd : HasDerivAt Q (deriv Q t) t := (hQ.differentiable (by simp) t).hasDerivAt
  have hn : HasDerivAt (fun s => narrow m (Q s)) 0 t :=
    h0 ▸ (((contDiff_narrow m).comp hQ).differentiable (by simp) t).hasDerivAt
  have hc : ∀ i : Fin 3, HasDerivAt (fun s => Q s i) (deriv Q t i) t := fun i => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  have hn' : ∀ i : Fin 3, HasDerivAt (fun s => narrow m (Q s) i) 0 t := fun i => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hn
  have e₁ : deriv Q t 1 = 0 := (hc 1).unique (by simpa [narrow] using hn' 1)
  have e₂ : deriv Q t 2 = 0 := (hc 2).unique (by simpa [narrow] using hn' 2)
  set χ := plateau 0 (1 / 16) (Q t 2) with hχ
  have hχd : HasDerivAt (fun s => plateau 0 (1 / 16) (Q s 2)) 0 t := by
    have hp := ((contDiff_plateau 0 (1 / 16)).differentiable (by simp) (Q t 2)).hasDerivAt.comp t
      (hc 2)
    simpa [Function.comp_def, e₂] using hp
  have h₀ : HasDerivAt (fun s => narrow m (Q s) 0)
      ((0 - 0) * (Q t 0 - 2) + (1 - χ) * deriv Q t 0 +
        (0 * (Q t 0 * ((m + 1) / (m + 5))) + χ * (deriv Q t 0 * ((m + 1) / (m + 5))))) t := by
    have := ((((hasDerivAt_const t (1 : ℝ)).sub hχd).mul ((hc 0).sub_const 2)).add
      (hχd.mul ((hc 0).mul_const (((m : ℝ) + 1) / (m + 5)))))
    simpa [narrow, hχ, Pi.add_def, Pi.mul_def, Pi.sub_def] using this
  have e₀ := h₀.unique (hn' 0)
  have hκ : (0 : ℝ) < (m + 1) / (m + 5) := by positivity
  obtain ⟨p₀, p₁⟩ := plateau_mem 0 (1 / 16) (Q t 2)
  have e₀' : ((1 - χ) + χ * ((m + 1) / (m + 5))) * deriv Q t 0 = 0 := by linear_combination e₀
  have : deriv Q t 0 = 0 := by
    refine (mul_eq_zero.1 e₀').resolve_left fun h => ?_
    rw [← hχ] at p₀ p₁
    rcases p₁.eq_or_lt with h' | h'
    · rw [h'] at h; linarith
    · nlinarith [mul_nonneg p₀ hκ.le]
  ext j
  fin_cases j
  exacts [this, e₁, e₂]

/-- The curves of the wide picture: the two outer ones and the inner strands. -/
def wide (S : Fin (m + 4) → ℝ → V) (A B : ℝ → V) (p : Fin m) (t : ℝ) : V :=
  if (p : ℕ) = 0 then A t else if (p : ℕ) + 1 = m then B t else S (col m (p + 2)) t

/-- The wide picture squeezed into the box. -/
def drawing (S : Fin (m + 4) → ℝ → V) (A B : ℝ → V) (p : Fin m) (t : ℝ) : V :=
  narrow m (wide S A B p t)

/-- The positions of the left arc. -/
def leftOwn (m : ℕ) : Set (Fin (m + 4)) := {j | (j : ℕ) ≤ 2}

/-- The positions of the right arc. -/
def rightOwn (m : ℕ) : Set (Fin (m + 4)) := {j | m + 1 ≤ (j : ℕ)}

/-- An inner strand is a component. -/
lemma IsWideStrands.isComponent_inner {S : Fin (m + 4) → ℝ → V} {π : Equiv.Perm (Fin (m + 4))}
    (h : IsWideStrands S π) {j : Fin (m + 4)} (hj : π j = j) (h₁ : 2 ≤ (j : ℕ))
    (h₂ : (j : ℕ) ≤ m + 1) : IsComponent S {j} ∅ ((j : ℝ) + 1) (S j) where
  contDiff := h.contDiff j
  deriv_ne_zero t h0 := by
    have h' := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      ((h.contDiff j).differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero] at h'
    have h1 : HasDerivAt (fun s => S j s 2) (1 : ℝ) t := by
      simpa only [h.height] using hasDerivAt_id' t
    exact one_ne_zero (h1.unique (by simpa [Function.comp_def] using h'))
  straight t ht := by
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rw [h.bottom j t (by linarith), hj]
    · exact h.top j t (by linarith)
  mem t ht := by
    refine ⟨by rwa [h.height], (h.bounds j t).1, (h.bounds j t).2, fun hb => ?_⟩
    rw [h.height] at hb
    simp only [mem_Icc, not_and_or, not_le] at hb
    have e : S j t 0 = (j : ℝ) + 1 := by
      rcases hb with hb | hb
      · rw [h.bottom j t (by linarith), hj]; simp
      · rw [h.top j t (by linarith)]; simp
    rw [e]
    have : (2 : ℝ) ≤ (j : ℕ) := by exact_mod_cast h₁
    have : ((j : ℕ) : ℝ) ≤ m + 1 := by exact_mod_cast h₂
    constructor <;> linarith
  injective s _ t _ e := by simpa [h.height] using congrArg (fun v : V => v 2) e
  cert t _ := Or.inl ⟨j, rfl, by rw [h.height]⟩
  apart _ _ _ := id

/-- Components with separate positions and regions give arcs in the box. -/
theorem isArcs_drawing (hm : 2 ≤ m) {S : Fin (m + 4) → ℝ → V} {π : Equiv.Perm (Fin (m + 4))}
    (hS : IsWideStrands S π) (hπ : ∀ j : Fin (m + 4), 3 ≤ (j : ℕ) → (j : ℕ) ≤ m → π j = j)
    {A B : ℝ → V} {UA UB : Set V} (hA : IsComponent S (leftOwn m) UA 3 A)
    (hB : IsComponent S (rightOwn m) UB (m + 2) B) (hU : Disjoint UA UB) :
    IsArcs (drawing S A B) := by
  have hcol : ∀ p : Fin m, (col m (p + 2) : ℕ) = p + 2 := fun p =>
    col_val (by have := p.isLt; omega)
  set own : Fin m → Set (Fin (m + 4)) := fun p =>
    if (p : ℕ) = 0 then leftOwn m else if (p : ℕ) + 1 = m then rightOwn m else {col m (p + 2)}
  set U : Fin m → Set V := fun p =>
    if (p : ℕ) = 0 then UA else if (p : ℕ) + 1 = m then UB else ∅
  have hc : ∀ p : Fin m, IsComponent S (own p) (U p) ((p : ℝ) + 3) (wide S A B p) := by
    intro p
    by_cases h₀ : (p : ℕ) = 0
    · rw [show wide S A B p = A from funext fun t => if_pos h₀]
      simp only [own, U, h₀, if_true, Nat.cast_zero, zero_add]
      exact hA
    by_cases h₁ : (p : ℕ) + 1 = m
    · have : ((p : ℕ) : ℝ) + 3 = m + 2 := by
        have : ((p : ℕ) : ℝ) + 1 = m := by exact_mod_cast h₁
        linarith
      rw [show wide S A B p = B from funext fun t => (if_neg h₀).trans (if_pos h₁)]
      simp only [own, U, if_neg h₀, if_pos h₁, this]
      exact hB
    · have := p.isLt
      have hc' := hS.isComponent_inner (j := col m (p + 2))
        (hπ _ (by rw [hcol]; omega) (by rw [hcol]; omega)) (by rw [hcol]; omega)
        (by rw [hcol]; omega)
      rw [show wide S A B p = S (col m (p + 2)) from
        funext fun t => (if_neg h₀).trans (if_neg h₁)]
      simp only [own, U, if_neg h₀, if_neg h₁]
      have e : ((col m (p + 2) : Fin (m + 4)) : ℝ) + 1 = (p : ℝ) + 3 := by
        rw [hcol]
        push_cast
        ring
      rwa [e] at hc'
  have hown : ∀ p q : Fin m, p ≠ q → ∀ j, j ∈ own p → j ∉ own q := by
    intro p q hpq j hp hq
    have h := Fin.val_ne_of_ne hpq
    have hp2 := p.isLt
    have hq2 := q.isLt
    simp only [own] at hp hq
    split_ifs at hp hq <;> simp [leftOwn, rightOwn, Fin.ext_iff, hcol] at hp hq <;> omega
  have hUd : ∀ p q : Fin m, p ≠ q → Disjoint (U p) (U q) := by
    intro p q hpq
    have h := Fin.val_ne_of_ne hpq
    simp only [U]
    split_ifs <;> first
      | exact hU | exact hU.symm | exact disjoint_empty _ | exact empty_disjoint _ | omega
  refine
    { contDiff := fun p => (contDiff_narrow m).comp (hc p).contDiff
      straight := fun p t ht => ?_
      mem := fun p t ht => ?_
      injective := fun p q s hs t ht e => ?_
      deriv_ne_zero := fun p t =>
        deriv_narrow_comp_ne_zero m (hc p).contDiff ((hc p).deriv_ne_zero t) }
  · rw [drawing, (hc p).straight t ht, narrow_straight m ht, strand_nil]
    ext j
    fin_cases j <;> simp
    ring
  · obtain ⟨hz, hx, hy, hband⟩ := (hc p).mem t ht
    set v := wide S A B p t
    obtain ⟨p₀, p₁⟩ := plateau_mem 0 (1 / 16) (v 2)
    have hκ : (0 : ℝ) < (m + 1) / (m + 5) := by positivity
    have hκ' : ((m : ℝ) + 1) / (m + 5) * (m + 5) = m + 1 :=
      div_mul_cancel₀ _ (by positivity)
    refine ⟨?_, by simpa [drawing, narrow, v, abs_le] using hy,
      by simpa [drawing, narrow, v] using hz⟩
    show (narrow m v) 0 ∈ Icc (0 : ℝ) (m + 1)
    by_cases hb : v 2 ∈ Icc (1 / 16 : ℝ) (15 / 16)
    · rw [narrow_of_mem m hb]
      simp
      exact ⟨mul_nonneg (by linarith [hx.1]) hκ.le, by nlinarith [hx.2]⟩
    · obtain ⟨b₁, b₂⟩ := hband hb
      simp [narrow]
      simp at p₀ p₁
      constructor
      · nlinarith [mul_nonneg (mul_nonneg p₀ (by linarith [hx.1] : 0 ≤ v 0)) hκ.le]
      · nlinarith [mul_le_mul_of_nonneg_left
          (show v 0 * ((m + 1) / (m + 5)) ≤ (m : ℝ) + 1 by nlinarith [hx.2]) p₀]
  · have e' : wide S A B p s = wide S A B q t := narrow_injective m e
    by_cases hpq : p = q
    · subst hpq
      exact ⟨rfl, (hc p).injective hs ht e'⟩
    exfalso
    rcases (hc p).cert s hs with ⟨i, hi, ei⟩ | hi <;>
      rcases (hc q).cert t ht with ⟨j, hj, ej⟩ | hj
    · have : i = j := hS.injective i j _ (by rw [← ei, e', ← ej])
      exact hown p q hpq i hi (this ▸ hj)
    · exact (hc q).apart i (hown p q hpq i hi) _ (ei ▸ e' ▸ hj)
    · exact (hc p).apart j (hown q p (Ne.symm hpq) j hj) _ (ej ▸ e'.symm ▸ hi)
    · exact (hUd p q hpq).le_bot ⟨hi, e' ▸ hj⟩

/-! ### Fingers -/

namespace Finger

/-- The arc along the strands of `P`, `N` and `R` that turns at the heights of `Z`. -/
def finger (S : Fin (m + 4) → ℝ → V) (R P N : Fin (m + 4)) (Z : ℝ → ℝ) (t : ℝ) : V :=
  S P (Z t) + capWeight t • (S N (Z t) - S P (Z t)) + cupWeight t • (S R (Z t) - S N (Z t))

/-- A height with a cap and a cup in their windows. -/
structure IsHeight (Z : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ Z
  outside : ∀ t ∉ Ioo (0 : ℝ) 1, Z t = t
  mem : ∀ t ∈ Icc (0 : ℝ) 1, Z t ∈ Icc (0 : ℝ) 1
  first : InjOn Z (Iic (7 / 24))
  middle : InjOn Z (Icc (3 / 8) (5 / 8))
  last : InjOn Z (Ici (17 / 24))
  slope : ∀ t, t ≤ 7 / 24 ∨ t ∈ Icc (3 / 8 : ℝ) (5 / 8) ∨ 17 / 24 ≤ t → deriv Z t ≠ 0
  band : ∀ t ∈ Icc (7 / 24 : ℝ) (17 / 24), Z t ∈ Icc (1 / 16 : ℝ) (15 / 16)
  first_le : ∀ t ≤ 7 / 24, Z t ≤ 15 / 16
  le_last : ∀ t, 17 / 24 ≤ t → 1 / 16 ≤ Z t
  apart : ∀ t ∈ Icc (7 / 24 : ℝ) (3 / 8), ∀ t' ∈ Icc (5 / 8 : ℝ) (17 / 24), Z t' < Z t

variable {S : Fin (m + 4) → ℝ → V} {R P N : Fin (m + 4)} {Z : ℝ → ℝ} {cR cP cN : ℝ}

lemma finger_first {t : ℝ} (h : t ≤ 7 / 24) : finger S R P N Z t = S P (Z t) := by
  simp [finger, capWeight, cupWeight, window_of_le (by norm_num : (7 / 24 : ℝ) < 3 / 8) h,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.trans (by norm_num))]

lemma finger_middle {t : ℝ} (h : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    finger S R P N Z t = S N (Z t) := by
  simp [finger, capWeight, cupWeight, window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) h.1,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) h.2]

lemma finger_last {t : ℝ} (h : 17 / 24 ≤ t) : finger S R P N Z t = S R (Z t) := by
  simp [finger, capWeight, cupWeight,
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (by linarith : (3 / 8 : ℝ) ≤ t),
    window_of_ge (by norm_num : (5 / 8 : ℝ) < 17 / 24) h]

/-- The strands in which a finger can turn. -/
structure IsFingered (S : Fin (m + 4) → ℝ → V) (R P N : Fin (m + 4)) (Z : ℝ → ℝ)
    (cR cP cN : ℝ) : Prop where
  cap : ∀ t ∈ Icc (7 / 24 : ℝ) (3 / 8),
    S P (Z t) = !₂[cP, 0, Z t] ∧ S N (Z t) = !₂[cN, 0, Z t]
  cup : ∀ t ∈ Icc (5 / 8 : ℝ) (17 / 24),
    S N (Z t) = !₂[cN, 0, Z t] ∧ S R (Z t) = !₂[cP, 0, Z t]
  free : ∀ t ∈ Icc (7 / 24 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (17 / 24), ∀ j,
    S j (Z t) 0 ∉ Ioo (min cP cN) (max cP cN)
  bottom : ∀ z ≤ 1 / 16, S P z = !₂[cR, 0, z]
  top : ∀ z, 15 / 16 ≤ z → S R z = !₂[cR, 0, z]

/-- The region where a finger turns. -/
def turns (Z : ℝ → ℝ) (cP cN : ℝ) : Set V :=
  {v | v 0 ∈ Ioo (min cP cN) (max cP cN) ∧
    v 2 ∈ Z '' (Icc (7 / 24 : ℝ) (3 / 8) ∪ Icc (5 / 8 : ℝ) (17 / 24))}

lemma mix_mem_Ioo {p q w : ℝ} (hne : p ≠ q) (hw : w ∈ Ioo (0 : ℝ) 1) :
    p + w * (q - p) ∈ Ioo (min p q) (max p q) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith [hw.1, hw.2]
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith [hw.1, hw.2]

variable {π : Equiv.Perm (Fin (m + 4))} (hS : IsWideStrands S π) (hZ : IsHeight Z)
  (hF : IsFingered S R P N Z cR cP cN)

include hS in
lemma finger_two (t : ℝ) : finger S R P N Z t 2 = Z t := by simp [finger, hS.height]

include hF in
lemma finger_cap {t : ℝ} (h : t ∈ Icc (7 / 24 : ℝ) (3 / 8)) :
    finger S R P N Z t = !₂[cP + capWeight t * (cN - cP), 0, Z t] := by
  obtain ⟨h₁, h₂⟩ := hF.cap t h
  simp only [finger, cupWeight, h₁, h₂,
    window_of_le (by norm_num : (5 / 8 : ℝ) < 17 / 24) (h.2.trans (by norm_num)), zero_smul,
    add_zero]
  ext j
  fin_cases j <;> simp

include hF in
lemma finger_cup {t : ℝ} (h : t ∈ Icc (5 / 8 : ℝ) (17 / 24)) :
    finger S R P N Z t = !₂[cN + cupWeight t * (cP - cN), 0, Z t] := by
  obtain ⟨h₁, h₂⟩ := hF.cup t h
  simp only [finger, capWeight, h₁, h₂,
    window_of_ge (by norm_num : (7 / 24 : ℝ) < 3 / 8) (le_trans (by norm_num) h.1), one_smul,
    add_sub_cancel]
  ext j
  fin_cases j <;> simp

include hS hF in
/-- Where the two weights are whole the finger follows a strand, elsewhere it turns. -/
lemma finger_cases (hPN : cP ≠ cN) (t : ℝ) :
    (t ≤ 7 / 24 ∧ finger S R P N Z t = S P (Z t)) ∨
    (t ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧ finger S R P N Z t = S N (Z t)) ∨
    (17 / 24 ≤ t ∧ finger S R P N Z t = S R (Z t)) ∨
    (t ∈ Ioo (7 / 24 : ℝ) (3 / 8) ∪ Ioo (5 / 8 : ℝ) (17 / 24) ∧
      finger S R P N Z t ∈ turns Z cP cN ∧ finger S R P N Z t 1 = 0) := by
  rcases le_or_gt t (7 / 24) with h₁ | h₁
  · exact Or.inl ⟨h₁, finger_first h₁⟩
  rcases lt_or_ge t (3 / 8) with h₂ | h₂
  · refine Or.inr (Or.inr (Or.inr ⟨Or.inl ⟨h₁, h₂⟩, ⟨?_, t, Or.inl ⟨h₁.le, h₂.le⟩, ?_⟩, ?_⟩))
    · rw [finger_cap hF ⟨h₁.le, h₂.le⟩]
      simpa [capWeight] using mix_mem_Ioo hPN (window_mem_Ioo (by norm_num) ⟨h₁, h₂⟩)
    · rw [finger_two hS]
    · simp [finger_cap hF ⟨h₁.le, h₂.le⟩]
  rcases le_or_gt t (5 / 8) with h₃ | h₃
  · exact Or.inr (Or.inl ⟨⟨h₂, h₃⟩, finger_middle ⟨h₂, h₃⟩⟩)
  rcases lt_or_ge t (17 / 24) with h₄ | h₄
  · refine Or.inr (Or.inr (Or.inr ⟨Or.inr ⟨h₃, h₄⟩, ⟨?_, t, Or.inr ⟨h₃.le, h₄.le⟩, ?_⟩, ?_⟩))
    · rw [finger_cup hF ⟨h₃.le, h₄.le⟩, min_comm, max_comm]
      simpa [cupWeight] using mix_mem_Ioo hPN.symm (window_mem_Ioo (by norm_num) ⟨h₃, h₄⟩)
    · rw [finger_two hS]
    · simp [finger_cup hF ⟨h₃.le, h₄.le⟩]
  · exact Or.inr (Or.inr (Or.inl ⟨h₄, finger_last h₄⟩))

lemma contDiff_finger {S : ℝ → Fin (m + 4) → ℝ → V} {Z : ℝ → ℝ → ℝ}
    (hS : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 j q.2)
    (hZ : ContDiff ℝ ∞ fun q : ℝ × ℝ => Z q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => finger (S q.1) R P N (Z q.1) q.2 := by
  have h : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => S q.1 j (Z q.1 q.2) := fun j =>
    (hS j).comp (contDiff_fst.prodMk hZ)
  exact ((h P).add ((contDiff_capWeight.comp contDiff_snd).smul ((h N).sub (h P)))).add
    ((contDiff_cupWeight.comp contDiff_snd).smul ((h R).sub (h N)))

include hS hZ hF in
/-- A finger is a component. -/
theorem isComponent_finger (hR : R ≠ P) (hRN : R ≠ N) (hP : P ≠ N) (hPN : cP ≠ cN)
    (hcR : cR ∈ Icc (3 : ℝ) (m + 2)) (hcP : cP ∈ Icc (1 : ℝ) (m + 4))
    (hcN : cN ∈ Icc (1 : ℝ) (m + 4)) (own : Set (Fin (m + 4))) (hown : R ∈ own ∧ P ∈ own ∧ N ∈ own)
        :
    IsComponent S own (turns Z cP cN) cR (finger S R P N Z) := by
  have hsm : ContDiff ℝ ∞ (finger S R P N Z) :=
    (contDiff_finger (S := fun _ => S) (Z := fun _ => Z)
      (fun j => (hS.contDiff j).comp contDiff_snd) (hZ.contDiff.comp contDiff_snd)).comp
      (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  refine
    { contDiff := hsm
      deriv_ne_zero := fun t h0 => ?_
      straight := fun t ht => ?_
      mem := fun t ht => ?_
      injective := fun s _ t _ e => ?_
      cert := fun t _ => ?_
      apart := ?_ }
  · have hz : HasDerivAt Z 0 t := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt :
          HasDerivAt (finger S R P N Z) (0 : V) t)
      simpa [Function.comp_def, finger_two hS] using h
    have hx : HasDerivAt (fun t => finger S R P N Z t 0) 0 t := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (h0 ▸ (hsm.differentiable (by simp) t).hasDerivAt :
          HasDerivAt (finger S R P N Z) (0 : V) t)
      simpa [Function.comp_def] using h
    rcases finger_cases hS hF hPN t with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hZ.slope t (Or.inl h) hz.deriv
    · exact hZ.slope t (Or.inr (Or.inl h)) hz.deriv
    · exact hZ.slope t (Or.inr (Or.inr h)) hz.deriv
    · rcases h with h | h
      · have hev : (fun t => finger S R P N Z t 0) =ᶠ[𝓝 t]
            fun t => cP + capWeight t * (cN - cP) := by
          filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
          simp [finger_cap hF ⟨hu.1.le, hu.2.le⟩]
        have := (hx.congr_of_eventuallyEq hev.symm).unique
          (((hasDerivAt_window _ _ t).mul_const (cN - cP)).const_add cP)
        exact mul_ne_zero (deriv_window_pos (by norm_num) h).ne' (sub_ne_zero.2 hPN.symm) this.symm
      · have hev : (fun t => finger S R P N Z t 0) =ᶠ[𝓝 t]
            fun t => cN + cupWeight t * (cP - cN) := by
          filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
          simp [finger_cup hF ⟨hu.1.le, hu.2.le⟩]
        have := (hx.congr_of_eventuallyEq hev.symm).unique
          (((hasDerivAt_window _ _ t).mul_const (cP - cN)).const_add cN)
        exact mul_ne_zero (deriv_window_pos (by norm_num) h).ne' (sub_ne_zero.2 hPN) this.symm
  · simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rw [finger_first (ht.trans (by norm_num)), hZ.outside t fun hm => not_lt.2 ht hm.1,
        hF.bottom t (by linarith)]
    · rw [finger_last (le_trans (by norm_num) ht), hZ.outside t fun hm => not_lt.2 ht hm.2,
        hF.top t (by linarith)]
  · rw [finger_two hS]
    refine ⟨hZ.mem t ht, ?_⟩
    rcases finger_cases hS hF hPN t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, ⟨e, -⟩, e'⟩
    · rw [e]
      refine ⟨(hS.bounds P _).1, (hS.bounds P _).2, fun hb => ?_⟩
      have hle : Z t ≤ 1 / 16 := by
        by_contra hc
        exact hb ⟨(not_le.1 hc).le, hZ.first_le t h⟩
      rw [hF.bottom _ hle]
      simpa using hcR
    · rw [e]
      exact ⟨(hS.bounds N _).1, (hS.bounds N _).2, fun hb =>
        absurd (hZ.band t ⟨le_trans (by norm_num) h.1, h.2.trans (by norm_num)⟩) hb⟩
    · rw [e]
      refine ⟨(hS.bounds R _).1, (hS.bounds R _).2, fun hb => ?_⟩
      have hle : 15 / 16 ≤ Z t := by
        by_contra hc
        exact hb ⟨hZ.le_last t h, (not_le.1 hc).le⟩
      rw [hF.top _ hle]
      simpa using hcR
    · refine ⟨⟨le_trans (le_min hcP.1 hcN.1) e.1.le, e.2.le.trans (max_le hcP.2 hcN.2)⟩,
        by rw [e']; simp, fun hb => absurd (hZ.band t ?_) hb⟩
      rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  · have hz : Z s = Z t := by rw [← finger_two hS (R := R) (P := P) (N := N) (Z := Z), e, finger_two
        hS]
    have hone : ∀ {s t} {i : Fin (m + 4)}, finger S R P N Z s = S i (Z s) →
        finger S R P N Z t ∈ turns Z cP cN → finger S R P N Z s ≠ finger S R P N Z t := by
      intro s t i hs ⟨hx, u, hu, huz⟩ e
      rw [← e, hs] at hx
      rw [← e, finger_two hS] at huz
      exact hF.free u hu i (huz ▸ hx)
    have hsame : ∀ {s t} {i j : Fin (m + 4)}, finger S R P N Z s = S i (Z s) →
        finger S R P N Z t = S j (Z t) → finger S R P N Z s = finger S R P N Z t → i = j := by
      intro s t i j hs ht e
      have hz : Z s = Z t := by rw [← finger_two hS (R := R) (P := P) (N := N) (Z := Z), e,
          finger_two hS]
      exact hS.injective i j (Z t) (by rw [← ht, ← e, hs, hz])
    rcases finger_cases hS hF hPN s with ⟨h, es⟩ | ⟨h, es⟩ | ⟨h, es⟩ | ⟨h, es, -⟩ <;>
      rcases finger_cases hS hF hPN t with ⟨k, et⟩ | ⟨k, et⟩ | ⟨k, et⟩ | ⟨k, et, -⟩
    · exact hZ.first h k hz
    · exact absurd (hsame es et e) hP
    · exact absurd (hsame es et e) hR.symm
    · exact absurd e (hone es et)
    · exact absurd (hsame es et e) hP.symm
    · exact hZ.middle h k hz
    · exact absurd (hsame es et e) hRN.symm
    · exact absurd e (hone es et)
    · exact absurd (hsame es et e) hR
    · exact absurd (hsame es et e) hRN
    · exact hZ.last h k hz
    · exact absurd e (hone es et)
    · exact absurd e.symm (hone et es)
    · exact absurd e.symm (hone et es)
    · exact absurd e.symm (hone et es)
    · have ex := congrArg (fun v : V => v 0) e
      have hcap := window_strictMonoOn (by norm_num : (7 / 24 : ℝ) < 3 / 8)
      have hcup := window_strictMonoOn (by norm_num : (5 / 8 : ℝ) < 17 / 24)
      rcases h with h | h <;> rcases k with k | k
      · simp [finger_cap hF ⟨h.1.le, h.2.le⟩, finger_cap hF ⟨k.1.le, k.2.le⟩,
          sub_ne_zero.2 hPN.symm] at ex
        exact hcap.injOn ⟨h.1.le, h.2.le⟩ ⟨k.1.le, k.2.le⟩ ex
      · exact absurd hz (hZ.apart s ⟨h.1.le, h.2.le⟩ t ⟨k.1.le, k.2.le⟩).ne'
      · exact absurd hz (hZ.apart t ⟨k.1.le, k.2.le⟩ s ⟨h.1.le, h.2.le⟩).ne
      · simp [finger_cup hF ⟨h.1.le, h.2.le⟩, finger_cup hF ⟨k.1.le, k.2.le⟩,
          sub_ne_zero.2 hPN] at ex
        exact hcup.injOn ⟨h.1.le, h.2.le⟩ ⟨k.1.le, k.2.le⟩ ex
  · rw [finger_two hS]
    rcases finger_cases hS hF hPN t with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e, -⟩
    exacts [Or.inl ⟨P, hown.2.1, e⟩, Or.inl ⟨N, hown.2.2, e⟩, Or.inl ⟨R, hown.1, e⟩, Or.inr e]
  · rintro j - z ⟨hx, u, hu, huz⟩
    rw [hS.height] at huz
    exact hF.free u hu j (huz ▸ hx)

/-- The height of a finger, also when shrunk. -/
theorem isHeight_shrink {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    IsHeight fun t => shrink k (height t) := by
  have hmono := shrink_strictMono hk hk1
  have hband : ∀ z ∈ Icc (1 / 16 : ℝ) (15 / 16), shrink k z ∈ Icc (1 / 16 : ℝ) (15 / 16) := by
    intro z hz
    rw [shrink_of_mem k hz]
    constructor <;> nlinarith [hz.1, hz.2]
  refine
    { contDiff := contDiff_shrink.comp (contDiff_const.prodMk contDiff_height)
      outside := fun t ht => by rw [height_of_notMem ht, shrink_of_notMem k ht]
      mem := fun t ht => shrink_mem hk hk1 (height_mem ht)
      first := hmono.injective.comp_injOn strictMonoOn_height_first.injOn
      middle := hmono.injective.comp_injOn fun s hs t ht e => by
        rw [height_middle hs, height_middle ht] at e
        linarith
      last := hmono.injective.comp_injOn strictMonoOn_height_last.injOn
      slope := fun t ht h0 => ?_
      band := fun t ht => hband _ (height_mem_band ht)
      first_le := fun t ht => ?_
      le_last := fun t ht => ?_
      apart := fun t ht t' ht' => hmono ?_ }
  · have hd : HasDerivAt (fun t => shrink k (height t))
        (deriv (shrink k) (height t) * deriv height t) t :=
      ((contDiff_shrink.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        (height t)).hasDerivAt.comp t (contDiff_height.differentiable (by simp) t).hasDerivAt
    rw [hd.deriv] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact (deriv_shrink_pos hk hk1 _).ne' h
    · obtain ⟨d₁, d₂, d₃⟩ := deriv_height t
      rcases ht with ht | ht | ht
      · linarith [d₁ ht]
      · linarith [d₂ ht]
      · linarith [d₃ ht]
  · exact (hmono.monotone ((height_first_le ht).trans (by norm_num : (35 / 48 : ℝ) ≤ 15 /
        16))).trans
      (hband _ ⟨by norm_num, le_rfl⟩).2
  · exact (hband _ ⟨le_rfl, by norm_num⟩).1.trans
      (hmono.monotone (le_trans (by norm_num : (1 / 16 : ℝ) ≤ 13 / 48) (height_last_ge ht)))
  · linarith [(height_cap_mem ht).1, (height_cup_mem ht').2]

/-- The height of a finger. -/
theorem isHeight_height : IsHeight height := by
  simpa [shrink_one] using isHeight_shrink one_pos le_rfl

include hS in
/-- Straight positions above and below the middle carry a finger that turns there. -/
theorem isFingered_height (hRv : (R : ℝ) + 1 = cR ∧ (P : ℝ) + 1 = cP ∧ (N : ℝ) + 1 = cN)
    (hπ : π R = P ∧ π P = R ∧ π N = N)
    (hfree : ∀ j : Fin (m + 4), (j : ℝ) + 1 ∉ Ioo (min cP cN) (max cP cN)) :
    IsFingered S R P N height cR cP cN := by
  obtain ⟨hr, hp, hn⟩ := hRv
  obtain ⟨hπR, hπP, hπN⟩ := hπ
  refine
    { cap := fun t ht => ?_
      cup := fun t ht => ?_
      free := fun t ht j => ?_
      bottom := fun z hz => by rw [hS.bottom P z (by linarith), hπP, hr]
      top := fun z hz => by rw [hS.top R z (by linarith), hr] }
  · have := (height_cap_mem ht).1
    exact ⟨by rw [hS.top P _ (by linarith), hp], by rw [hS.top N _ (by linarith), hn]⟩
  · have := (height_cup_mem ht).2
    exact ⟨by rw [hS.bottom N _ (by linarith), hπN, hn],
      by rw [hS.bottom R _ (by linarith), hπR, hp]⟩
  · rcases ht with ht | ht
    · have := (height_cap_mem ht).1
      rw [hS.top j _ (by linarith)]
      simpa using hfree j
    · have := (height_cup_mem ht).2
      rw [hS.bottom j _ (by linarith)]
      simpa using hfree (π j)

end Finger

end Canon.BraidWord
