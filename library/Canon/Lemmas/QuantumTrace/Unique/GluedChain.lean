/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcParam

/-!
# The chains of an arc system glued to a fan

Let two triangulated surfaces be glued along an edge of each, and let an arc system `x` of the
first one and an arc system `y` of the second one (the fan) be such that every arc of the fan
starts on the glued edge, at an end of an arc of `x`: the `i`-th arc of the fan starts at the
end `ends i` of `x`.  The arcs of the two systems then form *chains* in the glued surface: an arc
of `x`, continued at each of its ends on the glued edge by the arc of the fan that starts there.

This file fixes the vocabulary.  The chain of the `j`-th arc of `x` is a curve of the glued
surface whose parameter `t` runs through the arc for `0 ≤ t ≤ 1`, and through the arc of the fan
attached at the start (at the end) of the arc for `t < 0` (for `1 < t`): the point of the
parameter at the distance `d` beyond an end `p` is the point of the fan arc at the parameter
`d / ℓ p`, where `ℓ p > 0` is the *length* given to the fan arc attached at `p`.

## Main definitions

* `Skein.fanAt ends p`: the arc of the fan that starts at the end `p`, if there is one.
* `Skein.beyondParam b d`: the parameter at the distance `d` beyond the end `b` of `[0, 1]`.
* `Skein.gluedChain G f x g y ends ℓ j`: the chain of the `j`-th arc.
* `Skein.chainDom ℓ j`, `Skein.chainParam ℓ j`: the interval of the parameters of the chain of
  the `j`-th arc, and the affine bijection of `[0, 1]` onto it.
* `Skein.chainHeight ends η j`: the heights `η j` of the `j`-th arc continued along its chain by
  the heights of its ends on the glued edge.
* `Skein.gluedBands G f x g y ends ℓ η r`: the vertical bands over the chains.
* `Skein.chainState ends σ s`: the states of the ends of the chains: `s i` at the far end of the
  `i`-th arc of the fan, and `σ` at the ends of `x` where no arc of the fan starts.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

/-- The coordinate of a point of a collar line of the side `k` at the vertex `k`. -/
@[simp]
theorem collarPoint_self (k : Fin 3) (t u : ℝ) : collarPoint k t u k = 1 - t := by
  simp [collarPoint]

/-- The coordinate of a point of a collar line of the side `k` at the vertex `k + 1`. -/
@[simp]
theorem collarPoint_add_one (k : Fin 3) (t u : ℝ) : collarPoint k t u (k + 1) = t - u := by
  fin_cases k <;> simp [collarPoint]

/-- The coordinate of a point of a collar line of the side `k` at the vertex `k + 2`: the
distance from the side. -/
@[simp]
theorem collarPoint_add_two (k : Fin 3) (t u : ℝ) : collarPoint k t u (k + 2) = u := by
  fin_cases k <;> simp [collarPoint]

end Surface

namespace Skein

open Surface Surface.IdealTriangulation

universe u v t

variable {S T Q : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Q]
  {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : IdealTriangulation S F E}
  {lam₂ : IdealTriangulation T F₂ E₂} {lamQ : IdealTriangulation Q FQ EQ} {m n : ℕ}

/-! ### The arc of the fan at an end -/

section FanAt

variable {ends : Fin n → Fin m × Bool}

open Classical in
/-- The arc of the fan that starts at the end `p` of the arc system, if there is one. -/
def fanAt (ends : Fin n → Fin m × Bool) (p : Fin m × Bool) : Option (Fin n) :=
  if h : ∃ i, ends i = p then some h.choose else none

/-- The arc of the fan at the end where the `i`-th arc of the fan starts is the `i`-th arc. -/
theorem fanAt_ends (hends : Function.Injective ends) (i : Fin n) :
    fanAt ends (ends i) = some i := by
  have h : ∃ i', ends i' = ends i := ⟨i, rfl⟩
  rw [fanAt, dif_pos h]
  exact congrArg some (hends h.choose_spec)

/-- The `i`-th arc of the fan is the arc of the fan at the end `p` exactly if it starts there. -/
theorem fanAt_eq_some_iff (hends : Function.Injective ends) {p : Fin m × Bool} {i : Fin n} :
    fanAt ends p = some i ↔ ends i = p := by
  constructor
  · intro h
    by_cases hp : ∃ i', ends i' = p
    · rw [fanAt, dif_pos hp] at h
      rw [← Option.some.inj h]
      exact hp.choose_spec
    · rw [fanAt, dif_neg hp] at h
      exact absurd h (by simp)
  · rintro rfl
    exact fanAt_ends hends i

/-- No arc of the fan starts at the end `p` exactly if `p` is not in the list of the ends. -/
theorem fanAt_eq_none_iff {p : Fin m × Bool} : fanAt ends p = none ↔ p ∉ range ends := by
  constructor
  · intro h hp
    have hp' : ∃ i, ends i = p := hp
    rw [fanAt, dif_pos hp'] at h
    exact absurd h (by simp)
  · intro hp
    have hp' : ¬∃ i, ends i = p := hp
    rw [fanAt, dif_neg hp']

end FanAt

/-! ### The parameters of a chain -/

/-- The parameter at the distance `d` beyond the end `b` of the interval `[0, 1]`: `1 + d` for
the end `1`, and `-d` for the end `0`. -/
def beyondParam (b : Bool) (d : ℝ) : ℝ :=
  bif b then 1 + d else -d

@[simp]
theorem beyondParam_true (d : ℝ) : beyondParam true d = 1 + d :=
  rfl

@[simp]
theorem beyondParam_false (d : ℝ) : beyondParam false d = -d :=
  rfl

/-- The parameter at the distance `0` beyond an end is the end. -/
@[simp]
theorem beyondParam_zero (b : Bool) : beyondParam b 0 = endParam b := by
  cases b <;> simp [endParam]

/-- The distance from a parameter beyond an end to the end. -/
theorem abs_beyondParam_sub (b : Bool) {d : ℝ} (hd : 0 ≤ d) :
    |beyondParam b d - endParam b| = d := by
  cases b
  · simp [endParam, abs_of_nonneg hd]
  · simp [endParam, abs_of_nonneg hd]

/-- A parameter beyond an end by a positive distance is not a parameter of `[0, 1]`. -/
theorem beyondParam_notMem (b : Bool) {d : ℝ} (hd : 0 < d) : beyondParam b d ∉ Icc (0 : ℝ) 1 := by
  cases b
  · simp only [beyondParam_false, mem_Icc, not_and]
    intro h
    linarith
  · simp only [beyondParam_true, mem_Icc, not_and]
    intro _ h
    linarith

/-- The end beyond which a parameter lies that is beyond an end by a positive distance. -/
theorem decide_one_lt_beyondParam (b : Bool) {d : ℝ} (hd : 0 < d) :
    decide (1 < beyondParam b d) = b := by
  cases b
  · exact decide_eq_false (by simp only [beyondParam_false]; linarith)
  · exact decide_eq_true (by simp only [beyondParam_true]; linarith)

/-- A parameter which is not in `[0, 1]` lies beyond an end by a positive distance. -/
theorem exists_beyondParam_of_notMem {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    ∃ (b : Bool) (d : ℝ), 0 < d ∧ t = beyondParam b d := by
  by_cases h1 : 1 < t
  · exact ⟨true, t - 1, by linarith, by simp⟩
  · have h0 : t < 0 := by
      by_contra h0
      exact ht ⟨not_lt.1 h0, not_lt.1 h1⟩
    exact ⟨false, -t, by linarith, by simp⟩

/-- The interval of the parameters of the chain of the `j`-th arc, for the lengths `ℓ` of the
arcs of the fan attached at the ends. -/
def chainDom (ℓ : Fin m × Bool → ℝ) (j : Fin m) : Set ℝ :=
  Icc (-ℓ (j, false)) (1 + ℓ (j, true))

/-- The affine map that sends `[0, 1]` onto the interval of the parameters of the chain of the
`j`-th arc. -/
def chainParam (ℓ : Fin m × Bool → ℝ) (j : Fin m) (s : ℝ) : ℝ :=
  -ℓ (j, false) + (ℓ (j, false) + 1 + ℓ (j, true)) * s

/-- The two ends of the interval of the parameters of a chain. -/
theorem chainParam_endParam (ℓ : Fin m × Bool → ℝ) (j : Fin m) (b : Bool) :
    chainParam ℓ j (endParam b) = beyondParam b (ℓ (j, b)) := by
  cases b
  · simp [chainParam, endParam]
  · simp [chainParam, endParam]
    ring

/-- The parameters of `[0, 1]` go to parameters of the chain. -/
theorem chainParam_mem {ℓ : Fin m × Bool → ℝ} (hℓ : ∀ p, 0 ≤ ℓ p) (j : Fin m) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : chainParam ℓ j s ∈ chainDom ℓ j := by
  have h1 := hℓ (j, false)
  have h2 := hℓ (j, true)
  have h3 : 0 ≤ (ℓ (j, false) + 1 + ℓ (j, true)) * s := mul_nonneg (by linarith) hs.1
  have h4 : (ℓ (j, false) + 1 + ℓ (j, true)) * s ≤ (ℓ (j, false) + 1 + ℓ (j, true)) * 1 :=
    mul_le_mul_of_nonneg_left hs.2 (by linarith)
  constructor
  · simp only [chainParam]
    linarith
  · simp only [chainParam]
    linarith

/-- Every parameter of the chain comes from a parameter of `[0, 1]`. -/
theorem exists_chainParam_eq {ℓ : Fin m × Bool → ℝ} (hℓ : ∀ p, 0 ≤ ℓ p) (j : Fin m) {t : ℝ}
    (ht : t ∈ chainDom ℓ j) : ∃ s ∈ Icc (0 : ℝ) 1, chainParam ℓ j s = t := by
  have h1 := hℓ (j, false)
  have h2 := hℓ (j, true)
  have hL : 0 < ℓ (j, false) + 1 + ℓ (j, true) := by linarith
  refine ⟨(t + ℓ (j, false)) / (ℓ (j, false) + 1 + ℓ (j, true)), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [ht.1]) hL.le
  · rw [div_le_one hL]
    linarith [ht.2]
  · simp only [chainParam]
    field_simp
    ring

/-- The affine map onto the parameters of a chain is injective. -/
theorem chainParam_injective {ℓ : Fin m × Bool → ℝ} (hℓ : ∀ p, 0 ≤ ℓ p) (j : Fin m) :
    Function.Injective (chainParam ℓ j) := by
  intro s s' h
  have h1 := hℓ (j, false)
  have h2 := hℓ (j, true)
  have hL : ℓ (j, false) + 1 + ℓ (j, true) ≠ 0 := by linarith
  simp only [chainParam, add_right_inj] at h
  exact mul_left_cancel₀ hL h

/-! ### The chains -/

section Chain

variable (G : Gluing lam lam₂ lamQ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
  (g : Fin n → F₂) (y : Fin n → ℝ → Fin 3 → ℝ) (ends : Fin n → Fin m × Bool)
  (ℓ : Fin m × Bool → ℝ)

open Classical in
/-- The chain of the `j`-th arc of the arc system `x`, in the glued surface: for `0 ≤ t ≤ 1` the
point of the arc at the parameter `t`; for a parameter `t` at the distance `d > 0` beyond an end
`p` of the arc, the point at the parameter `d / ℓ p` of the arc of the fan that starts at `p`.
(Where no arc of the fan starts at `p` the value is of no use.) -/
def gluedChain (j : Fin m) (t : ℝ) : Q :=
  if t ∈ Icc (0 : ℝ) 1 then G.map₁ (lam.arcCurve (f j) (x j) t)
  else
    match fanAt ends (j, decide (1 < t)) with
    | some i => G.map₂ (lam₂.arcCurve (g i) (y i)
        (|t - endParam (decide (1 < t))| / ℓ (j, decide (1 < t))))
    | none => G.map₁ (lam.arcCurve (f j) (x j) t)

variable {G f x g y ends ℓ}

/-- The chain of an arc at a parameter of the arc. -/
theorem gluedChain_of_mem (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gluedChain G f x g y ends ℓ j t = G.map₁ (lam.arcCurve (f j) (x j) t) := by
  unfold gluedChain
  rw [if_pos ht]

/-- The chain of an arc at the distance `d > 0` beyond the end where the `i`-th arc of the fan
starts. -/
theorem gluedChain_beyondParam (hends : Function.Injective ends) {i : Fin n} {j : Fin m}
    {b : Bool} (hi : ends i = (j, b)) {d : ℝ} (hd : 0 < d) :
    gluedChain G f x g y ends ℓ j (beyondParam b d) =
      G.map₂ (lam₂.arcCurve (g i) (y i) (d / ℓ (j, b))) := by
  unfold gluedChain
  rw [if_neg (beyondParam_notMem b hd), decide_one_lt_beyondParam b hd,
    (fanAt_eq_some_iff hends).2 hi, abs_beyondParam_sub b hd.le]

end Chain

/-! ### Heights, bands and states -/

open Classical in
/-- The heights `η j` of the `j`-th arc, continued along its chain: beyond an end of the arc
where an arc of the fan starts, the height is that of the end. -/
def chainHeight (ends : Fin n → Fin m × Bool) (η : Fin m → ℝ → ℝ) (j : Fin m) (t : ℝ) : ℝ :=
  if t < 0 ∧ (j, false) ∈ range ends then η j 0
  else if 1 < t ∧ (j, true) ∈ range ends then η j 1 else η j t

/-- The height of a chain at a parameter of the arc. -/
theorem chainHeight_of_mem (ends : Fin n → Fin m × Bool) (η : Fin m → ℝ → ℝ) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : chainHeight ends η j t = η j t := by
  unfold chainHeight
  rw [if_neg fun h => absurd h.1 (not_lt.2 ht.1), if_neg fun h => absurd h.1 (not_lt.2 ht.2)]

/-- The height of a chain beyond an end where an arc of the fan starts. -/
theorem chainHeight_beyondParam {ends : Fin n → Fin m × Bool} (η : Fin m → ℝ → ℝ) {j : Fin m}
    {b : Bool} (hb : (j, b) ∈ range ends) {d : ℝ} (hd : 0 ≤ d) :
    chainHeight ends η j (beyondParam b d) = arcEndHeight η (j, b) := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [beyondParam_zero, chainHeight_of_mem ends η j (by cases b <;> simp [endParam])]
    rfl
  · unfold chainHeight
    cases b
    · rw [if_pos ⟨by simp only [beyondParam_false]; linarith, hb⟩]
      rfl
    · rw [if_neg fun h => absurd h.1 (by simp only [beyondParam_true]; linarith),
        if_pos ⟨by simp only [beyondParam_true]; linarith, hb⟩]
      rfl

/-- The vertical bands over the chains of the arcs of `x`, with the heights `η` continued along
the chains and the half-width `r`; the `j`-th band is parametrised over `[0, 1]` by the affine
map `Skein.chainParam ℓ j`. -/
def gluedBands (G : Gluing lam lam₂ lamQ) (f : Fin m → F) (x : Fin m → ℝ → Fin 3 → ℝ)
    (g : Fin n → F₂) (y : Fin n → ℝ → Fin 3 → ℝ) (ends : Fin n → Fin m × Bool)
    (ℓ : Fin m × Bool → ℝ) (η : Fin m → ℝ → ℝ) (r : ℝ) : Fin m → ℝ × ℝ → Q × ℝ :=
  fun j => verticalBand (fun s => gluedChain G f x g y ends ℓ j (chainParam ℓ j s))
    (fun s => chainHeight ends η j (chainParam ℓ j s)) r

/-- The states of the ends of the chains: the state `s i` at the far end of the `i`-th arc of
the fan, and the state `σ` at the ends of the arc system where no arc of the fan starts. -/
def chainState (ends : Fin n → Fin m × Bool) (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ) :
    Fin m → Bool → ℤˣ :=
  fun j b => match fanAt ends (j, b) with
    | some i => s i
    | none => σ j b

/-- The state of the end of a chain beyond the end where the `i`-th arc of the fan starts. -/
theorem chainState_ends {ends : Fin n → Fin m × Bool} (hends : Function.Injective ends)
    (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ) (i : Fin n) :
    chainState ends σ s (ends i).1 (ends i).2 = s i := by
  unfold chainState
  rw [fanAt_ends hends i]

/-- The state of the end of a chain at an end where no arc of the fan starts. -/
theorem chainState_of_notMem {ends : Fin n → Fin m × Bool} (σ : Fin m → Bool → ℤˣ)
    (s : Fin n → ℤˣ) {p : Fin m × Bool} (hp : p ∉ range ends) :
    chainState ends σ s p.1 p.2 = σ p.1 p.2 := by
  unfold chainState
  rw [fanAt_eq_none_iff.2 hp]

end Skein
