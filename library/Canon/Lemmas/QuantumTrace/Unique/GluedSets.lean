/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedChain

/-!
# The bands over the chains of an arc system glued to a fan, as sets

The vertical bands over the chains of an arc system `x` glued to a fan `y`
(`Skein.gluedBands`) are, as a set, the union of the images of the vertical bands over the arcs
of `x` and over the arcs of the fan; the ends of the bands over the chains are the ends of the
bands of `x` at which no arc of the fan starts and the far ends of the bands of the fan.

## Main results

* `Skein.gluedBands_of_mem`, `Skein.gluedBands_of_beyondParam`: the points of the bands over the
  chains.
* `Skein.arcBandSet_gluedBands`: the set of the points of the bands over the chains.
* `Skein.gluedBands_endParam_of_notMem`, `Skein.gluedBands_endParam_ends`,
  `Skein.bandEnds_gluedBands`: the ends of the bands over the chains.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation

universe u v t

variable {S T Q : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Q]
  {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : IdealTriangulation S F E}
  {lam₂ : IdealTriangulation T F₂ E₂} {lamQ : IdealTriangulation Q FQ EQ} {m n : ℕ}
  {G : Gluing lam lam₂ lamQ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂}
  {y : Fin n → ℝ → Fin 3 → ℝ} {ends : Fin n → Fin m × Bool} {ℓ : Fin m × Bool → ℝ}

/-! ### The points of the bands over the chains -/

/-- Over the parameters of the arc, the band over the chain of the `j`-th arc is the image of the
band over the arc. -/
theorem gluedBands_of_mem (η : Fin m → ℝ → ℝ) (r : ℝ) (j : Fin m) {s : ℝ}
    (hs : chainParam ℓ j s ∈ Icc (0 : ℝ) 1) (w : ℝ) :
    gluedBands G f x g y ends ℓ η r j (s, w) =
      Prod.map G.map₁ id (arcBands lam f x η r j (chainParam ℓ j s, w)) := by
  simp only [gluedBands, arcBands, verticalBand, Prod.map_apply, id_eq]
  rw [gluedChain_of_mem j hs, chainHeight_of_mem ends η j hs]

/-- At the distance `d > 0` beyond the end of the `j`-th arc where the `i`-th arc of the fan
starts, the band over the chain is the image of the band over the arc of the fan, with the
constant height of the end, at the parameter `d / ℓ`. -/
theorem gluedBands_of_beyondParam (hends : Function.Injective ends) (η : Fin m → ℝ → ℝ)
    (r : ℝ) {i : Fin n} {j : Fin m} {b : Bool} (hi : ends i = (j, b)) {s d : ℝ} (hd : 0 < d)
    (hs : chainParam ℓ j s = beyondParam b d) (w : ℝ) :
    gluedBands G f x g y ends ℓ η r j (s, w) =
      Prod.map G.map₂ id (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r i
        (d / ℓ (j, b), w)) := by
  simp only [gluedBands, arcBands, verticalBand, Prod.map_apply, id_eq]
  rw [hs, gluedChain_beyondParam hends hi hd, chainHeight_beyondParam η ⟨i, hi⟩ hd.le, hi]

/-! ### The set of the points of the bands over the chains -/

/-- A parameter at a distance `d ≥ 0` beyond an end of the `j`-th arc is a parameter of the
chain exactly if `d` is at most the length of the arc of the fan attached at this end. -/
theorem beyondParam_mem_chainDom (hℓ : ∀ p, 0 ≤ ℓ p) (j : Fin m) (b : Bool) {d : ℝ}
    (hd : 0 ≤ d) : beyondParam b d ∈ chainDom ℓ j ↔ d ≤ ℓ (j, b) := by
  have h1 := hℓ (j, false)
  have h2 := hℓ (j, true)
  cases b
  · simp only [beyondParam_false, chainDom, mem_Icc]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
  · simp only [beyondParam_true, chainDom, mem_Icc]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

/-- **The bands over the chains, as a set.**  Let the lengths `ℓ` be positive at the ends where
an arc of the fan starts and zero at the other ends, and let the `i`-th arc of the fan start, in
the glued surface, at the end `ends i` of the arc system.  Then the set of the points of the
vertical bands over the chains is the union of the images of the vertical bands over the arcs
of the arc system, with the heights `η`, and over the arcs of the fan, the `i`-th one at the
constant height of the end `ends i`. -/
theorem arcBandSet_gluedBands (hends : Function.Injective ends) (hℓ : ∀ i, 0 < ℓ (ends i))
    (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0)
    (hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve (g i) (y i) 0))
    (η : Fin m → ℝ → ℝ) (r : ℝ) :
    arcBandSet (gluedBands G f x g y ends ℓ η r) =
      Prod.map G.map₁ id '' arcBandSet (arcBands lam f x η r) ∪
        Prod.map G.map₂ id ''
          arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r) := by
  have hℓn : ∀ p, 0 ≤ ℓ p := fun p => by
    by_cases hp : p ∈ range ends
    · obtain ⟨i, rfl⟩ := hp
      exact (hℓ i).le
    · exact (hℓ₀ p hp).ge
  -- the points of the bands of the arc system are points of the bands over the chains
  have hleft : ∀ (j : Fin m) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → ∀ w ∈ Icc (-1 : ℝ) 1,
      Prod.map G.map₁ id (arcBands lam f x η r j (τ, w)) ∈
        arcBandSet (gluedBands G f x g y ends ℓ η r) := by
    intro j τ hτ w hw
    have hdom : τ ∈ chainDom ℓ j :=
      ⟨by linarith [hℓn (j, false), hτ.1], by linarith [hℓn (j, true), hτ.2]⟩
    obtain ⟨s, hs, hsτ⟩ := exists_chainParam_eq hℓn j hdom
    refine mem_iUnion.2 ⟨j, (s, w), ⟨hs, hw⟩, ?_⟩
    rw [gluedBands_of_mem η r j (hsτ ▸ hτ) w, hsτ]
  ext p
  constructor
  · intro hp
    obtain ⟨j, ⟨s, w⟩, ⟨hs, hw⟩, rfl⟩ := mem_iUnion.1 hp
    have hdom := chainParam_mem hℓn j hs
    by_cases ht : chainParam ℓ j s ∈ Icc (0 : ℝ) 1
    · exact Or.inl ⟨_, mem_iUnion.2 ⟨j, (chainParam ℓ j s, w), ⟨ht, hw⟩, rfl⟩,
        (gluedBands_of_mem η r j ht w).symm⟩
    · obtain ⟨b, d, hd, htd⟩ := exists_beyondParam_of_notMem ht
      have hdle : d ≤ ℓ (j, b) := by
        rw [htd] at hdom
        exact (beyondParam_mem_chainDom hℓn j b hd.le).1 hdom
      have hmem : (j, b) ∈ range ends := by
        by_contra hnot
        rw [hℓ₀ _ hnot] at hdle
        exact absurd hd (not_lt.2 hdle)
      obtain ⟨i, hi⟩ := hmem
      have hpos : 0 < ℓ (j, b) := hi ▸ hℓ i
      exact Or.inr ⟨_, mem_iUnion.2 ⟨i, (d / ℓ (j, b), w),
        ⟨⟨(div_pos hd hpos).le, (div_le_one hpos).2 hdle⟩, hw⟩, rfl⟩,
        (gluedBands_of_beyondParam hends η r hi hd htd w).symm⟩
  · rintro (⟨_, hq, rfl⟩ | ⟨_, hq, rfl⟩)
    · obtain ⟨j, ⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩ := mem_iUnion.1 hq
      exact hleft j τ hτ w hw
    · obtain ⟨i, ⟨τ, w⟩, ⟨hτ, hw⟩, rfl⟩ := mem_iUnion.1 hq
      have hτ' : τ ∈ Icc (0 : ℝ) 1 := hτ
      rcases hτ'.1.eq_or_lt with rfl | hpos
      · -- the start of an arc of the fan is the end of an arc of the arc system
        have hpt : Prod.map G.map₂ id
            (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r i (0, w)) =
            Prod.map G.map₁ id
              (arcBands lam f x η r (ends i).1 (endParam (ends i).2, w)) := by
          simp only [arcBands, verticalBand, Prod.map_apply, id_eq, ← hjoin i]
          rfl
        rw [hpt]
        exact hleft _ _ (by cases (ends i).2 <;> simp [endParam]) w hw
      · have hℓi := hℓ i
        generalize hjb : ends i = q at hℓi
        obtain ⟨j, b⟩ := q
        have hℓpos : 0 < ℓ (j, b) := hℓi
        have hd : 0 < τ * ℓ (j, b) := mul_pos hpos hℓpos
        have hdle : τ * ℓ (j, b) ≤ ℓ (j, b) := mul_le_of_le_one_left hℓpos.le hτ'.2
        have hdom : beyondParam b (τ * ℓ (j, b)) ∈ chainDom ℓ j :=
          (beyondParam_mem_chainDom hℓn j b hd.le).2 hdle
        obtain ⟨s, hs, hst⟩ := exists_chainParam_eq hℓn j hdom
        refine mem_iUnion.2 ⟨j, (s, w), ⟨hs, hw⟩, ?_⟩
        rw [gluedBands_of_beyondParam hends η r hjb hd hst w, mul_div_assoc, div_self hℓpos.ne',
          mul_one]

/-! ### The ends of the bands over the chains -/

/-- At an end of the arc system where no arc of the fan starts, the end of the band over the
chain is the image of the end of the band over the arc. -/
theorem gluedBands_endParam_of_notMem (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0)
    (η : Fin m → ℝ → ℝ) (r : ℝ) {j : Fin m} {b : Bool} (hp : (j, b) ∉ range ends) (w : ℝ) :
    gluedBands G f x g y ends ℓ η r j (endParam b, w) =
      Prod.map G.map₁ id (arcBands lam f x η r j (endParam b, w)) := by
  have h1 : chainParam ℓ j (endParam b) = endParam b := by
    rw [chainParam_endParam, hℓ₀ _ hp, beyondParam_zero]
  have h2 : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
  have h3 : chainParam ℓ j (endParam b) ∈ Icc (0 : ℝ) 1 := by
    rw [h1]
    exact h2
  rw [gluedBands_of_mem η r j h3 w, h1]

/-- At the end of the arc system where the `i`-th arc of the fan starts, the end of the band
over the chain is the image of the far end of the band over this arc of the fan. -/
theorem gluedBands_endParam_ends (hends : Function.Injective ends) (hℓ : ∀ i, 0 < ℓ (ends i))
    (η : Fin m → ℝ → ℝ) (r : ℝ) (i : Fin n) (w : ℝ) :
    gluedBands G f x g y ends ℓ η r (ends i).1 (endParam (ends i).2, w) =
      Prod.map G.map₂ id (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r i (1, w)) := by
  have hpos := hℓ i
  rw [gluedBands_of_beyondParam hends η r (i := i) rfl hpos (chainParam_endParam ℓ _ _) w,
    div_self hpos.ne']

/-- **The ends of the bands over the chains.**  With the states `chainState ends σ s`, the ends
with the state `l` of the vertical bands over the chains are the ends of the bands of the arc
system at which no arc of the fan starts, with the states `σ`, and the far ends of the bands of
the fan, with the states `s`. -/
theorem bandEnds_gluedBands (hends : Function.Injective ends)
    (hℓ : ∀ i, 0 < ℓ (ends i)) (hℓ₀ : ∀ p, p ∉ range ends → ℓ p = 0)
    (η : Fin m → ℝ → ℝ) {r : ℝ} (hr : 0 < r) (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ)
    (l : ℤˣ) :
    bandEnds (gluedBands G f x g y ends ℓ η r) (chainState ends σ s) l =
      {p | ∃ q : Fin m × Bool, q ∉ range ends ∧ σ q.1 q.2 = l ∧
          p.1 = G.map₁ (lam.arcCurve (f q.1) (x q.1) (endParam q.2)) ∧
          |p.2 - arcEndHeight η q| ≤ r} ∪
        {p | ∃ i, s i = l ∧ p.1 = G.map₂ (lam₂.arcCurve (g i) (y i) 1) ∧
          |p.2 - arcEndHeight η (ends i)| ≤ r} := by
  -- the heights of the points of an end of a vertical band
  have hw : ∀ {h z : ℝ}, |z - h| ≤ r → (z - h) / r ∈ Icc (-1 : ℝ) 1 ∧ h + r * ((z - h) / r) = z :=
    fun {h z} hz => ⟨by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_one hr]
      exact hz, by field_simp; ring⟩
  have hw' : ∀ {h w : ℝ}, w ∈ Icc (-1 : ℝ) 1 → |h + r * w - h| ≤ r := fun {h w} hw => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hw)
  ext p
  rw [mem_bandEnds_iff]
  constructor
  · rintro ⟨⟨j, b⟩, hl, w, hw₁, rfl⟩
    by_cases hq : (j, b) ∈ range ends
    · obtain ⟨i, hi⟩ := hq
      have hl' : s i = l := by
        rw [← hl, ← chainState_ends hends σ s i, hi]
      have hpt := gluedBands_endParam_ends (G := G) (f := f) (x := x) (g := g) (y := y) hends hℓ
        η r i w
      rw [hi] at hpt
      refine Or.inr ⟨i, hl', ?_, ?_⟩
      · rw [hpt]
        rfl
      · rw [hpt]
        exact hw' hw₁
    · have hl' : σ j b = l := by
        rw [← hl, ← chainState_of_notMem σ s hq]
      have hpt := gluedBands_endParam_of_notMem (G := G) (f := f) (x := x) (g := g) (y := y)
        hℓ₀ η r hq w
      refine Or.inl ⟨(j, b), hq, hl', ?_, ?_⟩
      · rw [hpt]
        rfl
      · rw [hpt]
        exact hw' hw₁
  · rintro (⟨⟨j, b⟩, hq, hl, h1, h2⟩ | ⟨i, hl, h1, h2⟩)
    · obtain ⟨hw₁, hw₂⟩ := hw h2
      refine ⟨(j, b), by rw [← hl, ← chainState_of_notMem σ s hq], _, hw₁, ?_⟩
      rw [gluedBands_endParam_of_notMem hℓ₀ η r hq]
      exact Prod.ext h1.symm hw₂
    · obtain ⟨hw₁, hw₂⟩ := hw h2
      refine ⟨ends i, by rw [← hl, chainState_ends hends σ s i], _, hw₁, ?_⟩
      rw [gluedBands_endParam_ends hends hℓ η r i]
      exact Prod.ext h1.symm hw₂

end Skein
