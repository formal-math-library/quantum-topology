/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Defs
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Homothety
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Shell
import Canon.Lemmas.Skein.RelativeKauffman.Stacking.Levels
import Canon.Lemmas.Skein.EndGluing.Basic

/-!
# The two half-size copies of the cylinder

Elementary facts on the affine maps `stackUp` and `stackDown` of the cylinder onto its two
half-size copies, on the chords (`chordPoint`) and on framed points that can be stacked.

## Main results

* `contDiff_stackUp`, `stackUp_injective`, `injective_fderiv_stackUp` and the same for
  `stackDown`: the two maps are smooth embeddings.
* `stackUp_mem_cyl`, `stackUp_mem_interior_cyl`, `stackUp_eq_self`: the upper copy lies in the
  cylinder, and in its interior except for the lids and the upper line, which is fixed; the same
  for the lower copy.
* `eq_of_stackUp_eq_stackDown`: the two copies meet only along the axis, in the images of the
  lower line and of the upper line.
* `stackUp_chordPoint`, `stackDown_chordPoint`: the copies of the chords at the fixed lines.
* `IsStackPts.apply_one`, `IsStackPts.mem_cyl`: a framed point of a system that can be stacked
  lies on the upper line or on the lower line.
* `stackPiece a₁ a₂ u`, `stackBands b₁ b₂ u`: the copies of the rectangles and of the closed bands
  of two families of relative links, at the time `u` clamped to `[0, 1]`.
-/

open scoped Manifold ContDiff Topology

open Set Function

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## Coordinates -/

@[simp]
theorem chordPoint_apply_zero (s : ℝ) (p : E3) : chordPoint s p 0 = p 0 := by
  simp [chordPoint]

@[simp]
theorem chordPoint_apply_one (s : ℝ) (p : E3) : chordPoint s p 1 = (1 - s) * p 1 := by
  simp [chordPoint]

@[simp]
theorem chordPoint_apply_two (s : ℝ) (p : E3) : chordPoint s p 2 = p 2 := by
  simp [chordPoint]

@[simp]
theorem stackUp_apply_zero (p : E3) : stackUp p 0 = p 0 / 2 := by
  simp [stackUp]

@[simp]
theorem stackUp_apply_one (p : E3) : stackUp p 1 = (p 1 + 1) / 2 := by
  simp [stackUp]

@[simp]
theorem stackUp_apply_two (p : E3) : stackUp p 2 = p 2 := by
  simp [stackUp]

@[simp]
theorem stackDown_apply_zero (p : E3) : stackDown p 0 = p 0 / 2 := by
  simp [stackDown]

@[simp]
theorem stackDown_apply_one (p : E3) : stackDown p 1 = (p 1 - 1) / 2 := by
  simp [stackDown]

@[simp]
theorem stackDown_apply_two (p : E3) : stackDown p 2 = p 2 := by
  simp [stackDown]

/-- Two points of space with the same coordinates are equal. -/
theorem ext3 {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## The two maps are smooth embeddings -/

/-- The coordinates are smooth. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun p : E3 => p i :=
  contDiff_euclidean.1 contDiff_id i

/-- The map onto the upper copy is smooth. -/
theorem contDiff_stackUp : ContDiff ℝ ∞ stackUp := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa using (contDiff_coord 0).div_const 2
  · simpa using ((contDiff_coord 1).add contDiff_const).div_const 2
  · simpa using contDiff_coord 2

/-- The map onto the lower copy is smooth. -/
theorem contDiff_stackDown : ContDiff ℝ ∞ stackDown := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa using (contDiff_coord 0).div_const 2
  · simpa using ((contDiff_coord 1).sub contDiff_const).div_const 2
  · simpa using contDiff_coord 2

/-- The map onto the upper copy is injective. -/
theorem stackUp_injective : Injective stackUp := fun p q h => by
  have h0 := congrArg (fun r : E3 => r 0) h
  have h1 := congrArg (fun r : E3 => r 1) h
  have h2 := congrArg (fun r : E3 => r 2) h
  simp only [stackUp_apply_zero, stackUp_apply_one, stackUp_apply_two] at h0 h1 h2
  exact ext3 (by linarith) (by linarith) h2

/-- The map onto the lower copy is injective. -/
theorem stackDown_injective : Injective stackDown := fun p q h => by
  have h0 := congrArg (fun r : E3 => r 0) h
  have h1 := congrArg (fun r : E3 => r 1) h
  have h2 := congrArg (fun r : E3 => r 2) h
  simp only [stackDown_apply_zero, stackDown_apply_one, stackDown_apply_two] at h0 h1 h2
  exact ext3 (by linarith) (by linarith) h2

/-- A smooth map with a smooth left inverse has an injective differential. -/
theorem injective_fderiv_of_leftInverse {f g : E3 → E3} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (h : ∀ p, g (f p) = p) (p : E3) : Injective (fderiv ℝ f p) := by
  have hc : fderiv ℝ (g ∘ f) p = (fderiv ℝ g (f p)).comp (fderiv ℝ f p) :=
    fderiv_comp p ((hg.differentiable (by simp)) _) ((hf.differentiable (by simp)) _)
  have hid : g ∘ f = id := funext h
  rw [hid, fderiv_id] at hc
  intro v w hvw
  have := congrArg (fun L : E3 →L[ℝ] E3 => L v) hc
  have h' := congrArg (fun L : E3 →L[ℝ] E3 => L w) hc
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [this, h', hvw]

/-- The differential of the map onto the upper copy is injective. -/
theorem injective_fderiv_stackUp (p : E3) : Injective (fderiv ℝ stackUp p) := by
  have hg : ContDiff ℝ ∞ fun q : E3 => (!₂[2 * q 0, 2 * q 1 - 1, q 2] : E3) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa using contDiff_const.mul (contDiff_coord 0)
    · simpa using (contDiff_const.mul (contDiff_coord 1)).sub contDiff_const
    · simpa using contDiff_coord 2
  refine injective_fderiv_of_leftInverse contDiff_stackUp hg (fun q => ?_) p
  exact ext3 (by simp; ring) (by simp; ring) (by simp)

/-- The differential of the map onto the lower copy is injective. -/
theorem injective_fderiv_stackDown (p : E3) : Injective (fderiv ℝ stackDown p) := by
  have hg : ContDiff ℝ ∞ fun q : E3 => (!₂[2 * q 0, 2 * q 1 + 1, q 2] : E3) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa using contDiff_const.mul (contDiff_coord 0)
    · simpa using (contDiff_const.mul (contDiff_coord 1)).add contDiff_const
    · simpa using contDiff_coord 2
  refine injective_fderiv_of_leftInverse contDiff_stackDown hg (fun q => ?_) p
  exact ext3 (by simp; ring) (by simp; ring) (by simp)

/-! ## The two copies in the cylinder -/

/-- The upper copy lies in the cylinder. -/
theorem stackUp_mem_cyl {p : E3} (hp : p ∈ cyl) : stackUp p ∈ cyl := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, by simpa using h2, by simpa using h3⟩
  simp only [stackUp_apply_zero, stackUp_apply_one]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]

/-- The lower copy lies in the cylinder. -/
theorem stackDown_mem_cyl {p : E3} (hp : p ∈ cyl) : stackDown p ∈ cyl := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨?_, by simpa using h2, by simpa using h3⟩
  simp only [stackDown_apply_zero, stackDown_apply_one]
  nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]

/-- The upper copy of a point of the cylinder strictly between the lids and off the upper line
is an interior point. -/
theorem stackUp_mem_interior_cyl {p : E3} (hp : p ∈ cyl) (h0 : 0 < p 2) (h1 : p 2 < 1)
    (h : p 0 ≠ 0 ∨ p 1 ≠ 1) : stackUp p ∈ interior cyl := by
  refine mem_interior_cyl_of_lt ?_ (by simpa using h0) (by simpa using h1)
  simp only [stackUp_apply_zero, stackUp_apply_one]
  have h2 := hp.1
  rcases h with h | h
  · have : 0 < p 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]
  · have : 0 < (p 1 - 1) ^ 2 := by
      have : p 1 - 1 ≠ 0 := sub_ne_zero.2 h
      positivity
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)]

/-- The lower copy of a point of the cylinder strictly between the lids and off the lower line
is an interior point. -/
theorem stackDown_mem_interior_cyl {p : E3} (hp : p ∈ cyl) (h0 : 0 < p 2) (h1 : p 2 < 1)
    (h : p 0 ≠ 0 ∨ p 1 ≠ -1) : stackDown p ∈ interior cyl := by
  refine mem_interior_cyl_of_lt ?_ (by simpa using h0) (by simpa using h1)
  simp only [stackDown_apply_zero, stackDown_apply_one]
  have h2 := hp.1
  rcases h with h | h
  · have : 0 < p 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (p 1 - 1), sq_nonneg (p 1 + 1)]
  · have : 0 < (p 1 + 1) ^ 2 := by
      have : p 1 + 1 ≠ 0 := fun h' => h (by linarith)
      positivity
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]

/-- The upper copy of an interior point is an interior point. -/
theorem stackUp_mem_interior_cyl_of_mem_interior {p : E3} (hp : p ∈ interior cyl) :
    stackUp p ∈ interior cyl := by
  obtain ⟨h0, h1⟩ := pos_of_mem_interior_cyl hp
  refine stackUp_mem_interior_cyl (interior_subset hp) h0 h1 ?_
  by_contra hcon
  push Not at hcon
  have := sq_add_sq_lt_one_of_mem_interior_cyl hp
  rw [hcon.1, hcon.2] at this
  norm_num at this

/-- The lower copy of an interior point is an interior point. -/
theorem stackDown_mem_interior_cyl_of_mem_interior {p : E3} (hp : p ∈ interior cyl) :
    stackDown p ∈ interior cyl := by
  obtain ⟨h0, h1⟩ := pos_of_mem_interior_cyl hp
  refine stackDown_mem_interior_cyl (interior_subset hp) h0 h1 ?_
  by_contra hcon
  push Not at hcon
  have := sq_add_sq_lt_one_of_mem_interior_cyl hp
  rw [hcon.1, hcon.2] at this
  norm_num at this

/-- The map onto the upper copy fixes the upper line. -/
theorem stackUp_eq_self {p : E3} (h0 : p 0 = 0) (h1 : p 1 = 1) : stackUp p = p :=
  ext3 (by simp [h0]) (by simp [h1]) (by simp)

/-- The map onto the lower copy fixes the lower line. -/
theorem stackDown_eq_self {p : E3} (h0 : p 0 = 0) (h1 : p 1 = -1) : stackDown p = p :=
  ext3 (by simp [h0]) (by rw [stackDown_apply_one, h1]; norm_num) (by simp)

/-- The upper copy of the chord at a point of the upper line is this chord, run through at half
the speed. -/
theorem stackUp_chordPoint {p : E3} (h0 : p 0 = 0) (h1 : p 1 = 1) (s : ℝ) :
    stackUp (chordPoint s p) = chordPoint (s / 2) p :=
  ext3 (by simp [h0]) (by simp [h1]; ring) (by simp)

/-- The lower copy of the chord at a point of the lower line is this chord, run through at half
the speed. -/
theorem stackDown_chordPoint {p : E3} (h0 : p 0 = 0) (h1 : p 1 = -1) (s : ℝ) :
    stackDown (chordPoint s p) = chordPoint (s / 2) p :=
  ext3 (by simp [h0]) (by simp [h1]; ring) (by simp)

/-- **The two copies meet only along the axis**: if the upper copy of a point of the cylinder is
the lower copy of another, the first lies on the lower line, the second on the upper line, at the
same height. -/
theorem eq_of_stackUp_eq_stackDown {p q : E3} (hp : p ∈ cyl) (hq : q ∈ cyl)
    (h : stackUp p = stackDown q) :
    p 0 = 0 ∧ p 1 = -1 ∧ q 0 = 0 ∧ q 1 = 1 ∧ p 2 = q 2 := by
  have e0 := congrArg (fun r : E3 => r 0) h
  have e1 := congrArg (fun r : E3 => r 1) h
  have e2 := congrArg (fun r : E3 => r 2) h
  simp only [stackUp_apply_zero, stackUp_apply_one, stackUp_apply_two, stackDown_apply_zero,
    stackDown_apply_one, stackDown_apply_two] at e0 e1 e2
  have hp1 := hp.1
  have hq1 := hq.1
  have hp' : -1 ≤ p 1 := by nlinarith [sq_nonneg (p 0)]
  have hq' : q 1 ≤ 1 := by nlinarith [sq_nonneg (q 0)]
  have hp1' : p 1 = -1 := by linarith
  have hq1' : q 1 = 1 := by linarith
  have hp0 : p 0 = 0 := by
    rw [hp1'] at hp1
    have : p 0 ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  have hq0 : q 0 = 0 := by
    rw [hq1'] at hq1
    have : q 0 ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  exact ⟨hp0, hp1', hq0, hq1', e2⟩

/-! ## Framed points that can be stacked -/

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- The framed points lie in the cylinder. -/
theorem IsStackPts.mem_cyl (hξ : IsStackPts ξ) (i : Fin k) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ξ i t ∈ cyl :=
  regionBoundary_cyl_subset (hξ.framed.2.2.2 i t ht)

/-- A framed point of a system that can be stacked lies on the upper line or on the lower
line. -/
theorem IsStackPts.apply_one (hξ : IsStackPts ξ) (i : Fin k) :
    (∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = 1) ∨ ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = -1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsq : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = 1 ∨ ξ i t 1 = -1 := fun t ht => by
    have h1 := hξ.side i t ht
    rw [hξ.line i t ht] at h1
    have h2 : (ξ i t 1 - 1) * (ξ i t 1 + 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hc : ContinuousOn (fun t => ξ i t 1) (Icc (-1 : ℝ) 1) :=
    ((contDiff_coord 1).continuous).comp_continuousOn (hξ.framed.1 i).continuousOn
  have hconst : ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 1 = ξ i 0 1 := fun t ht =>
    isPreconnected_Icc.constant_of_mapsTo (T := ({1, -1} : Set ℝ))
      (Set.toFinite _).isDiscrete hc (fun s hs => by
        rcases hsq s hs with h | h
        · exact Or.inl h
        · exact Or.inr h) ht h0
  rcases hsq 0 h0 with h | h
  · exact Or.inl fun t ht => (hconst t ht).trans h
  · exact Or.inr fun t ht => (hconst t ht).trans h

/-! ## The pieces of a stack -/

variable {n₁ m₁ n₂ m₂ : ℕ}

/-- The pieces of the stack of two families of rectangles: the rectangles of the first family in
the upper copy of the cylinder and those of the second in the lower copy.  The time is clamped to
`[0, 1]` by `Real.smoothTransition`. -/
def stackPiece (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3) (u : ℝ) :
    Fin m₁ ⊕ Fin m₂ → ℝ × ℝ → E3 :=
  Sum.elim (fun j q => stackUp (a₁ (Real.smoothTransition u) j q))
    fun j q => stackDown (a₂ (Real.smoothTransition u) j q)

/-- The closed bands of the stack of two families of closed bands: the bands of the first family
in the upper copy of the cylinder and those of the second in the lower copy.  The time is clamped
to `[0, 1]` by `Real.smoothTransition`. -/
def stackBands (b₁ : ℝ → Fin n₁ → ℝ × ℝ → E3) (b₂ : ℝ → Fin n₂ → ℝ × ℝ → E3) (u : ℝ) :
    Fin (n₁ + n₂) → ℝ × ℝ → E3 :=
  Fin.append (fun i q => stackUp (b₁ (Real.smoothTransition u) i q))
    fun i q => stackDown (b₂ (Real.smoothTransition u) i q)

/-- A piece of the upper copy read from an end is the copy of the rectangle read from this
end. -/
theorem endChart_stackPiece_inl (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3)
    (u : ℝ) (j : Fin m₁) (e : Bool) (q : ℝ × ℝ) :
    EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inl j, e) q =
      stackUp (EndGluing.endChart (a₁ (Real.smoothTransition u)) (j, e) q) := by
  cases e <;> simp [EndGluing.endChart, stackPiece]

/-- A piece of the lower copy read from an end is the copy of the rectangle read from this
end. -/
theorem endChart_stackPiece_inr (a₁ : ℝ → Fin m₁ → ℝ × ℝ → E3) (a₂ : ℝ → Fin m₂ → ℝ × ℝ → E3)
    (u : ℝ) (j : Fin m₂) (e : Bool) (q : ℝ × ℝ) :
    EndGluing.endChart (stackPiece a₁ a₂ u) (Sum.inr j, e) q =
      stackDown (EndGluing.endChart (a₂ (Real.smoothTransition u)) (j, e) q) := by
  cases e <;> simp [EndGluing.endChart, stackPiece]

end RelKauffmanCylinder

end Skein
