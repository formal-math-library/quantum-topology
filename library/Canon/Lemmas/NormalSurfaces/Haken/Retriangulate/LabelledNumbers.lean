/-
Tetrahedra placed among the weights on labels, with numbers of flat discs.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.FlatBands

/-!
# Flat discs in labelled tetrahedra

Tetrahedra are given by their labels, no two with the same, and placed in the space of weights on
the labels.  If each edge has as many points in all its tetrahedra, the bands about the flat discs
agree where tetrahedra meet.

## Main definitions and results

* `NormalSurfaces.Retriangulate.placeMap`: a tetrahedron in the space of weights.
* `NormalSurfaces.Retriangulate.IsLabelledNumbers`: numbers that agree on common edges.
* `NormalSurfaces.Retriangulate.cutComplement`: what the bands leave of the tetrahedra.
* `NormalSurfaces.Retriangulate.IsLabelledNumbers.mem_flatBand_iff`: common points see the same
  bands.

This file contains lemmas and auxiliary definitions only.
-/

open Set NormalSurface Function

namespace NormalSurfaces.Retriangulate

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N} {x : τ × Fin 10 → ℕ}

/-- The tetrahedron `t` placed among the weights on the labels. -/
noncomputable def placeMap (V : τ → Fin 4 → Fin N) (t : τ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
  ∑ b, (LinearMap.proj b).smulRight (Pi.single (V t b) 1)

/-- Numbers of discs on tetrahedra with different label sets that agree on common edges. -/
structure IsLabelledNumbers (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Prop where
  /-- The numbers are of triangles and squares. -/
  numbers : IsDiscNumbers x
  /-- The corners of a tetrahedron have different labels. -/
  label_injective : ∀ t, Injective (V t)
  /-- Different tetrahedra have different sets of labels. -/
  eq_of_range_eq : ∀ t u, range (V t) = range (V u) → t = u
  /-- A common edge has the same number of points. -/
  edgeGaps_eq : ∀ t u b c b' c', V t b = V u b' → V t c = V u c' →
    edgeGaps x t b c = edgeGaps x u b' c'

/-- What the open bands of half width one quarter leave of the tetrahedra. -/
def cutComplement (V : τ → Fin 4 → Fin N) (x : τ × Fin 10 → ℕ) : Set (Fin N → ℝ) :=
  ⋃ t, (fun y : stdSimplex ℝ (Fin 4) => placeMap V t y) ''
    (flatBand x t {r | |r| < 1 / 4})ᶜ

section Place

variable (hV : ∀ t, Injective (V t))
include hV

/-- A weight at a label of a tetrahedron. -/
theorem placeMap_apply_label (t : τ) (y : Fin 4 → ℝ) (b : Fin 4) :
    placeMap V t y (V t b) = y b := by
  simp [placeMap, Pi.single_apply, (hV t).eq_iff]

omit hV in
/-- A weight at another label is zero. -/
theorem placeMap_apply_of_notMem (t : τ) (y : Fin 4 → ℝ) {v : Fin N} (hv : ∀ b, V t b ≠ v) :
    placeMap V t y v = 0 := by
  simp [placeMap, fun b => (hv b).symm]

/-- The placing is injective. -/
theorem placeMap_injective (t : τ) : Injective (placeMap V t) := fun y y' h => funext fun b => by
  rw [← placeMap_apply_label hV t y b, h, placeMap_apply_label hV]

/-- A point in two tetrahedra has its weight at common labels. -/
theorem exists_label_of_ne_zero {t u : τ} {y y' : Fin 4 → ℝ}
    (h : placeMap V t y = placeMap V u y') {b : Fin 4} (hb : y b ≠ 0) :
    ∃ b', V u b' = V t b ∧ y' b' = y b := by
  by_contra hcon
  push Not at hcon
  have e := congrFun h (V t b)
  rw [placeMap_apply_label hV] at e
  by_cases hex : ∃ b', V u b' = V t b
  · obtain ⟨b', hb'⟩ := hex
    rw [← hb', placeMap_apply_label hV] at e
    exact hcon b' hb' e.symm
  · push Not at hex
    exact hb (e.trans (placeMap_apply_of_notMem u y' hex))

end Place

namespace IsLabelledNumbers

variable (h : IsLabelledNumbers V x)
include h

/-- **Common points see the same bands.** -/
theorem mem_flatBand_iff {R : Set ℝ} (hneg : ∀ r ∈ R, -r ∈ R) (hsmall : ∀ r ∈ R, |r| < 1 / 2)
    {t u : τ} {y y' : stdSimplex ℝ (Fin 4)} (he : placeMap V t y = placeMap V u y') :
    y' ∈ flatBand x u R ↔ y ∈ flatBand x t R := by
  classical
  have hV := h.label_injective
  by_cases h0 : ∀ b, (y : Fin 4 → ℝ) b ≠ 0
  · -- an inner point determines its tetrahedron
    choose f hf _ using fun b => exists_label_of_ne_zero hV he (h0 b)
    have hfb : Bijective f := Finite.injective_iff_bijective.1 fun b c hbc => hV t (by
      rw [← hf b, ← hf c, hbc])
    have htu : t = u := h.eq_of_range_eq t u (Subset.antisymm
      (range_subset_iff.2 fun b => ⟨f b, hf b⟩)
      (range_subset_iff.2 fun c => by
        obtain ⟨b, rfl⟩ := hfb.2 c
        exact ⟨b, (hf b).symm⟩))
    subst htu
    rw [Subtype.ext (placeMap_injective hV t he)]
  push Not at h0
  obtain ⟨a, ha⟩ := h0
  by_cases h1 : ∀ b, b ≠ a → (y : Fin 4 → ℝ) b ≠ 0
  · -- a point inside a face
    choose f hf hfy using fun b hb => exists_label_of_ne_zero hV he (h1 b hb)
    obtain ⟨a', ha'⟩ : ∃ a', ∀ b (hb : b ≠ a), f b hb ≠ a' := by
      by_contra hcon
      push Not at hcon
      choose g hg hg' using hcon
      have hcard := Fintype.card_le_of_injective (fun c => (⟨g c, hg c⟩ : {b // b ≠ a}))
        fun c d e => by
          rw [← hg' c, ← hg' d]
          simp only [Subtype.mk.injEq] at e
          simp only [e]
      simp at hcard
    have hσ : Bijective fun b => if hb : b = a then a' else f b hb :=
      Finite.injective_iff_bijective.1 fun b c hbc => by
        by_cases hb : b = a <;> by_cases hc : c = a
        · rw [hb, hc]
        · rw [dif_pos hb, dif_neg hc] at hbc
          exact absurd hbc.symm (ha' c hc)
        · rw [dif_neg hb, dif_pos hc] at hbc
          exact absurd hbc (ha' b hb)
        · rw [dif_neg hb, dif_neg hc] at hbc
          exact hV t (by rw [← hf b hb, ← hf c hc, hbc])
    refine h.numbers.mem_flatBand_transfer hneg hsmall (a := a) (Equiv.ofBijective _ hσ)
      ha (fun b => ?_) fun b c hb hc => ?_
    · by_cases hb : b = a
      · simp only [Equiv.ofBijective_apply, hb, ha]
        by_contra hne
        obtain ⟨c, hc, hc'⟩ := exists_label_of_ne_zero hV he.symm hne
        have hca : c ≠ a := by rintro rfl; exact hne (hc'.symm.trans ha)
        exact ha' c hca (hV u ((hf c hca).trans hc))
      · simp only [Equiv.ofBijective_apply, dif_neg hb, hfy b hb]
    · simp only [Equiv.ofBijective_apply, dif_neg hb, dif_neg hc]
      exact h.edgeGaps_eq u t _ _ b c (hf b hb) (hf c hc)
  · -- a point on an edge
    push Not at h1
    obtain ⟨a₂, ha₂, ha₂0⟩ := h1
    obtain ⟨b, c, hbc, hrest⟩ := (by decide : ∀ a a₂ : Fin 4, a₂ ≠ a →
      ∃ b c, b ≠ c ∧ ∀ d, d ≠ b → d ≠ c → d = a ∨ d = a₂) a a₂ ha₂
    have hzero : ∀ d, d ≠ b → d ≠ c → (y : Fin 4 → ℝ) d = 0 := fun d h1 h2 => by
      rcases hrest d h1 h2 with rfl | rfl <;> assumption
    have hvertex : ∀ b, (∀ d, d ≠ b → (y : Fin 4 → ℝ) d = 0) →
        (y' ∈ flatBand x u R ↔ y ∈ flatBand x t R) := by
      intro b hb
      have hyb : (y : Fin 4 → ℝ) b ≠ 0 := fun h0 => one_ne_zero (α := ℝ) ((coord_sum y).symm.trans
        (Finset.sum_eq_zero fun d _ => if hd : d = b then hd ▸ h0 else hb d hd))
      obtain ⟨b', hb', -⟩ := exists_label_of_ne_zero hV he hyb
      refine iff_of_false (h.numbers.notMem_flatBand_vertex hneg hsmall (b := b') fun d hd => ?_)
        (h.numbers.notMem_flatBand_vertex hneg hsmall hb)
      by_contra hne
      obtain ⟨e, he', he''⟩ := exists_label_of_ne_zero hV he.symm hne
      have heb : e = b := by_contra fun hne' => hne (he''.symm.trans (hb e hne'))
      subst heb
      exact hd (hV u (he'.symm.trans hb'.symm))
    by_cases hb : (y : Fin 4 → ℝ) b = 0
    · exact hvertex c fun d hd => if hdb : d = b then hdb ▸ hb else hzero d hdb hd
    by_cases hc : (y : Fin 4 → ℝ) c = 0
    · exact hvertex b fun d hd => if hdc : d = c then hdc ▸ hc else hzero d hd hdc
    obtain ⟨b', hb', -⟩ := exists_label_of_ne_zero hV he hb
    obtain ⟨c', hc', hyc⟩ := exists_label_of_ne_zero hV he hc
    have hbc' : b' ≠ c' := fun e => hbc (hV t (by rw [← hb', ← hc', e]))
    rw [h.numbers.mem_flatBand_iff_edge hneg hsmall hbc hzero,
      h.numbers.mem_flatBand_iff_edge hneg hsmall hbc' fun d h1 h2 => ?_,
      h.edgeGaps_eq u t b' c' b c hb' hc', hyc]
    by_contra hne
    obtain ⟨e, he', he''⟩ := exists_label_of_ne_zero hV he.symm hne
    by_cases heb : e = b
    · subst heb; exact h1 (hV u (he'.symm.trans hb'.symm))
    by_cases hec : e = c
    · subst hec; exact h2 (hV u (he'.symm.trans hc'.symm))
    exact hne (he''.symm.trans (hzero e heb hec))

end IsLabelledNumbers

end NormalSurfaces.Retriangulate
