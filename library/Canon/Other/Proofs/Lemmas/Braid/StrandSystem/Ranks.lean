import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Crossings
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Sheets

/-!
# The ranks of the sheets of a braided link along the angle

The rank of a sheet at an angle is the number of sheets further out on the ray. It is constant
while the sheet meets no double point, and then avoids both positions of every crossing whose
angle it passes; at a visit of a crossing it changes from one of those positions to the other.

## Main results

* `Canon.Link.IsBraided.sheetRank_eq_of_noDoublePoint`
* `Canon.Link.IsBraided.sheetRank_visit`
-/

noncomputable section

open Set Function

namespace Canon.Link.IsBraided

variable {L : Link} (hb : L.IsBraided)
include hb

/-- The number of sheets further out than a sheet on the ray at an angle. -/
def sheetRank (a : hb.Sheet) (φ : ℝ) : ℕ := hb.numOuter (hb.sheetRadius a φ) φ

/-- The parameter of a sheet on a ray has the rank of the sheet there. -/
lemma rank_pointAt (a : hb.Sheet) (φ : ℝ) :
    hb.rank a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) = hb.sheetRank a φ :=
  (hb.numOuter_eq_of_turns (φ := φ) (k := ((a.2 : ℕ) : ℤ)) (by simp [hb.turns_paramAt])).symm

/-- The distance of a sheet from the axis by its first coordinate. -/
lemma sheetRadius_eq_exp (a : hb.Sheet) (φ : ℝ) :
    hb.sheetRadius a φ = Real.exp (-(hb.sheetCoord a φ).1) := by
  simp [sheetRadius, sheetCoord, radius]

/-- After one turn a sheet has the rank of the next one. -/
lemma sheetRank_add_one (a : hb.Sheet) (φ : ℝ) :
    hb.sheetRank a (φ + 1) = hb.sheetRank (hb.nextSheet a) φ := by
  rw [sheetRank, hb.numOuter_add_one, hb.sheetRadius_eq_exp, hb.sheetCoord_add_one,
    ← hb.sheetRadius_eq_exp, sheetRank]

/-- A sheet further out has the smaller rank. -/
lemma sheetRank_lt_of_fst_lt {a b : hb.Sheet} {φ : ℝ}
    (h : (hb.sheetCoord a φ).1 < (hb.sheetCoord b φ).1) :
    hb.sheetRank a φ < hb.sheetRank b φ := by
  rw [hb.sheetCoord_fst_lt_iff] at h
  have := hb.numOuter_add_card_le (φ := φ) h.le {a} (by simpa using h)
  rw [Finset.card_singleton] at this
  exact this

/-- Two sheets at one distance on a ray make a double point. -/
lemma isDoublePoint_of_fst_eq {a b : hb.Sheet} (hab : a ≠ b) {φ : ℝ}
    (h : (hb.sheetCoord a φ).1 = (hb.sheetCoord b φ).1) :
    L.IsDoublePoint (hb.pointAt a φ) :=
  L.isDoublePoint_of_eq (p := hb.pointAt a φ) (q := hb.pointAt b φ)
    (hb.shadow_pointAt (k := ((a.2 : ℕ) : ℤ))
      (show L.turns a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))) = φ + ((a.2 : ℕ) : ℤ) by
        simp [hb.turns_paramAt])
      ((hb.sheetCoord_fst_eq_iff a b φ).1 h).symm)
    fun e => hab (hb.eq_of_sameParam e).symm

variable {D : LinkDiagram} {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
  (hV : D.IsVisitPlacement L strand)
include hV

/-- A double point of a sheet is a visit of a crossing at its angle. -/
lemma exists_visit_pointAt {a : hb.Sheet} {φ : ℝ} (h : L.IsDoublePoint (hb.pointAt a φ)) :
    ∃ x, SameParam (hb.pointAt a φ) (strand x) ∧
      ∃ l : ℤ, φ = L.crossingAngle strand x.1 + l := by
  obtain ⟨x, hx⟩ := hV.exists_visit h
  set u := hb.paramAt a.1 (φ + (a.2 : ℕ))
  refine ⟨x, ⟨by rw [hx]; rfl, -⌊u⌋, by rw [hx]; simp [pointAt, Int.fract, sub_eq_add_neg, u]⟩, ?_⟩
  obtain ⟨-, m, hm⟩ := hb.turns_visit hV x
  rw [hx] at hm
  have hf := hb.turns_add_int a.1 (Int.fract u) ⌊u⌋
  rw [Int.fract_add_floor, hb.turns_paramAt] at hf
  refine ⟨m + ⌊u⌋ * hb.winding a.1 - (a.2 : ℕ), ?_⟩
  simp only at hm ⊢
  push_cast
  linarith

/-- Away from double points the rank of a sheet is constant, and it is neither position of a
crossing whose angle is passed. -/
lemma sheetRank_eq_of_noDoublePoint {a : hb.Sheet} {φ₀ φ₁ : ℝ} (h₀₁ : φ₀ ≤ φ₁)
    (h : ∀ ψ ∈ Icc φ₀ φ₁, ¬ L.IsDoublePoint (hb.pointAt a ψ)) :
    hb.sheetRank a φ₁ = hb.sheetRank a φ₀ ∧ ∀ c (l : ℤ),
      L.crossingAngle strand c + l ∈ Icc φ₀ φ₁ →
        hb.sheetRank a φ₀ ≠ hb.level strand c ∧
          hb.sheetRank a φ₀ ≠ hb.level strand c + 1 := by
  set g : ℝ → ℝ := fun ψ => hb.paramAt a.1 (ψ + (a.2 : ℕ)) with hg
  have hS : IsPreconnected (g '' Icc φ₀ φ₁) := isPreconnected_Icc.image g
    ((hb.continuous_paramAt a.1).comp (continuous_id.add continuous_const)).continuousOn
  have hd : ∀ u ∈ g '' Icc φ₀ φ₁, ¬ L.IsDoublePoint (a.1, u) := by
    rintro u ⟨ψ, hψ, rfl⟩
    exact h ψ hψ
  have hc : ∀ ψ ∈ Icc φ₀ φ₁, hb.sheetRank a ψ = hb.sheetRank a φ₀ := fun ψ hψ => by
    rw [← hb.rank_pointAt, ← hb.rank_pointAt]
    exact hb.rank_eq_of_no_doublePoint hS hd (mem_image_of_mem g hψ)
      (mem_image_of_mem g ⟨le_rfl, h₀₁⟩)
  refine ⟨hc φ₁ ⟨h₀₁, le_rfl⟩, fun c l hl => ?_⟩
  rw [← hc _ hl, ← hb.rank_pointAt]
  exact hb.rank_ne_level hV (hd _ (mem_image_of_mem g hl)) (k := l + ((a.2 : ℕ) : ℤ))
    (by rw [hb.turns_paramAt]; push_cast; ring)

/-- At a visit of a crossing the rank of a sheet changes from one position of the crossing to the
other. -/
lemma sheetRank_visit (hL : L.IsGeneric) {a : hb.Sheet} {φ₀ φ φ₁ : ℝ} (h₀ : φ₀ < φ) (h₁ : φ < φ₁)
    {x : Fin D.numCrossings × Bool} (hx : SameParam (hb.pointAt a φ) (strand x))
    (h : ∀ ψ ∈ Icc φ₀ φ₁, ψ ≠ φ → ¬ L.IsDoublePoint (hb.pointAt a ψ)) :
    hb.sheetRank a φ₀ =
        hb.level strand x.1 + (if (D.isPositive x.1 != x.2) then 0 else 1) ∧
      hb.sheetRank a φ₁ =
        hb.level strand x.1 + (if (D.isPositive x.1 != x.2) then 1 else 0) := by
  set g : ℝ → ℝ := fun ψ => hb.paramAt a.1 (ψ + (a.2 : ℕ)) with hg
  obtain ⟨hi, k, hk⟩ := hx
  simp only [pointAt] at hi hk
  set s := g φ with hs
  have hmono : StrictMono g := fun y z hyz =>
    (hb.turns_strictMono a.1).lt_iff_lt.1 (by simp [hg, hb.turns_paramAt, hyz])
  have hdp : ∀ u ∈ Icc (g φ₀) (g φ₁), u ≠ s → ¬ L.IsDoublePoint (a.1, u) := fun u hu hus => by
    have hψ : g (L.turns a.1 u - (a.2 : ℕ)) = u := by simp [hg, hb.paramAt_turns]
    have hmem : L.turns a.1 u - (a.2 : ℕ) ∈ Icc φ₀ φ₁ :=
      ⟨hmono.le_iff_le.1 (hψ.symm ▸ hu.1), hmono.le_iff_le.1 (hψ.symm ▸ hu.2)⟩
    have := h _ hmem fun e => hus (by rw [← hψ, e])
    simpa [pointAt, hb.paramAt_turns] using this
  have hsh : L.shadow a.1 s = L.shadow (strand (x.1, !x.2)).1 (strand (x.1, !x.2)).2 := by
    rw [← hV.shadow_other x, hk, ← hi, L.shadow_add_int]
  have hne : ¬ SameParam (a.1, s) (strand (x.1, !x.2)) := fun e => by
    refine hV.not_sameParam_other x ?_
    obtain ⟨e₁, j, e₂⟩ := e
    simp only at e₁ e₂
    exact ⟨hi.symm.trans e₁, j - k, by rw [e₂, hk]; push_cast; ring⟩
  have hneg : planeCross (deriv (L.shadow a.1) s)
      (deriv (L.shadow (strand (x.1, !x.2)).1) (strand (x.1, !x.2)).2) < 0 ↔
        (D.isPositive x.1 != x.2) = true := by
    rw [← hV.planeCross_neg_iff hL x, hk, ← hi, L.deriv_shadow_add_int]
  have hrank : hb.rank a.1 s = hb.level strand x.1 := by
    rw [← hb.rank_visit hV x, rank, rank, hk, ← hi, hb.radius_add_int, hb.turns_add_int,
      show L.turns a.1 s + (k : ℝ) * (hb.winding a.1 : ℕ) =
        L.turns a.1 s + ((k * hb.winding a.1 : ℤ) : ℝ) by push_cast; ring, hb.numOuter_add_int]
  constructor
  · have hlt := hmono h₀
    obtain ⟨v, hv⟩ := nonempty_Ioo.2 hlt
    rw [← hb.rank_pointAt, show hb.paramAt a.1 (φ₀ + (a.2 : ℕ)) = g φ₀ from rfl,
      hb.rank_eq_of_no_doublePoint (S := Ico (g φ₀) s) isPreconnected_Ico
        (fun u hu => hdp u ⟨hu.1, hu.2.le.trans (hmono h₁).le⟩ hu.2.ne) ⟨le_rfl, hlt⟩
        (Ioo_subset_Ico_self hv),
      hb.rank_eq_left hL (δ := s - g φ₀) (sub_pos.2 hlt) hsh hne
        (fun u hu => hdp u ⟨by linarith [hu.1], hu.2.le.trans (hmono h₁).le⟩ hu.2.ne) v
        ⟨by linarith [hv.1], hv.2⟩, hrank]
    simp only [hneg]
  · have hlt := hmono h₁
    obtain ⟨v, hv⟩ := nonempty_Ioo.2 hlt
    rw [← hb.rank_pointAt, show hb.paramAt a.1 (φ₁ + (a.2 : ℕ)) = g φ₁ from rfl,
      hb.rank_eq_of_no_doublePoint (S := Ioc s (g φ₁)) isPreconnected_Ioc
        (fun u hu => hdp u ⟨(hmono h₀).le.trans hu.1.le, hu.2⟩ hu.1.ne') ⟨hlt, le_rfl⟩
        (Ioo_subset_Ioc_self hv),
      hb.rank_eq_right hL (δ := g φ₁ - s) (sub_pos.2 hlt) hsh hne
        (fun u hu => hdp u ⟨(hmono h₀).le.trans hu.1.le, by linarith [hu.2]⟩ hu.1.ne') v
        ⟨hv.1, by linarith [hv.2]⟩, hrank]
    simp only [hneg]

end Canon.Link.IsBraided
