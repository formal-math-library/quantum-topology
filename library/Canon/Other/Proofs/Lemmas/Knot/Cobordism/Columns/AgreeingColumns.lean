import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowStretches

/-!
# The columns inside a disc of surfaces that agree over it

Let two cobordisms agree over a round disc that is the disc of a column of each during the whole
time. Then every column of one inside the open disc is a column of the other, and an elementary
column an elementary one of the same degree.

## Main results

* `LinkCobordism.AgreeOn.isColumn`, `LinkCobordism.AgreeOn.isElementaryColumn`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism.AgreeOn

variable {L₀ L₁ K₀ K₁ : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c c' : ℝ × ℝ} {r r' s t : ℝ} (h : AgreeOn T T' (roundDisc c r) (Icc 0 1))
  (hcol : T'.IsColumn c r 0 1) (hin : roundDisc c' r' ⊆ openRoundDisc c r)
include h hcol hin

/-- A column inside the disc of one surface is a column of the other. -/
theorem isColumn (hcol' : T.IsColumn c' r' s t) : T'.IsColumn c' r' s t := by
  have hopen : openRoundDisc c r ⊆ roundDisc c r := fun P hP => le_of_lt (α := ℝ) hP
  have hrim : ∀ p : SpaceTime, (p.1 0 - c'.1) ^ 2 + (p.1 1 - c'.2) ^ 2 = r' ^ 2 →
      shadowPoint p ∈ roundDisc c r := fun p hp => hopen (hin (le_of_eq hp))
  have hgen : ∀ τ ∈ Icc s t, ∀ U : Set (ℝ × ℝ), T.IsGenericOver τ U →
      T'.IsGenericOver τ (U ∩ roundDisc c r ∪ (openRoundDisc c r)ᶜ) := fun τ hτ U hU =>
    (h.isGenericOver (hU.mono inter_subset_left) (hcol'.subset hτ) fun _ hx => hx.2).union
      (hcol.generic_outside τ (hcol'.subset hτ))
  refine
    { radius_pos := hcol'.radius_pos
      lt := hcol'.lt
      subset := hcol'.subset
      generic_start := (hgen s (left_mem_Icc.2 hcol'.lt.le) _ hcol'.generic_start).mono
        fun x _ => ?_
      generic_end := (hgen t (right_mem_Icc.2 hcol'.lt.le) _ hcol'.generic_end).mono fun x _ => ?_
      generic_outside := fun τ hτ =>
        (hgen τ hτ _ (hcol'.generic_outside τ hτ)).mono fun x hx => ?_
      rim_transverse := fun p hp hpt hr v hv => ?_
      rim_injective := fun p hp q hq hpt hr he hsh => ?_ }
  · by_cases hx : x ∈ openRoundDisc c r
    exacts [.inl ⟨mem_univ x, hopen hx⟩, .inr hx]
  · by_cases hx : x ∈ openRoundDisc c r
    exacts [.inl ⟨mem_univ x, hopen hx⟩, .inr hx]
  · by_cases hx' : x ∈ openRoundDisc c r
    exacts [.inl ⟨hx, hopen hx'⟩, .inr hx']
  · have hI := hcol'.subset hpt
    have hpT := (h.mem_carrier_iff hI (hrim p hr)).2 hp
    exact hcol'.rim_transverse p hpT hpt hr v (h.tangentSpan_eq hpT hI (hrim p hr) ▸ hv)
  · have hI := hcol'.subset hpt
    exact hcol'.rim_injective p ((h.mem_carrier_iff hI (hrim p hr)).2 hp) q
      ((h.mem_carrier_iff (he ▸ hI) (hsh ▸ hrim p hr)).2 hq) hpt hr he hsh

/-- An elementary column inside the disc of one surface is one of the other, of the same
degree. -/
theorem isElementaryColumn {d : ℤ} (hcol' : T.IsElementaryColumn c' r' s t d) :
    T'.IsElementaryColumn c' r' s t d := by
  refine hcol'.congr_of_isOpen (h.isColumn hcol hin hcol'.toIsColumn) (isOpen_openRoundDisc c r)
    hin fun z hz => ⟨fun hzT => ?_, fun hzT => ?_⟩
  · exact (h.mem_carrier_iff (T'.mem_slab z hzT) (le_of_lt (α := ℝ) hz)).2 hzT
  · exact (h.mem_carrier_iff (T.mem_slab z hzT) (le_of_lt (α := ℝ) hz)).1 hzT

end Canon.LinkCobordism.AgreeOn

end
