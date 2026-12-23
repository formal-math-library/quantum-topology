/-
The knot with vertical framing over the core loop of the annulus made of two ideal triangles.
-/
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Teichmuller.AnnulusLoop
import Canon.Skein.VerticalArc

/-!
# The core knot of the annulus of two triangles

The core loop of the annulus made of two ideal triangles is run once during each period: two
parameters with the same point differ by an integer.  With its smoothness and its non-vanishing
velocity this makes the vertical band over the loop an embedded annulus in the thickened
surface, a knot with vertical framing whose projection is the loop.

## Main definitions and statements

* `Teichmuller.exists_int_of_annulusLoop_eq`: the loop is run once.
* `Teichmuller.annulusKnot`: the knot with vertical framing over the core loop.
* `Teichmuller.isVerticalKnot_annulusKnot`: it is a vertical knot over the loop.
-/

open Set
open scoped Manifold ContDiff

namespace Teichmuller

open Surface Surface.IdealRealization

/-- The point of the core loop of the annulus at a time `s` of the first period. -/
theorem annulusLoop_eq_of_fract (t : ℝ) :
    annulusLoop t = annulusLoop (Int.fract t) := by
  unfold annulusLoop
  rw [Int.fract_fract]

/-- Two times of the first period with the same point of the core loop are equal. -/
theorem annulusLoop_injOn : InjOn annulusLoop (Ico (0 : ℝ) 1) := by
  have hs := (Fact.out : SideLeTwo annulusSide)
  have hinj : ∀ (f : Fin 2) (k l : Fin 3), annulusSide f k = annulusSide f l → k = l := by
    decide
  have key : ∀ s s' : ℝ, 0 ≤ s → s ≤ 1 / 2 → 1 / 2 < s' → s' < 1 →
      annulusLoop s ≠ annulusLoop s' := by
    intro s s' h0 h1 h0' h1' h
    rw [annulusLoop_of_le 0 (by simpa using h0) (by simpa using h1),
      annulusLoop_of_ge 0 (by simpa using h0'.le) (by simpa using h1'.le)] at h
    simp only [Int.cast_zero, sub_zero] at h
    rw [mkOfPlane_of_mem 0 (annulusLoop_mem_zero h0 h1),
      mkOfPlane_of_mem 1 (annulusLoop_mem_one h0'.le h1'.le)] at h
    rcases (mk_eq_mk_iff hs).1 h with ⟨h01, -⟩ | hg
    · exact absurd h01 (by decide)
    · refine not_sideGlued_of_pos (side := annulusSide) (p := ⟨1, _⟩) (q := ⟨0, _⟩) ?_ hg.symm
      intro i
      fin_cases i <;> simp <;> linarith
  intro s hs0 s' hs0' h
  rcases le_or_gt s (1 / 2) with h1 | h1 <;> rcases le_or_gt s' (1 / 2) with h1' | h1'
  · rw [annulusLoop_of_le 0 (by simpa using hs0.1) (by simpa using h1),
      annulusLoop_of_le 0 (by simpa using hs0'.1) (by simpa using h1')] at h
    simp only [Int.cast_zero, sub_zero] at h
    rw [mkOfPlane_of_mem 0 (annulusLoop_mem_zero hs0.1 h1),
      mkOfPlane_of_mem 0 (annulusLoop_mem_zero hs0'.1 h1')] at h
    rcases (mk_eq_mk_iff hs).1 h with ⟨-, hx⟩ | ⟨k, l, hne, hkl, -⟩
    · have := congrFun (congrArg Subtype.val hx) 1
      simpa using this
    · exact absurd (by rw [hinj 0 k l hkl]) hne
  · exact absurd h (key s s' hs0.1 h1 h1' hs0'.2)
  · exact absurd h.symm (key s' s hs0'.1 h1' h1 hs0.2)
  · rw [annulusLoop_of_ge 0 (by simpa using h1.le) (by simpa using hs0.2.le),
      annulusLoop_of_ge 0 (by simpa using h1'.le) (by simpa using hs0'.2.le)] at h
    simp only [Int.cast_zero, sub_zero] at h
    rw [mkOfPlane_of_mem 1 (annulusLoop_mem_one h1.le hs0.2.le),
      mkOfPlane_of_mem 1 (annulusLoop_mem_one h1'.le hs0'.2.le)] at h
    rcases (mk_eq_mk_iff hs).1 h with ⟨-, hx⟩ | ⟨k, l, hne, hkl, -⟩
    · have := congrFun (congrArg Subtype.val hx) 2
      simp at this
      linarith
    · exact absurd (by rw [hinj 1 k l hkl]) hne

/-- The core loop of the annulus is run once: two parameters with the same point differ by an
integer. -/
theorem exists_int_of_annulusLoop_eq {u u' : ℝ} (h : annulusLoop u = annulusLoop u') :
    ∃ k : ℤ, u' = u + k := by
  rw [annulusLoop_eq_of_fract u, annulusLoop_eq_of_fract u'] at h
  have hf := annulusLoop_injOn ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    ⟨Int.fract_nonneg u', Int.fract_lt_one u'⟩ h
  refine ⟨⌊u'⌋ - ⌊u⌋, ?_⟩
  have e := Int.fract_add_floor u
  have e' := Int.fract_add_floor u'
  push_cast
  linarith

/-- The vertical band of half-height `1` over the core loop of the annulus, at the height `0`,
is a band family. -/
theorem isBandFamily_annulusLoop :
    Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => Skein.verticalBand annulusLoop (fun _ => 0) 1) :=
  Skein.isBandFamily_verticalBand_fin_one one_pos contMDiff_annulusLoop contDiff_const
    periodic_annulusLoop (fun _ => rfl) mfderiv_annulusLoop_ne_zero
    (fun _ _ h => Or.inl (exists_int_of_annulusLoop_eq h)) isInteriorPoint_annulusLoop

/-- The knot with vertical framing over the core loop of the annulus: the stated tangle without
ends whose points are the points over the loop at the heights between `-1` and `1`. -/
noncomputable def annulusKnot (L : Type*) :
    Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization annulusSide)) L :=
  Skein.linkTangle _ L isBandFamily_annulusLoop

/-- The knot over the core loop of the annulus is a knot with vertical framing over this
loop. -/
theorem isVerticalKnot_annulusKnot (L : Type*) : (annulusKnot L).IsVerticalKnot annulusLoop :=
  ⟨fun _ => 0, 1, Skein.isTangleParam_of_isBandFamily isBandFamily_annulusLoop _, rfl,
    fun _ => rfl⟩

end Teichmuller
