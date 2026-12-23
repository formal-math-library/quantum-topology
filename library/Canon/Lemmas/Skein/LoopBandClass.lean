/-
The class of a vertical band over a closed curve, in the skein algebra of a marked surface.
-/
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.VerticalLoopLift

/-!
# The class of a vertical band over a closed curve

All the vertical bands over a closed curve without marked points have one class in the skein
algebra of a marked surface: neither the parametrisation of the curve, nor the heights of the
band, nor its half-width matter.

## Main results

* `Skein.MullerSkein.exists_isotopic_prod_Icc_of_verticalBand`: a tangle that is a vertical
  band over a curve without marked points is isotopic to the tangle without ends whose points
  are those of the product of the curve with `[-1, 1]`.
* `Skein.MullerSkein.mk_eq_of_verticalBand`: two vertical bands over one curve without marked
  points have the same class.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Let the tangle `T` be the vertical band of half-width `r > 0` over a curve `γ` that passes
through no point twice on `[0, 1]`, except that its two end points may coincide, and let the
curve contain no marked point.  Then `T` is isotopic to the tangle without ends whose points
are those of the product of the curve with `[-1, 1]`. -/
theorem exists_isotopic_prod_Icc_of_verticalBand {P : Set S} {T : StatedTangle I P Unit}
    {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hT : 0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' →
        t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
      T.1.1 = verticalBand γ η r '' bandRect ∧
      (IsTangleParam I P (fun _ : Fin 1 => verticalBand γ η r) (fun j : Fin 0 => j.elim0) ∨
        IsTangleParam I P (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)))
    (hP : γ '' Icc 0 1 ∩ P = ∅) :
    ∃ U : StatedTangle I P Unit, U.1.1 = (γ '' Icc 0 1) ×ˢ Icc (-1 : ℝ) 1 ∧
      (∀ l, U.1.2 l = ∅) ∧ T.IsotopicB U := by
  obtain ⟨hr, hinj, hT, hloop | harc⟩ := hT
  · have hb := hloop.1.1
    have hγp := VerticalBandFamily.periodic_curve hb
    have hηp := VerticalBandFamily.periodic_height hb
    obtain ⟨hb', hiso⟩ := StatedTangle.isotopic_linkTangle_of_verticalBand (X := P) (L := Unit)
      (T := T) hr hb (fun t t' e => exists_int_of_periodic_of_eq hγp hinj e)
      (hT.trans (bandSet_verticalBand_eq_image hr hγp hηp).symm)
    refine ⟨linkTangle P Unit hb', ?_, fun l => rfl, hiso⟩
    change bandSet _ = _
    rw [bandSet_verticalBand_zero_one, ← image_Icc_eq_range_of_periodic hγp]
  · have hX : (verticalBand γ η r (0, 0)).1 ∈ P :=
      (harc.2.1 0 0 (by simp) 0 ⟨by norm_num, by norm_num⟩).1
    have hmem : γ 0 ∈ γ '' Icc 0 1 ∩ P :=
      ⟨mem_image_of_mem γ (left_mem_Icc.2 zero_le_one), hX⟩
    rw [hP] at hmem
    exact hmem.elim

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)
  (R : Type*) [CommRing R] (q : Rˣ)

/-- **The class of a closed curve does not depend on the band.**  Two tangles that are vertical
bands over parametrisations of one curve without marked points have the same class in the skein
algebra of the marked surface. -/
theorem mk_eq_of_verticalBand {T U : StatedTangle I P Unit} {γ γ' : ℝ → S} {η η' : ℝ → ℝ}
    {r r' : ℝ}
    (hT : 0 < r ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' →
        t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
      T.1.1 = verticalBand γ η r '' bandRect ∧
      (IsTangleParam I P (fun _ : Fin 1 => verticalBand γ η r) (fun j : Fin 0 => j.elim0) ∨
        IsTangleParam I P (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ η r)))
    (hU : 0 < r' ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ' t = γ' t' →
        t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
      U.1.1 = verticalBand γ' η' r' '' bandRect ∧
      (IsTangleParam I P (fun _ : Fin 1 => verticalBand γ' η' r') (fun j : Fin 0 => j.elim0) ∨
        IsTangleParam I P (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ' η' r')))
    (hC : γ '' Icc 0 1 = γ' '' Icc 0 1) (hP : γ '' Icc 0 1 ∩ P = ∅) :
    mk o P R q T = mk o P R q U := by
  obtain ⟨T', hT1, hT2, hTi⟩ := exists_isotopic_prod_Icc_of_verticalBand hT hP
  obtain ⟨U', hU1, hU2, hUi⟩ := exists_isotopic_prod_Icc_of_verticalBand hU (hC ▸ hP)
  have e : T' = U' := Subtype.ext (Prod.ext (hT1.trans (hC ▸ hU1.symm))
    (funext fun l => (hT2 l).trans (hU2 l).symm))
  rw [mk_eq_of_isotopic o P R q hTi, mk_eq_of_isotopic o P R q hUi, e]

end Skein.MullerSkein
