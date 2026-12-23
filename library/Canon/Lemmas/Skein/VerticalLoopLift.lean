/-
Vertical bands over a closed curve that is run through once: their points and their isotopy
class.
-/
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Lemmas.Skein.TangleStack

/-!
# Vertical bands over a simple closed curve

A vertical band over a closed curve `γ` of period `1` that is run through once is determined up
to isotopy by the curve: changing the height function to `0` and the half-width to `1` along a
straight line is an isotopy of boundary tangles.

## Main results

* `Skein.bandSet_verticalBand_eq_image`: the points of a vertical band over a curve of period
  `1` are those with parameter in `[0, 1]`.
* `Skein.bandSet_verticalBand_zero_one`: the band of height `0` and half-width `1` sweeps out the
  product of the curve with `[-1, 1]`.
* `Skein.StatedTangle.isotopic_linkTangle_of_verticalBand`: a tangle whose points are those of a
  vertical band over a closed curve run through once is isotopic to the band of height `0` and
  half-width `1` over the same curve.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Periodic

variable {F : Type*} {γ : ℝ → F}

/-- A curve of period `1` takes all its values on `[0, 1]`. -/
theorem image_Icc_eq_range_of_periodic (hγ : Function.Periodic γ 1) :
    γ '' Icc 0 1 = range γ := by
  refine (image_subset_range _ _).antisymm ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨y, hy, e⟩ := hγ.exists_mem_Ico₀ one_pos t
  exact ⟨y, Ico_subset_Icc_self hy, e.symm⟩

/-- If a curve of period `1` passes through no point twice on `[0, 1]`, except at the two end
points, then two parameters with the same point differ by an integer. -/
theorem exists_int_of_periodic_of_eq (hγ : Function.Periodic γ 1)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ t = γ t' →
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) {t t' : ℝ} (e : γ t = γ t') :
    ∃ k : ℤ, t' = t + k := by
  have hfr : ∀ x : ℝ, γ (Int.fract x) = γ x := by
    intro x
    have h := hγ.sub_int_mul_eq (x := x) ⌊x⌋
    rw [mul_one] at h
    exact h
  have h01 : ∀ x : ℝ, Int.fract x ∈ Icc (0 : ℝ) 1 :=
    fun x => ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have e' : γ (Int.fract t) = γ (Int.fract t') := by rw [hfr, hfr, e]
  have key : Int.fract t = Int.fract t' := by
    rcases hinj _ (h01 t) _ (h01 t') e' with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (Int.fract_lt_one t').ne
    · exact absurd h (Int.fract_lt_one t).ne
  refine ⟨⌊t'⌋ - ⌊t⌋, ?_⟩
  have h1 := Int.floor_add_fract t
  have h2 := Int.floor_add_fract t'
  push_cast
  linarith

/-- If two parameters of a curve with the same point always differ by an integer, the curve
passes through no point twice on `[0, 1]`, except at the two end points. -/
theorem eq_or_ends_of_exists_int (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (e : γ t = γ t') :
    t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) := by
  obtain ⟨k, hk⟩ := hinj t t' e
  have hk1 : (k : ℝ) ≤ 1 := by linarith [ht.1, ht'.2]
  have hk2 : (-1 : ℝ) ≤ k := by linarith [ht.2, ht'.1]
  have hk1' : k ≤ 1 := by exact_mod_cast hk1
  have hk2' : -1 ≤ k := by exact_mod_cast hk2
  have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · right; right
    push_cast at hk
    exact ⟨by linarith [ht.2, ht'.1], by linarith [ht.2, ht'.1]⟩
  · left
    push_cast at hk
    linarith
  · right; left
    push_cast at hk
    exact ⟨by linarith [ht.1, ht'.2], by linarith [ht.1, ht'.2]⟩

/-- The points of a vertical band over a curve of period `1`, with a height function of period
`1` and half-width `r > 0`, are those with parameter in `[0, 1]`. -/
theorem bandSet_verticalBand_eq_image {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hγ : Function.Periodic γ 1) (hη : Function.Periodic η 1) :
    bandSet (fun _ : Fin 1 => verticalBand γ η r) = verticalBand γ η r '' bandRect := by
  rw [bandSet_verticalBand_fin_one, image_verticalBand_bandRect _ _ hr, abs_of_pos hr]
  ext p
  constructor
  · rintro ⟨t, e, hp⟩
    have h1 : γ (Int.fract t) = γ t := by
      have h := hγ.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h
      exact h
    have h2 : η (Int.fract t) = η t := by
      have h := hη.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at h
      exact h
    exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by rw [h1, e],
      by rw [h2]; exact hp⟩
  · rintro ⟨t, -, e, hp⟩
    exact ⟨t, e, hp⟩

/-- The vertical band of height `0` and half-width `1` over a curve sweeps out the product of the
curve with the segment `[-1, 1]`. -/
theorem bandSet_verticalBand_zero_one (γ : ℝ → F) :
    bandSet (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) = range γ ×ˢ Icc (-1 : ℝ) 1 := by
  rw [bandSet_verticalBand_fin_one]
  ext p
  simp only [mem_ofPred_eq, sub_zero, abs_one, mem_prod, mem_range, mem_Icc, abs_le]
  constructor
  · rintro ⟨t, e, h⟩
    exact ⟨⟨t, e.symm⟩, h⟩
  · rintro ⟨⟨t, e⟩, h⟩
    exact ⟨t, e.symm, h⟩

end Periodic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- **The vertical bands over a simple closed curve are isotopic.**  Let the vertical band over
a curve `γ`, with height function `η` and half-width `r > 0`, be a family of one band, the curve
being run through once: two parameters with the same point differ by an integer.  Then the band
of height `0` and half-width `1` over `γ` is a family of one band, and a stated tangle whose
points are those of the first band is isotopic to the link tangle of the second. -/
theorem StatedTangle.isotopic_linkTangle_of_verticalBand {T : StatedTangle I X L} {γ : ℝ → S}
    {η : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ η r))
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hT : T.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ η r)) :
    ∃ hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1),
      T.IsotopicB (linkTangle X L hb') := by
  have hγ := VerticalBandFamily.contMDiff_curve hb
  have hη := VerticalBandFamily.contDiff_height hb
  have hγp := VerticalBandFamily.periodic_curve hb
  have hηp := VerticalBandFamily.periodic_height hb
  have himm := VerticalBandFamily.mfderiv_curve_ne_zero hb
  have hint := VerticalBandFamily.isInteriorPoint_curve hb
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand γ (fun t => (1 - u) * η t) ((1 - u) * r + u)) := by
    intro u hu
    have hpos : 0 < (1 - u) * r + u := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hr
      · have : 0 ≤ (1 - u) * r := mul_nonneg (by linarith [hu.2]) hr.le
        linarith
    exact isBandFamily_verticalBand_fin_one hpos hγ (contDiff_const.mul hη) hγp
      (fun t => by simp only [hηp t]) himm (fun t t' e => Or.inl (hinj t t' e)) hint
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e1 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (1 : ℝ)) * η t)
      ((1 - (1 : ℝ)) * r + 1)) = fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1 := by
    simp only [sub_self, zero_mul, zero_add]
  have e0 : (fun _ : Fin 1 => verticalBand γ (fun t => (1 - (0 : ℝ)) * η t)
      ((1 - (0 : ℝ)) * r + 0)) = fun _ : Fin 1 => verticalBand γ η r := by
    simp only [sub_zero, one_mul, add_zero]
  have hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) := by
    have := hfam 1 h1
    rwa [e1] at this
  refine ⟨hb', 1, 0, fun u _ => verticalBand γ (fun t => (1 - u) * η t) ((1 - u) * r + u),
    fun _ j => j.elim0, fun j => j.elim0, ⟨fun _ => ?_, fun j => j.elim0⟩,
    fun u hu => isTangleParam_of_isBandFamily (hfam u hu) _, ?_, ?_⟩
  · have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ p.2.1) :=
      hγ.comp (contDiff_fst.comp contDiff_snd).contMDiff
    have hsnd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1) * η p.2.1 + ((1 - p.1) * r + p.1) * p.2.2) := by
      have hη' : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => η p.2.1) :=
        hη.comp (contDiff_fst.comp contDiff_snd)
      fun_prop
    exact hfst.prodMk hsnd.contMDiff
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change T.1.1 = bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right, hT]
      exact congrArg bandSet e0.symm
    · change T.1.2 l = bandEnds _ _ l
      rw [bandEnds_fin_zero]
      refine T.ends_eq_empty_of_isInteriorPoint (fun p hp => ?_) l
      rw [hT] at hp
      obtain ⟨i, s, t, ht, rfl⟩ := hp
      exact hb.2.2.2.2 i s t ht
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change bandSet _ = bandSystemSet _ _
      rw [bandSystemSet_fin_zero_right]
      exact congrArg bandSet e1.symm
    · change (∅ : Set (S × ℝ)) = bandEnds _ _ l
      rw [bandEnds_fin_zero]

end Skein
