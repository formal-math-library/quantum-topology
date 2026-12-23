/-
Vertical tangles in a thickened surface: knots over closed curves, explicit arcs.
-/
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.CircleBand
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vertical knots and vertical arcs as stated tangles

A family of closed bands in the interior of a thickened surface `S × ℝ` is a boundary tangle
without ends.  This file treats the case of a single vertical band
`Skein.verticalBand γ h r : (t, s) ↦ (γ t, h t + r * s)` over a closed curve `γ` of `S`, and
describes by equations the points and the ends of the vertical arcs of
`Canon/Lemmas/Skein/ArcTangle.lean`.

## Main results

* `Skein.isTangleParam_of_isBandFamily`, `Skein.linkTangle`: closed bands alone parametrise a
  boundary tangle; the stated tangle without ends that they sweep out.
* `Skein.StatedTangle.ends_eq_empty_of_isInteriorPoint`: a stated tangle whose points are all
  interior points has no ends.
* `Skein.bandSet_verticalBand_fin_one`: the set swept out by one vertical band.
* `Skein.VerticalBandFamily.periodic_curve`, `contMDiff_curve`, `mfderiv_curve_ne_zero`,
  `isInteriorPoint_curve`, `exists_int_of_curve_eq`, `exists_int_of_period`: if one vertical band
  is a band family, then its curve is a smooth immersed closed curve of period `1` in the interior
  of `S`, the heights separate its double points, and the curve has no period other than the
  integers.
* `Skein.isBandFamily_verticalBand_fin_one`: the converse.
* `Skein.FigureEight.isBandFamily_band`: the figure-eight curve `t ↦ (sin 2πt, sin 4πt)` of the
  plane, lifted by the heights `cos 2πt`, which separate the two strands through its double
  point.
* `Skein.mem_bandEnds_verticalBand`: the ends of a vertical arc.
* `Skein.sumStripTangle`: two arcs across the two strips of a disjoint union of two strips, with
  `Skein.mem_sumStripTangle_bands_inl` and its companions, which read its parts over each strip.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Sets

variable {M : Type*}

/-- The empty family of rectangles sweeps out the empty set. -/
theorem arcBandSet_fin_zero (a : Fin 0 → ℝ × ℝ → M) : arcBandSet a = ∅ := by
  simp [arcBandSet]

/-- With no rectangle, the set of points of the bands is the set swept out by the closed
bands. -/
theorem bandSystemSet_fin_zero_right {n : ℕ} (c : Fin n → ℝ × ℝ → M) (a : Fin 0 → ℝ × ℝ → M) :
    bandSystemSet c a = bandSet c := by
  rw [bandSystemSet, arcBandSet_fin_zero, union_empty]

/-- With no rectangle there are no ends. -/
theorem bandEnds_fin_zero {L : Type*} (a : Fin 0 → ℝ × ℝ → M) (σ : Fin 0 → Bool → L) (l : L) :
    bandEnds a σ l = ∅ := by
  ext p
  simp only [bandEnds, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨j, -⟩
  exact j.elim0

/-- The set swept out by a single vertical band over a curve `γ`, with height function `h` and
half-width `r`: the points over `γ t` whose height is within `|r|` of `h t`. -/
theorem bandSet_verticalBand_fin_one (γ : ℝ → M) (h : ℝ → ℝ) (r : ℝ) :
    bandSet (fun _ : Fin 1 => verticalBand γ h r) =
      {p | ∃ t, p.1 = γ t ∧ |p.2 - h t| ≤ |r|} := by
  ext p
  constructor
  · rintro ⟨-, t, s, hs, rfl⟩
    refine ⟨t, rfl, ?_⟩
    simp only [verticalBand_apply, add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg r) hs
  · rintro ⟨t, h1, h2⟩
    by_cases hr : r = 0
    · subst hr
      have h3 : p.2 = h t := by
        rw [abs_zero] at h2
        exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)))
      exact ⟨0, t, 0, by simp, Prod.ext h1.symm (by simp [h3])⟩
    · refine ⟨0, t, (p.2 - h t) / r, ?_, Prod.ext h1.symm ?_⟩
      · rw [abs_div]
        exact div_le_one_of_le₀ h2 (abs_nonneg r)
      · simp only [verticalBand_apply]
        field_simp
        ring

end Sets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- **Closed bands alone are a boundary tangle.**  A family of closed bands in the interior of
`S × ℝ`, with no rectangle, parametrises a boundary tangle, whatever the end locus. -/
theorem isTangleParam_of_isBandFamily {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) (a : Fin 0 → ℝ × ℝ → S × ℝ) :
    IsTangleParam I X c a := by
  refine ⟨⟨hc, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_⟩,
    fun j => j.elim0, fun j => j.elim0, ?_⟩
  · rw [arcBandSet_fin_zero]
    exact disjoint_empty _
  · intro p hp q _ hpb
    rw [bandSystemSet_fin_zero_right] at hp
    obtain ⟨i, s, t, ht, rfl⟩ := hp
    exact absurd hpb
      (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.2.2.2.2 i s t ht))

variable (X L) in
/-- The stated tangle without ends swept out by a family of closed bands: a framed link, seen as
a stated boundary tangle. -/
def linkTangle {n : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    StatedTangle I X L :=
  ⟨(bandSet c, fun _ => ∅), n, 0, c, fun j => j.elim0, fun j => j.elim0,
    isTangleParam_of_isBandFamily hc _, (bandSystemSet_fin_zero_right _ _).symm,
    funext fun l => (bandEnds_fin_zero _ _ l).symm⟩

/-- A stated tangle whose points are all interior points of the thickened surface has no
ends. -/
theorem StatedTangle.ends_eq_empty_of_isInteriorPoint (T : StatedTangle I X L)
    (hT : ∀ p ∈ T.1.1, (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p) (l : L) : T.1.2 l = ∅ := by
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T.2
  rw [he]
  ext p
  simp only [mem_empty_iff_false, iff_false]
  have key : ∀ j : Fin m, ∀ u ∈ bandRect, u.1 = 0 ∨ u.1 = 1 → False := by
    intro j u hu h01
    have hmem : a j u ∈ T.1.1 := by
      rw [hB]
      exact Or.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩)
    exact ((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hT _ hmem)
      ((hca.1.2.2.2.2.1 j u hu).2 h01)
  rintro ⟨j, s, hs, ⟨-, -⟩ | ⟨-, -⟩⟩
  · exact key j (0, s) ⟨by simp, hs⟩ (Or.inl rfl)
  · exact key j (1, s) ⟨by simp, hs⟩ (Or.inr rfl)

/-! ### A single vertical band that is a band family -/

namespace VerticalBandFamily

variable {γ : ℝ → S} {h : ℝ → ℝ} {r : ℝ}

/-- The half-width of a vertical band that is a band family is not zero. -/
theorem ne_zero (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) :
    r ≠ 0 := by
  rintro rfl
  have := (hb.2.2.2.1 0 0 0 1 0 (-1) (by simp) (by simp) (by simp [verticalBand])).2.1
  norm_num at this

/-- The curve of a vertical band that is a band family has period `1`. -/
theorem periodic_curve
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) :
    Function.Periodic γ 1 :=
  fun t => congrArg Prod.fst (hb.2.1 0 t 0)

/-- The height function of a vertical band that is a band family has period `1`. -/
theorem periodic_height
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) :
    Function.Periodic h 1 := by
  intro t
  simpa [verticalBand] using congrArg Prod.snd (hb.2.1 0 t 0)

/-- The curve of a vertical band that is a band family is smooth. -/
theorem contMDiff_curve
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact contMDiff_fst.comp ((hb.1 0).comp h1)

/-- The height function of a vertical band that is a band family is smooth. -/
theorem contDiff_height
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) :
    ContDiff ℝ ∞ h := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => h t + r * 0) :=
    contMDiff_snd.comp ((hb.1 0).comp h1)
  have h3 : (fun t : ℝ => h t + r * 0) = h := by
    funext t
    simp
  rw [h3] at h2
  exact contMDiff_iff_contDiff.1 h2

/-- The curve of a vertical band that is a band family is an immersion. -/
theorem mfderiv_curve_ne_zero
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0 := by
  intro h0
  have hr := ne_zero hb
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t, (0 : ℝ)).1 :=
    (contMDiff_curve hb).mdifferentiableAt (by simp)
  have hh : DifferentiableAt ℝ h (t, (0 : ℝ)).1 :=
    (contDiff_height hb).differentiable (by simp) t
  have h0' : mfderiv 𝓘(ℝ, ℝ) I γ (t, (0 : ℝ)).1 = 0 := h0
  have hinj := hb.2.2.1 0 t 0 (by simp)
  rw [mfderiv_verticalBand r hγ hh, h0'] at hinj
  have hinj' : Function.Injective
      ((((0 : ℝ →L[ℝ] E).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        (deriv h t • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ)) :
        ℝ × ℝ → E × ℝ) := hinj
  have e : ((r, -deriv h t) : ℝ × ℝ) = 0 := by
    apply hinj'
    refine Prod.ext ?_ ?_
    · simp
    · simp
      ring
  exact hr (congrArg Prod.fst e)

/-- The curve of a vertical band that is a band family lies in the interior of the surface. -/
theorem isInteriorPoint_curve
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) (t : ℝ) :
    I.IsInteriorPoint (γ t) :=
  isInteriorPoint_prod_real_iff.1 (hb.2.2.2.2 0 t 0 (by simp))

/-- The heights of a vertical band that is a band family separate the double points of its
curve: two parameters with the same point of the curve and heights no further apart than the
width of the band differ by an integer. -/
theorem exists_int_of_curve_eq
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) {t t' : ℝ}
    (e : γ t = γ t') (hd : |h t - h t'| ≤ 2 * |r|) : ∃ k : ℤ, t' = t + k := by
  have hr := ne_zero hb
  have hd1 : |(h t' - h t) / (2 * r)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_two, abs_sub_comm]
    exact div_le_one_of_le₀ hd (by positivity)
  have key := hb.2.2.2.1 0 0 t ((h t' - h t) / (2 * r)) t' (-((h t' - h t) / (2 * r))) hd1
    (by rwa [abs_neg]) ?_
  · exact key.2.2
  · refine Prod.ext e ?_
    simp only [verticalBand_apply]
    field_simp
    ring

/-- The curve of a vertical band that is a band family is run through once: it has no period
other than the integers. -/
theorem exists_int_of_period
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r)) {c : ℝ}
    (hc : ∀ t, γ (t + c) = γ t) : ∃ k : ℤ, c = k := by
  have hcont : Continuous h := (contDiff_height hb).continuous
  have hper := periodic_height hb
  obtain ⟨t₁, -, h₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hcont.continuousOn
  obtain ⟨t₂, -, h₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
    hcont.continuousOn
  have hmax : ∀ t, h t ≤ h t₁ := by
    intro t
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [e]
    exact h₁ (Ico_subset_Icc_self hy)
  have hmin : ∀ t, h t₂ ≤ h t := by
    intro t
    obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos t
    rw [e]
    exact h₂ (Ico_subset_Icc_self hy)
  have hg : Continuous fun t => h (t + c) - h t := by fun_prop
  obtain ⟨t₀, ht₀⟩ : (0 : ℝ) ∈ range fun t => h (t + c) - h t :=
    mem_range_of_exists_le_of_exists_ge hg ⟨t₁, sub_nonpos.2 (hmax _)⟩
      ⟨t₂, sub_nonneg.2 (hmin _)⟩
  have ht₀' : h t₀ - h (t₀ + c) = 0 := by
    have : h (t₀ + c) - h t₀ = 0 := ht₀
    linarith
  obtain ⟨k, hk⟩ := exists_int_of_curve_eq hb (hc t₀).symm
    (by rw [ht₀', abs_zero]; positivity)
  exact ⟨k, by linarith⟩

end VerticalBandFamily

/-- **A vertical band over an immersed closed curve is a band family.**  Let `γ` be a smooth
immersed curve of period `1` in the interior of `S`, let `h` be a smooth height function of
period `1` and let `r > 0`, such that two parameters with the same point of the curve either
differ by an integer or have heights further apart than `2 * r`.  Then the vertical band
`Skein.verticalBand γ h r` is a family of one band. -/
theorem isBandFamily_verticalBand_fin_one {γ : ℝ → S} {h : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hh : ContDiff ℝ ∞ h) (hγp : Function.Periodic γ 1)
    (hhp : Function.Periodic h 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hsep : ∀ t t', γ t = γ t' → (∃ k : ℤ, t' = t + k) ∨ 2 * r < |h t - h t'|)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ h r) :=
  isBandFamily_verticalBand (γ := fun _ => γ) (h := fun _ => h) (r := fun _ => r) (fun _ => hr)
    (fun _ => hγ) (fun _ => hh) (fun _ => hγp) (fun _ => hhp) (fun _ => himm)
    (fun i j t t' e => (hsep t t' e).imp (fun hk => ⟨Subsingleton.elim i j, hk⟩)
      (fun hlt => by linarith)) (fun _ => hint)

/-! ### The figure-eight curve -/

namespace FigureEight

/-- The figure-eight curve `t ↦ (sin 2πt, sin 4πt)` of the plane: a smooth immersed closed curve
of period `1` with a single double point, the origin, passed at the parameters `0` and
`1 / 2`. -/
noncomputable def curve (t : ℝ) : ℝ × ℝ :=
  (Real.sin (2 * Real.pi * t), Real.sin (4 * Real.pi * t))

/-- The height function `t ↦ cos 2πt`, which lifts the two strands of the figure-eight curve
through its double point to the heights `1` and `-1`. -/
noncomputable def height (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * t)

/-- The figure-eight curve is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  unfold curve
  fun_prop

/-- The height function is smooth. -/
theorem contDiff_height : ContDiff ℝ ∞ height := by
  unfold height
  fun_prop

/-- The figure-eight curve has period `1`. -/
theorem periodic_curve : Function.Periodic curve 1 := by
  intro t
  unfold curve
  have e1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  have e2 : 4 * Real.pi * (t + 1) = 4 * Real.pi * t + 2 * Real.pi + 2 * Real.pi := by ring
  rw [e1, e2, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi]

/-- The height function has period `1`. -/
theorem periodic_height : Function.Periodic height 1 := by
  intro t
  unfold height
  have e1 : 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := by ring
  rw [e1, Real.cos_add_two_pi]

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_curve (t : ℝ) :
    HasDerivAt curve (Real.cos (2 * Real.pi * t) * (2 * Real.pi),
      Real.cos (4 * Real.pi * t) * (4 * Real.pi)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    have := (hasDerivAt_id t).const_mul (2 * Real.pi)
    rw [mul_one] at this
    exact (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t this
  have h2 : HasDerivAt (fun s : ℝ => Real.sin (4 * Real.pi * s))
      (Real.cos (4 * Real.pi * t) * (4 * Real.pi)) t := by
    have := (hasDerivAt_id t).const_mul (4 * Real.pi)
    rw [mul_one] at this
    exact (Real.hasDerivAt_sin (4 * Real.pi * t)).comp t this
  exact h1.prodMk h2

/-- The figure-eight curve is an immersion. -/
theorem mfderiv_curve_ne_zero (t : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) curve t ≠ 0 := by
  rw [mfderiv_eq_fderiv]
  intro h0
  have h1 : deriv curve t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, h0]
    rfl
  rw [(hasDerivAt_curve t).deriv] at h1
  have hpi := Real.pi_pos
  have e1 : Real.cos (2 * Real.pi * t) = 0 := by
    have := congrArg Prod.fst h1
    simpa [hpi.ne'] using this
  have e2 : Real.cos (4 * Real.pi * t) = 0 := by
    have := congrArg Prod.snd h1
    simpa [hpi.ne'] using this
  have e3 : 4 * Real.pi * t = 2 * (2 * Real.pi * t) := by ring
  rw [e3, Real.cos_two_mul, e1] at e2
  norm_num at e2

/-- Two parameters with the same point of the figure-eight curve differ by an integer, or they
are the two parameters of the double point, where the heights are `1` and `-1`. -/
theorem curve_eq_imp {t t' : ℝ} (e : curve t = curve t') :
    (∃ k : ℤ, t' = t + k) ∨ 2 * (1 / 2 : ℝ) < |height t - height t'| := by
  have e1 : Real.sin (2 * Real.pi * t) = Real.sin (2 * Real.pi * t') := congrArg Prod.fst e
  have e2 : Real.sin (4 * Real.pi * t) = Real.sin (4 * Real.pi * t') := congrArg Prod.snd e
  have e3 : ∀ s : ℝ, 4 * Real.pi * s = 2 * (2 * Real.pi * s) := fun s => by ring
  rw [e3 t, e3 t', Real.sin_two_mul, Real.sin_two_mul, ← e1] at e2
  by_cases hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * t')
  · left
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc e1)
    refine ⟨-k, ?_⟩
    have hpi := Real.pi_pos
    have h0 : 2 * Real.pi * (t - t' - k) = 0 := by linarith
    have h1 := (mul_eq_zero.1 h0).resolve_left (by positivity)
    push_cast
    linarith
  · right
    have hs : Real.sin (2 * Real.pi * t) = 0 := by
      by_contra hs
      exact hc (mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) e2)
    have c1 : Real.cos (2 * Real.pi * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hs] at this
      linarith [this]
    have c2 : Real.cos (2 * Real.pi * t') ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * t')
      rw [← e1, hs] at this
      linarith [this]
    have hsum : Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * t') = 0 := by
      have h0 : (Real.cos (2 * Real.pi * t) - Real.cos (2 * Real.pi * t')) *
          (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * t')) = 0 := by
        linear_combination c1 - c2
      exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hc)
    have hdiff : height t - height t' = 2 * Real.cos (2 * Real.pi * t) := by
      unfold height
      linarith
    have habs : |Real.cos (2 * Real.pi * t)| = 1 := by
      rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, c1]
      norm_num
    rw [hdiff, abs_mul, abs_two, habs]
    norm_num

/-- **The lifted figure-eight is a band.**  The vertical band of half-width `1 / 2` over the
figure-eight curve, with the heights `cos 2πt`, is a family of one band in the thickened plane:
an embedded annulus whose projection has a double point. -/
theorem isBandFamily_band :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand curve height (1 / 2)) :=
  isBandFamily_verticalBand_fin_one (by norm_num) (contMDiff_iff_contDiff.2 contDiff_curve)
    contDiff_height periodic_curve periodic_height mfderiv_curve_ne_zero
    (fun _ _ e => curve_eq_imp e) (fun _ => BoundarylessManifold.isInteriorPoint)

/-- The figure-eight curve passes through the origin at the parameters `0` and `1 / 2`. -/
theorem curve_zero_eq_curve_half : curve 0 = curve (1 / 2) := by
  unfold curve
  have e1 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  have e2 : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
  rw [e1, e2]
  simp

end FigureEight

/-! ### Vertical arcs by equations -/

section Arcs

variable {F L : Type*}

/-- The ends with label `l` of the vertical band over a curve `γ`, with height function `η` and
half-width `r > 0`, whose end `t = 0` has the label `ε₁` and whose end `t = 1` has the label
`ε₂`: the vertical segment of half-length `r` around `(γ 0, η 0)` if `ε₁ = l`, and the one around
`(γ 1, η 1)` if `ε₂ = l`. -/
theorem mem_bandEnds_verticalBand (γ : ℝ → F) (η : ℝ → ℝ) {r : ℝ} (hr : 0 < r) (ε₁ ε₂ l : L)
    (p : F × ℝ) :
    p ∈ bandEnds (fun _ : Fin 1 => verticalBand γ η r) (fun _ b => bif b then ε₂ else ε₁) l ↔
      (ε₁ = l ∧ p.1 = γ 0 ∧ |p.2 - η 0| ≤ r) ∨ (ε₂ = l ∧ p.1 = γ 1 ∧ |p.2 - η 1| ≤ r) := by
  have key : ∀ x : ℝ, (∃ s ∈ Icc (-1 : ℝ) 1, verticalBand γ η r (x, s) = p) ↔
      p.1 = γ x ∧ |p.2 - η x| ≤ r := by
    intro x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, ?_⟩
      simp only [verticalBand_apply, add_sub_cancel_left, abs_mul, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (abs_le.2 hs)
    · rintro ⟨e, hq⟩
      rw [abs_le] at hq
      refine ⟨(p.2 - η x) / r, ⟨?_, ?_⟩, Prod.ext e.symm ?_⟩
      · rw [le_div_iff₀ hr]
        linarith [hq.1]
      · rw [div_le_iff₀ hr]
        linarith [hq.2]
      · simp only [verticalBand_apply]
        field_simp
        ring
  rw [mem_bandEnds_fin_one]
  simp only [Bool.cond_false, Bool.cond_true]
  constructor
  · rintro ⟨s, hs, ⟨hl, e⟩ | ⟨hl, e⟩⟩
    · exact Or.inl ⟨hl, (key 0).1 ⟨s, hs, e⟩⟩
    · exact Or.inr ⟨hl, (key 1).1 ⟨s, hs, e⟩⟩
  · rintro (⟨hl, h⟩ | ⟨hl, h⟩)
    · obtain ⟨s, hs, e⟩ := (key 0).2 h
      exact ⟨s, hs, Or.inl ⟨hl, e⟩⟩
    · obtain ⟨s, hs, e⟩ := (key 1).2 h
      exact ⟨s, hs, Or.inr ⟨hl, e⟩⟩

end Arcs

/-- A point of the half-plane is the point of parameter `t ∈ [0, 1]` of the curve `Skein.arch g`
exactly when its two coordinates are `t (1 - t)` and `g t`. -/
theorem eq_arch_iff (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : EuclideanHalfSpace 2) :
    x = arch g t ↔ x.val 0 = t * (1 - t) ∧ x.val 1 = g t := by
  have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
  constructor
  · rintro rfl
    exact ⟨by rw [arch_val_zero, max_eq_left h0], arch_val_one g t⟩
  · rintro ⟨e0, e1⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [arch, max_eq_left h0] using e0
    · simpa [arch] using e1

section Explicit

variable {L' : Type*}

/-- The points of the U-turn tangle: those over the arc `t ↦ (t (1 - t), t)`, within `1 / 2` of
the height `h₀ + (h₁ - h₀) t`. -/
theorem uTurnTangle_bands {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ : L') :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
      q.1.val 1 = t ∧ |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2} := by
  rw [uTurnTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext q
  constructor
  · rintro ⟨t, ht, e, hq⟩
    obtain ⟨e0, e1⟩ := (eq_arch_iff id ht _).1 e
    exact ⟨t, ht, e0, e1, hq⟩
  · rintro ⟨t, ht, e0, e1, hq⟩
    exact ⟨t, ht, (eq_arch_iff id ht _).2 ⟨e0, e1⟩, hq⟩

/-- The ends with label `l` of the U-turn tangle: the vertical segment of half-length `1 / 2`
around height `h₀` over the boundary point `(0, 0)` if `ε₀ = l`, and the one around height `h₁`
over the boundary point `(0, 1)` if `ε₁ = l`. -/
theorem uTurnTangle_ends {h₀ h₁ : ℝ} (hh : 1 < |h₀ - h₁|) (ε₀ ε₁ l : L') :
    (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l = {q | q.1.val 0 = 0 ∧
      ((ε₀ = l ∧ q.1.val 1 = 0 ∧ |q.2 - h₀| ≤ 1 / 2) ∨
        (ε₁ = l ∧ q.1.val 1 = 1 ∧ |q.2 - h₁| ≤ 1 / 2))} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext q
  have key := mem_bandEnds_verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t)
    (by norm_num : (0 : ℝ) < 1 / 2) ε₀ ε₁ l q
  simp only [eq_arch_iff id h0, eq_arch_iff id h1, id, mul_zero, add_zero, mul_one, sub_self,
    sub_zero, add_sub_cancel] at key
  have hmem : q ∈ (uTurnTangle h₀ h₁ hh ε₀ ε₁).1.2 l ↔
      q ∈ bandEnds (fun _ : Fin 1 => verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2))
        (fun _ b => bif b then ε₁ else ε₀) l := Iff.rfl
  rw [hmem, key, mem_ofPred_eq]
  tauto

/-- A stated tangle of the thickened half-plane with the points and the ends of the U-turn is the
U-turn tangle. -/
theorem eq_uTurnTangle
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L'} {h₀ h₁ : ℝ}
    (hh : 1 < |h₀ - h₁|) {ε₀ ε₁ : L'}
    (hT : T.1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧ q.1.val 1 = t ∧
      |q.2 - (h₀ + (h₁ - h₀) * t)| ≤ 1 / 2})
    (hε : ∀ l, T.1.2 l = {q | q.1.val 0 = 0 ∧ ((ε₀ = l ∧ q.1.val 1 = 0 ∧ |q.2 - h₀| ≤ 1 / 2) ∨
      (ε₁ = l ∧ q.1.val 1 = 1 ∧ |q.2 - h₁| ≤ 1 / 2))}) :
    T = uTurnTangle h₀ h₁ hh ε₀ ε₁ :=
  Subtype.ext (Prod.ext (hT.trans (uTurnTangle_bands hh ε₀ ε₁).symm)
    (funext fun l => (hε l).trans (uTurnTangle_ends hh ε₀ ε₁ l).symm))

/-- The points of the teardrop tangle: those over the closed curve
`t ↦ (t (1 - t), t (1 - t) (1 - 2 t))`, within `1 / 4` of the height `t`. -/
theorem teardropTangle_bands (ε₀ ε₁ : L') :
    (teardropTangle ε₀ ε₁).1.1 = {q | ∃ t ∈ Icc (0 : ℝ) 1, q.1.val 0 = t * (1 - t) ∧
      q.1.val 1 = t * (1 - t) * (1 - 2 * t) ∧ |q.2 - t| ≤ 1 / 4} := by
  rw [teardropTangle, arcTangle_bands, image_verticalBand_bandRect _ _ (by norm_num)]
  ext q
  constructor
  · rintro ⟨t, ht, e, hq⟩
    obtain ⟨e0, e1⟩ := (eq_arch_iff teardropCoord ht _).1 e
    exact ⟨t, ht, e0, e1, by simpa using hq⟩
  · rintro ⟨t, ht, e0, e1, hq⟩
    exact ⟨t, ht, (eq_arch_iff teardropCoord ht _).2 ⟨e0, e1⟩, by simpa using hq⟩

/-- A stated tangle of the thickened strip with the points and the ends of the arc across the
strip is the strip tangle: its points lie over the segment `[0, 1] × {0}`, within `r` of the
height `h₀ + (h₁ - h₀) x`, and its two ends lie over the boundary points `(0, 0)` and `(1, 0)`. -/
theorem eq_stripTangle
    {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L'} {h₀ h₁ r : ℝ} (hr : 0 < r)
    {ε₀ ε₁ : L'}
    (hT : T.1.1 = {q | q.1.2 = 0 ∧ |q.2 - (h₀ + (h₁ - h₀) * (q.1.1 : ℝ))| ≤ r})
    (hε : ∀ l, T.1.2 l = {q | q.1.2 = 0 ∧ ((ε₀ = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - h₀| ≤ r) ∨
      (ε₁ = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - h₁| ≤ r))}) :
    T = stripTangle h₀ h₁ r hr ε₀ ε₁ := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun l => ?_)
  · rw [hT]
    ext q
    exact (mem_stripTangle_bands hr ε₀ ε₁ q).symm
  · rw [hε l]
    ext q
    exact (mem_stripTangle_ends hr ε₀ ε₁ l q).symm

/-- The straight path across the strip starts at the point `(0, 0)`. -/
theorem stripPath_zero : stripPath 0 = (0, 0) :=
  Prod.ext (Subtype.ext (by simp [stripPath])) rfl

/-- The straight path across the strip ends at the point `(1, 0)`. -/
theorem stripPath_one : stripPath 1 = (1, 0) :=
  Prod.ext (Subtype.ext (by simp [stripPath])) rfl

end Explicit

/-! ### Two arcs across two strips -/

/-- Two points of a set `X` on which a continuous function `f` takes integer values, and which lie
in the same connected component of `X`, have the same value of `f`. -/
theorem eq_of_connectedComponentIn_eq {α : Type*} [TopologicalSpace α] {X : Set α} {f : α → ℝ}
    (hf : ContinuousOn f X) (hX : ∀ x ∈ X, ∃ n : ℤ, f x = n) {x y : α} (hx : x ∈ X) (hy : y ∈ X)
    (h : connectedComponentIn X x = connectedComponentIn X y) : f x = f y := by
  have hmem : y ∈ connectedComponentIn X x := by
    rw [h]
    exact mem_connectedComponentIn hy
  have himg := (isPreconnected_connectedComponentIn (F := X) (x := x)).image f
    (hf.mono (connectedComponentIn_subset X x))
  have key : ∀ u v : α, u ∈ connectedComponentIn X x → v ∈ connectedComponentIn X x →
      ¬ f u < f v := by
    intro u v hu hv hlt
    obtain ⟨n, hn⟩ := hX u (connectedComponentIn_subset X x hu)
    obtain ⟨m, hm⟩ := hX v (connectedComponentIn_subset X x hv)
    have hnm : n < m := by
      rw [hn, hm] at hlt
      exact_mod_cast hlt
    have hsub := himg.Icc_subset ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have hmid : (n : ℝ) + 1 / 2 ∈ Icc (f u) (f v) := by
      rw [hn, hm]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      constructor <;> linarith
    obtain ⟨w, hw, e⟩ := hsub hmid
    obtain ⟨k, hk⟩ := hX w (connectedComponentIn_subset X x hw)
    rw [hk] at e
    have h2 : (2 * k : ℤ) = 2 * n + 1 := by
      have : (2 * (k : ℝ)) = 2 * n + 1 := by linarith
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.1 (key y x hmem (mem_connectedComponentIn hx)))
    (not_lt.1 (key x y (mem_connectedComponentIn hx) hmem))

/-- The function on the disjoint union of two strips which is the first coordinate on the first
strip and the first coordinate plus `2` on the second: it takes the values `0`, `1`, `2`, `3` on
the four boundary lines. -/
def sumStripCoord : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → ℝ :=
  Sum.elim (fun z => (z.1 : ℝ)) (fun z => (z.1 : ℝ) + 2)

/-- The separating function of the two strips is smooth. -/
theorem contMDiff_sumStripCoord :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ sumStripCoord := by
  have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x + 2) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact h1.sumElim (h2.comp h1)

/-- The straight paths across the two strips: the path number `0` crosses the first strip and the
path number `1` crosses the second. -/
noncomputable def sumPath (j : Fin 2) (t : ℝ) : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) :=
  if j = 0 then Sum.inl (stripPath t) else Sum.inr (stripPath t)

/-- The heights of two arcs: linear from `a₀` to `a₁` for the arc number `0` and from `b₀` to `b₁`
for the arc number `1`. -/
def sumHeight (a₀ a₁ b₀ b₁ : ℝ) (j : Fin 2) (t : ℝ) : ℝ :=
  if j = 0 then a₀ + (a₁ - a₀) * t else b₀ + (b₁ - b₀) * t

/-- The value of the separating function along the two paths. -/
theorem sumStripCoord_sumPath (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sumStripCoord (sumPath j t) = t + 2 * (j : ℕ) := by
  fin_cases j
  · simp [sumPath, sumStripCoord, stripPath_fst_coe ht]
  · simp [sumPath, sumStripCoord, stripPath_fst_coe ht]

/-- The two paths are smooth on `[0, 1]`. -/
theorem contMDiffOn_sumPath (j : Fin 2) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (sumPath j) (Icc 0 1) := by
  fin_cases j
  · exact ContMDiff.inl.comp_contMDiffOn contMDiffOn_stripPath
  · exact ContMDiff.inr.comp_contMDiffOn contMDiffOn_stripPath

/-- The two paths have nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_sumPath_ne_zero (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (sumPath j) (Icc 0 1) t ≠ 0 := by
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1)
    ((contMDiff_sumStripCoord.mdifferentiable (by simp)) _)
    (((contMDiffOn_sumPath j).mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  have h1 : HasDerivWithinAt (fun s : ℝ => s + 2 * ((j : ℕ) : ℝ)) 1 (Icc 0 1) t :=
    (hasDerivWithinAt_id t _).add_const _
  exact h1.congr (fun s hs => sumStripCoord_sumPath j hs) (sumStripCoord_sumPath j ht)

/-- Two points of the two paths with parameters in `[0, 1]` agree only if they are the same point
of the same path. -/
theorem sumPath_eq_imp {j j' : Fin 2} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (e : sumStripCoord (sumPath j t) = sumStripCoord (sumPath j' t')) :
    j = j' ∧ t = t' := by
  rw [sumStripCoord_sumPath j ht, sumStripCoord_sumPath j' ht'] at e
  fin_cases j <;> fin_cases j' <;> simp at e ⊢ <;> linarith [ht.1, ht.2, ht'.1, ht'.2]

/-- The two paths meet the boundary exactly at their end points. -/
theorem sumPath_mem_boundary_iff (j : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sumPath j t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ↔
      t = 0 ∨ t = 1 := by
  rw [ModelWithCorners.boundary_disjointUnion, ← stripPath_mem_boundary_iff ht]
  fin_cases j
  · simp [sumPath, Sum.inl_injective.mem_set_image]
  · simp [sumPath, Sum.inr_injective.mem_set_image]

/-- The separating function takes integer values on the boundary of the two strips. -/
theorem exists_int_sumStripCoord {x : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) :
    ∃ n : ℤ, sumStripCoord x = n := by
  rw [ModelWithCorners.boundary_disjointUnion] at hx
  rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · rcases (mem_boundary_strip_iff z).1 hz with h | h
    · exact ⟨0, by simp [sumStripCoord, h]⟩
    · exact ⟨1, by simp [sumStripCoord, h]⟩
  · rcases (mem_boundary_strip_iff z).1 hz with h | h
    · exact ⟨2, by simp [sumStripCoord, h]⟩
    · exact ⟨3, by simp [sumStripCoord, h]; norm_num⟩

/-- **Two arcs across two strips.**  The vertical bands over the straight paths across the two
strips of a disjoint union, with heights going linearly from `a₀` to `a₁` over the first strip and
from `b₀` to `b₁` over the second, and half-width `r > 0`, form a boundary tangle with ends
anywhere on the boundary: the four ends lie over four different boundary lines. -/
theorem isTangleParam_sumPath {a₀ a₁ b₀ b₁ r : ℝ} (hr : 0 < r)
    (c : Fin 0 → ℝ × ℝ → ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) c
      (fun j : Fin 2 => verticalBand (sumPath j) (sumHeight a₀ a₁ b₀ b₁ j) r) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact z0
    · exact z1
  refine isTangleParam_verticalArcs (γ := sumPath) (η := sumHeight a₀ a₁ b₀ b₁)
    (r := fun _ => r) (isBandFamily_fin_zero _ c) ?_ contMDiffOn_sumPath
    (fun j t ht => mfderivWithin_sumPath_ne_zero j ht) ?_ (fun _ => hr) ?_
    (fun j t ht => sumPath_mem_boundary_iff j ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro j
    fin_cases j
    · change ContDiffOn ℝ ∞ (fun t : ℝ => a₀ + (a₁ - a₀) * t) (Icc 0 1)
      fun_prop
    · change ContDiffOn ℝ ∞ (fun t : ℝ => b₀ + (b₁ - b₀) * t) (Icc 0 1)
      fun_prop
  · intro j j' t ht t' ht' e
    exact Or.inl (sumPath_eq_imp ht ht' (congrArg sumStripCoord e))
  · intro j
    exact ⟨(sumPath_mem_boundary_iff j z0).2 (Or.inl rfl),
      (sumPath_mem_boundary_iff j z1).2 (Or.inr rfl)⟩
  · intro j j' t ht t' ht' e
    refine Or.inl (sumPath_eq_imp (h01 t ht) (h01 t' ht') ?_)
    refine eq_of_connectedComponentIn_eq contMDiff_sumStripCoord.continuous.continuousOn
      (fun x hx => exists_int_sumStripCoord hx) ?_ ?_ e
    · exact (sumPath_mem_boundary_iff j (h01 t ht)).2 ht
    · exact (sumPath_mem_boundary_iff j' (h01 t' ht')).2 ht'

/-- The tangle of two arcs across the two strips of a disjoint union: over the first strip the
arc from height `a₀`, with label `ε₀`, to height `a₁`, with label `ε₁`; over the second strip the
arc from height `b₀`, with label `δ₀`, to height `b₁`, with label `δ₁`. -/
noncomputable def sumStripTangle {L : Type*} (a₀ a₁ b₀ b₁ r : ℝ) (hr : 0 < r) (ε₀ ε₁ δ₀ δ₁ : L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun j : Fin 2 => verticalBand (sumPath j) (sumHeight a₀ a₁ b₀ b₁ j) r),
    bandEnds (fun j : Fin 2 => verticalBand (sumPath j) (sumHeight a₀ a₁ b₀ b₁ j) r)
      (fun j b => if j = 0 then (bif b then ε₁ else ε₀) else (bif b then δ₁ else δ₀))),
    ⟨0, 2, fun i => i.elim0, _,
      fun j b => if j = 0 then (bif b then ε₁ else ε₀) else (bif b then δ₁ else δ₀),
      isTangleParam_sumPath hr _, rfl, rfl⟩⟩

section SumStripTangle

variable {L : Type*} {a₀ a₁ b₀ b₁ r : ℝ} (hr : 0 < r) (ε₀ ε₁ δ₀ δ₁ : L)

/-- The part over the first strip of the tangle of two arcs is the arc across the first strip. -/
theorem mem_sumStripTangle_bands_inl (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ) :
    (Sum.inl z, x) ∈ (sumStripTangle a₀ a₁ b₀ b₁ r hr ε₀ ε₁ δ₀ δ₁).1.1 ↔
      (z, x) ∈ (stripTangle a₀ a₁ r hr ε₀ ε₁).1.1 := by
  rw [stripTangle, arcTangle_bands]
  change (Sum.inl z, x) ∈ bandSystemSet _ _ ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  simp only [mem_iUnion, Fin.exists_fin_two, mem_image]
  constructor
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · refine ⟨u, hu, ?_⟩
      simp only [verticalBand, sumPath, sumHeight, if_true, Prod.mk.injEq] at e ⊢
      exact ⟨Sum.inl_injective e.1, e.2⟩
    · simp [verticalBand, sumPath] at e
  · rintro ⟨u, hu, e⟩
    left
    refine ⟨u, hu, ?_⟩
    simp only [verticalBand, sumPath, sumHeight, if_true, Prod.mk.injEq] at e ⊢
    exact ⟨congrArg Sum.inl e.1, e.2⟩

/-- The part over the second strip of the tangle of two arcs is the arc across the second
strip. -/
theorem mem_sumStripTangle_bands_inr (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ) :
    (Sum.inr z, x) ∈ (sumStripTangle a₀ a₁ b₀ b₁ r hr ε₀ ε₁ δ₀ δ₁).1.1 ↔
      (z, x) ∈ (stripTangle b₀ b₁ r hr δ₀ δ₁).1.1 := by
  rw [stripTangle, arcTangle_bands]
  change (Sum.inr z, x) ∈ bandSystemSet _ _ ↔ _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]
  simp only [mem_iUnion, Fin.exists_fin_two, mem_image]
  constructor
  · rintro (⟨u, hu, e⟩ | ⟨u, hu, e⟩)
    · simp [verticalBand, sumPath] at e
    · refine ⟨u, hu, ?_⟩
      simp only [verticalBand, sumPath, sumHeight, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        if_false, Prod.mk.injEq] at e ⊢
      exact ⟨Sum.inr_injective e.1, e.2⟩
  · rintro ⟨u, hu, e⟩
    right
    refine ⟨u, hu, ?_⟩
    simp only [verticalBand, sumPath, sumHeight, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      if_false, Prod.mk.injEq] at e ⊢
    exact ⟨congrArg Sum.inr e.1, e.2⟩

/-- The ends over the first strip of the tangle of two arcs are the ends of the arc across the
first strip, with the same labels. -/
theorem mem_sumStripTangle_ends_inl (l : L) (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ) :
    (Sum.inl z, x) ∈ (sumStripTangle a₀ a₁ b₀ b₁ r hr ε₀ ε₁ δ₀ δ₁).1.2 l ↔
      (z, x) ∈ (stripTangle a₀ a₁ r hr ε₀ ε₁).1.2 l := by
  rw [stripTangle, mem_arcTangle_ends]
  change (Sum.inl z, x) ∈ bandEnds
    (fun j : Fin 2 => verticalBand (sumPath j) (sumHeight a₀ a₁ b₀ b₁ j) r)
    (fun j b => if j = 0 then (bif b then ε₁ else ε₀) else (bif b then δ₁ else δ₀)) l ↔ _
  simp only [bandEnds, mem_ofPred_eq, Fin.exists_fin_two]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · refine ⟨s, hs, ?_⟩
      simp only [verticalBand, sumPath, sumHeight, if_true, Bool.cond_false, Bool.cond_true,
        Prod.mk.injEq] at h ⊢
      rcases h with ⟨hl, e1, e2⟩ | ⟨hl, e1, e2⟩
      · exact Or.inl ⟨hl, Sum.inl_injective e1, e2⟩
      · exact Or.inr ⟨hl, Sum.inl_injective e1, e2⟩
    · simp [verticalBand, sumPath] at h
  · rintro ⟨s, hs, h⟩
    left
    refine ⟨s, hs, ?_⟩
    simp only [verticalBand, sumPath, sumHeight, if_true, Bool.cond_false, Bool.cond_true,
      Prod.mk.injEq] at h ⊢
    rcases h with ⟨hl, e1, e2⟩ | ⟨hl, e1, e2⟩
    · exact Or.inl ⟨hl, congrArg Sum.inl e1, e2⟩
    · exact Or.inr ⟨hl, congrArg Sum.inl e1, e2⟩

/-- The ends over the second strip of the tangle of two arcs are the ends of the arc across the
second strip, with the same labels. -/
theorem mem_sumStripTangle_ends_inr (l : L) (z : Icc (0 : ℝ) 1 × ℝ) (x : ℝ) :
    (Sum.inr z, x) ∈ (sumStripTangle a₀ a₁ b₀ b₁ r hr ε₀ ε₁ δ₀ δ₁).1.2 l ↔
      (z, x) ∈ (stripTangle b₀ b₁ r hr δ₀ δ₁).1.2 l := by
  rw [stripTangle, mem_arcTangle_ends]
  change (Sum.inr z, x) ∈ bandEnds
    (fun j : Fin 2 => verticalBand (sumPath j) (sumHeight a₀ a₁ b₀ b₁ j) r)
    (fun j b => if j = 0 then (bif b then ε₁ else ε₀) else (bif b then δ₁ else δ₀)) l ↔ _
  simp only [bandEnds, mem_ofPred_eq, Fin.exists_fin_two]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · simp [verticalBand, sumPath] at h
    · refine ⟨s, hs, ?_⟩
      simp only [verticalBand, sumPath, sumHeight, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        if_false, Bool.cond_false, Bool.cond_true, Prod.mk.injEq] at h ⊢
      rcases h with ⟨hl, e1, e2⟩ | ⟨hl, e1, e2⟩
      · exact Or.inl ⟨hl, Sum.inr_injective e1, e2⟩
      · exact Or.inr ⟨hl, Sum.inr_injective e1, e2⟩
  · rintro ⟨s, hs, h⟩
    right
    refine ⟨s, hs, ?_⟩
    simp only [verticalBand, sumPath, sumHeight, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      if_false, Bool.cond_false, Bool.cond_true, Prod.mk.injEq] at h ⊢
    rcases h with ⟨hl, e1, e2⟩ | ⟨hl, e1, e2⟩
    · exact Or.inl ⟨hl, congrArg Sum.inr e1, e2⟩
    · exact Or.inr ⟨hl, congrArg Sum.inr e1, e2⟩

end SumStripTangle

/-! ### The two halves of the strip -/

/-- The map of the strip onto its left half is injective. -/
theorem injective_stripLeft : Function.Injective stripLeft := by
  intro z w h
  have e1 : ((stripLeft z).1 : ℝ) = (stripLeft w).1 := by rw [h]
  have e2 : (stripLeft z).2 = (stripLeft w).2 := by rw [h]
  simp only [stripLeft] at e1 e2
  exact Prod.ext (Subtype.ext (by linarith)) e2

/-- The map of the strip onto its right half is injective. -/
theorem injective_stripRight : Function.Injective stripRight := by
  intro z w h
  have e1 : ((stripRight z).1 : ℝ) = (stripRight w).1 := by rw [h]
  have e2 : (stripRight z).2 = (stripRight w).2 := by rw [h]
  simp only [stripRight] at e1 e2
  exact Prod.ext (Subtype.ext (by linarith)) e2

/-- A map of the strip to itself which halves the first coordinate and keeps the second is the
map onto the left half. -/
theorem eq_stripLeft {j : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj : ∀ z, ((j z).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j z).2 = z.2) : j = stripLeft :=
  funext fun z => Prod.ext (Subtype.ext (hj z).1) (hj z).2

/-- A map of the strip to itself which sends the first coordinate `x` to `(x + 1) / 2` and keeps
the second is the map onto the right half. -/
theorem eq_stripRight {j : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    (hj : ∀ z, ((j z).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j z).2 = z.2) : j = stripRight :=
  funext fun z => Prod.ext (Subtype.ext (hj z).1) (hj z).2

/-- A map of the disjoint union of two strips to the strip which is the map onto the left half on
the first strip and the map onto the right half on the second. -/
theorem eq_sumElim_strip {j : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ) → Icc (0 : ℝ) 1 × ℝ}
    (hl : ∀ z, ((j (Sum.inl z)).1 : ℝ) = (z.1 : ℝ) / 2 ∧ (j (Sum.inl z)).2 = z.2)
    (hr : ∀ z, ((j (Sum.inr z)).1 : ℝ) = ((z.1 : ℝ) + 1) / 2 ∧ (j (Sum.inr z)).2 = z.2) :
    j = Sum.elim stripLeft stripRight := by
  funext z
  rcases z with z | z
  · exact Prod.ext (Subtype.ext (hl z).1) (hl z).2
  · exact Prod.ext (Subtype.ext (hr z).1) (hr z).2

end Skein
