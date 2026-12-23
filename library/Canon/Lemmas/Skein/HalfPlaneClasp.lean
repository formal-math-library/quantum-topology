/-
A descending semicircular band of the half-plane, the half-disc under it, and the closed band
clasped around it.
-/
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.MarkedLinkStack
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A closed band clasped around a descending semicircular band

In the thickened closed half-plane with the two marked points `(0, -1)` and `(0, 1)`, the
semicircular band of scale `1` with height `1 / 2 - t` at the parameter `(t, s)` descends from
height `1 / 2` over `(0, -1)` to height `-1 / 2` over `(0, 1)`.  At height `0` it passes through
the hole of the closed band `halfPlaneBall '' standardAnnulus`, which lies at height `0`: the two
bands are clasped.

## Main statements

* `Skein.HalfPlaneBand.isMarkedLink_arcBand_descent`,
  `Skein.HalfPlaneBand.isMarkedLink_arcBand_descent_union`: the descending band, alone and
  together with the closed band, is a link of the marked half-plane.
* `Skein.HalfPlaneBand.image_arcBand_descent`: the descending band in coordinates.
* `Skein.HalfPlaneBand.slopedHalfDisc`: the half-disc between the inner edge of a semicircular
  band of varying height and the boundary wall, with its properties.
* `Skein.HalfPlaneBand.exists_disc_arcBand_descent_union`: the half-disc under the descending
  band, for a parametrisation of the two clasped bands; this half-disc meets the closed band.
* `Skein.HalfPlaneBand.mem_annulus_of_eq_zero`: the points at height `0` over the curve
  `(x - 1)² + x (y² - 2) = 0` of the half-plane lie on the closed band.
-/

open scoped Manifold ContDiff
open Set

namespace Skein.HalfPlaneBand

/-! ### The descending band -/

/-- The height `1 / 2 - t` is smooth on the rectangle. -/
theorem contDiffOn_descent : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 / 2 - p.1) bandRect :=
  (contDiff_const.sub contDiff_fst).contDiffOn

/-- The semicircular band of scale `1` with height `1 / 2 - t` parametrises a link of the
half-plane with the two marked points `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLinkParam_arcBand_descent :
    IsMarkedLinkParam (𝓡∂ 2) markedPair
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => arcBand 1 fun p => 1 / 2 - p.1) :=
  ⟨isBandSystem_arcBand one_pos contDiffOn_descent,
    fun _ p _ q _ h _ => by
      show (1 : ℝ) / 2 - p.1 = 1 / 2 - q.1
      rw [h],
    fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
    fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_descent⟩

/-- The semicircular band of scale `1` with height `1 / 2 - t` is a link of the half-plane with
the two marked points `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLink_arcBand_descent :
    IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect) :=
  ⟨0, 1, Fin.elim0, _, isMarkedLinkParam_arcBand_descent, (bandSystemSet_single _).symm⟩

/-- The coordinates of the point of parameter `(t, s)` of a semicircular band of scale `1`. -/
theorem arcBand_one_val {ζ : ℝ × ℝ → ℝ} {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    (arcBand 1 ζ (t, s)).1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
      (arcBand 1 ζ (t, s)).1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t)) := by
  have hp : (t, s) ∈ bandRect := ⟨ht, hs⟩
  rw [arcBand_fst, pt_val_zero, pt_val_one, max_eq_left (arcX_nonneg_of_mem one_pos hp)]
  simp only [arcX, arcY, rho]
  constructor <;> ring

/-- The descending band in coordinates: its points are the points at height `1 / 2 - t` over
the points `(r sin (π t), -r cos (π t))` of the half-plane with `r = 7 / 8 + s / 4`, for
`0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`. -/
theorem image_arcBand_descent :
    (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect =
      {q | ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, q.2 = 1 / 2 - t ∧
        q.1.val 0 = (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
        q.1.val 1 = -((7 / 8 + s / 4) * Real.cos (Real.pi * t))} := by
  ext q
  constructor
  · rintro ⟨⟨t, s⟩, hp, rfl⟩
    exact ⟨t, hp.1, s, hp.2, rfl, arcBand_one_val hp.1 hp.2⟩
  · rintro ⟨t, ht, s, hs, hz, h0, h1⟩
    refine ⟨(t, s), ⟨ht, hs⟩, Prod.ext (Subtype.ext ?_) hz.symm⟩
    obtain ⟨k0, k1⟩ := arcBand_one_val (ζ := fun p => 1 / 2 - p.1) ht hs
    ext i
    fin_cases i
    · exact k0.trans h0.symm
    · exact k1.trans h1.symm

/-- The descending band passes through the hole of the closed band: the two do not meet. -/
theorem disjoint_arcBand_descent_annulus :
    Disjoint ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect)
      (halfPlaneBall '' standardAnnulus) := by
  rw [Set.disjoint_left, image_arcBand_descent, image_halfPlaneBall_standardAnnulus]
  rintro q ⟨t, ht, s, hs, hz, h0, h1⟩ ⟨hz0, u, v, huv, -, hu, hv⟩
  have ht2 : t = 1 / 2 := by linarith
  subst ht2
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  rw [hsin, mul_one] at h0
  rw [hcos, mul_zero, neg_zero] at h1
  have hv0 : v = 0 := hv.symm.trans h1
  subst hv0
  have hexp : Real.exp u = 7 / 8 + s / 4 := hu.symm.trans h0
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rcases le_or_gt 0 u with hu0 | hu0
  · have hu1 : 1 ≤ u := by nlinarith
    have := Real.exp_le_exp.2 hu1
    linarith [hs.2]
  · have hu1 : u ≤ -1 := by nlinarith
    have h3 : Real.exp u ≤ Real.exp (-1) := Real.exp_le_exp.2 hu1
    have h4 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp (-1) ≤ 1 / 2 := by nlinarith [Real.exp_pos (-1 : ℝ)]
    linarith [hs.1]

/-- The closed band `halfPlaneBall '' standardAnnulus` is parametrised by one annulus. -/
theorem isMarkedLinkParam_annulus :
    IsMarkedLinkParam (𝓡∂ 2) markedPair (fun _ : Fin 1 => fun p => halfPlaneBall (tiltedBand 0 p))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) :=
  (SkeinModule.isBandFamily_comp_tiltedBand isOrientedBall_halfPlaneBall 0).isMarkedLinkParam

theorem bandSystemSet_annulus :
    bandSystemSet (fun _ : Fin 1 => fun p => halfPlaneBall (tiltedBand 0 p))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) =
      halfPlaneBall '' standardAnnulus := by
  rw [bandSystemSet_elim0_right, bandSet_comp halfPlaneBall fun _ : Fin 1 => tiltedBand 0,
    bandSet_tiltedBand_zero]

/-- The descending band together with the closed band clasped around it is a link of the
half-plane with the two marked points `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLink_arcBand_descent_union :
    IsMarkedLink (𝓡∂ 2) markedPair
      ((arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪ halfPlaneBall '' standardAnnulus) :=
  isMarkedLink_arcBand_descent.union
    isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus
    disjoint_arcBand_descent_annulus

/-! ### The half-disc under a band of varying height -/

/-- The half-disc between the inner edge of the semicircular band of scale `1` with height
`η t` at the parameter `(t, s)` and the boundary wall: the point of parameter `(t, r)` lies over
the same point of the half-plane as the point of the half-disc `halfDisc 1 0`, at the height
`η t`. -/
noncomputable def slopedHalfDisc (η : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  ((halfDisc 1 0 p).1, η p.1)

theorem continuousOn_slopedHalfDisc {η : ℝ → ℝ} (hη : Continuous η) :
    ContinuousOn (slopedHalfDisc η) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  (continuous_fst.comp_continuousOn (continuousOn_halfDisc one_pos 0)).prodMk
    (hη.comp continuous_fst).continuousOn

theorem injOn_slopedHalfDisc (η : ℝ → ℝ) :
    InjOn (slopedHalfDisc η) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp q hq h => by
  have h1 : (slopedHalfDisc η p).1 = (slopedHalfDisc η q).1 := congrArg Prod.fst h
  exact injOn_halfDisc one_pos 0 hp hq (Prod.ext h1 rfl)

/-- The side `r = 0` of the half-disc is the inner edge of the band. -/
theorem slopedHalfDisc_zero (η : ℝ → ℝ) (t : ℝ) :
    slopedHalfDisc η (t, 0) = arcBand 1 (fun p => η p.1) (t, -1) :=
  Prod.ext (by rw [slopedHalfDisc, halfDisc_zero]; rfl) rfl

/-- The three other sides of the half-disc lie on the boundary of the thickened half-plane. -/
theorem slopedHalfDisc_mem_boundary (η : ℝ → ℝ) {p : ℝ × ℝ} (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1) :
    slopedHalfDisc η p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) :=
  mem_boundary_thickened_iff.2
    ((mem_boundary_thickened_iff (q := halfDisc 1 0 p)).1 (halfDisc_mem_boundary 1 0 h))

/-- The half-disc meets the band exactly in the inner edge of the band. -/
theorem image_slopedHalfDisc_inter (η : ℝ → ℝ) :
    slopedHalfDisc η '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (arcBand 1 fun p => η p.1) '' bandRect =
      (arcBand 1 fun p => η p.1) '' (Icc (0 : ℝ) 1 ×ˢ {(-1 : ℝ)}) := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨p', hp', h⟩⟩
    have h2 : (arcBand 1 (fun q => η q.1) p').1 = (slopedHalfDisc η p).1 := congrArg Prod.fst h
    have h1 : arcBand 1 (fun _ => 0) p' = halfDisc 1 0 p := Prod.ext h2 rfl
    have h0 : halfDisc 1 0 p ∈ halfDisc 1 0 '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        (arcBand 1 fun _ => 0) '' bandRect :=
      ⟨⟨p, hp, rfl⟩, ⟨p', hp', h1⟩⟩
    rw [image_halfDisc_inter one_pos 0] at h0
    obtain ⟨p'', hp'', h''⟩ := h0
    have hp''R : p'' ∈ bandRect := by
      refine ⟨hp''.1, ?_⟩
      rw [show p''.2 = -1 from hp''.2]
      norm_num
    have e : p'' = p' :=
      ((isBandSystem_arcBand one_pos (contDiffOn_const (c := (0 : ℝ)))).2.2.2.1 0 0 p'' hp''R
        p' hp' (h''.trans h1.symm)).2
    exact ⟨p', e ▸ hp'', h⟩
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hs' : s = -1 := hs
    subst hs'
    exact ⟨⟨(t, 0), ⟨ht, by norm_num, by norm_num⟩, slopedHalfDisc_zero η t⟩,
      ⟨(t, -1), ⟨ht, by norm_num, by norm_num⟩, rfl⟩⟩

/-- For a parametrisation of the descending band together with the closed band clasped around
it, the half-disc under the descending band joins the inner edge of that band to the boundary
wall.  This half-disc meets the closed band. -/
theorem exists_disc_arcBand_descent_union :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
      IsMarkedLinkParam (𝓡∂ 2) markedPair c a ∧
      (arcBand 1 fun p => 1 / 2 - p.1) '' bandRect ∪ halfPlaneBall '' standardAnnulus =
        bandSystemSet c a ∧
      ∃ (j : Fin m) (e : ℝ) (h : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ), |e| = 1 ∧
        ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧ InjOn h (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, h (t, 0) = a j (t, e)) ∧
        (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
          h p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) := by
  have hd : Disjoint
      (bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (fun _ : Fin 1 => arcBand 1 fun p => 1 / 2 - p.1))
      (bandSystemSet (fun _ : Fin 1 => fun p => halfPlaneBall (tiltedBand 0 p))
        (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) := by
    rw [bandSystemSet_single, bandSystemSet_annulus]
    exact disjoint_arcBand_descent_annulus
  refine ⟨_, _, _, _, isMarkedLinkParam_arcBand_descent.append isMarkedLinkParam_annulus hd, ?_,
    Fin.castAdd 0 0, -1, slopedHalfDisc fun t => 1 / 2 - t, by simp,
    continuousOn_slopedHalfDisc (continuous_const.sub continuous_id), injOn_slopedHalfDisc _,
    fun t _ => ?_, fun p _ hp => slopedHalfDisc_mem_boundary _ hp⟩
  · rw [TangleStack.bandSystemSet_append, bandSystemSet_single, bandSystemSet_annulus]
  · rw [Fin.append_left]
    exact slopedHalfDisc_zero _ t

/-! ### A curve on the closed band -/

/-- The hyperbolic cosine is at least `1 + u² / 2`. -/
theorem one_add_sq_div_two_le_cosh (u : ℝ) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h1 : Real.cosh u = 2 * Real.sinh (u / 2) ^ 2 + 1 := by
    have h := Real.cosh_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    rw [h, Real.cosh_sq]
    ring
  have h2 : (u / 2) ^ 2 ≤ Real.sinh (u / 2) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  rw [h1]
  nlinarith

/-- A point at height `0` of the thickened half-plane whose point `(x, y)` of the half-plane
satisfies `(x - 1)² + x (y² - 2) = 0` lies on the closed band `halfPlaneBall '' standardAnnulus`:
in the coordinates `(u, v) = (log x, y)` of the coordinate ball the curve is
`2 cosh u + v² = 4`, which lies between the circles of radii `1` and `2`. -/
theorem mem_annulus_of_eq_zero {q : EuclideanHalfSpace 2 × ℝ} (hz : q.2 = 0)
    (h : (q.1.val 0 - 1) ^ 2 + q.1.val 0 * (q.1.val 1 ^ 2 - 2) = 0) :
    q ∈ halfPlaneBall '' standardAnnulus := by
  have hX0 : 0 ≤ q.1.val 0 := q.1.property
  have hX : 0 < q.1.val 0 := by
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0] at h
      norm_num at h
    · exact h0
  set X := q.1.val 0 with hXdef
  set Y := q.1.val 1 with hYdef
  have hcosh : Real.cosh (Real.log X) = 2 - Y ^ 2 / 2 := by
    rw [Real.cosh_log hX]
    field_simp
    linear_combination h
  have ha := one_add_sq_div_two_le_cosh (Real.log X)
  have hu2 : Real.log X ^ 2 / 2 ≤ 1 := by nlinarith [sq_nonneg Y]
  have hb : Real.cosh (Real.log X) ≤ 1 + Real.log X ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq (Real.log X)
    have h2 : |Real.log X ^ 2 / 2| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact hu2
    have h3 := Real.abs_exp_sub_one_le h2
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.log X ^ 2 / 2)] at h3
    have h4 := (abs_le.1 h3).2
    linarith
  rw [image_halfPlaneBall_standardAnnulus]
  exact ⟨hz, Real.log X, Y, by nlinarith [sq_nonneg Y], by nlinarith [sq_nonneg Y],
    (Real.exp_log hX).symm, rfl⟩

end Skein.HalfPlaneBand
