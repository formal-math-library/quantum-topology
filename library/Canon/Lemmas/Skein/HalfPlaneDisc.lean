/-
Links of the marked half-plane: semicircular bands, a trivial framed knot, half-discs.
-/
import Canon.Skein.MarkedLink
import Canon.Lemmas.Skein.HalfPlaneBall

/-!
# Concrete links of the marked closed half-plane

The thickened closed half-plane `EuclideanHalfSpace 2 × ℝ` is the simplest thickened surface with
boundary.  This file provides the explicit geometry used to test the skein algebra of a marked
surface on it.

* `Skein.IsBandFamily.isMarkedLink`: a family of disjoint embedded annuli in the interior is a
  link of the marked surface, whatever the marked points.
* `Skein.IsOrientedBall.isMarkedLink_image_standardAnnulus`: the trivial framed knot in a
  coordinate ball is a link of every marked surface.
* `Skein.HalfPlaneBand.isMarkedLink_arcBand_markedPair`,
  `Skein.HalfPlaneBand.isMarkedLink_arcBand_two_markedFour`: the semicircular bands are links of
  the half-plane with two or four marked points.
* `Skein.HalfPlaneBand.image_arcBand_bandRect`,
  `Skein.HalfPlaneBand.image_halfPlaneBall_standardAnnulus`: the semicircular bands and the
  trivial framed knot of the coordinate ball in coordinates.
* `Skein.HalfPlaneBand.halfDisc lam z`: the half-disc between the inner edge of the semicircular
  band of scale `lam` at height `z` and the boundary line, parametrised by the unit square; it is
  continuous and injective, three of its sides lie on the boundary, and it meets the band in the
  inner edge only.
* `Skein.HalfPlaneBand.false_of_disc_avoiding_markedFour`: with the four marked points, no such
  disc under the band of scale `2` has its boundary arc away from the marked points.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

section Marked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A family of pairwise disjoint embedded annuli in the interior of the thickened surface,
with no rectangle, parametrises a link of the marked surface, whatever the marked points. -/
theorem IsBandFamily.isMarkedLinkParam {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) :
    IsMarkedLinkParam I B c (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) :=
  ⟨HalfPlaneBand.isBandSystem_elim0_right hc, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0⟩

/-- The set swept out by a family of pairwise disjoint embedded annuli in the interior of the
thickened surface is a link of the marked surface. -/
theorem IsBandFamily.isMarkedLink {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) : IsMarkedLink I B (bandSet c) :=
  ⟨n, 0, c, Fin.elim0, hc.isMarkedLinkParam, (HalfPlaneBand.bandSystemSet_elim0_right c).symm⟩

variable [IsManifold I ∞ F]

/-- The trivial framed knot in an oriented coordinate ball of the thickened surface, the image
of the standard flat annulus, is a link of the marked surface. -/
theorem IsOrientedBall.isMarkedLink_image_standardAnnulus
    {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : IsOrientedBall o φ) : IsMarkedLink I B (φ '' standardAnnulus) := by
  have h := (SkeinModule.isBandFamily_comp_tiltedBand hφ 0).isMarkedLink (I := I) (B := B)
  rwa [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero] at h

end Marked

namespace HalfPlaneBand

/-! ### Semicircular bands as links of the marked half-plane -/

/-- The semicircular band of scale `1` at the constant height `z` is a link of the half-plane
with the two marked points `(0, -1)` and `(0, 1)`. -/
theorem isMarkedLink_arcBand_markedPair (z : ℝ) :
    IsMarkedLink (𝓡∂ 2) markedPair ((arcBand 1 fun _ => z) '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => arcBand 1 fun _ => z,
    ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
      fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-- The semicircular band of scale `2` at the constant height `z` is a link of the half-plane
with the four marked points `(0, ±1)` and `(0, ±2)`. -/
theorem isMarkedLink_arcBand_two_markedFour (z : ℝ) :
    IsMarkedLink (𝓡∂ 2) markedFour ((arcBand 2 fun _ => z) '' bandRect) :=
  ⟨0, 1, Fin.elim0, fun _ => arcBand 2 fun _ => z,
    ⟨isBandSystem_arcBand two_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
      fun _ _ ht => existsUnique_arcBand_two_end_markedFour _ ht,
      fun _ => exists_flat_deformation_arcBand two_pos contDiffOn_const⟩,
    (bandSystemSet_single _).symm⟩

/-! ### Coordinates of the semicircular bands and of the trivial knot -/

/-- The semicircular band of scale `lam` at the constant height `z`, in coordinates: its points
are the points at height `z` over the points `(r sin (π t), -r cos (π t))` of the half-plane with
`r = lam * (7 / 8 + s / 4)`, for `0 ≤ t ≤ 1` and `-1 ≤ s ≤ 1`. -/
theorem image_arcBand_bandRect {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    (arcBand lam fun _ => z) '' bandRect =
      {q | q.2 = z ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1,
        q.1.val 0 = lam * (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
        q.1.val 1 = -(lam * (7 / 8 + s / 4) * Real.cos (Real.pi * t))} := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      (arcBand lam (fun _ => z) (t, s)).1.val 0 = lam * (7 / 8 + s / 4) * Real.sin (Real.pi * t) ∧
      (arcBand lam (fun _ => z) (t, s)).1.val 1 =
        -(lam * (7 / 8 + s / 4) * Real.cos (Real.pi * t)) := by
    intro t ht s hs
    have hp : (t, s) ∈ bandRect := ⟨ht, hs⟩
    rw [arcBand_fst, pt_val_zero, pt_val_one, max_eq_left (arcX_nonneg_of_mem hlam hp)]
    simp only [arcX, arcY, rho]
    constructor <;> ring
  ext q
  constructor
  · rintro ⟨⟨t, s⟩, hp, rfl⟩
    exact ⟨rfl, t, hp.1, s, hp.2, key t hp.1 s hp.2⟩
  · rintro ⟨hz, t, ht, s, hs, h0, h1⟩
    refine ⟨(t, s), ⟨ht, hs⟩, Prod.ext (Subtype.ext ?_) hz.symm⟩
    obtain ⟨k0, k1⟩ := key t ht s hs
    ext i
    fin_cases i
    · exact k0.trans h0.symm
    · exact k1.trans h1.symm

/-- The trivial framed knot of the coordinate ball `halfPlaneBall`, in coordinates: its points
are the points at height `0` over the points `(exp u, v)` of the half-plane with
`1 ≤ u² + v² ≤ 4`. -/
theorem image_halfPlaneBall_standardAnnulus :
    halfPlaneBall '' standardAnnulus =
      {q | q.2 = 0 ∧ ∃ u v : ℝ, 1 ≤ u * u + v * v ∧ u * u + v * v ≤ 4 ∧
        q.1.val 0 = Real.exp u ∧ q.1.val 1 = v} := by
  have key : ∀ p : EuclideanSpace ℝ (Fin 3),
      (halfPlaneBall p).1.val 0 = Real.exp (p 0) ∧ (halfPlaneBall p).1.val 1 = p 1 := by
    intro p
    have h : (halfPlaneBall p).1 = pt (Real.exp (p 0)) (p 1) := by
      simp [halfPlaneBall, halfPlaneChart]
    rw [h, pt_val_zero, pt_val_one, max_eq_left (Real.exp_pos _).le]
    exact ⟨rfl, rfl⟩
  ext q
  constructor
  · rintro ⟨p, ⟨h2, h1, h4⟩, rfl⟩
    exact ⟨h2, p 0, p 1, h1, h4, key p⟩
  · rintro ⟨hz, u, v, h1, h4, h0, hv⟩
    refine ⟨!₂[u, v, 0], ⟨by simp, by simpa using h1, by simpa using h4⟩,
      Prod.ext (Subtype.ext ?_) (by simp [halfPlaneBall, hz])⟩
    obtain ⟨k0, k1⟩ := key !₂[u, v, 0]
    ext i
    fin_cases i
    · exact k0.trans (by simpa using h0.symm)
    · exact k1.trans (by simpa using hv.symm)

/-! ### The half-disc under a semicircular band -/

/-- The half-disc between the inner edge of the semicircular band of scale `lam` at height `z`
and the boundary line, parametrised by the unit square: the point of parameter `(t, r)` lies
over the point `(5 / 8 * lam * (1 - r) * sin (π t), -(5 / 8 * lam * (1 - r / 2) * cos (π t)))`
of the half-plane, at height `z`.  For `r = 0` this is the inner edge of the band; for `r = 1`
and for `t = 0` or `t = 1` the point lies on the boundary line. -/
noncomputable def halfDisc (lam z : ℝ) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  band (fun p : ℝ × ℝ => 5 / 8 * lam * (1 - p.2) * Real.sin (Real.pi * p.1))
    (fun p : ℝ × ℝ => -(5 / 8 * lam * (1 - p.2 / 2) * Real.cos (Real.pi * p.1))) (fun _ => z)

theorem halfDisc_x_nonneg {lam : ℝ} (hlam : 0 < lam) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ 5 / 8 * lam * (1 - p.2) * Real.sin (Real.pi * p.1) := by
  have h1 := sin_pi_mul_nonneg hp.1
  have h2 : 0 ≤ 1 - p.2 := by linarith [hp.2.2]
  positivity

/-- The half-disc is continuous on the unit square. -/
theorem continuousOn_halfDisc {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    ContinuousOn (halfDisc lam z) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  refine (contMDiffOn_band (n := 0)
    (x := fun p : ℝ × ℝ => 5 / 8 * lam * (1 - p.2) * Real.sin (Real.pi * p.1))
    ?_ ?_ contDiffOn_const fun p hp => halfDisc_x_nonneg hlam hp).continuousOn
  · exact ContDiff.contDiffOn (by fun_prop)
  · exact ContDiff.contDiffOn (by fun_prop)

/-- Two nested half-ellipses with different parameters do not meet. -/
theorem halfDisc_aux {u u' S C S' C' : ℝ} (hu : 0 ≤ u) (hlt : u < u') (e1 : u * S = u' * S')
    (e2 : (1 + u) * C = (1 + u') * C') (e3 : S' ^ 2 + C' ^ 2 = 1) (e4 : S ^ 2 + C ^ 2 = 1) :
    False := by
  have key : u' ^ 2 * (1 + u') ^ 2 = (1 + u') ^ 2 * u ^ 2 * S ^ 2 + u' ^ 2 * (1 + u) ^ 2 * C ^ 2 := by
    linear_combination (-(u' ^ 2 * (1 + u') ^ 2)) * e3 -
      ((1 + u') ^ 2 * (u' * S' + u * S)) * e1 - (u' ^ 2 * ((1 + u') * C' + (1 + u) * C)) * e2
  have h1 : 0 ≤ (1 + u') ^ 2 * (u' ^ 2 - u ^ 2) * S ^ 2 := by
    have : 0 ≤ u' ^ 2 - u ^ 2 := by nlinarith
    positivity
  have h2 : 0 ≤ u' ^ 2 * ((1 + u') ^ 2 - (1 + u) ^ 2) * C ^ 2 := by
    have : 0 ≤ (1 + u') ^ 2 - (1 + u) ^ 2 := by nlinarith
    positivity
  have hsum : (1 + u') ^ 2 * (u' ^ 2 - u ^ 2) * S ^ 2 +
      u' ^ 2 * ((1 + u') ^ 2 - (1 + u) ^ 2) * C ^ 2 = 0 := by
    linear_combination key + (u' ^ 2 * (1 + u') ^ 2) * e4
  have hS : (1 + u') ^ 2 * (u' ^ 2 - u ^ 2) * S ^ 2 = 0 := by linarith
  have hC : u' ^ 2 * ((1 + u') ^ 2 - (1 + u) ^ 2) * C ^ 2 = 0 := by linarith
  have hu' : 0 < u' := lt_of_le_of_lt hu hlt
  have hS0 : S ^ 2 = 0 := by
    have hpos : 0 < (1 + u') ^ 2 * (u' ^ 2 - u ^ 2) := by
      have : 0 < u' ^ 2 - u ^ 2 := by nlinarith
      positivity
    exact (mul_eq_zero.1 hS).resolve_left hpos.ne'
  have hC0 : C ^ 2 = 0 := by
    have hpos : 0 < u' ^ 2 * ((1 + u') ^ 2 - (1 + u) ^ 2) := by
      have : 0 < (1 + u') ^ 2 - (1 + u) ^ 2 := by nlinarith
      positivity
    exact (mul_eq_zero.1 hC).resolve_left hpos.ne'
  rw [hS0, hC0] at e4
  norm_num at e4

/-- The half-disc is injective on the unit square. -/
theorem injOn_halfDisc {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    InjOn (halfDisc lam z) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨t, r⟩ hp ⟨t', r'⟩ hq h
  obtain ⟨hx, hy, -⟩ := (band_eq_iff
    (x := fun p : ℝ × ℝ => 5 / 8 * lam * (1 - p.2) * Real.sin (Real.pi * p.1))
    (y := fun p : ℝ × ℝ => -(5 / 8 * lam * (1 - p.2 / 2) * Real.cos (Real.pi * p.1)))
    (z := fun _ => z) (halfDisc_x_nonneg hlam hp) (halfDisc_x_nonneg hlam hq)).1 h
  simp only at hx hy
  have hc : (5 / 8 * lam) ≠ 0 := by positivity
  have e1 : (1 - r) * Real.sin (Real.pi * t) = (1 - r') * Real.sin (Real.pi * t') := by
    have : 5 / 8 * lam * ((1 - r) * Real.sin (Real.pi * t)) =
        5 / 8 * lam * ((1 - r') * Real.sin (Real.pi * t')) := by linarith
    exact mul_left_cancel₀ hc this
  have e2 : (1 + (1 - r)) * Real.cos (Real.pi * t) =
      (1 + (1 - r')) * Real.cos (Real.pi * t') := by
    have : 5 / 8 * lam * ((1 + (1 - r)) * Real.cos (Real.pi * t)) =
        5 / 8 * lam * ((1 + (1 - r')) * Real.cos (Real.pi * t')) := by linarith
    exact mul_left_cancel₀ hc this
  have e3 := Real.sin_sq_add_cos_sq (Real.pi * t)
  have e4 := Real.sin_sq_add_cos_sq (Real.pi * t')
  have hr0 : 0 ≤ 1 - r := by linarith [hp.2.2]
  have hr0' : 0 ≤ 1 - r' := by linarith [hq.2.2]
  have hrr : r = r' := by
    rcases lt_trichotomy (1 - r) (1 - r') with hlt | heq | hgt
    · exact (halfDisc_aux hr0 hlt e1 e2 e4 e3).elim
    · linarith
    · exact (halfDisc_aux hr0' hgt e1.symm e2.symm e3 e4).elim
  subst hrr
  have hcos : Real.cos (Real.pi * t) = Real.cos (Real.pi * t') :=
    mul_left_cancel₀ (by linarith : (1 + (1 - r)) ≠ 0) e2
  have hmem : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → Real.pi * s ∈ Icc (0 : ℝ) Real.pi := fun hs =>
    ⟨mul_nonneg Real.pi_pos.le hs.1, by nlinarith [Real.pi_pos, hs.2]⟩
  have ht : Real.pi * t = Real.pi * t' := Real.injOn_cos (hmem hp.1) (hmem hq.1) hcos
  rw [mul_left_cancel₀ Real.pi_pos.ne' ht]

/-- The side `r = 0` of the half-disc is the inner edge of the semicircular band. -/
theorem halfDisc_zero (lam z t : ℝ) :
    halfDisc lam z (t, 0) = arcBand lam (fun _ => z) (t, -1) := by
  simp only [halfDisc, arcBand, band, arcX, arcY, rho]
  congr 2 <;> ring

/-- The three other sides of the half-disc lie on the boundary of the thickened half-plane. -/
theorem halfDisc_mem_boundary (lam z : ℝ) {p : ℝ × ℝ} (h : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1) :
    halfDisc lam z p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) := by
  rw [halfDisc, band_mem_boundary_iff]
  rcases h with h | h | h
  · rw [h]; simp
  · rw [h]; simp
  · rw [h]; simp

/-- The half-disc meets the semicircular band exactly in the inner edge of the band. -/
theorem image_halfDisc_inter {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    halfDisc lam z '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ (arcBand lam fun _ => z) '' bandRect =
      (arcBand lam fun _ => z) '' (Icc (0 : ℝ) 1 ×ˢ {(-1 : ℝ)}) := by
  ext x
  constructor
  · rintro ⟨⟨⟨t, r⟩, hq, rfl⟩, ⟨⟨t', s⟩, hp, h⟩⟩
    have h1 : (arcBand lam (fun _ => z) (t', s)).1 = (halfDisc lam z (t, r)).1 :=
      congrArg Prod.fst h
    rw [arcBand_fst, halfDisc, band, pt_eq_iff, max_eq_left (arcX_nonneg_of_mem hlam hp),
      max_eq_left (halfDisc_x_nonneg hlam hq)] at h1
    obtain ⟨hx, hy⟩ := h1
    simp only [arcX, arcY] at hx hy
    have e3 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have e4 := Real.sin_sq_add_cos_sq (Real.pi * t')
    have hρ := rho_ge (bandRect_snd hp).1
    have hr0 : 0 ≤ 1 - r := by linarith [hq.2.2]
    have hr1 : 1 - r ≤ 1 := by linarith [hq.2.1]
    have hsq : (lam * rho s) ^ 2 = (5 / 8 * lam) ^ 2 *
        ((1 - r) ^ 2 * Real.sin (Real.pi * t) ^ 2 +
          (1 - r / 2) ^ 2 * Real.cos (Real.pi * t) ^ 2) := by
      have : (lam * Real.sin (Real.pi * t') * rho s) ^ 2 +
          (-(lam * Real.cos (Real.pi * t')) * rho s) ^ 2 =
          (5 / 8 * lam * (1 - r) * Real.sin (Real.pi * t)) ^ 2 +
          (-(5 / 8 * lam * (1 - r / 2) * Real.cos (Real.pi * t))) ^ 2 := by rw [hx, hy]
      linear_combination this + (-(lam * rho s) ^ 2) * e4
    have hle : (1 - r) ^ 2 * Real.sin (Real.pi * t) ^ 2 +
        (1 - r / 2) ^ 2 * Real.cos (Real.pi * t) ^ 2 ≤ 1 := by
      have ha : (1 - r) ^ 2 ≤ 1 := by nlinarith
      have hb : (1 - r / 2) ^ 2 ≤ 1 := by nlinarith [hq.2.1, hq.2.2]
      nlinarith [sq_nonneg (Real.sin (Real.pi * t)), sq_nonneg (Real.cos (Real.pi * t))]
    have hρ' : rho s ≤ 5 / 8 := by
      have h5 : (lam * rho s) ^ 2 ≤ (5 / 8 * lam) ^ 2 := by
        rw [hsq]
        have : 0 ≤ (5 / 8 * lam) ^ 2 := by positivity
        nlinarith
      have h6 : lam * rho s ≤ 5 / 8 * lam := by
        have h7 : 0 ≤ 5 / 8 * lam := by positivity
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      nlinarith
    have hs : s = -1 := by
      have : rho s = 5 / 8 := le_antisymm hρ' hρ
      unfold rho at this
      linarith
    subst hs
    exact ⟨(t', -1), ⟨hp.1, rfl⟩, h⟩
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    have hs' : s = -1 := hs
    subst hs'
    refine ⟨⟨(t, 0), ⟨ht, by norm_num, by norm_num⟩, halfDisc_zero lam z t⟩,
      ⟨(t, -1), ⟨ht, by norm_num, by norm_num⟩, rfl⟩⟩

/-! ### No half-disc avoids the marked points -/

/-- Every point of the closed half-plane is the point with its two coordinates. -/
theorem pt_val_self (x : EuclideanHalfSpace 2) : pt (x.val 0) (x.val 1) = x := by
  apply EuclideanHalfSpace.ext
  rw [pt_val, max_eq_left x.property]
  ext i
  fin_cases i <;> rfl

/-- A point of the thickened closed half-plane lies on the boundary exactly when the first
coordinate of its point of the half-plane vanishes. -/
theorem mem_boundary_thickened_iff {q : EuclideanHalfSpace 2 × ℝ} :
    q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ↔ q.1.val 0 = 0 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  constructor
  · rintro ⟨h, -⟩
    rw [← pt_val_self q.1, pt_mem_boundary_iff] at h
    exact le_antisymm h q.1.property
  · intro h
    refine ⟨?_, mem_univ _⟩
    rw [← pt_val_self q.1, pt_mem_boundary_iff]
    exact h.le

/-- The second coordinate of a point of the closed half-plane depends continuously on it. -/
theorem continuous_val_one : Continuous fun x : EuclideanHalfSpace 2 => x.val 1 :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val

/-- A continuous function on an interval which avoids the value `c` stays on one side of it. -/
theorem lt_iff_lt_of_forall_ne {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Icc a b, g t ≠ c) : c < g a ↔ c < g b := by
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  constructor
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc' hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc
  · intro h1
    by_contra h2
    obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hab hg ⟨not_lt.1 h2, h1.le⟩
    exact h t ht htc


/-- A boundary point of the semicircular band of scale `2` at height `0` has height `0` and
lies over a point of the boundary line at distance at least `5 / 4` from the origin. -/
theorem arcBand_two_boundary {q : EuclideanHalfSpace 2 × ℝ}
    (hq : q ∈ (arcBand 2 fun _ => 0) '' bandRect)
    (hb : q ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ)) :
    q.2 = 0 ∧ 5 / 4 ≤ |q.1.val 1| := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨rfl, ?_⟩
  have hx : arcX 2 p = 0 :=
    le_antisymm (band_mem_boundary_iff.1 hb) (arcX_nonneg_of_mem two_pos hp)
  rw [arcX_eq_zero_iff two_ne_zero (bandRect_fst hp) (bandRect_snd hp).1] at hx
  have hr := rho_ge (bandRect_snd hp).1
  obtain ⟨t, s⟩ := p
  rcases hx with h | h
  · have h' : t = 0 := h
    subst h'
    rw [arcBand_zero_fst, pt_val_one, abs_neg, abs_of_pos (by linarith)]
    linarith
  · have h' : t = 1 := h
    subst h'
    rw [arcBand_one_fst, pt_val_one, abs_of_pos (by linarith)]
    linarith

/-- The semicircular band of scale `2` at height `0`, with the four marked points `(0, ±1)`,
`(0, ±2)`, bounds no disc with an arc of the boundary that avoids the marked points: for any
parametrisation of it as a link of the marked half-plane, a continuous map of the square which
follows a long edge of a band along its bottom side cannot send the three other sides into the
boundary away from the marked points.  Indeed the two ends of the band lie over the two
segments `1 < y` and `y < -1` of the boundary line, and an arc of the boundary line joining
them passes over `(0, 1)`. -/
theorem false_of_disc_avoiding_markedFour {n m : ℕ}
    {c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    {a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ}
    (hP : IsMarkedLinkParam (𝓡∂ 2) markedFour c a)
    (hL : (arcBand 2 fun _ => 0) '' bandRect = bandSystemSet c a) (j : Fin m) (e : ℝ)
    (he : |e| = 1) (h : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
    (hcont : ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, h (t, 0) = a j (t, e))
    (hb : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      h p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (EuclideanHalfSpace 2 × ℝ) ∧
        (h p).1 ∉ markedFour) : False := by
  have hsys := hP.1
  have hinj := hsys.2.2.2.1
  have hbd := hsys.2.2.2.2.1 j
  have hca : ContinuousOn (a j) bandRect := (hsys.2.1 j).continuousOn
  have he' : e ∈ Icc (-1 : ℝ) 1 := abs_le.1 he.le
  -- the points of the ends of the band
  have key : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      (a j (t, s)).2 = 0 ∧ (a j (t, s)).1.val 0 = 0 ∧ 5 / 4 ≤ |(a j (t, s)).1.val 1| := by
    intro t ht s hs
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> norm_num
    have hp : (t, s) ∈ bandRect := ⟨ht', hs⟩
    have hmem : a j (t, s) ∈ (arcBand 2 fun _ => 0) '' bandRect := by
      rw [hL]
      exact arc_mem_bandSystemSet c a j hp
    have hbdry := (hbd (t, s) hp).2 ht
    exact ⟨(arcBand_two_boundary hmem hbdry).1, mem_boundary_thickened_iff.1 hbdry,
      (arcBand_two_boundary hmem hbdry).2⟩
  -- each end lies over one of the two marked points `(0, ±2)`, on the side of its point `e`
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∃ s ∈ Icc (-1 : ℝ) 1,
      (0 < (a j (t, e)).1.val 1 → a j (t, s) = (pt 0 2, 0)) ∧
      (¬ 0 < (a j (t, e)).1.val 1 → a j (t, s) = (pt 0 (-2), 0)) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> norm_num
    obtain ⟨p, ⟨hp, hpt, hpB⟩, -⟩ := hP.2.2.1 j t ht
    obtain ⟨t', s⟩ := p
    have hpt' : t' = t := hpt
    subst hpt'
    have hs : s ∈ Icc (-1 : ℝ) 1 := hp.2
    refine ⟨s, hs, ?_⟩
    obtain ⟨k2, k0, k1⟩ := key t' ht s hs
    -- the sign of the second coordinate is constant along the end
    have hg : ContinuousOn (fun s' => (a j (t', s')).1.val 1) (Icc (-1 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s' : ℝ => a j (t', s')) (Icc (-1 : ℝ) 1) :=
        hca.comp (by fun_prop) fun s' hs' => ⟨ht', hs'⟩
      exact continuous_val_one.comp_continuousOn (continuous_fst.comp_continuousOn h1)
    have hne : ∀ s' ∈ Icc (-1 : ℝ) 1, (a j (t', s')).1.val 1 ≠ 0 := by
      intro s' hs' h0'
      have := (key t' ht s' hs').2.2
      rw [h0', abs_zero] at this
      linarith
    have hside : ∀ s' ∈ Icc (-1 : ℝ) 1,
        (0 < (a j (t', -1)).1.val 1 ↔ 0 < (a j (t', s')).1.val 1) := fun s' hs' =>
      lt_iff_lt_of_forall_ne hs'.1 (hg.mono (Icc_subset_Icc_right hs'.2))
        fun u hu => hne u ⟨hu.1, hu.2.trans hs'.2⟩
    have hse : 0 < (a j (t', e)).1.val 1 ↔ 0 < (a j (t', s)).1.val 1 :=
      (hside e he').symm.trans (hside s hs)
    -- the marked point
    have hpt : (a j (t', s)).1 = pt 0 ((a j (t', s)).1.val 1) := by
      have hself := pt_val_self (a j (t', s)).1
      rw [k0] at hself
      exact hself.symm
    rw [hpt] at hpB
    simp only [markedFour, mem_insert_iff, mem_singleton_iff, pt_zero_eq_iff] at hpB
    constructor
    · intro hpos
      have hpos' := hse.1 hpos
      have h2 : (a j (t', s)).1.val 1 = 2 := by
        rcases hpB with h | h | h | h
        · rw [h] at hpos'; norm_num at hpos'
        · rw [h] at k1; norm_num at k1
        · rw [h] at hpos'; norm_num at hpos'
        · exact h
      exact Prod.ext (by rw [hpt, h2]) k2
    · intro hneg
      have hneg' : ¬ 0 < (a j (t', s)).1.val 1 := fun hh => hneg (hse.2 hh)
      have h2 : (a j (t', s)).1.val 1 = -2 := by
        rcases hpB with h | h | h | h
        · rw [h] at k1; norm_num at k1
        · rw [h] at hneg'; norm_num at hneg'
        · exact h
        · rw [h] at hneg'; norm_num at hneg'
      exact Prod.ext (by rw [hpt, h2]) k2
  -- the two ends lie on different sides
  have hopp : 0 < (a j (0, e)).1.val 1 ↔ ¬ 0 < (a j (1, e)).1.val 1 := by
    obtain ⟨s0, hs0, h0p, h0n⟩ := hend 0 (by simp)
    obtain ⟨s1, hs1, h1p, h1n⟩ := hend 1 (by simp)
    have hdis : a j (0, s0) ≠ a j (1, s1) := by
      intro heq
      have := (hinj j j (0, s0) ⟨by norm_num, hs0⟩ (1, s1) ⟨by norm_num, hs1⟩ heq).2
      simp at this
    constructor
    · intro hp0 hp1
      exact hdis ((h0p hp0).trans (h1p hp1).symm)
    · intro hn1
      by_contra hn0
      exact hdis ((h0n hn0).trans (h1n hn1).symm)
  -- the second coordinate along the three sides of the square avoids the value `1`
  set f : ℝ × ℝ → ℝ := fun p => (h p).1.val 1 with hf
  have hfc : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1) :=
    continuous_val_one.comp_continuousOn (continuous_fst.comp_continuousOn hcont)
  have hf1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 → f p ≠ 1 := by
    intro p hp hside h1
    obtain ⟨hbdry, hnot⟩ := hb p hp hside
    apply hnot
    have hx := mem_boundary_thickened_iff.1 hbdry
    have : (h p).1 = pt 0 1 := by
      have hself := pt_val_self (h p).1
      rw [hx, show (h p).1.val 1 = 1 from h1] at hself
      exact hself.symm
    rw [this]
    simp [markedFour]
  have hleft : 1 < f (0, 0) ↔ 1 < f (0, 1) :=
    lt_iff_lt_of_forall_ne (g := fun t => f (0, t)) zero_le_one
      (hfc.comp (by fun_prop) fun t ht => ⟨by norm_num, ht⟩)
      fun t ht => hf1 (0, t) ⟨by norm_num, ht⟩ (Or.inl rfl)
  have htop : 1 < f (0, 1) ↔ 1 < f (1, 1) :=
    lt_iff_lt_of_forall_ne (g := fun t => f (t, 1)) zero_le_one
      (hfc.comp (by fun_prop) fun t ht => ⟨ht, by norm_num⟩)
      fun t ht => hf1 (t, 1) ⟨ht, by norm_num⟩ (Or.inr (Or.inr rfl))
  have hright : 1 < f (1, 0) ↔ 1 < f (1, 1) :=
    lt_iff_lt_of_forall_ne (g := fun t => f (1, t)) zero_le_one
      (hfc.comp (by fun_prop) fun t ht => ⟨by norm_num, ht⟩)
      fun t ht => hf1 (1, t) ⟨by norm_num, ht⟩ (Or.inr (Or.inl rfl))
  have hwalk : 1 < f (0, 0) ↔ 1 < f (1, 0) := hleft.trans (htop.trans hright.symm)
  have e0 : f (0, 0) = (a j (0, e)).1.val 1 := by rw [hf]; simp only; rw [h0 0 (by norm_num)]
  have e1 : f (1, 0) = (a j (1, e)).1.val 1 := by rw [hf]; simp only; rw [h0 1 (by norm_num)]
  rw [e0, e1] at hwalk
  have k0 := (key 0 (by simp) e he').2.2
  have k1 := (key 1 (by simp) e he').2.2
  by_cases hp0 : 0 < (a j (0, e)).1.val 1
  · have hn1 := hopp.1 hp0
    rw [abs_of_pos hp0] at k0
    have : 1 < (a j (1, e)).1.val 1 := hwalk.1 (by linarith)
    exact hn1 (by linarith)
  · have hp1 : 0 < (a j (1, e)).1.val 1 := by
      by_contra hn1
      exact hp0 (hopp.2 hn1)
    rw [abs_of_pos hp1] at k1
    have : 1 < (a j (0, e)).1.val 1 := hwalk.2 (by linarith)
    exact hp0 (by linarith)

end HalfPlaneBand

end Skein
