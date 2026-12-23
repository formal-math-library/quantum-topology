/-
A ring which slides over a pillar in a pierced slab of `ℝ³`.
-/
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.PillarParity
import Canon.Lemmas.Skein.PillarSlide
import Canon.Lemmas.Skein.RelativeClosed
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Topology.SqrtLoop

/-!
# A ring slides over a pillar

In the pierced slab of `Skein.PillarSlide` a flat ring around the hole is moved sideways until it
lies beside the hole.  On its way it crosses the pillar, and its centre line crosses the cocore
once: without framed points, the ring around the hole slides over the pillar to the ring beside it
(`Skein.PillarSlide.isArcSlide_ring`).

The two rings have different classes in the skein module of the interior of the pierced slab: the
function `x + i y` has a continuous square root along the second one but not along the first one
(`Skein.PillarSlide.exists_ring_mk_ne`).  So this slide gives a relation that does not hold in the
pierced slab.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein.PillarSlide

open SlabBand

/-- The flat band of radii between `2/3` and `5/6` around the point `(c, 0, 0)` in the plane
`z = 0`. -/
def ringBand (c : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 / 4 + p.2 / 12) * cos (2 * π * p.1) + c, (3 / 4 + p.2 / 12) * sin (2 * π * p.1), 0]

@[simp]
theorem ringBand_apply_zero (c s t : ℝ) :
    ringBand c (s, t) 0 = (3 / 4 + t / 12) * cos (2 * π * s) + c := by
  simp [ringBand]

@[simp]
theorem ringBand_apply_one (c s t : ℝ) :
    ringBand c (s, t) 1 = (3 / 4 + t / 12) * sin (2 * π * s) := by
  simp [ringBand]

@[simp]
theorem ringBand_apply_two (c : ℝ) (p : ℝ × ℝ) : ringBand c p 2 = 0 := by
  simp [ringBand]

/-- The rings depend smoothly on their centre and their parameters. -/
theorem contDiff_ringBand : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ringBand q.1 q.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (3 / 4 + q.2.2 / 12) * cos (2 * π * q.2.1) + q.1
    exact ((by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 3 / 4 + q.2.2 / 12).mul
      (contDiff_cos.comp (by fun_prop))).add contDiff_fst
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (3 / 4 + q.2.2 / 12) * sin (2 * π * q.2.1)
    exact (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => 3 / 4 + q.2.2 / 12).mul
      (contDiff_sin.comp (by fun_prop))
  · exact contDiff_const

/-- The ring around `(c, 0, 0)` is a closed band. -/
theorem isBandFamily_ringBand (c : ℝ) :
    IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun _ : Fin 1 => ringBand c := by
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 / 2 : ℝ) • p + EuclideanSpace.single 0 c
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    (2 : ℝ) • (p - EuclideanSpace.single 0 c)
  have hf : ContDiff ℝ ∞ f := (contDiff_id.const_smul _).add contDiff_const
  have hg : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).const_smul _
  have hgf : Function.LeftInverse g f := fun p => by
    simp [f, g, smul_smul]
  have h0 : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun (_ : Fin 1) (p : ℝ × ℝ) =>
      tiltedBand 0 (widthAffine 0 (1 / 3) p) :=
    bandConditions_comp_widthAffine (W := {t : ℝ | |t| ≤ 1}) (W' := {t : ℝ | |t| ≤ 1})
      (isBandFamily_tiltedBand 0) id (fun _ => 0) (fun _ => 1 / 3) (fun _ => by norm_num)
      (fun _ t ht => by
        have h := abs_le.1 (show |t| ≤ 1 from ht)
        show |0 + 1 / 3 * t| ≤ 1
        exact abs_le.2 ⟨by linarith, by linarith⟩) fun i j _ _ _ _ _ _ => Subsingleton.elim i j
  have h := h0.comp_of_injOn hf.contMDiff hgf.injective.injOn
    (fun x _ => injective_mfderiv_of_leftInverse (hf.contMDiff.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (by simp)) hgf)
    fun x _ => BoundarylessManifold.isInteriorPoint
  have he : (fun (_ : Fin 1) (p : ℝ × ℝ) => f (tiltedBand 0 (widthAffine 0 (1 / 3) p))) =
      fun _ => ringBand c := by
    funext _ ⟨s, t⟩
    ext i
    fin_cases i <;> simp [f, tiltedBand] <;> ring
  rwa [he] at h

/-- The radii of the rings lie between `2/3` and `5/6`. -/
theorem ringBand_radius_mem {t : ℝ} (ht : |t| ≤ 1) :
    2 / 3 ≤ 3 / 4 + t / 12 ∧ 3 / 4 + t / 12 ≤ 5 / 6 := by
  have h := abs_le.1 ht
  exact ⟨by linarith, by linarith⟩

/-- The coordinates of a point of a ring around `(c, 0, 0)` differ from those of the centre by at
most `5/6`. -/
theorem abs_ringBand_le {s t : ℝ} (c : ℝ) (ht : |t| ≤ 1) :
    |ringBand c (s, t) 0 - c| ≤ 5 / 6 ∧ |ringBand c (s, t) 1| ≤ 5 / 6 := by
  obtain ⟨h1, h2⟩ := ringBand_radius_mem ht
  rw [ringBand_apply_zero, ringBand_apply_one, add_sub_cancel_right, abs_mul, abs_mul,
    abs_of_pos (show 0 < 3 / 4 + t / 12 by linarith)]
  exact ⟨(mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)).trans h2,
    (mul_le_of_le_one_right (by linarith) (abs_sin_le_one _)).trans h2⟩

/-- The ring around the hole and the ring beside it lie in the interior of the pierced slab. -/
theorem ringBand_mem_interior_pierced {c : ℝ} (hc : c = 0 ∨ c = 3 / 2) {s t : ℝ} (ht : |t| ≤ 1) :
    ringBand c (s, t) ∈ interior pierced := by
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ 1 / 4 < p 0 * p 0 + p 1 * p 1} ⊆
      interior pierced :=
    interior_maximal (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2⟩) isOpen_openPierced
  refine hsub ?_
  obtain ⟨h1, h2⟩ := ringBand_radius_mem ht
  obtain ⟨h3, -⟩ := abs_ringBand_le (s := s) c ht
  rw [abs_le] at h3
  rcases hc with rfl | rfl
  · refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    have h : ringBand 0 (s, t) 0 * ringBand 0 (s, t) 0 + ringBand 0 (s, t) 1 * ringBand 0 (s, t) 1 =
        (3 / 4 + t / 12) * (3 / 4 + t / 12) := by
      rw [ringBand_apply_zero, ringBand_apply_one]
      linear_combination (3 / 4 + t / 12) * (3 / 4 + t / 12) * cos_sq_add_sin_sq (2 * π * s)
    rw [h]
    nlinarith
  · refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    nlinarith [mul_self_nonneg (ringBand (3 / 2) (s, t) 1)]

/-- In the middle of the way from the hole to its side, the centre line of the ring runs through the
origin. -/
theorem ringBand_half : ringBand (3 / 2 * (1 / 2)) (1 / 2, 0) = 0 := by
  have h : 2 * π * (1 / 2) = π := by ring
  ext i
  fin_cases i
  · exact (ringBand_apply_zero _ _ _).trans (by rw [h, cos_pi, PiLp.zero_apply]; norm_num)
  · exact (ringBand_apply_one _ _ _).trans (by rw [h, sin_pi, mul_zero, PiLp.zero_apply])
  · exact ringBand_apply_two _ _

/-- The centre line of the ring moved from the hole to its side crosses the cocore of the pillar
transversely, in the middle of its way. -/
theorem crossesCocoreAt_ringBand :
    CrossesCocoreAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pillarMap
      (fun q => ringBand (3 / 2 * q.1) (q.2, 0)) (1 / 2, 1 / 2) := by
  set c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => ringBand (3 / 2 * q.1) (q.2, 0) with hc
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardCocore := by simp [standardCocore]
  have hcos : cos (2 * π * (1 / 2)) = -1 := by
    rw [show 2 * π * (1 / 2) = π by ring, cos_pi]
  have hsin : sin (2 * π * (1 / 2)) = 0 := by
    rw [show 2 * π * (1 / 2) = π by ring, sin_pi]
  have hd : DifferentiableAt ℝ c (1 / 2, 1 / 2) :=
    ((contDiff_ringBand.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (3 / 2 * q.1, q.2, (0 : ℝ)))).differentiable (by simp)).differentiableAt
  -- the derivatives along the two axes
  have hline : ∀ {v : ℝ × ℝ} {w : EuclideanSpace ℝ (Fin 3)} {ℓ : ℝ → ℝ × ℝ} {τ : ℝ},
      HasDerivAt ℓ v τ → ℓ τ = (1 / 2, 1 / 2) →
      (∀ k, HasDerivAt (fun τ => c (ℓ τ) k) (w k) τ) → fderiv ℝ c (1 / 2, 1 / 2) v = w := by
    intro v w ℓ τ hℓ he h
    have h1 : HasFDerivAt c (fderiv ℝ c (1 / 2, 1 / 2)) (ℓ τ) := he ▸ hd.hasFDerivAt
    ext k
    exact ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ
      (h1.comp_hasDerivAt τ hℓ)).unique (h k)
  have hu : fderiv ℝ c (1 / 2, 1 / 2) (1, 0) = EuclideanSpace.single 0 (3 / 2) := by
    refine hline ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const _ _)) rfl fun k => ?_
    fin_cases k
    · simpa [c] using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul (3 / 2)).const_add
        (3 / 4 * cos (2 * π * (1 / 2)))
    · simpa [c] using hasDerivAt_const (1 / 2 : ℝ) (3 / 4 * sin (2 * π * (1 / 2)))
    · simpa [c] using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
  have hs : fderiv ℝ c (1 / 2, 1 / 2) (0, 1) = EuclideanSpace.single 1 (-(3 / 2 * π)) := by
    have hl : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * π)
    refine hline ((hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)).prodMk (hasDerivAt_id _)) rfl
      fun k => ?_
    fin_cases k
    · have h := ((hl.cos.const_mul (3 / 4)).add_const (3 / 2 * (1 / 2)))
      rw [hsin] at h
      simpa [c] using h
    · have h := hl.sin.const_mul (3 / 4)
      rw [hcos, show 3 / 4 * (-1 * (2 * π)) = -(3 / 2 * π) by ring] at h
      simpa [c] using h
    · simpa [c] using hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
  have hz : fderivWithin ℝ pillarMap standardHandle 0 (EuclideanSpace.single 2 1) =
      EuclideanSpace.single (2 : Fin 3) (3 : ℝ) := by
    have hp : HasFDerivAt pillarMap (fderiv ℝ pillarMap 0)
        ((0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      rw [zero_smul]
      exact (contDiff_pillarMap.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h1 := hp.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rw [one_smul] at h1
    have hu : UniqueDiffWithinAt ℝ standardHandle (0 : EuclideanSpace ℝ (Fin 3)) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.1
        (uniqueMDiffOn_solidCylinder 0 (standardCocore_subset h0))
    rw [fderivWithin_eq_fderiv hu (contDiff_pillarMap.differentiable (by simp)).differentiableAt]
    refine h1.unique ?_
    have h2 : (pillarMap ∘ fun τ : ℝ => id τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        fun τ => τ • EuclideanSpace.single (2 : Fin 3) (3 : ℝ) := by
      funext τ
      ext i
      fin_cases i <;> simp [pillarMap, mul_comm]
    rw [h2]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 3) (3 : ℝ))
  refine ⟨0, h0, ?_, ?_⟩
  · refine Eq.trans ?_ ringBand_half.symm
    ext i
    fin_cases i <;> simp
  · rw [mfderiv_eq_fderiv, mfderivWithin_eq_fderivWithin]
    have h : LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 3) (3 / 2 : ℝ),
        EuclideanSpace.single 1 (-(3 / 2 * π)), EuclideanSpace.single 2 3] := by
      refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
      have hk := fun k : Fin 3 => congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x k) hg
      have h0 := hk 0
      have h1 := hk 1
      have h2 := hk 2
      simp [Fin.sum_univ_three] at h0 h1 h2
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    rw [← hu, ← hs, ← hz] at h
    exact h

/-- **A ring slides over the pillar.**  Without framed points, the flat ring around the hole of the
pierced slab slides over the pillar to the flat ring beside the hole. -/
theorem isArcSlide_ring (ξ : Fin 0 → ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsArcSlide (Manifold.Orientation.euclidean 3) pierced (standardBall ∩ standardCylinder)
      {p | p 0 * p 0 + p 1 * p 1 = 1 / 4 ∧ p 2 = 0} ξ
      (bandSet fun _ : Fin 1 => ringBand 0) (bandSet fun _ : Fin 1 => ringBand (3 / 2)) := by
  -- a ring in the interior of a region is a relative framed link
  have hsys : ∀ (N : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ),
      (∀ s t, |t| ≤ 1 → ringBand c (s, t) ∈ interior N) →
        IsRelBandSystem 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) N ξ (fun _ : Fin 1 => ringBand c)
          (fun j : Fin 0 => j.elim0) := fun N c h =>
    isRelBandSystem_fin_zero_iff.2 ⟨isBandFamily_ringBand c, fun _ => h, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun i => i.elim0⟩
  have hrel : ∀ c : ℝ, c = 0 ∨ c = 3 / 2 → IsRelLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) pierced ξ
      (bandSet fun _ : Fin 1 => ringBand c) := fun c hc =>
    ⟨1, 0, _, fun j => j.elim0, hsys pierced c fun _ _ ht => ringBand_mem_interior_pierced hc ht, by
      rw [arcSet_elim0, union_empty]⟩
  obtain ⟨U, hU, -, hcube⟩ := exists_isHandleNhd_pillar
  -- the moving ring stays in the plane `z = 0` near the pillar
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t : ℝ, |t| ≤ 1 →
      |ringBand (3 / 2 * u) (s, t) 0| ≤ 5 / 2 ∧ |ringBand (3 / 2 * u) (s, t) 1| ≤ 5 / 2 := by
    intro u hu s t ht
    obtain ⟨h0, h1⟩ := abs_ringBand_le (s := s) (3 / 2 * u) ht
    rw [abs_le] at h0
    exact ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, h1.trans (by norm_num)⟩
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | |p 0| < 4 ∧ |p 2| < 3} ⊆
      interior (pierced ∪ standardBall ∩ standardCylinder) := by
    refine interior_maximal (fun p hp => ?_)
      ((isOpen_lt (SlabBand.continuous_apply 0).abs continuous_const).inter
        (isOpen_lt (SlabBand.continuous_apply 2).abs continuous_const))
    by_cases hc : 1 / 4 ≤ p 0 * p 0 + p 1 * p 1
    · exact Or.inl ⟨hp.1.le, hc⟩
    · refine Or.inr ⟨(mem_standardBall_iff p).2 ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, hp.2.le⟩,
        (not_le.1 hc).le⟩ <;>
      nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]
  have hU' : ∀ u ∈ Icc (0 : ℝ) 1, bandSet (fun _ : Fin 1 => ringBand (3 / 2 * u)) ⊆ U := by
    rintro u hu _ ⟨-, s, t, ht, rfl⟩
    obtain ⟨h0, h1⟩ := hmem u hu s t ht
    exact hcube _ h0 h1 (by rw [ringBand_apply_two]; norm_num)
  have hcore : ∀ (u : ℝ) (a : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      relCoreSet (fun _ : Fin 1 => ringBand (3 / 2 * u)) a =
        range fun s => ringBand (3 / 2 * u) (s, 0) := by
    intro u a
    ext x
    exact ⟨fun h => h.elim (fun ⟨_, s, h⟩ => ⟨s, h⟩) fun ⟨j, _⟩ => j.elim0,
      fun ⟨s, h⟩ => Or.inl ⟨0, s, h⟩⟩
  -- the centre line meets the cocore only at the origin, at the time `1/2`
  have haxis : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      ringBand (3 / 2 * u) (s, 0) ∈ pillarMap '' standardCocore →
        u = 1 / 2 ∧ ringBand (3 / 2 * u) (s, 0) = 0 := by
    rintro u hu s ⟨p, ⟨h0, h1, -⟩, hp⟩
    have e0 : ringBand (3 / 2 * u) (s, 0) 0 = 0 := by rw [← hp, pillarMap_apply_zero, h0, zero_div]
    have e1 : ringBand (3 / 2 * u) (s, 0) 1 = 0 := by rw [← hp, pillarMap_apply_one, h1, zero_div]
    refine ⟨?_, ?_⟩
    · rw [ringBand_apply_zero] at e0
      rw [ringBand_apply_one] at e1
      have hsin : sin (2 * π * s) = 0 := by linarith
      have hcs := cos_sq_add_sin_sq (2 * π * s)
      have hcos : cos (2 * π * s) = -(2 * u) := by linarith
      rw [hsin, hcos] at hcs
      have h : (2 * u - 1) * (2 * u + 1) = 0 := by linear_combination hcs
      rcases mul_eq_zero.1 h with h | h <;> linarith [hu.1]
    · ext i
      fin_cases i
      · exact e0
      · exact e1
      · exact ringBand_apply_two _ _
  refine ⟨⟨isTwoHandle_pillar, rfl⟩, hrel 0 (Or.inl rfl), hrel (3 / 2) (Or.inr rfl), pillarMap,
    isHandleParam_pillar, 1, 0, fun u _ => ringBand (3 / 2 * u), fun _ j => j.elim0, fun _ => ?_,
    fun j => j.elim0, fun u hu => ?_, ?_, ?_, ⟨U, hU, fun i => i.elim0, fun u hu => ?_⟩, 1 / 2,
    by norm_num, fun u hu hne => ?_, ⟨0, ?_⟩, Or.inl ⟨0, 1 / 2, crossesCocoreAt_ringBand⟩⟩
  · exact (contDiff_ringBand.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (3 / 2 * q.1, q.2))).contMDiff
  · refine hsys _ _ fun s t ht => hsub ⟨?_, ?_⟩
    · exact (hmem u hu s t ht).1.trans_lt (by norm_num)
    · rw [ringBand_apply_two]
      norm_num
  · rw [arcSet_elim0, union_empty]
    exact congrArg (fun c => bandSet fun _ : Fin 1 => ringBand c) (mul_zero _).symm
  · rw [arcSet_elim0, union_empty]
    exact congrArg (fun c => bandSet fun _ : Fin 1 => ringBand c) (mul_one _).symm
  · rw [arcSet_elim0, union_empty, sdiff_eq_empty.2 (hU' u hu)]
    have h0 := hU' 0 (by norm_num)
    rw [mul_zero] at h0
    exact (sdiff_eq_empty.2 h0).symm
  · rw [hcore, disjoint_left]
    rintro _ ⟨s, rfl⟩ h
    exact hne (haxis u hu s h).1
  · rw [hcore]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, h⟩
      exact (haxis _ (by norm_num) s h).2
    · rintro _ rfl
      exact ⟨⟨1 / 2, ringBand_half⟩, 0, by simp [standardCocore], by ext i; fin_cases i <;> simp⟩

/-- The ring around the hole and the ring beside it have different classes in the skein module of
the interior `U` of the pierced slab, over a ring in which `2 ≠ 0`, for `A + A⁻¹ = 1`: the sign
functional of the function `-(x + i y)` has the value `-1` on the first class and `1` on the
second. -/
theorem exists_ring_mk_ne {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hU : (U : Set (EuclideanSpace ℝ (Fin 3))) = interior pierced) (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    ∃ K₀ K₁ : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U,
      Subtype.val '' (K₀ : Set U) = (bandSet fun _ : Fin 1 => ringBand 0) ∧
      Subtype.val '' (K₁ : Set U) = (bandSet fun _ : Fin 1 => ringBand (3 / 2)) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₀ ≠
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₁ := by
  let u : U → ℂ := fun p => -planeCoord (p : EuclideanSpace ℝ (Fin 3))
  have hu : Continuous u := (planeCoord.continuous.comp continuous_subtype_val).neg
  have hne : ∀ p, u p ≠ 0 := fun p h => by
    obtain ⟨h0, h1⟩ := planeCoord_eq_zero_iff.1 (neg_eq_zero.1 h)
    have hp := (interior_subset (hU ▸ p.2 : (p : EuclideanSpace ℝ (Fin 3)) ∈ interior pierced) :
      (p : EuclideanSpace ℝ (Fin 3)) ∈ pierced).2
    rw [h0, h1] at hp
    norm_num at hp
  -- the two rings as framed links of the interior
  have hK : ∀ c : ℝ, c = 0 ∨ c = 3 / 2 → ∃ (b : Fin 1 → ℝ × ℝ → U)
      (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) U),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
        (∀ s t, |t| ≤ 1 → (b 0 (s, t) : EuclideanSpace ℝ (Fin 3)) = ringBand c (s, t)) ∧
        (K : Set U) = bandSet b ∧
        Subtype.val '' (K : Set U) = bandSet fun _ : Fin 1 => ringBand c := by
    intro c hc
    obtain ⟨b, hb, hbeq⟩ := (isBandFamily_ringBand c).exists_opens (U := U)
      fun _ s t ht => SetLike.mem_coe.1 (hU ▸ ringBand_mem_interior_pierced hc ht)
    exact ⟨b, ⟨bandSet b, 1, b, hb, rfl⟩, hb, fun s t ht => hbeq 0 s t ht, rfl,
      image_val_bandSet hbeq⟩
  obtain ⟨b₀, K₀, hb₀, hv₀, hK₀, hL₀⟩ := hK 0 (Or.inl rfl)
  obtain ⟨b₁, K₁, hb₁, hv₁, hK₁, hL₁⟩ := hK (3 / 2) (Or.inr rfl)
  have h₀ : K₀.sqrtSign u = -1 := by
    rw [K₀.sqrtSign_eq_prod_band hb₀ hK₀, Fin.prod_univ_one]
    refine pieceSign_of_not_hasSqrtOn (SqrtSection.not_hasSqrtOn_of_half_period
      (γ := fun s => b₀ 0 (s, 0)) ((hb₀.continuous 0).comp (continuous_id.prodMk continuous_const))
      (fun s => ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩) (fun s => hb₀.2.1 0 s 0) (fun s => ?_)
      fun s => hne _)
    show -planeCoord (b₀ 0 (s + 1 / 2, 0)) = -(-planeCoord (b₀ 0 (s, 0)))
    have hr : ringBand 0 (s + 1 / 2, 0) = -ringBand 0 (s, 0) := by
      have h : 2 * π * (s + 1 / 2) = 2 * π * s + π := by ring
      ext i
      fin_cases i
      · exact (ringBand_apply_zero _ _ _).trans (by
          rw [h, cos_add_pi, PiLp.neg_apply, Fin.zero_eta, ringBand_apply_zero]; ring)
      · exact (ringBand_apply_one _ _ _).trans (by
          rw [h, sin_add_pi, PiLp.neg_apply, Fin.mk_one, ringBand_apply_one]; ring)
      · exact (ringBand_apply_two _ _).trans (by simp)
    rw [hv₀ _ _ (by norm_num), hv₀ _ _ (by norm_num), hr, map_neg]
  have h₁ : K₁.sqrtSign u = 1 := by
    rw [K₁.sqrtSign_eq_prod_band hb₁ hK₁, Fin.prod_univ_one]
    refine pieceSign_of_hasSqrtOn (SqrtSection.hasSqrtOn_of_neg_mem_slitPlane hu.continuousOn ?_)
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    have ht' : |t| ≤ 1 := abs_le.2 ht
    have h := abs_le.1 (abs_ringBand_le (s := s) (3 / 2) ht').1
    refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    show 0 < (- -planeCoord (b₁ 0 (s, t))).re
    rw [neg_neg, hv₁ s t ht']
    have hre : ∀ p, (planeCoord p).re = p 0 := fun p => by simp [planeCoord]
    rw [hre]
    linarith [h.1]
  refine ⟨K₀, K₁, hL₀, hL₁, fun hcon => h2 ?_⟩
  have h := congrArg (SkeinModule.sqrtSignHom _ R A u hu hne hA) hcon
  rw [SkeinModule.sqrtSignHom_mk, SkeinModule.sqrtSignHom_mk, h₀, h₁] at h
  push_cast at h
  linear_combination -h

end Skein.PillarSlide
