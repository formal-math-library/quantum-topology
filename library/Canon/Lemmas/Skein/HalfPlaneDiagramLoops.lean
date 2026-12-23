/-
Two loops of the half-plane as stated diagrams, and a deformation between them.
-/
import Canon.Skein.DiagramDegree
import Canon.Skein.NLinkSkein
import Canon.Lemmas.Skein.ReturnArcValue
import Canon.Lemmas.Skein.NLinkEnds
import Canon.Lemmas.Skein.TangleDiagram.Examples
import Canon.Lemmas.Skein.HalfPlaneDiagramArcs
import Canon.Lemmas.Skein.TorusDiagram

/-!
# Loops of the half-plane in diagram position

A closed vertical band over a simple closed regular curve of a surface stands in diagram
position.  In the thickened half-plane this applies to the exchange loop (`Skein.exchangeLoop`)
and to the round loop, the image of the standard flat annulus turned upright
(`Skein.ribbonLoop`) under the coordinate ball `(u, v, w) ↦ ((exp u, v), w)`; the two are joined
by a family of closed vertical bands, all in diagram position.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Criterion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}

/-- **One closed vertical band in diagram position.**  Let the vertical band over the curve `γ`
of the surface, with height `η` and half-width `r`, parametrise a boundary tangle without
rectangles.  If `γ` is differentiable with nonzero velocity and is run through once in each
period `1`, the band stands in diagram position: its shadow has no double point. -/
theorem isDiagramPosition_verticalLoop {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hparam : IsTangleParam I X (fun _ : Fin 1 => verticalBand γ η r)
      (fun j : Fin 0 => j.elim0))
    (hd : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hγ' : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) :
    IsDiagramPosition I X (fun _ : Fin 1 => verticalBand γ η r)
      (fun j : Fin 0 => j.elim0) := by
  have key : ∀ i i' : Fin 1, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, γ t = γ t' →
      (i, t) = (i', t') := by
    intro i i' t ht t' ht' e
    obtain ⟨k, hk⟩ := hinj t t' e
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h2 : (k : ℝ) < 1 := by linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < (1 : ℤ) := by exact_mod_cast h2
    have h5 : k = 0 := by omega
    rw [h5, Int.cast_zero, add_zero] at hk
    exact Prod.ext (Subsingleton.elim _ _) hk.symm
  refine RibbonGrid.isDiagramPosition_closedBands _ (fun _ => γ) hparam (fun _ _ _ _ => rfl)
    (fun _ t ht => ?_) ?_ ?_
  · rw [mfderivWithin_eq_mfderiv
      ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) t (Ico_subset_Icc_self ht)).uniqueMDiffWithinAt (hd t)]
    exact fun h0 => hγ' t (ContinuousLinearMap.ext_ring h0)
  · refine finite_empty.subset ?_
    rintro z ⟨i, i', t, ht, t', ht', hne, hz, hz'⟩
    exact hne (key i i' t ht t' ht' (hz.trans hz'.symm))
  · intro i i' t ht t' ht' hne heq
    exact absurd (key i i' t ht t' ht' heq) hne

end Criterion

variable {L : Type*}

/-- The band of the exchange loop of the half-plane stands in diagram position. -/
theorem isDiagramPosition_exchangeLoop :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
      (fun j : Fin 0 => j.elim0) :=
  isDiagramPosition_verticalLoop (isTangleParam_of_isBandFamily isBandFamily_exchangeLoop _)
    (fun t => (contMDiff_loopCurve.mdifferentiable (by simp)) t) mfderiv_loopCurve_ne_zero
    (fun _ _ e => exists_int_of_loopCurve_eq e)

/-- The exchange loop of the half-plane stands in diagram position. -/
theorem isInDiagramPosition_exchangeLoop : (exchangeLoop L).IsInDiagramPosition := by
  refine ⟨1, 0, _, _, fun j => j.elim0, isDiagramPosition_exchangeLoop, ?_⟩
  refine Prod.ext ?_ (funext fun l => ?_)
  · change bandSet _ = bandSystemSet _ _
    rw [bandSystemSet_fin_zero_right]
  · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
    rw [bandEnds_fin_zero]

variable (L) in
/-- The round loop of the thickened half-plane: the image of the standard flat annulus turned
upright under the coordinate ball `(u, v, w) ↦ ((exp u, v), w)`, as a stated tangle without
ends. -/
def roundLoop : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle _ L (HalfPlaneBand.isBandFamily_halfPlaneBall_tiltedBand (Real.pi / 2))

/-- The bands of the round loop are the image of the standard loop under the coordinate ball. -/
theorem roundLoop_bands : (roundLoop L).1.1 = HalfPlaneBand.halfPlaneBall '' ribbonLoop := by
  change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) =>
    HalfPlaneBand.halfPlaneBall (tiltedBand (Real.pi / 2) p)) = _
  rw [bandSet_comp HalfPlaneBand.halfPlaneBall (fun _ : Fin 1 => tiltedBand (Real.pi / 2)),
    bandSet_tiltedBand_pi_div_two]
  rfl

/-- The round loop has no ends. -/
theorem roundLoop_ends : (roundLoop L).1.2 = fun _ => ∅ := rfl

/-- The band of the round loop is the vertical ribbon of half-width `1/2` over the curve with
the weight `1`. -/
theorem roundLoop_band_eq :
    (fun (_ : Fin 1) (p : ℝ × ℝ) => HalfPlaneBand.halfPlaneBall (tiltedBand (Real.pi / 2) p)) =
      fun _ : Fin 1 => verticalBand (morphCurve 1) (fun _ => 0) (1 / 2) :=
  funext fun _ => verticalBand_morphCurve_one.symm

/-- The vertical ribbon over the curve with the weight `lam ∈ [0, 1]`, of half-width `r > 0`,
stands in diagram position. -/
theorem isDiagramPosition_morphCurve {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : 0 < r) :
    IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun _ : Fin 1 => verticalBand (morphCurve lam) (fun _ => 0) r)
      (fun j : Fin 0 => j.elim0) :=
  isDiagramPosition_verticalLoop
    (isTangleParam_of_isBandFamily (isBandFamily_morphCurve hl hr) _)
    (fun t => ((contMDiff_morphCurve hl).mdifferentiable (by simp)) t)
    (mfderiv_morphCurve_ne_zero hl) (fun _ _ e => exists_int_of_morphCurve_eq hl e)

/-- The round loop of the half-plane stands in diagram position. -/
theorem isInDiagramPosition_roundLoop : (roundLoop L).IsInDiagramPosition := by
  refine ⟨1, 0, fun _ : Fin 1 => verticalBand (morphCurve 1) (fun _ => 0) (1 / 2),
    fun j => j.elim0, fun j => j.elim0,
    isDiagramPosition_morphCurve (right_mem_Icc.2 zero_le_one) (by norm_num), ?_⟩
  refine Prod.ext ?_ (funext fun l => ?_)
  · change bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) =>
      HalfPlaneBand.halfPlaneBall (tiltedBand (Real.pi / 2) p)) = bandSystemSet _ _
    rw [bandSystemSet_fin_zero_right, roundLoop_band_eq]
  · change (∅ : Set (EuclideanHalfSpace 2 × ℝ)) = bandEnds _ _ l
    rw [bandEnds_fin_zero]

/-- A stated tangle of the half-plane with no point over the boundary is positively ordered. -/
theorem isPositivelyOrdered_of_forall_fst_ne_zero
    {T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)} (h : ∀ p ∈ T.1.1, p.1.1 0 ≠ 0) :
    T.IsPositivelyOrdered halfPlaneOrientation := by
  rintro p hp q hq hpq
  exact absurd (HalfPlaneBoundary.val_zero_eq_zero_of_boundaryPrecedes hpq).1 (h p hp)

/-- The round loop has no point over the boundary of the half-plane. -/
theorem roundLoop_fst_ne_zero (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ (roundLoop L).1.1) :
    p.1.1 0 ≠ 0 := by
  have hp' : p ∈ bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) =>
      HalfPlaneBand.halfPlaneBall (tiltedBand (Real.pi / 2) p)) := hp
  rw [roundLoop_band_eq, bandSet_verticalBand_fin_one] at hp'
  obtain ⟨t, e, -⟩ := hp'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [e, morphCurve_val_zero h1]
  exact (morphX_pos h1 (Real.neg_one_le_cos _)).ne'

/-- The class of the round loop in the stated skein module of the half-plane is `-(q² + q⁻²)`
times the class of the empty tangle, with `q = r²`. -/
theorem StatedSkein.mk_roundLoop (R : Type*) [CommRing R] (r : Rˣ) :
    StatedSkein.mk halfPlaneOrientation R r (roundLoop ℤˣ) =
      (-((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4)) •
        StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  have h : StatedSkein.mk halfPlaneOrientation R r (roundLoop ℤˣ) =
      StatedSkein.mk halfPlaneOrientation R r (flatLoop ℤˣ) :=
    StatedSkein.mk_eq_of_isotopic (isotopic_linkTangle_tiltedBand (Real.pi / 2) 0)
  rw [h, StatedSkein.mk_loop isTrivialLoopUnion_flatLoop, ← neg_smul]
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e2, Units.val_pow_eq_pow_val]
  congr 1
  ring

/-- **The exchange loop is deformed into the round loop through diagrams.**  There is a smooth
family of closed vertical bands of the thickened half-plane, each in diagram position, which
starts with the band of the exchange loop and ends with the band of the round loop. -/
theorem exists_diagramFamily_exchangeLoop_roundLoop :
    ∃ c : ℝ → Fin 1 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ,
      IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c (fun _ (j : Fin 0) => j.elim0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsDiagramPosition (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (c u) (fun j : Fin 0 => j.elim0)) ∧
      bandSet (c 0) = (exchangeLoop L).1.1 ∧ bandSet (c 1) = (roundLoop L).1.1 := by
  have hmem : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hr : ∀ u : ℝ,
      0 < (1 - Real.smoothTransition u) * (1 / 4) + Real.smoothTransition u * (1 / 2) :=
    fun u => mean_pos (hmem u) (by norm_num) (by norm_num)
  refine ⟨fun u _ => verticalBand (morphCurve (Real.smoothTransition u)) (fun _ => 0)
      ((1 - Real.smoothTransition u) * (1 / 4) + Real.smoothTransition u * (1 / 2)),
    ⟨fun _ => contMDiff_morphFamily, fun j => j.elim0⟩,
    fun u _ => isDiagramPosition_morphCurve (hmem u) (hr u), ?_, ?_⟩
  · change _ = bandSet (fun _ : Fin 1 => verticalBand loopCurve (fun _ => 0) (1 / 4))
    simp only [Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [bandSet_verticalBand_fin_one, bandSet_verticalBand_fin_one]
    ext p
    constructor
    · rintro ⟨t, e, h⟩
      exact ⟨1 / 2 - t, by rw [e, morphCurve_zero], h⟩
    · rintro ⟨t, e, h⟩
      refine ⟨1 / 2 - t, ?_, h⟩
      rw [morphCurve_zero, e]
      congr 1
      ring
  · change _ = bandSet (fun (_ : Fin 1) (p : ℝ × ℝ) =>
      HalfPlaneBand.halfPlaneBall (tiltedBand (Real.pi / 2) p))
    simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add]
    rw [roundLoop_band_eq]

end Skein
