/-
The parametrisation of a neighbourhood of an interior edge of a smooth ideal triangulation,
corrected along the edge.
-/
import Canon.Lemmas.Surface.FlatComparison.EdgeParam

/-!
# The corrected parametrisation of a neighbourhood of an interior edge

The parametrisation `Surface.IdealTriangulation.edgeParam` of a neighbourhood of an interior
edge of a smooth ideal triangulation is smooth on each side of the edge, but the two sides need
not fit smoothly.  By the seam lemma `Manifold.Seam.exists_homeomorph_isLocalDiffeomorphAt` they
do after the side of the chosen face has been reparametrised.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.exists_isCollarCorrection_edgeParam`: there is a
  homeomorphism `J` of the plane, a collar correction (`Surface.IsCollarCorrection`: it preserves
  `Surface.stripRegion` and the upper half-plane and is the identity on and below the line and
  outside the collar `Surface.stripCollar`), such that `lam.edgeParam f k hb ∘ J` is smooth with
  bijective differential at every point of `Surface.stripRegion`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Surface

namespace IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] {F E : Type*}
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {lam : IdealTriangulation S F E}
  [hs : Fact (SideLeTwo lam.side)] (f : F) (k : Fin 3) (hb : ¬ IsBoundarySide lam.side f k)

/-- **The corrected parametrisation of a neighbourhood of an interior edge.**  For a side of a
face of a smooth ideal triangulation glued to another side, there is a collar correction `J`
(a homeomorphism of the plane which preserves the domain `Surface.stripRegion` of the
parametrisation `lam.edgeParam f k hb` of a neighbourhood of the edge and the upper half-plane,
and is the identity on and below the line and outside the collar `Surface.stripCollar` of the
line) such that the parametrisation composed with `J` is smooth with bijective differential at
every point of its domain, the points of the line included. -/
theorem IsSmooth.exists_isCollarCorrection_edgeParam (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ J : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsCollarCorrection J ∧
      ∀ p ∈ stripRegion,
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => lam.edgeParam f k hb (J p)) p ∧
        Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p => lam.edgeParam f k hb (J p)) p) := by
  obtain ⟨H, hH, hHs, hHV, hsign, hHline, hloc⟩ :=
    Manifold.Seam.exists_homeomorph_isLocalDiffeomorphAt (lam.edgeParam f k hb)
      mk_zero_mem_stripRegion (h.contMDiffOn_edgeParam_lower f k hb)
      (h.contMDiffOn_edgeParam_upper f k hb)
      (fun p hp hp0 => h.bijective_mfderivWithin_edgeParam_lower f k hb hp hp0)
      (fun s => h.bijective_mfderivWithin_edgeParam_upper f k hb (mk_zero_mem_stripRegion s)
        le_rfl)
      (fun s => lam.isInteriorPoint_edgeParam f k hb (mk_zero_mem_stripRegion s))
      isOpen_stripCollar mk_zero_mem_stripCollar
  -- the correction preserves the two half-planes and fixes the line
  have hnn : ∀ p : ℝ × ℝ, 0 ≤ (H p).2 ↔ 0 ≤ p.2 := fun p => by
    rw [← sign_nonneg_iff, hsign p, sign_nonneg_iff]
  have hnn' : ∀ p : ℝ × ℝ, 0 ≤ (H.symm p).2 ↔ 0 ≤ p.2 := fun p => by
    have h1 := hnn (H.symm p)
    rw [H.apply_symm_apply] at h1
    exact h1.symm
  have hpos' : ∀ p : ℝ × ℝ, 0 < p.2 → 0 < (H.symm p).2 := fun p hp => by
    have h1 := hsign (H.symm p)
    rw [H.apply_symm_apply, sign_eq_one_iff.2 hp] at h1
    exact sign_eq_one_iff.1 h1.symm
  have hline : ∀ p : ℝ × ℝ, 0 = p.2 → H p = p := fun p hp => by
    have h1 : p = (p.1, 0) := Prod.ext rfl hp.symm
    rw [h1]
    exact hHline p.1
  have hline' : ∀ p : ℝ × ℝ, 0 = p.2 → H.symm p = p := fun p hp =>
    H.symm_apply_eq.2 (hline p hp).symm
  -- the correction and its inverse are the identity outside the collar and preserve the collar
  have hfix : ∀ p ∉ stripCollar, H.symm p = p := fun p hp =>
    H.symm_apply_eq.2 (hHV p hp).symm
  have hcol : ∀ p ∈ stripCollar, H.symm p ∈ stripCollar := fun p hp => by
    by_contra hc
    have h1 := hHV _ hc
    rw [H.apply_symm_apply] at h1
    exact hc (h1 ▸ hp)
  let J : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => if 0 ≤ p.2 then H.symm p else p
      invFun := fun p => if 0 ≤ p.2 then H p else p
      left_inv := fun p => by
        by_cases hp : 0 ≤ p.2
        · simp only [if_pos hp, if_pos ((hnn' p).2 hp), H.apply_symm_apply]
        · simp only [if_neg hp]
      right_inv := fun p => by
        by_cases hp : 0 ≤ p.2
        · simp only [if_pos hp, if_pos ((hnn p).2 hp), H.symm_apply_apply]
        · simp only [if_neg hp]
      continuous_toFun := Continuous.if_le H.symm.continuous continuous_id continuous_const
        continuous_snd hline'
      continuous_invFun := Continuous.if_le H.continuous continuous_id continuous_const
        continuous_snd hline }
  have hJ : ∀ p, J p = if 0 ≤ p.2 then H.symm p else p := fun p => rfl
  have hstrip : ∀ p, J p ∈ stripRegion ↔ p ∈ stripRegion := by
    intro p
    rw [hJ]
    split_ifs with h0
    · by_cases hc : p ∈ stripCollar
      · exact iff_of_true (stripCollar_subset_stripRegion (hcol p hc))
          (stripCollar_subset_stripRegion hc)
      · rw [hfix p hc]
    · exact Iff.rfl
  refine ⟨J, ⟨hstrip, fun p => ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · rw [hJ]
    split_ifs with h0
    · exact iff_of_true ((hnn' p).2 h0) h0
    · exact Iff.rfl
  · rw [hJ]
    split_ifs with h0
    · rcases hp with hp | hp
      · exact hfix p hp
      · exact hline' p (le_antisymm h0 hp)
    · rfl
  · rcases lt_trichotomy p.2 0 with h0 | h0 | h0
    · -- below the line nothing is changed
      have hev : (fun p => lam.edgeParam f k hb (J p)) =ᶠ[𝓝 p] lam.edgeParam f k hb := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h0] with p' hp'
        rw [hJ, if_neg (not_le.2 hp')]
      refine ⟨(h.contMDiffAt_edgeParam f k hb hp h0.ne).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq]
      exact h.bijective_mfderiv_edgeParam f k hb hp h0.ne
    · -- on the line: the seam lemma
      have hp' : p = (p.1, 0) := Prod.ext rfl h0
      have hfun : (fun p => lam.edgeParam f k hb (J p)) = fun p : ℝ × ℝ =>
          if 0 ≤ p.2 then lam.edgeParam f k hb (H.symm p) else lam.edgeParam f k hb p := by
        funext p'
        rw [hJ]
        split_ifs <;> rfl
      have hl := hloc p.1
      rw [← hfun, ← hp'] at hl
      exact ⟨hl.contMDiffAt, (hl.mfderivToContinuousLinearEquiv (by simp)).bijective⟩
    · -- above the line: the parametrisation composed with a diffeomorphism
      have hev : (fun p => lam.edgeParam f k hb (J p)) =ᶠ[𝓝 p]
          lam.edgeParam f k hb ∘ H.symm := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h0] with p' hp'
        rw [hJ, if_pos (le_of_lt hp')]
        rfl
      have hq : H.symm p ∈ stripRegion := by
        have h1 := (hstrip p).2 hp
        rwa [hJ, if_pos h0.le] at h1
      have hq0 : (H.symm p).2 ≠ 0 := (hpos' p h0).ne'
      have hHd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ H.symm p := hHs.contMDiff.contMDiffAt
      have hqd := h.contMDiffAt_edgeParam f k hb hq hq0
      refine ⟨(hqd.comp p hHd).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.mfderiv_eq, mfderiv_comp p (hqd.mdifferentiableAt (by simp))
        (hHd.mdifferentiableAt (by simp))]
      refine (h.bijective_mfderiv_edgeParam f k hb hq hq0).comp ?_
      exact Manifold.bijective_mfderiv_of_leftInverse (hHd.mdifferentiableAt (by simp))
        (hH.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
        (Filter.Eventually.of_forall H.apply_symm_apply) rfl

end IdealTriangulation

end Surface
