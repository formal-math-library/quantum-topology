/-
A framing of a multicurve in the section can be taken collared.
-/
import Canon.Lemmas.Analysis.EndInverse
import Canon.Lemmas.Skein.RelFibred.CollaredForm
import Canon.Lemmas.Skein.RelFibred.Straighten
import Canon.Lemmas.Skein.Relative.EndNormal.CentreLines
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Relative.SmoothingZone
import Canon.Lemmas.Skein.Relative.Transport

/-!
# Collared framings of a multicurve

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface with boundary, with framed points `ξ i` in standard position
(`Skein.RelFibred.IsStandardEnds`) with respect to charts `χ i` of `F`.  A relative framed link
`L` which is a framing of the part of the zero section over a smooth relative multicurve `C`
has, in general, rectangles which are no collars near their ends.  This file replaces the pair
`(C, L)` by a pair with collared rectangles (`Skein.RelFibred.IsCollared`), with an isotopic
multicurve and the same class in the relative skein module.

The multicurve is first straightened at the collars, together with the framing, by an isotopy
of `W` (`Skein.RelFibred.exists_straighten_ends`).  Then near each end the centre line of a
rectangle runs on the centre line of the collar band, at a depth which is a smooth function of
the lengthwise parameter with nonzero derivative at the end
(`Skein.RelFibred.exists_contDiff_depth_of_straight`); an increasing change of the lengthwise
parameter of each rectangle makes the depth the parameter itself near both ends
(`MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends`,
`Skein.IsRelLinkParam.comp_lengthwise`).  Finally all the ends are made collars by a family
of relative framed links which does not move the centre lines
(`Skein.IsRelLinkParam.exists_family_isCollarEnd_of_centre`).

## Main results

* `Skein.RelFibred.exists_contDiff_depth_of_straight`: the depth of a centre line at a straight
  end.
* `Skein.RelFibred.exists_collared_framing`: a framing of a multicurve in the zero section can
  be taken collared.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The depth of a centre line at a straight end -/

omit [T2Space W] [IsManifold I ∞ W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The depth of a centre line at a straight end.**  Let `C` be a subset of the surface which
inside the collar of size `δ` of the chart `χ i` of standard ends lies on the centre line of
the collar, and let `G` be a rectangle, immersed at its corner `(0, 0)`, whose centre line
`σ ↦ G (σ, 0)` starts at the centre of the framed point `ξ i` and runs in the part of the zero
section over `C`.  Then near its start the centre line of `G` runs on the centre line of the
collar band: `G (σ, 0)` is the point of the collar band of depth `ρ σ`, for a smooth function
`ρ` with `ρ 0 = 0` and nonzero derivative at `0`. -/
theorem exists_contDiff_depth_of_straight
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {C : Set F} {δ : ℝ} (hδ : 0 < δ) (i : Fin k)
    (hstr : ∀ y ∈ C, y ∈ (χ i).source → (χ i y).1 0 ≤ δ → |(χ i y).1 1| ≤ 1 →
      (χ i y).1 1 = 0)
    {G : ℝ × ℝ → W} (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ G (Icc 0 1 ×ˢ Icc (-1) 1))
    (hinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I G (Icc 0 1 ×ˢ Icc (-1) 1) (0, 0)))
    (h0 : G (0, 0) = ξ i 0) (hGC : ∀ σ ∈ Icc (0 : ℝ) 1, G (σ, 0) ∈ s '' C) :
    ∃ (ρ : ℝ → ℝ) (η : ℝ), 0 < η ∧ ContDiff ℝ ∞ ρ ∧ ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧
      ∀ σ ∈ Icc 0 η, 0 ≤ ρ σ ∧ G (σ, 0) = collarBand s (χ i) (ρ σ, 0) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set z₀ : F := (χ i).symm (halfPoint 0 0) with hz₀
  have hz₀t : halfPoint 0 0 ∈ (χ i).target :=
    hst.halfPoint_mem_target_of_le i zero_le_one (by norm_num)
  have hz₀src : z₀ ∈ (χ i).source := (χ i).map_target hz₀t
  have hχz₀ : χ i z₀ = halfPoint 0 0 := (χ i).right_inv hz₀t
  have hsz₀ : s z₀ = ξ i 0 := (hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩).symm
  -- the centre line and its projection
  have hι : ContDiff ℝ ∞ (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) := contDiff_id.prodMk contDiff_const
  have hmaps : MapsTo (fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) (Icc 0 1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun σ hσ => ⟨hσ, by norm_num, by norm_num⟩
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun σ : ℝ => G (σ, 0)) (Icc 0 1) :=
    hG.comp hι.contMDiff.contMDiffOn hmaps
  have hpc : ∀ σ ∈ Icc (0 : ℝ) 1, p (G (σ, 0)) ∈ C ∧ s (p (G (σ, 0))) = G (σ, 0) := by
    intro σ hσ
    obtain ⟨y, hy, hys⟩ := hGC σ hσ
    rw [← hys, hE.proj_section]
    exact ⟨hy, rfl⟩
  have hpc0 : p (G (0, 0)) = z₀ := by rw [h0, ← hsz₀, hE.proj_section]
  have hcont : ContinuousWithinAt (fun σ : ℝ => p (G (σ, 0))) (Icc 0 1) 0 :=
    hE.contMDiff_proj.continuous.continuousAt.comp_continuousWithinAt
      (hcs.continuousOn 0 h01)
  have hsrc_ev : ∀ᶠ σ in 𝓝[Icc 0 1] (0 : ℝ), p (G (σ, 0)) ∈ (χ i).source :=
    hcont.preimage_mem_nhdsWithin (by rw [hpc0]; exact (χ i).open_source.mem_nhds hz₀src)
  have hχcont : ContinuousWithinAt (fun σ : ℝ => χ i (p (G (σ, 0)))) (Icc 0 1) 0 :=
    ((χ i).continuousAt (by rw [hpc0]; exact hz₀src)).comp_continuousWithinAt hcont
  have hcoord : ∀ l : Fin 2,
      ContinuousWithinAt (fun σ : ℝ => (χ i (p (G (σ, 0)))).1 l) (Icc 0 1) 0 := fun l =>
    ((EuclideanSpace.proj l).continuous.comp
      continuous_subtype_val).continuousAt.comp_continuousWithinAt hχcont
  have hval0 : ∀ l : Fin 2, (χ i (p (G (0, 0)))).1 l = 0 := by
    intro l
    rw [hpc0, hχz₀]
    fin_cases l <;> simp [halfPoint]
  have hev0 : ∀ᶠ σ in 𝓝[Icc 0 1] (0 : ℝ), (χ i (p (G (σ, 0)))).1 0 < min δ 1 :=
    (hcoord 0).eventually (gt_mem_nhds (by
      change (χ i (p (G (0, 0)))).1 0 < min δ 1
      rw [hval0]
      exact lt_min hδ one_pos))
  have hev1 : ∀ᶠ σ in 𝓝[Icc 0 1] (0 : ℝ), |(χ i (p (G (σ, 0)))).1 1| < 1 :=
    (continuous_abs.continuousAt.comp_continuousWithinAt (hcoord 1)).eventually
      (gt_mem_nhds (by
        change |(χ i (p (G (0, 0)))).1 1| < 1
        rw [hval0, abs_zero]
        exact one_pos))
  obtain ⟨η₀, hη₀, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    (by
      rw [← nhdsWithin_Icc_eq_nhdsGE (zero_lt_one : (0 : ℝ) < 1)]
      exact hsrc_ev.and (hev0.and hev1))
  set η : ℝ := min η₀ 1 with hηdef
  have hη : 0 < η := lt_min hη₀ one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have h0η : (0 : ℝ) ∈ Icc (0 : ℝ) η := ⟨le_rfl, hη.le⟩
  set r : ℝ → ℝ := fun σ => (χ i (p (G (σ, 0)))).1 0 with hr
  have hfacts : ∀ σ ∈ Icc (0 : ℝ) η, p (G (σ, 0)) ∈ (χ i).source ∧ 0 ≤ r σ ∧ r σ ≤ 1 ∧
      G (σ, 0) = s ((χ i).symm (halfPoint (r σ) 0)) := by
    intro σ hσ
    obtain ⟨h1, h2, h3⟩ := hsub ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hη1⟩
    have h4 := hstr _ (hpc σ hσ1).1 h1 (h2.le.trans (min_le_left _ _)) h3.le
    refine ⟨h1, (χ i (p (G (σ, 0)))).2, h2.le.trans (min_le_right _ _), ?_⟩
    have h5 : halfPoint (r σ) 0 = χ i (p (G (σ, 0))) := by
      have h6 := halfPoint_eta (χ i (p (G (σ, 0))))
      rwa [h4] at h6
    rw [h5, (χ i).left_inv h1, (hpc σ hσ1).2]
  have hD : UniqueDiffOn ℝ (Icc (0 : ℝ) η) := uniqueDiffOn_Icc hη
  -- the depth is smooth
  have hrs : ContDiffOn ℝ ∞ r (Icc 0 η) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ r (Icc 0 η) :=
      (contMDiffOn_inwardCoord (hst.isSmoothChart i)).comp
        (hE.contMDiff_proj.comp_contMDiffOn (hcs.mono (Icc_subset_Icc_right hη1)))
        fun σ hσ => (hfacts σ hσ).1
    exact contMDiffOn_iff_contDiffOn.1 h1
  -- the centre line is immersed at its start
  have hcinj : Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ) I (G ∘ fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) (Icc 0 η) 0) := by
    refine KRel.injective_mfderivWithin_comp_of_within hG hD
      (fun σ hσ => hmaps ⟨hσ.1, hσ.2.trans hη1⟩) h0η
      ((hι.differentiable (by simp)) 0).differentiableWithinAt ?_ hinj
    have hd : HasFDerivAt (fun σ : ℝ => ((σ, 0) : ℝ × ℝ))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
    rw [hd.differentiableAt.fderivWithin (hD 0 h0η), hd.fderiv]
    intro x y hxy
    exact congrArg Prod.fst hxy
  -- hence the derivative of the depth does not vanish
  have hderiv : derivWithin r (Icc 0 η) 0 ≠ 0 := by
    intro hzero
    have hκ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun τ : ℝ => s ((χ i).symm (halfPoint τ 0)))
        (Icc 0 1) :=
      hE.contMDiff_section.comp_contMDiffOn
        (contMDiffOn_centreLine (hst.isSmoothChart i) (hst.ball_subset i))
    have hmapsr : Icc (0 : ℝ) η ⊆ r ⁻¹' Icc 0 1 := fun σ hσ =>
      ⟨(hfacts σ hσ).2.1, (hfacts σ hσ).2.2.1⟩
    have hcomp := mfderivWithin_comp (0 : ℝ)
      ((hκ (r 0) (hmapsr h0η)).mdifferentiableWithinAt (by simp))
      ((hrs 0 h0η).differentiableWithinAt (by simp)).mdifferentiableWithinAt hmapsr
      (hD 0 h0η).uniqueMDiffWithinAt
    have hcongr : mfderivWithin 𝓘(ℝ, ℝ) I (G ∘ fun σ : ℝ => ((σ, 0) : ℝ × ℝ)) (Icc 0 η) 0 =
        mfderivWithin 𝓘(ℝ, ℝ) I ((fun τ : ℝ => s ((χ i).symm (halfPoint τ 0))) ∘ r)
          (Icc 0 η) 0 :=
      mfderivWithin_congr (fun σ hσ => (hfacts σ hσ).2.2.2) (hfacts 0 h0η).2.2.2
    have hz : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) r (Icc 0 η) 0 = 0 := by
      have h1 : fderivWithin ℝ r (Icc 0 η) 0 = 0 :=
        ContinuousLinearMap.ext_ring (by simpa [derivWithin] using hzero)
      rw [mfderivWithin_eq_fderivWithin]
      exact h1
    rw [hcongr, hcomp, hz, ContinuousLinearMap.comp_zero] at hcinj
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hcinj (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)
  -- the depth as a smooth function on the line
  obtain ⟨ρ, hρ, hρr⟩ := KRel.exists_contDiff_extension_Icc hη hrs
  have hρ0 : ρ 0 = 0 := by
    rw [hρr 0 h0η]
    exact hval0 0
  refine ⟨ρ, η, hη, hρ, hρ0, ?_, fun σ hσ => ?_⟩
  · rw [← ((hρ.differentiable (by simp)) 0).derivWithin (hD 0 h0η),
      derivWithin_congr hρr (hρr 0 h0η)]
    exact hderiv
  · rw [hρr σ hσ]
    exact ⟨(hfacts σ hσ).2.1, (hfacts σ hσ).2.2.2⟩

/-! ### Collared framings -/

/-- **A framing of a multicurve in the zero section can be taken collared.**  Let the framed
points `ξ i` be in standard position with respect to the zero section `s` of a bundle of
intervals and charts `χ i` so small that the zero section over the domain of each of them lies
in the domain of one chart of `W`.  Let the relative framed link `L` be a framing of the part
of the zero section over a smooth relative multicurve `C` of the surface whose end points lie
under the centres of the framed points.  Then there are a multicurve `C'`, isotopic to `C`
relative to the boundary, and a parametrised relative framed link `(b, a)` with collared
rectangles whose centre lines sweep out the part of the zero section over `C'`, with the same
class in the relative skein module as `L`. -/
theorem exists_collared_framing [T2Space F]
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) {C : Set F} {L : Set W}
    (hC : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C)
    (hL : Directed.IsRelFramingOf I univ ξ L (s '' C)) :
    ∃ (C' : Set F) (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      Surface.SmoothIsotopicRelBoundary C C' ∧ IsRelLinkParam I univ ξ b a ∧
      IsCollared s χ δ a ∧
      s '' C' = {x | (∃ i σ, b i (σ, 0) = x) ∨ ∃ j σ, 0 ≤ σ ∧ σ ≤ 1 ∧ a j (σ, 0) = x} ∧
      Directed.RelSkeinModule.mk o univ ξ R A L =
        Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hrect0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, h0⟩
  -- the multicurve is straightened at the collars, and the framing is carried along
  obtain ⟨C', δ₀, Ξ, hδ₀, hiso, hΞ, hΞ0, hΞb, hΞC, hstr⟩ := exists_straighten_ends hE hst hC
  have hbd : regionBoundary I (univ : Set W) = I.boundary W := regionBoundary_univ_eq_boundary
  have hLlink : Directed.IsRelLink I univ ξ L := hL.1
  have hiso₁ : Directed.RelBandIsotopic I univ ξ L (Ξ 1 '' L) := by
    have h1 := hLlink.relBandIsotopic_image_diffeomorph Ξ hΞ
      (fun u _ => by rw [image_univ]; exact (Ξ u).surjective.range_eq)
      (fun u _ x hx => hΞb u x (hbd ▸ hx))
    have h2 : Ξ 0 '' L = L := by
      ext x
      simp [hΞ0]
    rwa [h2] at h1
  have hfr₁ : Directed.IsRelFramingOf I univ ξ (Ξ 1 '' L) (s '' C') := by
    have h1 := hL.image_diffeomorph (Ξ 1) (ξ' := ξ)
      (fun i t ht => hΞb 1 _ (hbd ▸ hξ.2.2.2 i t ht))
    rwa [hΞC] at h1
  obtain ⟨-, n, m, b, a, hp, hL₁, hcore⟩ := hfr₁
  -- near each end the centre line of a rectangle runs on the centre line of the collar
  have hdepth : ∀ (j : Fin m) (e : Bool), ∃ (i : Fin k) (ρ : ℝ → ℝ) (η : ℝ),
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) ∧ 0 < η ∧ ContDiff ℝ ∞ ρ ∧
      ρ 0 = 0 ∧ deriv ρ 0 ≠ 0 ∧ ∀ σ ∈ Icc 0 η, 0 ≤ ρ σ ∧
        endGerm (a j) e (σ, 0) = collarBand s (χ i) (ρ σ, 0) := by
    intro j e
    obtain ⟨i, hi⟩ := hp.exists_endGerm_zero_eq j e
    have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, endGerm (a j) e (σ, 0) ∈ s '' C' := by
      intro σ hσ
      rw [hcore]
      cases e
      · exact Or.inr ⟨j, σ, hσ.1, hσ.2, by rw [endGerm_false, neg_zero]⟩
      · exact Or.inr ⟨j, 1 - σ, by linarith [hσ.2], by linarith [hσ.1], by rw [endGerm_true]⟩
    obtain ⟨ρ, η, hη, hρ, hρ0, hρd, hρc⟩ := exists_contDiff_depth_of_straight hE hst hδ₀ i
      (hstr i) (hp.contMDiffOn_endGerm j e) (hp.injective_mfderivWithin_endGerm j e hrect0)
      (hi 0 h0) hmem
    exact ⟨i, ρ, η, hi, hη, hρ, hρ0, hρd, hρc⟩
  choose ie ρ η hie hη hρ hρ0 hρd hρc using hdepth
  -- the lengthwise parameters are changed so that it does so at unit speed
  have hθ : ∀ j, ∃ (θ : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      θ 0 = 0 ∧ θ 1 = 1 ∧ ∀ σ ∈ Icc 0 ε, θ σ ∈ Icc 0 (min (η j false) (η j true)) ∧
        ρ j false (θ σ) = σ ∧ 1 - θ (1 - σ) ∈ Icc 0 (min (η j false) (η j true)) ∧
        ρ j true (1 - θ (1 - σ)) = σ := fun j =>
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends
      (lt_min (hη j false) (hη j true)) (hρ j false) (hρ j true) (hρ0 j false) (hρ0 j true)
      (fun σ hσ => (hρc j false σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩).1)
      (fun σ hσ => (hρc j true σ ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩).1)
      (hρd j false) (hρd j true)
  choose θ ε hε hθ hθd hθ0 hθ1 hθinv using hθ
  have hp₁ : IsRelLinkParam I univ ξ b fun j q => a j (θ j q.1, q.2) :=
    hp.comp_lengthwise hθ hθd hθ0 hθ1
  have hbij : ∀ j, BijOn (θ j) (Icc 0 1) (Icc 0 1) := fun j =>
    MonotoneInterpolation.bijOn_Icc_of_deriv_pos (hθ j) (hθd j) (hθ0 j) (hθ1 j)
  have harc : arcSet (fun j q => a j (θ j q.1, q.2)) = arcSet a := arcSet_comp_lengthwise a hbij
  obtain ⟨ε₀, hε₀, hε₀le, hε₀1⟩ : ∃ ε₀ > 0, (∀ j, ε₀ ≤ ε j) ∧ ε₀ ≤ 1 := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ j, d ≤ ε j) ∧ d ≤ 1 :=
      (Filter.eventually_all.2 fun j =>
        Filter.eventually_of_mem (Ioc_mem_nhdsGT (hε j)) fun d hd => hd.2).and
        (Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun d hd => hd.2)
    obtain ⟨d, hd, hd0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd.1, hd.2⟩
  have hcen₁ : ∀ j e, ∀ σ ∈ Icc 0 ε₀,
      endGerm (fun q : ℝ × ℝ => a j (θ j q.1, q.2)) e (σ, 0) =
        collarBand s (χ (ie j e)) (σ, 0) := by
    intro j e σ hσ
    obtain ⟨h1, h2, h3, h4⟩ := hθinv j σ ⟨hσ.1, hσ.2.trans (hε₀le j)⟩
    cases e
    · have h5 := (hρc j false (θ j σ) ⟨h1.1, h1.2.trans (min_le_left _ _)⟩).2
      rw [h2, endGerm_false] at h5
      rw [endGerm_false]
      exact h5
    · have h5 := (hρc j true (1 - θ j (1 - σ)) ⟨h3.1, h3.2.trans (min_le_right _ _)⟩).2
      rw [h4, endGerm_true, sub_sub_cancel] at h5
      rw [endGerm_true]
      exact h5
  -- all the ends are made collars, keeping the centre lines
  choose x₀ hx₀ using hsrc
  obtain ⟨ε', a₂, hε', hfam, ha₂0, hcol, hcen₂⟩ :=
    hp₁.exists_family_isCollarEnd_of_centre hξ
      (fun i => hst.isChartCollar_flatCollar hE i (hx₀ i)) hε₀ (fun i j e hje σ hσ => by
        have hi : ie j e = i := by
          have h1 := hje 0 h0
          have h2 := hie j e 0 h0
          have h3 : endGerm (fun q : ℝ × ℝ => a j (θ j q.1, q.2)) e (0, 0) =
              endGerm (a j) e (0, 0) := by
            cases e
            · rw [endGerm_false, endGerm_false, hθ0]
            · rw [endGerm_true, endGerm_true, sub_zero, hθ1]
          rw [h3, h2] at h1
          exact (hξ.2.2.1 _ _ 0 h0 0 h0 h1).1
        rw [collarMap_flatCollar_eq_collarBand hst i (hx₀ i)
          ⟨⟨hσ.1, hσ.2.trans hε₀1⟩, h0⟩, ← hi]
        exact hcen₁ j e σ hσ)
  have hp₂ := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨C', min ε' (1 / 4), n, m, b, a₂ 1, hiso, hp₂,
    isCollared_of_isCollarEnd hst hx₀ hp₂ hε' hcol, ?_, ?_⟩
  · rw [hcore]
    have hc₂ : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, a₂ 1 j (σ, 0) = a j (θ j σ, 0) :=
      hcen₂ 1 ⟨zero_le_one, le_rfl⟩
    ext x
    constructor
    · rintro (hx | ⟨j, σ, hσ0, hσ1, rfl⟩)
      · exact Or.inl hx
      · obtain ⟨σ', hσ', rfl⟩ := (hbij j).surjOn (⟨hσ0, hσ1⟩ : σ ∈ Icc (0 : ℝ) 1)
        exact Or.inr ⟨j, σ', hσ'.1, hσ'.2, hc₂ j σ' hσ'⟩
    · rintro (hx | ⟨j, σ, hσ0, hσ1, rfl⟩)
      · exact Or.inl hx
      · have h1 := (hbij j).mapsTo (⟨hσ0, hσ1⟩ : σ ∈ Icc (0 : ℝ) 1)
        exact Or.inr ⟨j, θ j σ, h1.1, h1.2, (hc₂ j σ ⟨hσ0, hσ1⟩).symm⟩
  · rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hiso₁, hL₁, ← harc,
      ← arcSet_congr ha₂0]
    exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hfam.relBandIsotopic

end Skein.RelFibred
