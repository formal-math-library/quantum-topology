/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Atlas
import Canon.Skein.BoundaryTangle
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The coordinate along the projection of a band

Let a smooth map `π` of a rectangle, or of a periodic strip, have nonzero differential and take
its values on a topological curve `γ`, that is `π = γ ∘ u` with `u` continuous.  Then every
parameter of `γ` is `u p` for a point `p` which is interior or is an end, and the images of short
segments through such points give smooth charts of the curve.  Hence the curve has a smooth
regular parameter `δ` and `π = δ ∘ x` with `x` smooth.

## Main statements

* `Skein.MullerSmoothing.exists_coordinate_rect`: the coordinate of a rectangle.
* `Skein.MullerSmoothing.exists_coordinate_strip`: the coordinate of a periodic strip.
-/

open Set Filter Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace Skein.MullerSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The differential of a map of a set of the plane is its derivative in the chart at the image
point. -/
theorem hasFDerivWithinAt_extChartAt_comp {π : ℝ × ℝ → S} {K : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (h : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I π K p) :
    HasFDerivWithinAt (extChartAt I (π p) ∘ π) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π K p :
      ℝ × ℝ →L[ℝ] E) K p := by
  simpa [writtenInExtChartAt, chartAt_self_eq, Function.comp_def] using h.hasMFDerivWithinAt.2

/-- **A chart of the curve from a segment.**  A segment in the source of `π` whose direction is
not annihilated by the differential gives a chart of the curve near the parameter of its point,
if this is inside the segment or is an end of the parameters. -/
theorem exists_isParamChart [IsManifold I ∞ S] {π : ℝ × ℝ → S} {γ : ℝ → S} {u : ℝ × ℝ → ℝ}
    {K : Set (ℝ × ℝ)} {J : Set ℝ} (hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π K)
    (hγ : ContinuousOn γ J) (hu : ContinuousOn u K) (hmaps : MapsTo u K J)
    (hfac : EqOn π (γ ∘ u) K) {p v : ℝ × ℝ} {y₀ y₁ : ℝ} (hy₀ : y₀ ≤ 0)
    (hy₁ : 0 ≤ y₁) (hy : y₀ < y₁) (hK : ∀ y ∈ Icc y₀ y₁, p + y • v ∈ K)
    (hv : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π K p v ≠ 0)
    (hend : (y₀ < 0 ∧ 0 < y₁) ∨ (∀ x ∈ J, u p ≤ x) ∨ ∀ x ∈ J, x ≤ u p) :
    ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ J ∧ Icc A B ∈ 𝓝[J] (u p) := by
  have h0 : (0 : ℝ) ∈ Icc y₀ y₁ := ⟨hy₀, hy₁⟩
  have hp : p ∈ K := by simpa using hK 0 h0
  set D : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π K p
  have hv' : D v ≠ 0 := hv
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hv'
  set Φ : S → ℝ := fun z => ℓ (extChartAt I (π p) z) with hΦ
  set κ : ℝ → S := fun y => π (p + y • v) with hκ
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun y : ℝ => p + y • v :=
    contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ κ (Icc y₀ y₁) := hπ.comp hline.contMDiffOn hK
  have hΦs : ∀ z ∈ (chartAt H (π p)).source, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ Φ z := fun z hz =>
    (ℓ.contDiff.contMDiff _).comp z (contMDiffAt_extChartAt' hz)
  -- a window in the chart in which the segment is a regular curve
  have hev : ∀ᶠ y in 𝓝[Icc y₀ y₁] (0 : ℝ), κ y ∈ (chartAt H (π p)).source :=
    (hκs.continuousOn 0 h0).eventually ((chartAt H (π p)).open_source.mem_nhds
      (by simp [κ]))
  obtain ⟨a₁, b₁, hab₁, h01, hsub₁, hs₁, hn₁⟩ := exists_Icc_mem_nhdsWithin hy h0 hev
  set f : ℝ → ℝ := fun y => Φ (κ y) with hf
  have hfs : ContDiffOn ℝ ∞ f (Icc a₁ b₁) := fun y hy' =>
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hΦs _ (hs₁ hy')).comp_contMDiffWithinAt y ((hκs y (hsub₁ hy')).mono hsub₁))
  have hd0 : HasDerivWithinAt f (ℓ (D v)) (Icc a₁ b₁) 0 := by
    have h1 := hasFDerivWithinAt_extChartAt_comp ((hπ p hp).mdifferentiableWithinAt (by simp))
    have h2 : HasDerivWithinAt (fun y : ℝ => p + y • v) v (Icc a₁ b₁) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).hasDerivWithinAt
    exact ℓ.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (h1.comp_hasDerivWithinAt_of_eq (0 : ℝ) h2 (fun y hy' => hK y (hsub₁ hy')) (by simp))
  have hne : derivWithin f (Icc a₁ b₁) 0 ≠ 0 := by
    rw [hd0.derivWithin (uniqueDiffOn_Icc hab₁ 0 h01)]
    exact hℓ
  obtain ⟨a, b, hab, h0ab, hsub, hs, hn⟩ := exists_Icc_mem_nhdsWithin hab₁ h01
    (((hfs.continuousOn_derivWithin (uniqueDiffOn_Icc hab₁) (by simp)) 0 h01).eventually_ne hne)
  have hfs' : ContDiffOn ℝ ∞ f (Icc a b) := hfs.mono hsub
  have hder : ∀ y ∈ Icc a b, derivWithin f (Icc a b) y ≠ 0 := fun y hy' => by
    rw [derivWithin_subset hsub (uniqueDiffOn_Icc hab y hy')
      (hfs.differentiableOn (by simp) y (hsub hy'))]
    exact hs hy'
  have hfinj : InjOn f (Icc a b) := by
    intro y hy1 z hz e
    by_contra hne'
    wlog hlt : y < z generalizing y z
    · exact this hz hy1 e.symm (Ne.symm hne') ((not_lt.1 hlt).lt_of_ne (Ne.symm hne'))
    obtain ⟨w, hw, hw0⟩ := exists_hasDerivAt_eq_zero hlt
      (hfs'.continuousOn.mono (Icc_subset_Icc hy1.1 hz.2)) e
      (f' := fun w => derivWithin f (Icc a b) w) fun w hw =>
        ((hfs'.differentiableOn (by simp) w
          ⟨hy1.1.trans hw.1.le, hw.2.le.trans hz.2⟩).hasDerivWithinAt).hasDerivAt
            (Icc_mem_nhds (hy1.1.trans_lt hw.1) (hw.2.trans_le hz.2))
    exact hder w ⟨hy1.1.trans hw.1.le, hw.2.le.trans hz.2⟩ hw0
  -- the parameters of the segment
  set η : ℝ → ℝ := fun y => u (p + y • v) with hη
  have hsubY : Icc a b ⊆ Icc y₀ y₁ := hsub.trans hsub₁
  have hKab : MapsTo (fun y : ℝ => p + y • v) (Icc a b) K := fun y hy' => hK y (hsubY hy')
  have hηc : ContinuousOn η (Icc a b) :=
    hu.comp hline.continuous.continuousOn hKab
  have hηf : ∀ y ∈ Icc a b, Φ (γ (η y)) = f y := fun y hy' => by
    simp only [hf, hκ, hη, hfac (hKab hy')]
    rfl
  have hηinj : InjOn η (Icc a b) := fun y hy1 z hz e => hfinj hy1 hz (by
    rw [← hηf y hy1, ← hηf z hz, e])
  obtain ⟨A, B, himg⟩ : ∃ A B, η '' Icc a b = Icc A B :=
    ⟨_, _, hηc.image_Icc hab.le⟩
  have hAB : A < B := by
    have hne' : η a ≠ η b := fun e => hab.ne (hηinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ e)
    have h1 := himg.subset ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
    have h2 := himg.subset ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
    rcases hne'.lt_or_gt with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hABJ : Icc A B ⊆ J := by
    rw [← himg]
    rintro _ ⟨y, hy', rfl⟩
    exact hmaps (hKab hy')
  have hpre : ∀ z ∈ Icc A B, ∃ y ∈ Icc a b, η y = z := fun z hz => himg.symm.subset hz
  have hchart : ∀ z ∈ Icc A B, γ z ∈ (chartAt H (π p)).source := by
    intro z hz
    obtain ⟨y, hy', rfl⟩ := hpre z hz
    have : κ y ∈ (chartAt H (π p)).source := hs₁ (hsub hy')
    rwa [show κ y = γ (η y) from hfac (hKab hy')] at this
  have hRc : ContinuousOn (fun z => Φ (γ z)) (Icc A B) := fun z hz =>
    (hΦs _ (hchart z hz)).continuousAt.comp_continuousWithinAt ((hγ.mono hABJ) z hz)
  have hRinj : InjOn (fun z => Φ (γ z)) (Icc A B) := by
    intro z hz w hw e
    obtain ⟨y, hy', rfl⟩ := hpre z hz
    obtain ⟨y', hy'', rfl⟩ := hpre w hw
    have e' : f y = f y' := by rw [← hηf y hy', ← hηf y' hy'']; exact e
    rw [hfinj hy' hy'' e']
  -- the neighbourhood
  have hN : Icc A B ∈ 𝓝[J] (u p) := by
    have hup : u p = η 0 := by simp [η]
    have hθ : η 0 ∈ Icc A B := himg.subset ⟨0, h0ab, rfl⟩
    have hA : A ∈ J := hABJ ⟨le_rfl, hAB.le⟩
    have hB : B ∈ J := hABJ ⟨hAB.le, le_rfl⟩
    rw [hup] at hend ⊢
    rcases hend with ⟨hl, hr⟩ | h | h
    · have h0n : Icc a b ∈ 𝓝 (0 : ℝ) := by
        have := nhdsWithin_le_of_mem hn₁ hn
        rwa [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hl hr)] at this
      obtain ⟨ha, hb⟩ := Icc_mem_nhds_iff.1 h0n
      have h1 := himg.subset ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
      have h2 := himg.subset ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
      refine mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds_iff.2 ?_)
      rcases hηc.strictMonoOn_of_injOn_Icc' hab.le hηinj with hm | hm
      · exact ⟨h1.1.trans_lt (hm ⟨le_rfl, hab.le⟩ h0ab ha),
          (hm h0ab ⟨hab.le, le_rfl⟩ hb).trans_le h2.2⟩
      · exact ⟨h2.1.trans_lt (hm h0ab ⟨hab.le, le_rfl⟩ hb),
          (hm ⟨le_rfl, hab.le⟩ h0ab ha).trans_le h1.2⟩
    · have hA' : A = η 0 := le_antisymm hθ.1 (h A hA)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show η 0 < B by linarith))] with x hx hx'
      exact ⟨hA' ▸ h x hx, hx'⟩
    · have hB' : B = η 0 := le_antisymm (h B hB) hθ.2
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (show A < η 0 by linarith))] with x hx hx'
      exact ⟨hx', hB' ▸ h x hx⟩
  -- the function increases after a change of sign
  obtain ⟨ε, hε, hεm⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ StrictMonoOn (fun z => ε * Φ (γ z)) (Icc A B) := by
    rcases hRc.strictMonoOn_of_injOn_Icc' hAB.le hRinj with hR | hR
    · exact ⟨1, one_ne_zero, fun z hz w hw h => by simpa using hR hz hw h⟩
    · exact ⟨-1, by norm_num, fun z hz w hw h => by simpa using hR hz hw h⟩
  set g : ℝ → ℝ := fun y => ε * f y with hg
  have hgs : ContDiffOn ℝ ∞ g (Icc a b) := contDiffOn_const.mul hfs'
  have hginj : InjOn g (Icc a b) := fun y hy1 z hz e =>
    hfinj hy1 hz (mul_left_cancel₀ hε e)
  have hgimg : g '' Icc a b = Icc (ε * Φ (γ A)) (ε * Φ (γ B)) := by
    have h1 : g '' Icc a b = (fun z => ε * Φ (γ z)) '' Icc A B := by
      rw [← himg, image_image]
      exact image_congr fun y hy' => by simp only [g, hηf y hy']
    rw [h1]
    exact Subset.antisymm
      (image_subset_iff.2 fun z hz => ⟨hεm.monotoneOn ⟨le_rfl, hAB.le⟩ hz hz.1,
        hεm.monotoneOn hz ⟨hAB.le, le_rfl⟩ hz.2⟩)
      (intermediate_value_Icc hAB.le (continuousOn_const.mul hRc))
  have hQ : ContDiffOn ℝ ∞ (invFunOn g (Icc a b)) (g '' Icc a b) := by
    refine hgs.leftInverse (uniqueDiffOn_Icc hab) (fun y hy' => ?_)
      (fun y hy' => hginj.leftInvOn_invFunOn hy')
      (continuousOn_invFunOn_of_isCompact isCompact_Icc hgs.continuousOn hginj)
    have hd : derivWithin g (Icc a b) y ≠ 0 := by
      rw [((hfs'.differentiableOn (by simp) y hy').hasDerivWithinAt.const_mul ε).derivWithin
        (uniqueDiffOn_Icc hab y hy')]
      exact mul_ne_zero hε (hder y hy')
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp [derivWithin]
  refine ⟨A, B, fun z => ε * Φ z, κ ∘ invFunOn g (Icc a b), ⟨hAB, hγ.mono hABJ,
    fun z hz => ((contDiff_const.mul contDiff_id).contMDiff _).comp (γ z) (hΦs _ (hchart z hz)), ?_,
        hεm, fun z hz => ?_⟩, hABJ, hN⟩
  · show ContMDiffOn 𝓘(ℝ, ℝ) I ∞ _ (Icc (ε * Φ (γ A)) (ε * Φ (γ B)))
    rw [← hgimg]
    refine (hκs.mono hsubY).comp hQ.contMDiffOn ?_
    rintro _ ⟨y, hy', rfl⟩
    show invFunOn g (Icc a b) (g y) ∈ Icc a b
    rw [hginj.leftInvOn_invFunOn hy']
    exact hy'
  · obtain ⟨y, hy', rfl⟩ := hpre z hz
    show κ (invFunOn g (Icc a b) (ε * Φ (γ (η y)))) = γ (η y)
    rw [hηf y hy', show invFunOn g (Icc a b) (ε * f y) = y from hginj.leftInvOn_invFunOn hy']
    exact hfac (hKab hy')

/-- A value of a continuous function on a band which is strictly between two of its values is
attained at an interior point of the band. -/
theorem exists_interior_eq {J : Set ℝ} (hJ : Convex ℝ J) (hJi : (interior J).Nonempty)
    {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u (J ×ˢ Icc (-1 : ℝ) 1)) {θ : ℝ}
    (hlt : ∃ q ∈ J ×ˢ Icc (-1 : ℝ) 1, u q < θ) (hgt : ∃ q ∈ J ×ˢ Icc (-1 : ℝ) 1, θ < u q) :
    ∃ p, p.1 ∈ interior J ∧ p.2 ∈ Ioo (-1 : ℝ) 1 ∧ u p = θ := by
  set O : Set (ℝ × ℝ) := interior J ×ˢ Ioo (-1 : ℝ) 1
  have hOK : O ⊆ J ×ˢ Icc (-1 : ℝ) 1 := prod_mono interior_subset Ioo_subset_Icc_self
  have hcl : J ×ˢ Icc (-1 : ℝ) 1 ⊆ closure O := by
    rw [closure_prod_eq, closure_Ioo (by norm_num),
      hJ.closure_interior_eq_closure_of_nonempty_interior hJi]
    exact prod_mono subset_closure Subset.rfl
  have hnb : ∀ q ∈ J ×ˢ Icc (-1 : ℝ) 1, ∀ T : Set ℝ, T ∈ 𝓝 (u q) → ∃ q' ∈ O, u q' ∈ T := by
    intro q hq T hT
    have := mem_closure_iff_nhdsWithin_neBot.1 (hcl hq)
    exact nonempty_of_mem (inter_mem (self_mem_nhdsWithin : O ∈ 𝓝[O] q)
      (((hu q hq).mono hOK).preimage_mem_nhdsWithin hT))
  obtain ⟨q, hq, hqθ⟩ := hlt
  obtain ⟨q₁, hq₁, hqθ₁⟩ := hgt
  obtain ⟨a, ha, hau⟩ := hnb q hq (Iio θ) (Iio_mem_nhds hqθ)
  obtain ⟨b, hb, hbu⟩ := hnb q₁ hq₁ (Ioi θ) (Ioi_mem_nhds hqθ₁)
  have hOc : IsPreconnected O := (hJ.interior.prod (convex_Ioo (-1 : ℝ) 1)).isPreconnected
  obtain ⟨p, hp, hpθ⟩ := hOc.intermediate_value ha hb (hu.mono hOK) ⟨le_of_lt hau, le_of_lt hbu⟩
  exact ⟨p, hp.1, hp.2, hpθ⟩

/-- The curve has a chart at the parameter of an interior point of the band. -/
theorem exists_isParamChart_of_interior [IsManifold I ∞ S] {π : ℝ × ℝ → S} {γ : ℝ → S}
    {u : ℝ × ℝ → ℝ} {J : Set ℝ}
    (hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π (J ×ˢ Icc (-1 : ℝ) 1))
    (hd : ∀ p ∈ J ×ˢ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π (J ×ˢ Icc (-1 : ℝ) 1) p ≠ 0)
    (hγ : ContinuousOn γ J) (hu : ContinuousOn u (J ×ˢ Icc (-1 : ℝ) 1))
    (hmaps : MapsTo u (J ×ˢ Icc (-1 : ℝ) 1) J)
    (hfac : EqOn π (γ ∘ u) (J ×ˢ Icc (-1 : ℝ) 1)) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ interior J) (hp2 : p.2 ∈ Ioo (-1 : ℝ) 1) :
    ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ J ∧ Icc A B ∈ 𝓝[J] (u p) := by
  have hp : p ∈ J ×ˢ Icc (-1 : ℝ) 1 := ⟨interior_subset hp1, Ioo_subset_Icc_self hp2⟩
  obtain ⟨v', hv⟩ := DFunLike.ne_iff.1 (hd p hp)
  let v : ℝ × ℝ := v'
  have hnhds : J ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 p :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.1 hp1) (Icc_mem_nhds hp2.1 hp2.2)
  have hline : Tendsto (fun y : ℝ => p + y • v) (𝓝 0) (𝓝 p) := by
    have : Continuous fun y : ℝ => p + y • v := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 (hline hnhds)
  refine exists_isParamChart hπ hγ hu hmaps hfac (y₀ := -(ρ / 2)) (y₁ := ρ / 2) (by linarith)
    (by linarith) (by linarith) (fun y hy => hρs ?_) (by simpa using hv)
    (Or.inl ⟨by linarith, by linarith⟩)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- At an end of a rectangle whose image under `π` is a point, the differential does not
annihilate the direction along the band. -/
theorem mfderivWithin_end_ne_zero {π : ℝ × ℝ → S} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hπ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I π bandRect (t₀, 0))
    (hd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π bandRect (t₀, 0) ≠ 0)
    (hconst : ∀ s ∈ Icc (-1 : ℝ) 1, π (t₀, s) = π (t₀, 0)) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π bandRect (t₀, 0) (1, 0) ≠ 0 := by
  have h1 := hasFDerivWithinAt_extChartAt_comp hπ
  set D : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π bandRect (t₀, 0)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h2 : HasDerivWithinAt (fun s : ℝ => ((t₀, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) 0 :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_const (0 : ℝ) t₀).prodMk (hasDerivAt_id 0))
  have h3 : HasDerivWithinAt (fun _ : ℝ => extChartAt I (π (t₀, 0)) (π (t₀, 0)))
      (D (0, 1)) (Icc (-1) 1) 0 :=
    (h1.comp_hasDerivWithinAt_of_eq (0 : ℝ) h2 (fun s hs => ⟨ht₀, hs⟩) rfl).congr
      (fun s hs => by simp [hconst s hs]) (by simp)
  have h4 : D (0, 1) = 0 :=
    (h3.derivWithin (uniqueDiffOn_Icc (by norm_num) 0 h0)).symm.trans
      ((hasDerivWithinAt_const (0 : ℝ) _ _).derivWithin (uniqueDiffOn_Icc (by norm_num) 0 h0))
  intro h5
  refine hd (ContinuousLinearMap.ext fun w => ?_)
  have h5' : D (1, 0) = 0 := h5
  show D w = 0
  rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
    map_smul, map_smul, h4, h5', smul_zero, smul_zero, add_zero]

/-- **The coordinate of a rectangle.**  If the smooth map `π` of the rectangle has nonzero
differential and runs on the curve `γ` from its start to its end, the curve has a smooth regular
parameter `δ` on `[0, 1]` and `π = δ ∘ x` with `x` smooth. -/
theorem exists_coordinate_rect [IsManifold I ∞ S] {π : ℝ × ℝ → S} {γ : ℝ → S} {u : ℝ × ℝ → ℝ}
    (hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π bandRect)
    (hd : ∀ p ∈ bandRect, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π bandRect p ≠ 0)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1)) (hu : ContinuousOn u bandRect)
    (hmaps : MapsTo u bandRect (Icc 0 1)) (hfac : EqOn π (γ ∘ u) bandRect)
    (h0 : ∀ s ∈ Icc (-1 : ℝ) 1, u (0, s) = 0) (h1 : ∀ s ∈ Icc (-1 : ℝ) 1, u (1, s) = 1) :
    ∃ (δ : ℝ → S) (x : ℝ × ℝ → ℝ), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ (Icc 0 1) ∧
      (∀ X ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I δ (Icc 0 1) X ≠ 0) ∧
      InjOn δ (Icc 0 1) ∧ δ '' Icc 0 1 = γ '' Icc 0 1 ∧ ContDiffOn ℝ ∞ x bandRect ∧
      MapsTo x bandRect (Icc 0 1) ∧ (∀ p ∈ bandRect, x p = 0 ↔ u p = 0) ∧
      (∀ p ∈ bandRect, x p = 1 ↔ u p = 1) ∧ EqOn π (δ ∘ x) bandRect := by
  have hJi : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.2 one_pos
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hI0⟩
  have hp1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hI0⟩
  have hatlas : ∀ θ ∈ Icc (0 : ℝ) 1, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧
      Icc A B ⊆ Icc 0 1 ∧ Icc A B ∈ 𝓝[Icc 0 1] θ := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with rfl | hθ0
    · suffices h : ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ Icc 0 1 ∧
          Icc A B ∈ 𝓝[Icc 0 1] u (0, 0) by rwa [h0 0 hI0] at h
      refine exists_isParamChart hπ hγ hu hmaps hfac (v := (1, 0)) (y₀ := 0) (y₁ := 1) le_rfl
        zero_le_one one_pos (fun y hy => ?_)
        (mfderivWithin_end_ne_zero ⟨le_rfl, zero_le_one⟩
          ((hπ _ hp0).mdifferentiableWithinAt (by simp)) (hd _ hp0) fun s hs => ?_)
        (Or.inr (Or.inl fun x hx => by rw [h0 0 hI0]; exact hx.1))
      · simpa [bandRect] using hy
      · have hps : ((0 : ℝ), s) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, hs⟩
        simp [hfac hps, hfac hp0, h0 s hs, h0 0 hI0]
    rcases hθ.2.eq_or_lt with rfl | hθ1
    · suffices h : ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ⊆ Icc 0 1 ∧
          Icc A B ∈ 𝓝[Icc 0 1] u (1, 0) by rwa [h1 0 hI0] at h
      refine exists_isParamChart hπ hγ hu hmaps hfac (v := (1, 0)) (y₀ := -1) (y₁ := 0)
        (by norm_num) le_rfl (by norm_num) (fun y hy => ?_)
        (mfderivWithin_end_ne_zero ⟨zero_le_one, le_rfl⟩
          ((hπ _ hp1).mdifferentiableWithinAt (by simp)) (hd _ hp1) fun s hs => ?_)
        (Or.inr (Or.inr fun x hx => by rw [h1 0 hI0]; exact hx.2))
      · simp only [bandRect, mem_prod, mem_Icc, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
          Prod.mk_add_mk, add_zero]
        exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, by norm_num, by norm_num⟩
      · have hps : ((1 : ℝ), s) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, hs⟩
        simp [hfac hps, hfac hp1, h1 s hs, h1 0 hI0]
    obtain ⟨p, hpi, hps, rfl⟩ := exists_interior_eq (convex_Icc _ _) hJi hu
      ⟨_, hp0, by rw [h0 0 hI0]; exact hθ0⟩ ⟨_, hp1, by rw [h1 0 hI0]; exact hθ1⟩
    exact exists_isParamChart_of_interior hπ hd hγ hu hmaps hfac hpi hps
  obtain ⟨G, δ, hG, hG0, hG1, hGs, hδ, hδd, hval, himg, hcomp⟩ := exists_coordinate_Icc hatlas
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGm : MapsTo G (Icc 0 1) (Icc 0 1) := fun X hX =>
    ⟨hG0 ▸ hG.monotoneOn hz hX hX.1, hG1 ▸ hG.monotoneOn hX ho hX.2⟩
  refine ⟨δ, G ∘ u, hδ, hδd, ?_, himg, hcomp _ u hu hmaps (hπ.congr fun p hp => (hfac hp).symm),
    hGm.comp hmaps, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · intro X hX Y hY e
    obtain ⟨z, hz', rfl⟩ := hGs hX
    obtain ⟨w, hw', rfl⟩ := hGs hY
    rw [hval z hz', hval w hw'] at e
    rw [hγi hz' hw' e]
  · exact ⟨fun h => hG.injOn (hmaps hp) hz (h.trans hG0.symm), fun h => by
      rw [comp_apply, h, hG0]⟩
  · exact ⟨fun h => hG.injOn (hmaps hp) ho (h.trans hG1.symm), fun h => by
      rw [comp_apply, h, hG1]⟩
  · rw [hfac hp]
    exact (hval _ (hmaps hp)).symm

/-- **The coordinate of a periodic strip.**  If the smooth map `π` of the strip of period `1` has
nonzero differential and runs once around the closed curve `γ`, the curve has a smooth regular
parameter `δ` of period `1` and `π = δ ∘ x` with `x` smooth of degree one. -/
theorem exists_coordinate_strip [IsManifold I ∞ S] {π : ℝ × ℝ → S} {γ : ℝ → S} {u : ℝ × ℝ → ℝ}
    (hπ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ π (univ ×ˢ Icc (-1 : ℝ) 1))
    (hd : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I π (univ ×ˢ Icc (-1 : ℝ) 1) p ≠ 0)
    (hγ : Continuous γ) (hper : Periodic γ 1)
    (hinj : ∀ θ θ', γ θ = γ θ' → ∃ k : ℤ, θ' = θ + k)
    (hu : ContinuousOn u (univ ×ˢ Icc (-1 : ℝ) 1))
    (hu1 : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, u (t + 1, s) = u (t, s) + 1)
    (hfac : EqOn π (γ ∘ u) (univ ×ˢ Icc (-1 : ℝ) 1)) :
    ∃ (δ : ℝ → S) (x : ℝ × ℝ → ℝ), ContMDiff 𝓘(ℝ, ℝ) I ∞ δ ∧
      (∀ X, mfderiv 𝓘(ℝ, ℝ) I δ X ≠ 0) ∧ Periodic δ 1 ∧
      (∀ X Y, δ X = δ Y → ∃ k : ℤ, Y = X + k) ∧ range δ = range γ ∧
      ContDiffOn ℝ ∞ x (univ ×ˢ Icc (-1 : ℝ) 1) ∧
      (∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, x (t + 1, s) = x (t, s) + 1) ∧
      EqOn π (δ ∘ x) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hnat : ∀ n : ℕ, u ((n : ℝ), 0) = u (0, 0) + n ∧ u (-(n : ℝ), 0) = u (0, 0) - n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      refine ⟨by rw [hu1 n 0 h0, ih.1]; ring, ?_⟩
      have h := hu1 (-((n : ℝ) + 1)) 0 h0
      rw [show -((n : ℝ) + 1) + 1 = -(n : ℝ) by ring, ih.2] at h
      linarith
  have hatlas : ∀ θ : ℝ, ∃ A B Φ c, IsParamChart I γ A B Φ c ∧ Icc A B ∈ 𝓝 θ := by
    intro θ
    obtain ⟨n, hn⟩ := exists_nat_gt |θ - u (0, 0)|
    obtain ⟨hn₁, hn₂⟩ := abs_lt.1 hn
    obtain ⟨p, hpi, hps, rfl⟩ := exists_interior_eq convex_univ
      (by rw [interior_univ]; exact univ_nonempty) hu (θ := θ)
      ⟨(-(n : ℝ), 0), ⟨mem_univ _, h0⟩, by rw [(hnat n).2]; linarith⟩
      ⟨((n : ℝ), 0), ⟨mem_univ _, h0⟩, by rw [(hnat n).1]; linarith⟩
    obtain ⟨A, B, Φ, c, hC, -, hN⟩ := exists_isParamChart_of_interior hπ hd hγ.continuousOn hu
      (mapsTo_univ _ _) hfac hpi hps
    rw [nhdsWithin_univ] at hN
    exact ⟨A, B, Φ, c, hC, hN⟩
  obtain ⟨G, δ, hG, hG1, hδ, hδd, hδp, hval, hGs, hcomp⟩ := exists_coordinate_periodic hper hatlas
  refine ⟨δ, G ∘ u, hδ, hδd, hδp, fun X Y e => ?_, Subset.antisymm ?_ ?_,
    hcomp _ u hu (hπ.congr fun p hp => (hfac hp).symm), fun t s hs => ?_, fun p hp => ?_⟩
  · obtain ⟨z, rfl⟩ := hGs X
    obtain ⟨w, rfl⟩ := hGs Y
    rw [hval, hval] at e
    obtain ⟨k, rfl⟩ := hinj z w e
    refine ⟨k, ?_⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hG1, ih (by rw [← hper.int_mul k z, mul_one]; push_cast; rfl)]
      ring
    | pred k ih =>
      push_cast at ih ⊢
      have h := hG1 (z + (-(k : ℝ) - 1))
      rw [show z + (-(k : ℝ) - 1) + 1 = z + -(k : ℝ) by ring,
        ih (by rw [← hper.int_mul (-k) z, mul_one]; push_cast; rfl)] at h
      linarith
  · rintro _ ⟨X, rfl⟩
    obtain ⟨z, rfl⟩ := hGs X
    exact ⟨z, (hval z).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨G z, hval z⟩
  · simp [hu1 t s hs, hG1]
  · rw [hfac hp]
    exact (hval _).symm

end Skein.MullerSmoothing
