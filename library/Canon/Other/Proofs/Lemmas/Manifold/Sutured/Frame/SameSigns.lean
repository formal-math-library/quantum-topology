import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Functions with the same signs

Two functions that are positive, zero and negative at the same points near a common regular zero
have positively proportional differentials there. So one may take the place of the other in any
transversality condition. Likewise a function may be replaced by one with the same zeros on a
regular level of another.

## Main results

* `Canon.mfderiv_eq_zero_of_same_signs`
* `Canon.surjective_mfderiv_prodMk_congr`
* `Canon.surjective_mfderiv_clm_comp`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A function that is not negative where another is positive does not fall along a direction in
which the other rises from a common zero. -/
private theorem hasDerivAt_nonneg_of_nonneg {a b : ℝ → ℝ} {a' b' : ℝ} (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha' : 0 < a')
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < a s → 0 ≤ b s) : 0 ≤ b' := by
  have hlim : Tendsto (fun s : ℝ => slope b 0 s) (𝓝[>] 0) (𝓝 b') :=
    hb.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)
  refine ge_of_tendsto hlim ?_
  have hapos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope a 0 s :=
    (ha.tendsto_slope.mono_left (nhdsWithin_mono _ fun s hs => ne_of_gt hs)).eventually_const_lt ha'
  filter_upwards [hapos, h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with s hs hs' (hs0 : 0 < s)
  rw [slope_def_field, ha0, sub_zero, sub_zero] at hs
  rw [slope_def_field, hb0, sub_zero, sub_zero]
  exact div_nonneg (hs' ((div_pos_iff_of_pos_right hs0).1 hs)) hs0.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E N] {f g : N → ℝ} {x : N}

/-- A differential read in the chart at the point. -/
private theorem mfderiv_eq_fderiv_comp_chartAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : N → V} (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F x) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x v =
      fderiv ℝ (F ∘ (chartAt E x).symm) (chartAt E x x) v := by
  rw [hF.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- A function differentiable at a point, along the line of a vector in the chart there. -/
private theorem hasDerivAt_chartLine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : N → V} (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F x) (v : E) :
    HasDerivAt (fun s : ℝ => F ((chartAt E x).symm (chartAt E x x + s • v)))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F x v : V) 0 := by
  rw [mfderiv_eq_fderiv_comp_chartAt hF]
  have hd : DifferentiableAt ℝ (F ∘ (chartAt E x).symm) (chartAt E x x) := by
    have h := (mdifferentiableAt_iff F x).1 hF |>.2
    simpa [writtenInExtChartAt, differentiableWithinAt_univ, chartAt_self_eq] using h
  have hl : HasDerivAt (fun s : ℝ => chartAt E x x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (chartAt E x x)
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem nonneg_mfderiv_of_nonneg (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) (hf0 : f x = 0) (hg0 : g x = 0)
    (h : ∀ᶠ y in 𝓝 x, 0 < f y → 0 ≤ g y) {v : E}
    (hv : (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) :
    (0 : ℝ) ≤ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x v := by
  set c := chartAt E x
  have hx : c.symm (c x) = x := c.left_inv (mem_chart_source E x)
  refine hasDerivAt_nonneg_of_nonneg (hasDerivAt_chartLine hf v) (hasDerivAt_chartLine hg v)
    (by simpa [c, hx] using hf0) (by simpa [c, hx] using hg0) hv ?_
  have hline : Tendsto (fun s : ℝ => c.symm (c x + s • v)) (𝓝 0) (𝓝 x) := by
    have h₁ : Tendsto (fun s : ℝ => c x + s • v) (𝓝 0) (𝓝 (c x)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h₂ := (c.continuousAt_symm (c.map_source (mem_chart_source E x))).tendsto.comp h₁
    rwa [hx] at h₂
  exact hline.eventually h

/-- Where two functions have the same signs near a common zero, regular for the first, the
differential of the second vanishes on the kernel of that of the first. -/
theorem mfderiv_eq_zero_of_same_signs (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) (hf0 : f x = 0) (hg0 : g x = 0)
    (hfx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, 0 < f y → 0 ≤ g y) {v : E}
    (hv : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v = (0 : ℝ)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x v = (0 : ℝ) := by
  let df : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  let dg : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
  obtain ⟨u, hu⟩ : ∃ u, 0 < df u := by
    obtain ⟨u, hu⟩ : ∃ u, df u ≠ 0 := by
      by_contra! hall
      exact hfx (ContinuousLinearMap.ext hall)
    rcases hu.lt_or_gt with h' | h'
    exacts [⟨-u, by rw [map_neg]; linarith⟩, ⟨u, h'⟩]
  have key : ∀ w, df w = 0 → 0 ≤ dg w := fun w hw => by
    have hlim : Tendsto (fun ε : ℝ => dg (w + ε • u)) (𝓝[>] 0) (𝓝 (dg w)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine nonneg_mfderiv_of_nonneg hf hg hf0 hg0 h (show (0 : ℝ) < df (w + ε • u) from ?_)
    rw [map_add, map_smul, hw, zero_add, smul_eq_mul]
    positivity
  have h₁ : df v = 0 := hv
  have h₂ := key (-v) (by rw [map_neg, h₁, neg_zero])
  rw [map_neg, neg_nonneg] at h₂
  exact show dg v = 0 from le_antisymm h₂ (key v h₁)

/-- In a transversality condition a regular function may be replaced by one with the same signs. -/
theorem surjective_mfderiv_prodMk_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : N → V} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x)
    (hf0 : f x = 0) (hg0 : g x = 0) (hgx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, 0 < f y → 0 ≤ g y)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (f y, G y)) x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (g y, G y)) x) := by
  let df : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  let dg : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
  let dG : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x
  have hfG : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (f y, G y)) x = df.prod dG :=
    (show HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (f y, G y)) x (df.prod dG) from
      ⟨hf.hasMFDerivAt.1.prodMk hG.hasMFDerivAt.1,
        hf.hasMFDerivAt.2.prodMk hG.hasMFDerivAt.2⟩).mfderiv
  have hgG : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (g y, G y)) x = dg.prod dG :=
    (show HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) (fun y => (g y, G y)) x (dg.prod dG) from
      ⟨hg.hasMFDerivAt.1.prodMk hG.hasMFDerivAt.1,
        hg.hasMFDerivAt.2.prodMk hG.hasMFDerivAt.2⟩).mfderiv
  rw [hfG] at hs
  rw [hgG]
  have hsp : ∀ p : ℝ × V, ∃ v : E, df v = p.1 ∧ dG v = p.2 := fun p => by
    obtain ⟨v, hv⟩ := hs p
    exact ⟨v, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  have hfx : df ≠ 0 := fun h0 => by
    obtain ⟨u, hu, -⟩ := hsp (1, 0)
    simp [h0] at hu
  have hker : ∀ v, df v = 0 → dg v = 0 := fun v hv =>
    mfderiv_eq_zero_of_same_signs hf hg hf0 hg0 hfx h hv
  rintro ⟨a, b⟩
  obtain ⟨u, hu⟩ : ∃ u, dg u ≠ 0 := by
    by_contra! hall
    exact hgx (ContinuousLinearMap.ext hall)
  obtain ⟨w, hw₁, hw₂⟩ := hsp (0, b - dG ((a / dg u) • u))
  exact ⟨(a / dg u) • u + w, Prod.ext
    (show dg ((a / dg u) • u + w) = a by simp [hker w hw₁, div_mul_cancel₀ a hu])
    (show dG ((a / dg u) • u + w) = b by simp only [map_add, hw₂, add_sub_cancel])⟩

/-- A surjective differential stays so after a surjective linear map. -/
theorem surjective_mfderiv_clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : N → V}
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x) {L : V →L[ℝ] W} (hL : Surjective L)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (fun y => L (G y)) x) := by
  have h₁ := (L.hasFDerivAt (x := G x)).hasMFDerivAt.comp x hG.hasMFDerivAt
  rw [show (fun y => L (G y)) = L ∘ G from rfl, h₁.mfderiv]
  exact hL.comp hs

/-- The differential of a pair. -/
private theorem hasMFDerivAt_pair {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : N → W}
    {L : E →L[ℝ] ℝ} {M : E →L[ℝ] W} (h : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x L)
    (h' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, W) H x M) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × W) (fun y => (f y, H y)) x (L.prod M) :=
  ⟨h.1.prodMk h'.1, h.2.prodMk h'.2⟩

/-- On a regular level of `u` a function with independent differential may be replaced, in a
transversality condition, by one that vanishes on its zeros there. -/
theorem surjective_mfderiv_congr_on_zeros [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : N → ℝ} {G : N → V}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ u) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x) (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G x)
    (hu0 : u x = 0) (hf0 : f x = 0) (hzero : ∀ᶠ y in 𝓝 x, u y = 0 → f y = 0 → g y = 0)
    (hs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × V) (fun y => (u y, f y, G y)) x))
    (hgs : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, g y)) x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × V) (fun y => (u y, g y, G y)) x) := by
  have hmd : ∀ {φ : N → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ →
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x := fun h => (h x).mdifferentiableAt (by simp)
  let du : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x
  let df : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
  let dg : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x
  let dG : E →L[ℝ] V := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G x
  have hdu : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) u x du := (hmd hu).hasMFDerivAt
  have hdf : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x df := (hmd hf).hasMFDerivAt
  have hdg : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g x dg := hg.hasMFDerivAt
  rw [(hasMFDerivAt_pair hdu (hasMFDerivAt_pair hdf hG.hasMFDerivAt)).mfderiv] at hs
  rw [(hasMFDerivAt_pair hdu hdg).mfderiv] at hgs
  rw [(hasMFDerivAt_pair hdu (hasMFDerivAt_pair hdg hG.hasMFDerivAt)).mfderiv]
  have hsp : ∀ a b c, ∃ v : E, du v = a ∧ df v = b ∧ dG v = c := fun a b c => by
    obtain ⟨v, hv⟩ := hs (a, b, c)
    exact ⟨v, congrArg Prod.fst hv, congrArg (fun p => p.2.1) hv, congrArg (fun p => p.2.2) hv⟩
  -- the differential of `g` vanishes along the common zeros
  have hker : ∀ v, du v = 0 → df v = 0 → dg v = 0 := by
    set e := chartAt E x
    have hxe : x ∈ e.source := mem_chart_source E x
    have hx : e.symm (e x) = x := e.left_inv hxe
    let F : E → ℝ × ℝ := fun z => (u (e.symm z), f (e.symm z))
    have hF : ContDiffAt ℝ ∞ F (e x) := (contMDiffOn_iff_contDiffOn.1
      ((hu.prodMk_space hf).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
      (e.open_target.mem_nhds (e.map_source hxe))
    have hd : ∀ w, fderiv ℝ F (e x) w = (du w, df w) := fun w => by
      have h := mfderiv_eq_fderiv_comp_chartAt ((hmd hu).prodMk_space (hmd hf)) w
      rw [(hasMFDerivAt_pair hdu hdf).mfderiv] at h
      exact h.symm
    have hstrict := hF.hasStrictFDerivAt (by simp)
    have hrange : (fderiv ℝ F (e x)).range = ⊤ := LinearMap.range_eq_top.2 fun p => by
      obtain ⟨v, h₁, h₂, -⟩ := hsp p.1 p.2 0
      exact ⟨v, (hd v).trans (Prod.ext h₁ h₂)⟩
    let s := hstrict.implicitFunction F _ hrange (F (e x))
    have hs' : HasStrictFDerivAt s (fderiv ℝ F (e x)).ker.subtypeL 0 :=
      hstrict.to_implicitFunction hrange
    have hs0 : s 0 = e x := by
      have h := (hstrict.eq_implicitFunction hrange).self_of_nhds
      rwa [hstrict.implicitToOpenPartialHomeomorph_self hrange] at h
    have hlevel : ∀ᶠ w in 𝓝 0, F (s w) = F (e x) := by
      have h := hstrict.map_implicitFunction_eq hrange
      exact ((continuous_const.prodMk continuous_id).tendsto'
        (0 : (fderiv ℝ F (e x)).ker) (F (e x), 0) rfl).eventually h
    have htend : Tendsto (fun w => e.symm (s w)) (𝓝 0) (𝓝 x) := by
      have h₁ := hs'.hasFDerivAt.continuousAt.tendsto
      rw [hs0] at h₁
      have h₂ := (e.continuousAt_symm (e.map_source hxe)).tendsto.comp h₁
      rwa [hx] at h₂
    have hzero' : (fun w => g (e.symm (s w))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hlevel, htend.eventually hzero] with w hw hw'
      simp only [F, hx, hu0, hf0, Prod.mk.injEq] at hw
      exact hw' hw.1 hw.2
    have hgd : DifferentiableAt ℝ (g ∘ e.symm) (s 0) := by
      rw [hs0]
      have h := (mdifferentiableAt_iff g x).1 hg |>.2
      simpa [writtenInExtChartAt, differentiableWithinAt_univ, chartAt_self_eq] using h
    have hcomp := (hgd.hasFDerivAt.comp (0 : (fderiv ℝ F (e x)).ker) hs'.hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hzero')
    intro v hv₁ hv₂
    have h := DFunLike.congr_fun hcomp
      (⟨v, show fderiv ℝ F (e x) v = 0 by rw [hd, hv₁, hv₂]; rfl⟩ : (fderiv ℝ F (e x)).ker)
    rw [hs0] at h
    exact (mfderiv_eq_fderiv_comp_chartAt hg v).trans h
  obtain ⟨w, hwu, hwf, hwG⟩ := hsp 0 1 0
  have hb : dg w ≠ 0 := fun hb => by
    obtain ⟨(v : E), hv⟩ := hgs (0, 1)
    have h₁ : du v = 0 := congrArg Prod.fst hv
    have h₂ : dg v = 1 := congrArg Prod.snd hv
    have := hker (v - df v • w) (by simp [h₁, hwu]) (by simp [hwf])
    simp [h₂, hb] at this
  rintro ⟨a, b, c⟩
  obtain ⟨v, hvu, -, hvG⟩ := hsp a 0 c
  exact ⟨v + ((b - dg v) / dg w) • w, Prod.ext (show du _ = a by simp [hvu, hwu])
    (Prod.ext (show dg _ = b by simp [div_mul_cancel₀ _ hb])
      (show dG _ = c by simp [hvG, hwG]))⟩

end Canon

end
