/-
Pushing a hypersurface into a manifold so that corners arise along two walls.
-/
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Supplements.FilledBordism.CornerHeight
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Introducing corners

The half-plane of the points `(h, w)` with `h ≥ 0` is mapped to the region above the graph of
`max (-w) 0`, keeping `w`.  The map is smooth away from the origin, where a corner arises.  Along a
collar of a hypersurface with a function `w` this pushes the part where `w` is negative into the
manifold.

## Main definitions and results

* `Supplements.IsBend θ`: the first coordinate of such a map.
* `Supplements.exists_isBend`: it exists.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- The function `θ` maps every half-line `h ≥ 0`, for a fixed `w`, increasingly to the half-line
from `max (-w) 0` on.  It is smooth away from the origin and the identity far out. -/
structure IsBend (θ : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous θ
  apply_zero w : θ (0, w) = max (-w) 0
  eq_self h w : 5 ≤ h → |w| ≤ 2 → θ (h, w) = h
  contDiffAt h w : 0 ≤ h → |w| ≤ 2 → (h, w) ≠ 0 → ContDiffAt ℝ ∞ θ (h, w)
  fderiv_pos h w : 0 ≤ h → |w| ≤ 2 → (h, w) ≠ 0 → 0 < fderiv ℝ θ (h, w) (1, 0)

/-- A function that is positive between `0` and `5` and does not decrease fast. -/
theorem exists_bendStep : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ s 0 = 0 ∧ (∀ h, 0 ≤ h → 0 ≤ s h) ∧
    (∀ h, 0 < h → h < 5 → 0 < s h) ∧ (∀ h, 5 ≤ h → s h = 0) ∧ (∀ h < 4, 0 < deriv s h) ∧
      ∀ h, 4 ≤ h → -1 < deriv s h := by
  let s₀ : ℝ → ℝ := fun h => h * Real.smoothTransition (5 - h)
  have hs₀ : ContDiff ℝ ∞ s₀ := by
    have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (4 : ℝ)) (b := 5)).exists_bound_of_continuousOn
    (hs₀.continuous_deriv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 4 (by norm_num))
  have hC1 : 0 < (C + 1)⁻¹ := by positivity
  have hd : ∀ h, deriv (fun h => (C + 1)⁻¹ * s₀ h) h = (C + 1)⁻¹ * deriv s₀ h := fun h =>
    deriv_const_mul _ (hs₀.differentiable (by simp) h)
  have hst : ∀ h, 0 ≤ Real.smoothTransition (5 - h) := fun h => Real.smoothTransition.nonneg _
  refine ⟨fun h => (C + 1)⁻¹ * s₀ h, contDiff_const.mul hs₀, by simp [s₀], fun h h0 => ?_,
    fun h h0 h5 => ?_, fun h h5 => ?_, fun h h4 => ?_, fun h h4 => ?_⟩
  · exact mul_nonneg hC1.le (mul_nonneg h0 (hst h))
  · exact mul_pos hC1 (mul_pos h0 (Real.smoothTransition.pos_of_pos (by linarith)))
  · simp [s₀, Real.smoothTransition.zero_of_nonpos (show 5 - h ≤ 0 by linarith)]
  · have h1 : s₀ =ᶠ[𝓝 h] id := by
      filter_upwards [Iio_mem_nhds h4] with t ht
      show t * Real.smoothTransition (5 - t) = t
      rw [Real.smoothTransition.one_of_one_le (by linarith [show t < 4 from ht]), mul_one]
    rw [hd, h1.deriv_eq, deriv_id, mul_one]
    exact hC1
  · rw [hd]
    rcases le_or_gt h 5 with h5 | h5
    · have h1 := (abs_le.1 (hC h ⟨h4, h5⟩)).1
      rw [inv_mul_eq_div, lt_div_iff₀ (by linarith)]
      linarith
    · have h1 : s₀ =ᶠ[𝓝 h] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h5] with t ht
        show t * Real.smoothTransition (5 - t) = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [show 5 < t from ht]), mul_zero]
      rw [h1.deriv_eq, deriv_const]
      norm_num

/-- The function exists. -/
theorem exists_isBend : ∃ θ, IsBend θ := by
  obtain ⟨s, hs, hs0, hs1, hs2, hs3, hs4, hs5⟩ := exists_bendStep
  have hpos : ∀ h w, 0 ≤ h → |w| ≤ 2 → (h, w) ≠ 0 → 0 < (h + w) ^ 2 + s h := by
    intro h w h0 hw hne
    have hw' := abs_le.1 hw
    rcases h0.eq_or_lt with rfl | h0
    · have hw0 : w ≠ 0 := fun hw0 => hne (by rw [hw0]; rfl)
      rw [hs0, zero_add, add_zero]
      positivity
    rcases lt_or_ge h 5 with h5 | h5
    · have := hs2 h h0 h5
      positivity
    · rw [hs3 h h5]
      have : 0 < h + w := by linarith
      positivity
  have hdiff : ∀ h w, 0 ≤ h → |w| ≤ 2 → (h, w) ≠ 0 → ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (p.1 - p.2 + √((p.1 + p.2) ^ 2 + s p.1)) / 2) (h, w) := by
    intro h w h0 hw hne
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2 + s p.1) (h, w) :=
      ((contDiff_fst.add contDiff_snd).pow 2).contDiffAt.add (hs.comp contDiff_fst).contDiffAt
    exact ((contDiff_fst.sub contDiff_snd).contDiffAt.add
      (h1.sqrt (hpos h w h0 hw hne).ne')).div_const 2
  refine ⟨fun p => (p.1 - p.2 + √((p.1 + p.2) ^ 2 + s p.1)) / 2, ?_, fun w => ?_,
    fun h w h5 hw => ?_, hdiff, fun h w h0 hw hne => ?_⟩
  · have := hs.continuous
    fun_prop
  · show (0 - w + √((0 + w) ^ 2 + s 0)) / 2 = _
    rw [hs0, zero_add, add_zero, Real.sqrt_sq_eq_abs]
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]
      ring
  · show (h - w + √((h + w) ^ 2 + s h)) / 2 = _
    rw [hs3 h h5, add_zero, Real.sqrt_sq (by linarith [abs_le.1 hw])]
    ring
  · have h1 := hpos h w h0 hw hne
    have h2 : HasDerivAt (fun t => (t + w) ^ 2 + s t) (2 * (h + w) + deriv s h) h := by
      have h3 := (((hasDerivAt_id h).add_const w).pow 2).add
        (hs.differentiable (by simp) h).hasDerivAt
      refine h3.congr_deriv ?_
      simp
    have h3 := (((hasDerivAt_id h).sub_const w).add (h2.sqrt h1.ne')).div_const 2
    have hγ : HasDerivAt (fun t : ℝ => (t, w)) ((1, 0) : ℝ × ℝ) h :=
      HasDerivAt.prodMk (hasDerivAt_id h) (hasDerivAt_const h w)
    have h4 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, w)) h
      ((hdiff h w h0 hw hne).differentiableAt (by simp)).hasFDerivAt hγ
    rw [h4.unique h3]
    have h5 : 0 < √((h + w) ^ 2 + s h) := Real.sqrt_pos.2 h1
    have h6 : |h + w| ≤ √((h + w) ^ 2 + s h) :=
      Real.abs_le_sqrt (by linarith [hs1 h h0])
    have h7 := abs_le.1 h6
    have h8 : 0 < 2 * √((h + w) ^ 2 + s h) + (2 * (h + w) + deriv s h) := by
      rcases lt_or_ge h 4 with h4 | h4
      · linarith [hs4 h h4]
      · linarith [hs5 h h4, (abs_le.1 hw).1]
    have h9 : (1 + (2 * (h + w) + deriv s h) / (2 * √((h + w) ^ 2 + s h))) / 2 =
        (2 * √((h + w) ^ 2 + s h) + (2 * (h + w) + deriv s h)) /
          (4 * √((h + w) ^ 2 + s h)) := by
      field_simp
      ring
    rw [h9]
    positivity

/-- For a fixed `w` the function is increasing. -/
theorem IsBend.strictMonoOn {θ : ℝ × ℝ → ℝ} (hθ : IsBend θ) {w : ℝ} (hw : |w| ≤ 2) :
    StrictMonoOn (fun h => θ (h, w)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (hθ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn fun h hh => ?_
  rw [interior_Ici] at hh
  have hne : (h, w) ≠ 0 := fun h0 => (ne_of_gt hh) (congrArg Prod.fst h0)
  have hγ : HasDerivAt (fun t : ℝ => (t, w)) ((1, 0) : ℝ × ℝ) h :=
    HasDerivAt.prodMk (hasDerivAt_id h) (hasDerivAt_const h w)
  have h4 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, w)) h
    ((hθ.contDiffAt h w (le_of_lt hh) hw hne).differentiableAt (by simp)).hasFDerivAt hγ
  exact (hθ.fderiv_pos h w (le_of_lt hh) hw hne).trans_eq h4.deriv.symm

/-- For a fixed `w` the values of the function are a half-line. -/
theorem IsBend.image_Ici {θ : ℝ × ℝ → ℝ} (hθ : IsBend θ) {w : ℝ} (hw : |w| ≤ 2) :
    (fun h => θ (h, w)) '' Ici 0 = Ici (max (-w) 0) := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨h, hh, rfl⟩
    exact (hθ.apply_zero w).symm.trans_le
      ((hθ.strictMonoOn hw).monotoneOn (mem_Ici.2 le_rfl) hh hh)
  · have h1 : θ (max y 5, w) = max y 5 := hθ.eq_self _ _ (le_max_right _ _) hw
    obtain ⟨h, hh, hhy⟩ := intermediate_value_Icc (f := fun h => θ (h, w))
      (show (0 : ℝ) ≤ max y 5 from le_max_of_le_right (by norm_num))
      (hθ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (show y ∈ Icc (θ (0, w)) (θ (max y 5, w)) from
        ⟨(hθ.apply_zero w).trans_le hy, (le_max_left _ _).trans_eq h1.symm⟩)
    exact ⟨h, hh.1, hhy⟩

section Push

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K N : Type*} [TopologicalSpace K]
  [ChartedSpace H K] [TopologicalSpace N] [ChartedSpace H' N] {κ : ℝ × K → N} {θ : ℝ × ℝ → ℝ}
  {w : K → ℝ}

/-- The map `(h, w) ↦ (θ (h, w), w)` along the collar `κ` of a hypersurface with a function `w`.
Only its values on the positive side of the hypersurface matter. -/
def cornerPush (κ : ℝ × K → N) (θ : ℝ × ℝ → ℝ) (w : K → ℝ) : N → N :=
  extend κ (fun p => κ (if p.1 ≤ -1 then p else (θ (p.1, w p.2), p.2))) id

omit [TopologicalSpace K] [TopologicalSpace N] in
theorem cornerPush_apply (hi : Injective κ) {p : ℝ × K} (hp : 0 ≤ p.1) :
    cornerPush κ θ w (κ p) = κ (θ (p.1, w p.2), p.2) :=
  (hi.extend_apply _ _ _).trans (congrArg κ (if_neg (by linarith)))

omit [TopologicalSpace K] [TopologicalSpace N] in
theorem cornerPush_of_notMem {x : N} (hx : x ∉ range κ) : cornerPush κ θ w x = x :=
  extend_apply' _ _ _ hx

/-- Far out the map is the identity. -/
theorem cornerPush_eventuallyEq [CompactSpace K] [T2Space N] (hκ : Continuous κ) (hi : Injective κ)
    (hθ : IsBend θ) (hw : ∀ k, |w k| ≤ 2) {x : N} (hx : x ∉ κ '' (Icc (-1) 5 ×ˢ univ)) :
    cornerPush κ θ w =ᶠ[𝓝 x] id := by
  refine extend_eventuallyEq hi ((isCompact_Icc.prod isCompact_univ).image hκ).isClosed
    (fun p hp => ?_) hx
  by_cases h1 : p.1 ≤ -1
  · rw [if_pos h1]
    rfl
  · have h5 : 5 ≤ p.1 := by
      by_contra! h5
      exact hp ⟨⟨(not_le.1 h1).le, h5.le⟩, trivial⟩
    rw [if_neg h1, hθ.eq_self _ _ h5 (hw _)]
    rfl

/-- The map `(h, k) ↦ (θ (h, w k), k)` of the collar. -/
def bendMap (θ : ℝ × ℝ → ℝ) (w : K → ℝ) (p : ℝ × K) : ℝ × K := (θ (p.1, w p.2), p.2)

theorem contMDiffAt_bendMap (hθ : IsBend θ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {p : ℝ × K}
    (h0 : 0 ≤ p.1) (h2 : |w p.2| ≤ 2) (hp : (p.1, w p.2) ≠ 0) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (bendMap θ w) p := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × K => (q.1, w q.2) :=
    contMDiff_fst.prodMk_space (hw.comp contMDiff_snd)
  exact ((hθ.contDiffAt _ _ h0 h2 hp).contMDiffAt.comp p h1.contMDiffAt).prodMk contMDiffAt_snd

theorem injective_mfderiv_bendMap (hθ : IsBend θ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {p : ℝ × K}
    (h0 : 0 ≤ p.1) (h2 : |w p.2| ≤ 2) (hp : (p.1, w p.2) ≠ 0) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (bendMap θ w) p) := by
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) w p.2
  have h1 := ((hw.mdifferentiableAt (x := p.2) (by simp)).hasMFDerivAt).comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p)
  have hf := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) p
  have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × K => (q.1, w q.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (D.comp (ContinuousLinearMap.snd ℝ ℝ E))) :=
    ⟨hf.1.prodMk h1.1, hf.2.prodMk h1.2⟩
  have h4 := (((hθ.contDiffAt _ _ h0 h2 hp).differentiableAt
    (by simp)).hasFDerivAt.hasMFDerivAt.comp p h3).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p)
  have h5 : ∀ v, mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (bendMap θ w) p v =
      (fderiv ℝ θ (p.1, w p.2) (v.1, D v.2), v.2) := fun v => congrArg (fun A => A v) h4.mfderiv
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h6 := (h5 v).symm.trans hv
  have h7 : v.2 = 0 := congrArg Prod.snd h6
  have h8 : fderiv ℝ θ (p.1, w p.2) (v.1, D v.2) = 0 := congrArg Prod.fst h6
  have h9 : ((v.1, D v.2) : ℝ × ℝ) = (v.1 : ℝ) • (1, 0) := by
    rw [h7]
    exact Prod.ext (mul_one _).symm ((map_zero D).trans (mul_zero _).symm)
  rw [h9, map_smul] at h8
  exact Prod.ext ((mul_eq_zero.1 h8).resolve_right (hθ.fderiv_pos _ _ h0 h2 hp).ne') h7

omit [TopologicalSpace N] in
/-- On the positive side the map is `bendMap` in the collar. -/
theorem cornerPush_comp_eventuallyEq (hi : Injective κ) {p : ℝ × K} (h0 : 0 ≤ p.1) :
    cornerPush κ θ w ∘ κ =ᶠ[𝓝 p] κ ∘ bendMap θ w := by
  rw [cornerPush, extend_comp hi]
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
    (show (-1 : ℝ) < p.1 by linarith)] with q hq
  exact congrArg κ (if_neg (not_le.2 hq))

variable (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) J ∞ κ) (hi : Injective κ) (hθ : IsBend θ)

include hd hi hθ

theorem continuousAt_cornerPush (hw : Continuous w) {p : ℝ × K} (h0 : 0 ≤ p.1) :
    ContinuousAt (cornerPush κ θ w) (κ p) := by
  refine (hd.isLocalHomeomorph.isOpenEmbedding_of_injective hi).continuousAt_iff.1 ?_
  refine ContinuousAt.congr (Continuous.continuousAt ?_) (cornerPush_comp_eventuallyEq hi h0).symm
  exact hd.contMDiff.continuous.comp ((hθ.continuous.comp
    (continuous_fst.prodMk (hw.comp continuous_snd))).prodMk continuous_snd)

variable (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) {p : ℝ × K} (h0 : 0 ≤ p.1) (h2 : |w p.2| ≤ 2)
  (hp : (p.1, w p.2) ≠ 0)

include hw h0 h2 hp

theorem contMDiffAt_cornerPush : ContMDiffAt J J ∞ (cornerPush κ θ w) (κ p) :=
  (hd p).contMDiffAt_of_comp (((hd _).contMDiffAt.comp p (contMDiffAt_bendMap hθ hw h0 h2
    hp)).congr_of_eventuallyEq (cornerPush_comp_eventuallyEq hi h0))

theorem injective_mfderiv_cornerPush : Injective (mfderiv J J (cornerPush κ θ w) (κ p)) := by
  have hdκ : ∀ q, Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) J κ q) := fun q =>
    ((hd q).mfderivToContinuousLinearEquiv (by simp)).bijective
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, rfl⟩ := (hdκ p).surjective v
  have h3 := mfderiv_comp_apply p ((contMDiffAt_cornerPush hd hi hθ hw h0 h2 hp).mdifferentiableAt
    (by simp)) ((hd p).mdifferentiableAt (by simp)) u
  have h4 := mfderiv_comp_apply p ((hd (bendMap θ w p)).mdifferentiableAt (by simp))
    ((contMDiffAt_bendMap hθ hw h0 h2 hp).mdifferentiableAt (by simp)) u
  have h5 : (mfderiv (𝓘(ℝ, ℝ).prod I) J (cornerPush κ θ w ∘ κ) p : ℝ × E →L[ℝ] E') =
      mfderiv (𝓘(ℝ, ℝ).prod I) J (κ ∘ bendMap θ w) p :=
    (cornerPush_comp_eventuallyEq hi h0).mfderiv_eq
  have h5 : mfderiv (𝓘(ℝ, ℝ).prod I) J κ (bendMap θ w p)
      (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (bendMap θ w) p u) = 0 :=
    h4.symm.trans ((congrArg (fun A : ℝ × E →L[ℝ] E' => A u) h5).symm.trans (h3.trans hv))
  have h6 := (injective_iff_map_eq_zero _).1 (hdκ _).injective _ h5
  rw [(injective_iff_map_eq_zero _).1 (injective_mfderiv_bendMap hθ hw h0 h2 hp) u h6]
  exact map_zero _

omit h2 in
/-- On the positive side of the hypersurface, away from the corners, the map preserves every
orientation. -/
theorem preservesAt_cornerPush [FiniteDimensional ℝ E'] [IsManifold J 1 N] [CompactSpace K]
    [T2Space N] (o : Manifold.Orientation J N) (h2 : ∀ k, |w k| ≤ 2) :
    o.PreservesAt o (cornerPush κ θ w) (κ p) := by
  have hne : ∀ t, p.1 ≤ t → (t, w p.2) ≠ 0 := fun t ht h => hp <| by
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    exact Prod.ext (le_antisymm (ht.trans_eq h3) h0) h4
  have hU : IsPreconnected (κ '' (Ici p.1 ×ˢ {p.2})) :=
    ((convex_Ici _).isPreconnected.prod isPreconnected_singleton).image _
      hd.contMDiff.continuous.continuousOn
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hU ?_ ?_
    (x₀ := κ (max p.1 6, p.2)) ⟨(max p.1 6, p.2), ⟨mem_Ici.2 (le_max_left _ _), rfl⟩, rfl⟩ ?_
    ⟨p, ⟨mem_Ici.2 le_rfl, rfl⟩, rfl⟩
  · rintro _ ⟨⟨t, k⟩, ⟨ht, rfl⟩, rfl⟩
    exact (contMDiffAt_cornerPush hd hi hθ hw (p := (t, p.2)) (h0.trans ht) (h2 _)
      (hne t ht)).of_le (by simp)
  · rintro _ ⟨⟨t, k⟩, ⟨ht, rfl⟩, rfl⟩
    let A : E' →ₗ[ℝ] E' := (mfderiv J J (cornerPush κ θ w) (κ (t, p.2))).toLinearMap
    have h3 : Injective A := injective_mfderiv_cornerPush hd hi hθ hw (p := (t, p.2))
      (h0.trans ht) (h2 _) (hne t ht)
    have h4 : Surjective A := LinearMap.injective_iff_surjective.1 h3
    exact ⟨h3, h4⟩
  · refine (o.preservesAt_id _).congr_of_eventuallyEq
      (cornerPush_eventuallyEq hd.contMDiff.continuous hi hθ h2 ?_).symm
    rintro ⟨q, hq, hqp⟩
    rw [hi hqp] at hq
    linarith [hq.1.2, le_max_right p.1 6]

end Push

section Region

variable {K N : Type*} {κ : ℝ × K → N} {θ : ℝ × ℝ → ℝ} {w : K → ℝ} (hi : Injective κ)
  (hθ : IsBend θ) (hw : ∀ k, |w k| ≤ 2)

include hi hθ hw

/-- The positive side of the hypersurface goes to the part above the graph of `max (-w) 0`. -/
theorem image_cornerPush : cornerPush κ θ w '' {x | ∀ p, κ p = x → 0 ≤ p.1} =
    {x | ∀ p, κ p = x → max (-w p.2) 0 ≤ p.1} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩ q hq
    by_cases h : x ∈ range κ
    · obtain ⟨p, rfl⟩ := h
      rw [cornerPush_apply hi (hx p rfl)] at hq
      rw [hi hq]
      exact (hθ.image_Ici (hw p.2)).subset ⟨p.1, hx p rfl, rfl⟩
    · rw [cornerPush_of_notMem h] at hq
      exact absurd ⟨q, hq⟩ h
  · by_cases h : x ∈ range κ
    · obtain ⟨p, rfl⟩ := h
      obtain ⟨t, ht, htp⟩ := (hθ.image_Ici (hw p.2)).ge (hx p rfl)
      refine ⟨κ (t, p.2), fun q hq => hi hq ▸ ht, ?_⟩
      exact (cornerPush_apply (p := (t, p.2)) hi ht).trans (congrArg κ (Prod.ext htp rfl))
    · exact ⟨x, fun p hp => absurd ⟨p, hp⟩ h, cornerPush_of_notMem h⟩

/-- On the positive side of the hypersurface the map is injective. -/
theorem injOn_cornerPush : InjOn (cornerPush κ θ w) {x | ∀ p, κ p = x → 0 ≤ p.1} := by
  intro x hx y hy hxy
  by_cases h : x ∈ range κ
  · obtain ⟨p, rfl⟩ := h
    rw [cornerPush_apply hi (hx p rfl)] at hxy
    by_cases h' : y ∈ range κ
    · obtain ⟨q, rfl⟩ := h'
      rw [cornerPush_apply hi (hy q rfl)] at hxy
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hi hxy)
      refine congrArg κ (Prod.ext ((hθ.strictMonoOn (hw p.2)).injOn (hx p rfl) (hy q rfl) ?_) h2)
      exact h1.trans (congrArg (fun k => θ (q.1, w k)) h2.symm)
    · rw [cornerPush_of_notMem h'] at hxy
      exact absurd ⟨_, hxy⟩ h'
  · rw [cornerPush_of_notMem h] at hxy
    by_cases h' : y ∈ range κ
    · obtain ⟨q, rfl⟩ := h'
      rw [cornerPush_apply hi (hy q rfl)] at hxy
      exact absurd ⟨_, hxy.symm⟩ h
    · rwa [cornerPush_of_notMem h'] at hxy

end Region

end Supplements

end
