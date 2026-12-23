/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Wall.ArcTransition
import Canon.Lemmas.Skein.Wall.GermOfTangle
import Canon.Lemmas.Skein.Wall.StripSlice

/-!
# Moving a germ inside a rectangle of a boundary tangle

The two moves of a germ of a band with ends inside its rectangle `a j`, used to join two
parametrisations of one boundary tangle by a family of germs.

* The *push* (`Skein.KRel.pushMap`): the transversal coordinate of the rectangle is moved from
  the clamped coordinate to a thin strip around the line `s = -1 + δ` near the lower side.
* The *straightening* (`Skein.KRel.straighten`): a map `Θ` of the strip `[0, 1] × ℝ` into the
  rectangle whose core is a graph over the first variable is moved, by convex combinations in
  the two coordinates of the rectangle, to a map with core `t ↦ (t, 0)` or `t ↦ (1 - t, 0)`.

The germ conditions are read off the map `Γ` of the strip into the rectangle:
`Skein.IsTangleParam.mfderivWithin_arc_comp`, `Skein.IsTangleParam.deriv_end_height_comp_pos`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-! ### A rectangle of a boundary tangle after a map into the rectangle -/

namespace IsTangleParam

/-- **The height along an end.**  Along an end of a rectangle of a boundary tangle, off the two
corners, the height has positive derivative. -/
theorem hasDerivAt_end_height (h : IsTangleParam I X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {s₀ : ℝ} (hs₀ : |s₀| < 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => (a j (t, s)).2) d s₀ := by
  have ht01 : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hs₀I : s₀ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hs₀.le
  have hp₀ : ((t, s₀) : ℝ × ℝ) ∈ bandRect := ⟨ht01, hs₀I⟩
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s₀) :=
    (h.1.2.1 j (t, s₀) hp₀).mdifferentiableWithinAt (by simp)
  have hinj := h.1.2.2.1 j (t, s₀) hp₀
  set D := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s₀) with hD
  have hDf : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (t, s₀) D :=
    hf.hasMFDerivWithinAt
  -- the vertical line through `(t, s₀)`
  set γ : ℝ → ℝ × ℝ := fun s => (t, s) with hγ
  have hγd : HasFDerivAt γ (ContinuousLinearMap.inr ℝ ℝ ℝ) s₀ :=
    (hasFDerivAt_const t s₀).prodMk (hasFDerivAt_id s₀)
  have hγm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Icc (-1 : ℝ) 1) s₀
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    hγd.hasMFDerivAt.hasMFDerivWithinAt
  have hmaps : Icc (-1 : ℝ) 1 ⊆ γ ⁻¹' bandRect := fun s hs => ⟨ht01, hs⟩
  have hcomp := HasMFDerivWithinAt.comp s₀ hDf hγm hmaps
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) s₀ :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc (by norm_num) s₀ hs₀I)
  -- the first component is constant along the line
  have hfst := (hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ, ℝ)) (a j (γ s₀))).comp_hasMFDerivWithinAt
    s₀ hcomp
  have hfstc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (Prod.fst ∘ a j ∘ γ) (Icc (-1 : ℝ) 1) s₀ 0 :=
    (hasMFDerivWithinAt_const (a j (t, 0)).1 (Icc (-1 : ℝ) 1) s₀).congr_of_eventuallyEq
      (Filter.mem_inf_of_right fun s hs => (h.2.1 j t ht s hs).2) (h.2.1 j t ht s₀ hs₀I).2
  have e1 := hu.eq hfst hfstc
  -- the height along the line
  have hsnd := (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ)) (a j (γ s₀))).comp_hasMFDerivWithinAt
    s₀ hcomp
  set D' : ℝ × ℝ →L[ℝ] E × ℝ := D with hD'
  have hsnd' : HasFDerivWithinAt (Prod.snd ∘ a j ∘ γ)
      ((ContinuousLinearMap.snd ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)))
      (Icc (-1 : ℝ) 1) s₀ :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hsnd
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 s₀ := Icc_mem_nhds (abs_lt.1 hs₀).1 (abs_lt.1 hs₀).2
  have hderiv : HasDerivAt (fun s => (a j (t, s)).2) ((D' ((0 : ℝ), (1 : ℝ))).2) s₀ :=
    (hsnd'.hasDerivWithinAt).hasDerivAt hnhds
  have e1' : (D' ((0 : ℝ), (1 : ℝ))).1 = 0 := by
    have h1 := DFunLike.congr_fun e1 (1 : ℝ)
    have h2 : (D' ((0 : ℝ), (1 : ℝ))).1 =
        ((ContinuousLinearMap.fst ℝ E ℝ).comp (D'.comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1 := by
      simp
    rw [h2]
    exact h1
  have hne : (D' ((0 : ℝ), (1 : ℝ))).2 ≠ 0 := by
    intro hzero
    have hv : D' ((0 : ℝ), (1 : ℝ)) = D' 0 := by
      rw [map_zero]
      exact Prod.ext e1' hzero
    have h3 : ((0 : ℝ), (1 : ℝ)) = (0 : ℝ × ℝ) := hinj hv
    have h4 := congrArg Prod.snd h3
    simp at h4
  have hnonneg : 0 ≤ (D' ((0 : ℝ), (1 : ℝ))).2 := by
    have h1 := (h.2.2.1 j t ht).monotoneOn.derivWithin_nonneg (x := s₀)
    rwa [hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) s₀ hs₀I)] at h1
  exact ⟨_, lt_of_le_of_ne hnonneg (Ne.symm hne), hderiv⟩

/-- The height of a rectangle of a boundary tangle along a curve which runs upwards through an
end, off the corners, has positive derivative. -/
theorem deriv_end_height_comp_pos (h : IsTangleParam I X c a) (j : Fin m) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) {w : ℝ → ℝ} {d : ℝ} (hw0 : |w 0| < 1) (hw : HasDerivAt w d 0)
    (hd : 0 < d) : 0 < deriv (fun s => (a j (t, w s)).2) 0 := by
  obtain ⟨d', hd', hH⟩ := h.hasDerivAt_end_height j ht hw0
  have hcomp : HasDerivAt (fun s => (a j (t, w s)).2) (d' * d) 0 :=
    HasDerivAt.comp (h₂ := fun s => (a j (t, s)).2) 0 hH hw
  rw [hcomp.deriv]
  exact mul_pos hd' hd

/-- **The differential of a rectangle after a map into the rectangle.** -/
theorem mfderivWithin_arc_comp (h : IsTangleParam I X c a) (j : Fin m) {s : Set (ℝ × ℝ)}
    {Γ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hs : UniqueDiffWithinAt ℝ s p)
    (hΓ : DifferentiableWithinAt ℝ Γ s p) (hmaps : MapsTo Γ s bandRect) (hp : p ∈ s) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => a j (Γ q)) s p =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (Γ p)).comp
        (fderivWithin ℝ Γ s p) := by
  have hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (Γ p) :=
    (h.1.2.1 j (Γ p) (hmaps hp)).mdifferentiableWithinAt (by simp)
  have hcomp := mfderivWithin_comp p hg hΓ.mdifferentiableWithinAt hmaps
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  rw [mfderivWithin_eq_fderivWithin] at hcomp
  exact hcomp

/-- The differential of a rectangle after a map into the rectangle with injective derivative is
injective. -/
theorem injective_mfderivWithin_arc_comp (h : IsTangleParam I X c a) (j : Fin m)
    {s : Set (ℝ × ℝ)} {Γ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hs : UniqueDiffWithinAt ℝ s p)
    (hΓ : DifferentiableWithinAt ℝ Γ s p) (hmaps : MapsTo Γ s bandRect) (hp : p ∈ s)
    (hinj : Function.Injective (fderivWithin ℝ Γ s p)) :
    Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => a j (Γ q)) s p) := by
  rw [h.mfderivWithin_arc_comp j hs hΓ hmaps hp]
  exact (h.1.2.2.1 j (Γ p) (hmaps hp)).comp hinj

/-- A rectangle after a map into the rectangle with injective derivative has the tangent planes
of the rectangle. -/
theorem range_mfderivWithin_arc_comp (h : IsTangleParam I X c a) (j : Fin m)
    {s : Set (ℝ × ℝ)} {Γ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hs : UniqueDiffWithinAt ℝ s p)
    (hΓ : DifferentiableWithinAt ℝ Γ s p) (hmaps : MapsTo Γ s bandRect) (hp : p ∈ s)
    (hinj : Function.Injective (fderivWithin ℝ Γ s p)) :
    LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q => a j (Γ q)) s
        p).toLinearMap =
      LinearMap.range (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect
        (Γ p)).toLinearMap := by
  rw [h.mfderivWithin_arc_comp j hs hΓ hmaps hp]
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_of_injective _ hinj
  have h3 : ∀ w, fderivWithin ℝ Γ s p (A.symm w) = w := fun w => by
    rw [← hA]
    exact A.apply_symm_apply w
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fderivWithin ℝ Γ s p w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨A.symm w, congrArg
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) bandRect (Γ p)) (h3 w)⟩

end IsTangleParam

namespace KRel

/-! ### The push towards the lower side -/

/-- The transversal coordinate during the push: the clamped coordinate at the time `0`, and from
the time `1 / 3` on a coordinate in the strip of width `δ` around `-1 + δ`. -/
def pushFibre (δ u s : ℝ) : ℝ :=
  (1 - slideStepFst u) * bandClamp s + slideStepFst u * (-1 + δ + δ / 2 * bandClamp s)

/-- The push starts at the clamped coordinate. -/
theorem pushFibre_zero_left (δ s : ℝ) : pushFibre δ 0 s = bandClamp s := by
  simp [pushFibre, slideStepFst_zero]

/-- The push is over at the time `1 / 3`. -/
theorem pushFibre_of_le (δ s : ℝ) {u : ℝ} (hu : 1 / 3 ≤ u) :
    pushFibre δ u s = -1 + δ + δ / 2 * bandClamp s := by
  simp [pushFibre, slideStepFst_of_le hu]

/-- The coordinate in the thin strip around `-1 + δ` lies in `[-1, 1]`. -/
theorem pushTarget_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (s : ℝ) :
    -1 + δ + δ / 2 * bandClamp s ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := bandClamp_mem_Icc s
  constructor
  · nlinarith [mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 2 + bandClamp s)]
  · nlinarith [mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 1 - bandClamp s)]

/-- The pushed coordinate lies in `[-1, 1]`. -/
theorem pushFibre_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u s : ℝ) :
    pushFibre δ u s ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := bandClamp_mem_Icc s
  obtain ⟨h3, h4⟩ := pushTarget_mem hδ0 hδ1 s
  have h5 := slideStepFst_nonneg u
  have h6 := slideStepFst_le_one u
  unfold pushFibre
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h6) (by linarith : (0 : ℝ) ≤ bandClamp s + 1),
      mul_nonneg h5 (by linarith : (0 : ℝ) ≤ -1 + δ + δ / 2 * bandClamp s + 1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h6) (by linarith : (0 : ℝ) ≤ 1 - bandClamp s),
      mul_nonneg h5 (by linarith : (0 : ℝ) ≤ 1 - (-1 + δ + δ / 2 * bandClamp s))]

/-- The pushed core. -/
theorem pushFibre_zero (δ u : ℝ) : pushFibre δ u 0 = slideStepFst u * (-1 + δ) := by
  simp [pushFibre]

/-- The pushed core stays off the two sides. -/
theorem abs_pushFibre_zero_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    |pushFibre δ u 0| < 1 := by
  have h5 := slideStepFst_nonneg u
  have h6 := slideStepFst_le_one u
  rw [pushFibre_zero, abs_lt]
  constructor <;> nlinarith

/-- The clamp has derivative `1` at `0`. -/
theorem hasDerivAt_bandClamp_zero : HasDerivAt bandClamp 1 0 :=
  (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq bandClamp_eventuallyEq

/-- The derivative of the pushed coordinate across the core. -/
theorem hasDerivAt_pushFibre (δ u : ℝ) :
    HasDerivAt (pushFibre δ u) (1 - slideStepFst u + slideStepFst u * (δ / 2)) 0 := by
  have h1 := (hasDerivAt_bandClamp_zero.const_mul (1 - slideStepFst u)).add
    (((hasDerivAt_bandClamp_zero.const_mul (δ / 2)).const_add (-1 + δ)).const_mul
      (slideStepFst u))
  have h2 : HasDerivAt (pushFibre δ u)
      ((1 - slideStepFst u) * 1 + slideStepFst u * (δ / 2 * 1)) 0 := h1
  exact h2.congr_deriv (by ring)

/-- The pushed coordinate increases across the core. -/
theorem pushFibre_deriv_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    0 < 1 - slideStepFst u + slideStepFst u * (δ / 2) := by
  have h5 := slideStepFst_nonneg u
  have h6 := slideStepFst_le_one u
  nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ 1 - δ / 2)]

/-- The push is smooth, jointly in the time and the coordinate. -/
theorem contDiff_pushFibre (δ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushFibre δ q.1 q.2 := by
  have h1 := contDiff_slideStepFst
  have h2 := contDiff_bandClamp
  unfold pushFibre
  fun_prop

/-- The push of the strip over `[0, 1]` into the rectangle: the first variable is kept and the
transversal coordinate is pushed. -/
def pushMap (δ u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, pushFibre δ u p.2)

/-- The push is smooth, jointly in the time and the variables of the strip. -/
theorem contDiff_pushMap (δ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => pushMap δ q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => pushFibre δ q.1 q.2.2 :=
    (contDiff_pushFibre δ).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact (contDiff_fst.comp contDiff_snd).prodMk h1

/-- The push maps the strip over `[0, 1]` into the rectangle. -/
theorem pushMap_mem {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : pushMap δ u p ∈ bandRect :=
  ⟨hp.1, pushFibre_mem hδ0 hδ1 u p.2⟩

/-- The push starts at the clamp of the transversal coordinate. -/
theorem pushMap_zero_left (δ : ℝ) (p : ℝ × ℝ) : pushMap δ 0 p = (p.1, bandClamp p.2) := by
  simp [pushMap, pushFibre_zero_left]

/-- The push does not move after the time `1 / 3`. -/
theorem pushMap_of_le (δ : ℝ) (p : ℝ × ℝ) {u : ℝ} (hu : 1 / 3 ≤ u) :
    pushMap δ u p = pushMap δ 1 p := by
  simp [pushMap, pushFibre_of_le δ p.2 hu, pushFibre_of_le δ p.2 (by norm_num : (1 : ℝ) / 3 ≤ 1)]

/-- The point of the core after the push. -/
theorem pushMap_one_core (δ t : ℝ) : pushMap δ 1 (t, 0) = (t, -1 + δ) := by
  simp [pushMap, pushFibre_zero, slideStepFst_of_le (by norm_num : (1 : ℝ) / 3 ≤ 1)]

/-- The derivative of the push at a point of the core. -/
theorem hasFDerivAt_pushMap (δ u t : ℝ) :
    HasFDerivAt (pushMap δ u) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 - slideStepFst u + slideStepFst u * (δ / 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (t, 0) :=
  hasFDerivAt_fst.prodMk
    (HasDerivAt.comp_hasFDerivAt (h₂ := pushFibre δ u) ((t, 0) : ℝ × ℝ) (hasDerivAt_pushFibre δ u)
      hasFDerivAt_snd)

/-- The derivative of the push along the strip is injective at the points of the core. -/
theorem injective_fderivWithin_pushMap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderivWithin ℝ (pushMap δ u) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0)) := by
  rw [(hasFDerivAt_pushMap δ u t).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_strip (t, 0) ⟨ht, mem_univ _⟩)]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    FunLike.coe_smul, ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul,
    Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rcases mul_eq_zero.1 hv2 with h0 | h0
  · exact absurd h0 (pushFibre_deriv_pos hδ0 hδ1 u).ne'
  · exact Prod.ext hv1 h0

/-! ### The straightening -/

/-- The straightening of a map `Θ` of the strip into the rectangle: at the rate `σ` the first
coordinate moves to the affine function `t ↦ (1 - ε) / 2 + ε * t` of the first variable and the
second coordinate to the clamped difference with its value on the core. -/
def straighten (Θ : ℝ × ℝ → ℝ × ℝ) (ε σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - σ) * (Θ p).1 + σ * ((1 - ε) / 2 + ε * p.1),
    (1 - σ) * (Θ p).2 + σ * bandClamp ((Θ p).2 - (Θ (p.1, 0)).2))

/-- At the rate `0` the map is not changed. -/
theorem straighten_zero (Θ : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) : straighten Θ ε 0 = Θ := by
  funext p
  simp [straighten]

/-- At the rate `1` the core is the core of the rectangle, run through by the affine function. -/
theorem straighten_one_core (Θ : ℝ × ℝ → ℝ × ℝ) (ε t : ℝ) :
    straighten Θ ε 1 (t, 0) = ((1 - ε) / 2 + ε * t, 0) := by
  simp [straighten]

section Straighten

variable {Θ : ℝ × ℝ → ℝ × ℝ} {ε σ : ℝ}

/-- The straightening is smooth on the strip, jointly in the time and the variables of the
strip. -/
theorem contDiffOn_straighten (hΘ : ContDiffOn ℝ ∞ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => straighten Θ ε (slideStepSnd q.1) q.2)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Θ q.2)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    hΘ.comp contDiff_snd.contDiffOn fun q hq => hq.2
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Θ (q.2.1, 0))
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    hΘ.comp ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).contDiffOn
      fun q hq => ⟨hq.2.1, mem_univ _⟩
  have hσ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => slideStepSnd q.1)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (contDiff_slideStepSnd.comp contDiff_fst).contDiffOn
  have hlin : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (1 - ε) / 2 + ε * q.2.1)
      ((univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_fst.comp contDiff_snd))).contDiffOn
  have h11 := contDiff_fst.comp_contDiffOn h1
  have h12 := contDiff_snd.comp_contDiffOn h1
  have h22 := contDiff_snd.comp_contDiffOn h2
  have hκ := contDiff_bandClamp.comp_contDiffOn (h12.sub h22)
  exact (((contDiffOn_const.sub hσ).mul h11).add (hσ.mul hlin)).prodMk
    (((contDiffOn_const.sub hσ).mul h12).add (hσ.mul hκ))

/-- The straightening at a fixed rate is smooth on the strip. -/
theorem contDiffOn_straighten_apply (hΘ : ContDiffOn ℝ ∞ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (ε σ : ℝ) : ContDiffOn ℝ ∞ (straighten Θ ε σ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
  have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Θ (p.1, 0)) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hΘ.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
  have hlin : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (1 - ε) / 2 + ε * p.1)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffOn
  have h11 := contDiff_fst.comp_contDiffOn hΘ
  have h12 := contDiff_snd.comp_contDiffOn hΘ
  have h22 := contDiff_snd.comp_contDiffOn h2
  have hκ := contDiff_bandClamp.comp_contDiffOn (h12.sub h22)
  exact ((contDiffOn_const.mul h11).add (contDiffOn_const.mul hlin)).prodMk
    ((contDiffOn_const.mul h12).add (contDiffOn_const.mul hκ))

/-- The straightening maps the strip into the rectangle. -/
theorem straighten_mem (hΘm : MapsTo Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) bandRect)
    (hε : ε = 1 ∨ ε = -1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : straighten Θ ε σ p ∈ bandRect := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hΘm hp
  obtain ⟨h5, h6⟩ := bandClamp_mem_Icc ((Θ p).2 - (Θ (p.1, 0)).2)
  obtain ⟨hp0, hp1⟩ := hp.1
  have hlin : (1 - ε) / 2 + ε * p.1 ∈ Icc (0 : ℝ) 1 := by
    rcases hε with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
  have hσ' : 0 ≤ 1 - σ := sub_nonneg.2 hσ1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact add_nonneg (mul_nonneg hσ' h1) (mul_nonneg hσ0 hlin.1)
  · show (1 - σ) * (Θ p).1 + σ * ((1 - ε) / 2 + ε * p.1) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left h2 hσ', mul_le_mul_of_nonneg_left hlin.2 hσ0]
  · show -1 ≤ (1 - σ) * (Θ p).2 + σ * bandClamp ((Θ p).2 - (Θ (p.1, 0)).2)
    nlinarith [mul_le_mul_of_nonneg_left h3 hσ', mul_le_mul_of_nonneg_left h5 hσ0]
  · show (1 - σ) * (Θ p).2 + σ * bandClamp ((Θ p).2 - (Θ (p.1, 0)).2) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left h4 hσ', mul_le_mul_of_nonneg_left h6 hσ0]

/-- The first coordinate of the straightening at the two ends. -/
theorem straighten_end_fst (hε : ε = 1 ∨ ε = -1) (h0 : ∀ s, (Θ (0, s)).1 = (1 - ε) / 2)
    (h1 : ∀ s, (Θ (1, s)).1 = (1 + ε) / 2) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (s : ℝ) :
    (straighten Θ ε σ (t, s)).1 = (1 - ε) / 2 + ε * t ∧
      ((1 - ε) / 2 + ε * t = 0 ∨ (1 - ε) / 2 + ε * t = 1) := by
  rcases ht with rfl | rfl
  · refine ⟨?_, ?_⟩
    · show (1 - σ) * (Θ (0, s)).1 + σ * ((1 - ε) / 2 + ε * 0) = (1 - ε) / 2 + ε * 0
      rw [h0 s]
      ring
    · rcases hε with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
  · refine ⟨?_, ?_⟩
    · show (1 - σ) * (Θ (1, s)).1 + σ * ((1 - ε) / 2 + ε * 1) = (1 - ε) / 2 + ε * 1
      rw [h1 s]
      ring
    · rcases hε with rfl | rfl
      · exact Or.inr (by norm_num)
      · exact Or.inl (by norm_num)

/-- Between the two ends the first coordinate of the straightening is strictly between `0`
and `1`. -/
theorem straighten_fst_mem_Ioo (hε : ε = 1 ∨ ε = -1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hΘ : (Θ (t, s)).1 ∈ Ioo (0 : ℝ) 1) :
    (straighten Θ ε σ (t, s)).1 ∈ Ioo (0 : ℝ) 1 := by
  have hlin : (1 - ε) / 2 + ε * t ∈ Ioo (0 : ℝ) 1 := by
    rcases hε with rfl | rfl
    · constructor <;> linarith [ht.1, ht.2]
    · constructor <;> linarith [ht.1, ht.2]
  have hσ' : 0 ≤ 1 - σ := sub_nonneg.2 hσ1
  show (1 - σ) * (Θ (t, s)).1 + σ * ((1 - ε) / 2 + ε * t) ∈ Ioo (0 : ℝ) 1
  rcases hσ0.eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using hΘ
  · constructor
    · nlinarith [mul_nonneg hσ' hΘ.1.le, mul_pos h0 hlin.1]
    · nlinarith [mul_le_mul_of_nonneg_left hΘ.2.le hσ', mul_lt_mul_of_pos_left hlin.2 h0]

/-- The derivative of the straightening at a point of the core, in terms of the derivative of
the map. -/
theorem fderivWithin_straighten {t : ℝ}
    (hΘ : DifferentiableWithinAt ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0))
    (ht : t ∈ Icc (0 : ℝ) 1) (ε σ : ℝ) (v : ℝ × ℝ) :
    fderivWithin ℝ (straighten Θ ε σ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) v =
      ((1 - σ) * (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) v).1 +
          σ * (ε * v.1),
        (1 - σ) * (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) v).2 +
          σ * ((fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) v).2 -
            (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (v.1, 0)).2)) := by
  set s : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hs
  set D := fderivWithin ℝ Θ s (t, 0) with hD
  have hp : ((t, 0) : ℝ × ℝ) ∈ s := ⟨ht, mem_univ _⟩
  have hΘ' : HasFDerivWithinAt Θ D s (t, 0) := hΘ.hasFDerivWithinAt
  set π : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0 with hπ
  have hπd : HasFDerivWithinAt (fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ)) π s (t, 0) :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) _)).hasFDerivWithinAt
  have hΘ₀ : HasFDerivWithinAt (fun p : ℝ × ℝ => Θ (p.1, 0)) (D.comp π) s (t, 0) :=
    HasFDerivWithinAt.comp (g := Θ) (t, 0) hΘ' hπd fun p hp => ⟨hp.1, mem_univ _⟩
  have h1 := hΘ'.fst
  have h2 := hΘ'.snd
  have h3 := hΘ₀.snd
  have hb : HasDerivAt bandClamp 1 ((Θ (t, 0)).2 - (Θ (((t, 0) : ℝ × ℝ).1, 0)).2) := by
    rw [sub_self]
    exact hasDerivAt_bandClamp_zero
  have h4 := hb.comp_hasFDerivWithinAt (f := fun p : ℝ × ℝ => (Θ p).2 - (Θ (p.1, 0)).2) (t, 0)
    (h2.sub h3)
  have hlin : HasFDerivWithinAt (fun p : ℝ × ℝ => (1 - ε) / 2 + ε * p.1)
      (ε • ContinuousLinearMap.fst ℝ ℝ ℝ) s (t, 0) :=
    ((hasFDerivAt_fst.const_mul ε).const_add _).hasFDerivWithinAt
  have hG := ((h1.const_mul (1 - σ)).add (hlin.const_mul σ)).prodMk
    ((h2.const_mul (1 - σ)).add (h4.const_mul σ))
  have hG' : HasFDerivWithinAt (straighten Θ ε σ) _ s (t, 0) := hG
  rw [hG'.fderivWithin (uniqueDiffOn_strip (t, 0) hp)]
  simp [π]

/-- **The derivative of the straightening is injective** along the core, when the derivative
of the map is dominated by its diagonal, with the signs of the straightening. -/
theorem injective_fderivWithin_straighten {t : ℝ}
    (hΘ : DifferentiableWithinAt ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0))
    (ht : t ∈ Icc (0 : ℝ) 1) (hε : ε = 1 ∨ ε = -1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hdet : |(fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).1 *
        (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).2| <
      |(fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).1 *
        (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).2|)
    (he : 0 < (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).2)
    (hα : 0 < ε * (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).1) :
    Function.Injective
      (fderivWithin ℝ (straighten Θ ε σ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderivWithin_straighten hΘ ht] at hv
  set D := fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) with hD
  have hlin : ∀ v : ℝ × ℝ, D v = v.1 • D (1, 0) + v.2 • D (0, 1) := fun v => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  set α := (D (1, 0)).1 with hαd
  set γ := (D (1, 0)).2 with hγd
  set β := (D (0, 1)).1 with hβd
  set e := (D (0, 1)).2 with hed
  have h1 : (D v).1 = v.1 * α + v.2 * β := by
    rw [hlin v]
    simp [hαd, hβd]
  have h2 : (D v).2 = v.1 * γ + v.2 * e := by
    rw [hlin v]
    simp [hγd, hed]
  have h3 : (D (v.1, 0)).2 = v.1 * γ := by
    rw [hlin (v.1, 0)]
    simp [hγd]
  obtain ⟨e1, e2⟩ := Prod.mk_eq_zero.1 hv
  rw [h1] at e1
  rw [h2, h3] at e2
  have hε2 : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have hαabs : |α * e| = ε * α * e := by
    rw [abs_mul, abs_of_pos he]
    congr 1
    rcases hε with rfl | rfl
    · rw [one_mul] at hα ⊢
      exact abs_of_pos hα
    · have hneg : α < 0 := by linarith
      rw [abs_of_neg hneg]
      ring
  have hβγ : ε * (β * γ) ≤ |β * γ| := by
    rcases hε with rfl | rfl
    · simpa using le_abs_self (β * γ)
    · simpa using neg_le_abs (β * γ)
  have hpos : 0 < ε * (((1 - σ) * α + σ * ε) * e - (1 - σ) * β * ((1 - σ) * γ)) := by
    have hexp : ε * (((1 - σ) * α + σ * ε) * e - (1 - σ) * β * ((1 - σ) * γ)) =
        (1 - σ) * (ε * α * e) + σ * e - (1 - σ) ^ 2 * (ε * (β * γ)) := by
      linear_combination (σ * e) * hε2
    rw [hexp]
    rcases hσ1.eq_or_lt with h1' | h1'
    · rw [h1']
      simpa using he
    · have hs : 0 < 1 - σ := by linarith
      have hle : (1 - σ) ^ 2 * (ε * (β * γ)) ≤ (1 - σ) * |β * γ| :=
        calc (1 - σ) ^ 2 * (ε * (β * γ)) ≤ (1 - σ) ^ 2 * |β * γ| :=
              mul_le_mul_of_nonneg_left hβγ (sq_nonneg _)
          _ ≤ (1 - σ) * |β * γ| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              nlinarith
      have hlt : (1 - σ) * |β * γ| < (1 - σ) * (ε * α * e) :=
        mul_lt_mul_of_pos_left (hdet.trans_eq hαabs) hs
      nlinarith [mul_nonneg hσ0 he.le]
  have hv1 : v.1 = 0 := by
    have hz : v.1 * (ε * (((1 - σ) * α + σ * ε) * e - (1 - σ) * β * ((1 - σ) * γ))) = 0 := by
      linear_combination (ε * e) * e1 - (ε * (1 - σ) * β) * e2
    exact (mul_eq_zero.1 hz).resolve_right hpos.ne'
  have hv2 : v.2 = 0 := by
    rw [hv1] at e2
    have hz : v.2 * e = 0 := by linear_combination e2
    exact (mul_eq_zero.1 hz).resolve_right he.ne'
  exact Prod.ext hv1 hv2

/-- The second coordinate of the straightening along a transversal has the derivative of the
second coordinate of the map. -/
theorem hasDerivAt_straighten_snd {t : ℝ}
    (hΘ : DifferentiableWithinAt ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0))
    (ht : t ∈ Icc (0 : ℝ) 1) (ε σ : ℝ) :
    HasDerivAt (fun s => (straighten Θ ε σ (t, s)).2)
      (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).2 0 := by
  set D := fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) with hD
  have hγ : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))
  have h1 : HasDerivAt (fun s => Θ (t, s)) (D (0, 1)) 0 :=
    HasFDerivWithinAt.comp_hasDerivAt (l := Θ) (0 : ℝ) hΘ.hasFDerivWithinAt hγ
      (Filter.Eventually.of_forall fun s => ⟨ht, mem_univ _⟩)
  have h2 : HasDerivAt (fun s => (Θ (t, s)).2) (D (0, 1)).2 0 :=
    HasFDerivAt.comp_hasDerivAt (l := Prod.snd) (l' := ContinuousLinearMap.snd ℝ ℝ ℝ) (0 : ℝ)
      hasFDerivAt_snd h1
  have hb : HasDerivAt bandClamp 1 ((Θ (t, 0)).2 - (Θ (t, 0)).2) := by
    rw [sub_self]
    exact hasDerivAt_bandClamp_zero
  have h3 : HasDerivAt (fun s => bandClamp ((Θ (t, s)).2 - (Θ (t, 0)).2)) (1 * (D (0, 1)).2) 0 :=
    HasDerivAt.comp (h₂ := bandClamp) (0 : ℝ) hb (h2.sub_const _)
  have h4 : HasDerivAt (fun s => (straighten Θ ε σ (t, s)).2)
      ((1 - σ) * (D (0, 1)).2 + σ * (1 * (D (0, 1)).2)) 0 :=
    (h2.const_mul (1 - σ)).add (h3.const_mul σ)
  exact h4.congr_deriv (by ring)

/-- The core of the straightening stays off the two sides of the rectangle. -/
theorem abs_straighten_core_snd_lt (ε : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {t : ℝ}
    (h : |(Θ (t, 0)).2| < 1) : |(straighten Θ ε σ (t, 0)).2| < 1 := by
  have h1 : (straighten Θ ε σ (t, 0)).2 = (1 - σ) * (Θ (t, 0)).2 := by
    simp [straighten]
  rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.2 hσ1)]
  nlinarith [abs_nonneg (Θ (t, 0)).2]

/-- **The core of the straightening is embedded**: its first coordinate is strictly monotone. -/
theorem injOn_straighten_core (hΘ : ContDiffOn ℝ ∞ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hε : ε = 1 ∨ ε = -1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hα : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ε * (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).1) :
    InjOn (fun t => straighten Θ ε σ (t, 0)) (Icc (0 : ℝ) 1) := by
  have hφ : StrictMonoOn (fun x => ε * (Θ (x, 0)).1) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ fun x hx => ?_
    · exact continuousOn_const.mul (continuous_fst.comp_continuousOn
        (hΘ.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx => ⟨hx, mem_univ _⟩))
    · rw [interior_Icc] at hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
      have hγ : HasDerivAt (fun x : ℝ => ((x, 0) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x (0 : ℝ))
      have hΘ' := ((hΘ (x, 0) ⟨hx', mem_univ _⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
      have h1 : HasDerivAt (fun x => Θ (x, 0)) _ x :=
        HasFDerivWithinAt.comp_hasDerivAt (l := Θ) x hΘ' hγ
          (Filter.mem_of_superset (Icc_mem_nhds hx.1 hx.2) fun y hy => ⟨hy, mem_univ _⟩)
      have h2 : HasDerivAt (fun x => (Θ (x, 0)).1) _ x :=
        HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ ℝ ℝ) x
          hasFDerivAt_fst h1
      rw [(h2.const_mul ε).deriv]
      exact hα x hx'
  have hε2 : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> norm_num
  have key : ∀ x, ε * (straighten Θ ε σ (x, 0)).1 =
      (1 - σ) * (ε * (Θ (x, 0)).1) + σ * (ε * (1 - ε) / 2 + x) := fun x => by
    simp only [straighten]
    linear_combination (σ * x) * hε2
  have hmono : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x < y →
      straighten Θ ε σ (x, 0) ≠ straighten Θ ε σ (y, 0) := by
    intro x hx y hy hlt hxy
    have h1 := congrArg (fun q : ℝ × ℝ => ε * q.1) hxy
    simp only [key] at h1
    have hd1 := hφ hx hy hlt
    have ha := mul_nonneg (sub_nonneg.2 hσ1) (sub_pos.2 hd1).le
    have hb := mul_nonneg hσ0 (sub_pos.2 hlt).le
    have hz1 : (1 - σ) * (ε * (Θ (y, 0)).1 - ε * (Θ (x, 0)).1) = 0 := by linarith
    have hz2 : σ * (y - x) = 0 := by linarith
    have hs1 : 1 - σ = 0 := (mul_eq_zero.1 hz1).resolve_right (sub_pos.2 hd1).ne'
    have hs2 : σ = 0 := (mul_eq_zero.1 hz2).resolve_right (sub_pos.2 hlt).ne'
    linarith
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact hmono x hx y hy hlt hxy
  · exact hmono y hy x hx hlt hxy.symm

end Straighten

/-! ### Germs inside a boundary tangle -/

/-- The map `Θ` of the strip over `[0, 1]` into the rectangle *can be straightened* with the
sign `ε`: it is smooth, maps the two ends of the strip into the ends `(1 - ε) / 2` and
`(1 + ε) / 2` of the rectangle and the rest of the strip off the ends, its core stays off the
two sides, and along the core its derivative is dominated by its diagonal, the first variable
being run through with the sign `ε` and the second upwards. -/
structure IsStraightenable (Θ : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) : Prop where
  /-- The sign is `1` or `-1`. -/
  sign : ε = 1 ∨ ε = -1
  /-- The map is smooth on the strip. -/
  contDiffOn : ContDiffOn ℝ ∞ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  /-- The map sends the strip into the rectangle. -/
  mapsTo : MapsTo Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) bandRect
  /-- The end `t = 0` goes to one end of the rectangle. -/
  fst_zero : ∀ s, (Θ (0, s)).1 = (1 - ε) / 2
  /-- The end `t = 1` goes to the other end of the rectangle. -/
  fst_one : ∀ s, (Θ (1, s)).1 = (1 + ε) / 2
  /-- The rest of the strip stays off the two ends of the rectangle. -/
  fst_mem_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s, (Θ (t, s)).1 ∈ Ioo (0 : ℝ) 1
  /-- The core stays off the two sides of the rectangle. -/
  abs_core_snd_lt : ∀ t ∈ Icc (0 : ℝ) 1, |(Θ (t, 0)).2| < 1
  /-- Along the core the derivative is dominated by its diagonal. -/
  det : ∀ t ∈ Icc (0 : ℝ) 1,
    |(fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).1 *
        (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).2| <
      |(fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).1 *
        (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).2|
  /-- Along the core the second coordinate increases across the core. -/
  snd_pos : ∀ t ∈ Icc (0 : ℝ) 1,
    0 < (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (0, 1)).2
  /-- The first coordinate runs along the core with the sign `ε`. -/
  fst_pos : ∀ t ∈ Icc (0 : ℝ) 1,
    0 < ε * (fderivWithin ℝ Θ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) (1, 0)).1

variable {n₀ m₀ : ℕ} {c₀ : Fin n₀ → ℝ × ℝ → S × ℝ} {b : Fin m₀ → ℝ × ℝ → S × ℝ}
  {C : Fin n → ℝ × ℝ → S × ℝ}

/-- **A germ inside a boundary tangle.**  Closed germs with cores in the closed bands of a
boundary tangle, together with the rectangles of the tangle after maps `Γ j` of the strip into
the rectangles, form a germ of a tangle as soon as each `Γ j` has injective derivative along its
core, an embedded core, sends exactly the two ends of the strip into the ends of the rectangle,
each into one end, and runs upwards through the ends, off the corners. -/
theorem _root_.Skein.IsTangleParam.isTangleGerm_comp (h : IsTangleParam I X c₀ b)
    (hC : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) C) (hCmem : ∀ i s, C i (s, 0) ∈ bandSet c₀)
    {ι : Fin m → Fin m₀} (hι : Function.Injective ι) {Γ : Fin m → ℝ × ℝ → ℝ × ℝ}
    (hΓ : ∀ j, ContDiffOn ℝ ∞ (Γ j) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hmaps : ∀ j, MapsTo (Γ j) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) bandRect)
    (hinj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (fderivWithin ℝ (Γ j) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0)))
    (hcore : ∀ j, InjOn (fun t => Γ j (t, 0)) (Icc (0 : ℝ) 1))
    (hend : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s,
      ((Γ j (t, s)).1 = 0 ∨ (Γ j (t, s)).1 = 1) ↔ (t = 0 ∨ t = 1))
    (hfst : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, (Γ j (t, s)).1 = (Γ j (t, 0)).1)
    (hoff : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), |(Γ j (t, 0)).2| < 1)
    (hup : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s => (Γ j (t, s)).2) d 0) :
    IsTangleGerm I X C fun j p => b (ι j) (Γ j p) := by
  obtain ⟨⟨-, hsm, -, hinjb, hbd, hdisj⟩, hends, -, hheight⟩ := id h
  have hend01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hstrip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ,
      ((t, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun t ht s => ⟨ht, mem_univ _⟩
  have hΓe : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (Γ j (t, 0)).1 ∈ ({0, 1} : Set ℝ) :=
    fun j t ht => (hend j t (hend01 t ht) 0).2 ht
  refine ⟨hC, fun j => ?_, fun j t ht => ?_, fun j j' t ht t' ht' e => ?_,
    fun i s j t ht e => ?_, fun j t ht s => ?_, fun j t ht s => ?_, fun j t ht => ?_,
    fun j j' t ht t' ht' hcomp hheq => ?_⟩
  · exact (hsm (ι j)).comp (contMDiffOn_iff_contDiffOn.2 (hΓ j)) (hmaps j)
  · exact h.injective_mfderivWithin_arc_comp (ι j) (uniqueDiffOn_strip (t, 0) (hstrip t ht 0))
      ((hΓ j (t, 0) (hstrip t ht 0)).differentiableWithinAt (by simp)) (hmaps j)
      (hstrip t ht 0) (hinj j t ht)
  · obtain ⟨hj, hp⟩ := hinjb (ι j) (ι j') _ (hmaps j (hstrip t ht 0)) _
      (hmaps j' (hstrip t' ht' 0)) e
    have hjj := hι hj
    subst hjj
    exact ⟨rfl, hcore j ht ht' hp⟩
  · refine disjoint_left.1 hdisj (hCmem i s) ?_
    rw [e]
    exact mem_iUnion.2 ⟨ι j, _, hmaps j (hstrip t ht 0), rfl⟩
  · exact (hbd (ι j) _ (hmaps j (hstrip t ht s))).trans (hend j t ht s)
  · have ht' := hend01 t ht
    have he := hΓe j t ht
    have hs2 := (hmaps j (hstrip t ht' s)).2
    have h02 := (hmaps j (hstrip t ht' 0)).2
    have e1 : Γ j (t, s) = ((Γ j (t, 0)).1, (Γ j (t, s)).2) := Prod.ext (hfst j t ht s) rfl
    have e2 : (b (ι j) (Γ j (t, s))).1 = (b (ι j) ((Γ j (t, 0)).1, 0)).1 :=
      (congrArg (fun q => (b (ι j) q).1) e1).trans (hends (ι j) _ he _ hs2).2
    have e3 : (b (ι j) (Γ j (t, 0))).1 = (b (ι j) ((Γ j (t, 0)).1, 0)).1 :=
      (hends (ι j) _ he _ h02).2
    exact ⟨e2.trans e3.symm, (hends (ι j) _ he _ h02).1⟩
  · obtain ⟨d, hd, hder'⟩ := hup j t ht
    have heq : (fun s => (b (ι j) (Γ j (t, s))).2) =
        fun s => (b (ι j) ((Γ j (t, 0)).1, (Γ j (t, s)).2)).2 :=
      funext fun s => congrArg (fun q => (b (ι j) q).2)
        (Prod.ext (hfst j t ht s) rfl : Γ j (t, s) = ((Γ j (t, 0)).1, (Γ j (t, s)).2))
    show 0 < deriv (fun s => (b (ι j) (Γ j (t, s))).2) 0
    rw [heq]
    exact h.deriv_end_height_comp_pos (ι j) (hΓe j t ht) (hoff j t ht) hder' hd
  · have ht01 := hend01 t ht
    have ht01' := hend01 t' ht'
    have hm := hmaps j (hstrip t ht01 0)
    have hm' := hmaps j' (hstrip t' ht01' 0)
    have hp : b (ι j) (Γ j (t, 0)) ∈ bandSystemSet c₀ b :=
      Or.inr (mem_iUnion.2 ⟨ι j, _, hm, rfl⟩)
    have hq : b (ι j') (Γ j' (t', 0)) ∈ bandSystemSet c₀ b :=
      Or.inr (mem_iUnion.2 ⟨ι j', _, hm', rfl⟩)
    have e := hheight _ hp _ hq ((hbd (ι j) _ hm).2 (hΓe j t ht))
      ((hbd (ι j') _ hm').2 (hΓe j' t' ht')) hcomp hheq
    obtain ⟨hj, hpp⟩ := hinjb (ι j) (ι j') _ hm _ hm' e
    have hjj := hι hj
    subst hjj
    exact ⟨rfl, hcore j ht01 ht01' hpp⟩

/-- **The pushed germ.**  The rectangles of a boundary tangle after the push, with closed germs
whose cores stay in the closed bands, form a germ of a tangle. -/
theorem _root_.Skein.IsTangleParam.isTangleGerm_pushMap (h : IsTangleParam I X c₀ b)
    (hC : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) C) (hCmem : ∀ i s, C i (s, 0) ∈ bandSet c₀)
    {δ : Fin m₀ → ℝ} (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j ≤ 1) (u : ℝ) :
    IsTangleGerm I X C fun j p => b j (pushMap (δ j) u p) := by
  refine h.isTangleGerm_comp hC hCmem (ι := id) Function.injective_id
    (Γ := fun j => pushMap (δ j) u) (fun j => ?_) (fun j p hp => pushMap_mem (hδ0 j) (hδ1 j) u hp)
    (fun j t ht => injective_fderivWithin_pushMap (hδ0 j) (hδ1 j) u ht)
    (fun j x _ y _ e => congrArg Prod.fst e) (fun j t _ s => Iff.rfl) (fun j t _ s => rfl)
    (fun j t _ => abs_pushFibre_zero_lt (hδ0 j) (hδ1 j) u)
    (fun j t _ => ⟨_, pushFibre_deriv_pos (hδ0 j) (hδ1 j) u, hasDerivAt_pushFibre (δ j) u⟩)
  exact ((contDiff_pushMap (δ j)).comp (contDiff_const.prodMk contDiff_id)).contDiffOn

/-- **The straightened germ.**  The rectangles of a boundary tangle after the straightenings of
maps of the strip which can be straightened, with closed germs whose cores stay in the closed
bands, form a germ of a tangle. -/
theorem _root_.Skein.IsTangleParam.isTangleGerm_straighten (h : IsTangleParam I X c₀ b)
    (hC : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) C) (hCmem : ∀ i s, C i (s, 0) ∈ bandSet c₀)
    {ι : Fin m → Fin m₀} (hι : Function.Injective ι) {Θ : Fin m → ℝ × ℝ → ℝ × ℝ}
    {ε : Fin m → ℝ} (hΘ : ∀ j, IsStraightenable (Θ j) (ε j)) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) : IsTangleGerm I X C fun j p => b (ι j) (straighten (Θ j) (ε j) σ p) := by
  have hend01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hdiff : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (Θ j) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) := fun j t ht =>
    ((hΘ j).contDiffOn (t, 0) ⟨ht, mem_univ _⟩).differentiableWithinAt (by simp)
  refine h.isTangleGerm_comp hC hCmem hι (Γ := fun j => straighten (Θ j) (ε j) σ)
    (fun j => contDiffOn_straighten_apply (hΘ j).contDiffOn (ε j) σ)
    (fun j p hp => straighten_mem (hΘ j).mapsTo (hΘ j).sign hσ0 hσ1 hp)
    (fun j t ht => injective_fderivWithin_straighten (hdiff j t ht) ht (hΘ j).sign hσ0 hσ1
      ((hΘ j).det t ht) ((hΘ j).snd_pos t ht) ((hΘ j).fst_pos t ht))
    (fun j => injOn_straighten_core (hΘ j).contDiffOn (hΘ j).sign hσ0 hσ1 (hΘ j).fst_pos)
    (fun j t ht s => ⟨fun h01 => ?_, fun h01 => ?_⟩) (fun j t ht s => ?_)
    (fun j t ht => abs_straighten_core_snd_lt (ε j) hσ0 hσ1
      ((hΘ j).abs_core_snd_lt t (hend01 t ht)))
    (fun j t ht => ⟨_, (hΘ j).snd_pos t (hend01 t ht),
      hasDerivAt_straighten_snd (hdiff j t (hend01 t ht)) (hend01 t ht) (ε j) σ⟩)
  · by_contra hne
    rw [not_or] at hne
    have hI : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    have hmem := straighten_fst_mem_Ioo (hΘ j).sign hσ0 hσ1 hI ((hΘ j).fst_mem_Ioo t hI s)
      (σ := σ)
    rcases h01 with h0 | h1
    · exact hmem.1.ne' h0
    · exact hmem.2.ne h1
  · have hst := straighten_end_fst (σ := σ) (hΘ j).sign (hΘ j).fst_zero (hΘ j).fst_one h01 s
    rw [hst.1]
    exact hst.2
  · rw [(straighten_end_fst (σ := σ) (hΘ j).sign (hΘ j).fst_zero (hΘ j).fst_one ht s).1,
      (straighten_end_fst (σ := σ) (hΘ j).sign (hΘ j).fst_zero (hΘ j).fst_one ht 0).1]

end KRel

end Skein
