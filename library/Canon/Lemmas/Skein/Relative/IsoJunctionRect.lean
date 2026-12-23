/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Wall.RectTransition

/-!
# Two parametrisations of one rectangle: from one narrowing to the other

Let `f` and `g` be two parametrisations of one embedded rectangle of a manifold by the rectangle
`[0, 1] × [-1, 1]`, both smooth with injective differential, which meets a set `B` exactly in its
two ends (`Skein.IsRectPair`); for a rectangle of a relative framed link `B` is the boundary of
the region.  The transition `θ = Skein.rectTransition g f` is a smooth bijection of the
rectangle, with injective derivative, which maps the ends to the ends.

The rectangle `f` narrowed by a width function `w'` is `g ∘ θ` narrowed by `w'`.  Narrowing
further in the second parametrisation, by the widths `1 - τ + τ * w x`, moves it for `τ` from `0`
to `1` into the rectangle `g` narrowed by `w`, through embedded rectangles with the same ends
(`Skein.KRel.junctionMap`).

## Main definitions

* `Skein.KRel.narrowMap r`: the change `(s, t) ↦ (s, r s * t)` of the width variable.
* `Skein.IsRectPair I B f g`: two parametrisations of one embedded rectangle which meets `B`
  in its two ends.
* `Skein.KRel.junctionMap θ w w' τ`: the change of parameters
  `narrowMap (1 - τ + τ * w) ∘ θ ∘ narrowMap w'`.

## Main results

* `Skein.IsRectPair.contMDiffOn_comp_junctionMap`,
  `Skein.IsRectPair.injective_mfderivWithin_comp_junctionMap`,
  `Skein.IsRectPair.injOn_comp_junctionMap`, `Skein.IsRectPair.comp_junctionMap_mem_iff`,
  `Skein.IsRectPair.comp_junctionMap_of_end`: the rectangles `g ∘ junctionMap θ w w' τ` are
  smooth jointly in the time and the point, embedded, meet `B` in their two ends and have the
  ends of `f`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KRel

/-! ### The change of the width variable -/

/-- The change of the width variable of the rectangle by the width function `r`. -/
def narrowMap (r : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, r p.1 * p.2)

/-- A change of the width variable by widths in `(0, 1]` maps the rectangle into itself. -/
theorem narrowMap_mem {r : ℝ → ℝ} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, r s ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    narrowMap r p ∈ bandRect := by
  refine ⟨hp.1, abs_le.1 ?_⟩
  change |r p.1 * p.2| ≤ 1
  rw [abs_mul, abs_of_pos (h0 p.1 hp.1)]
  exact (mul_le_of_le_one_right (h0 p.1 hp.1).le (abs_le.2 hp.2)).trans (h1 p.1 hp.1)

/-- A change of the width variable by positive widths is injective on the rectangle. -/
theorem injOn_narrowMap {r : ℝ → ℝ} (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s) :
    InjOn (narrowMap r) bandRect := by
  intro p hp p' _ h
  have h1 : p.1 = p'.1 := by
    have := congrArg Prod.fst h
    exact this
  have h2 : r p.1 * p.2 = r p'.1 * p'.2 := by
    have := congrArg Prod.snd h
    exact this
  rw [← h1] at h2
  exact Prod.ext h1 (mul_left_cancel₀ (h0 p.1 hp.1).ne' h2)

/-- Where the width is `1` the change of the width variable is the identity. -/
theorem narrowMap_eq_self {r : ℝ → ℝ} {p : ℝ × ℝ} (h : r p.1 = 1) : narrowMap r p = p := by
  rw [narrowMap, h, one_mul]

/-- The change of the width variable by a smooth width function is smooth. -/
theorem contDiff_narrowMap {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (narrowMap r) :=
  contDiff_fst.prodMk ((hr.comp contDiff_fst).mul contDiff_snd)

/-- Where the width does not vanish the change of the width variable is an immersion. -/
theorem injective_fderiv_narrowMap {r : ℝ → ℝ} (p : ℝ × ℝ) (hr : DifferentiableAt ℝ r p.1)
    (h0 : r p.1 ≠ 0) : Injective (fderiv ℝ (narrowMap r) p) :=
  injective_fderiv_narrow p hr h0

/-- The width `1 - τ + τ * w s`, between the width `1` and the width `w s`. -/
theorem mixWidth_pos {τ x : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : 0 < x) : 0 < 1 - τ + τ * x := by
  rcases hτ.2.eq_or_lt with h | h
  · rw [h]
    simpa using hx
  · have := mul_nonneg hτ.1 hx.le
    linarith

/-- The width `1 - τ + τ * x` is at most `1` when `x` is. -/
theorem mixWidth_le_one {τ x : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hx : x ≤ 1) : 1 - τ + τ * x ≤ 1 := by
  have := mul_le_mul_of_nonneg_left hx hτ.1
  linarith

/-! ### The change of parameters of the junction -/

/-- The change of parameters of the junction: narrow by `w'`, apply the transition `θ`, narrow
by the widths `1 - τ + τ * w x`. -/
def junctionMap (θ : ℝ × ℝ → ℝ × ℝ) (w w' : ℝ → ℝ) (τ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  narrowMap (fun x => 1 - τ + τ * w x) (θ (narrowMap w' p))

/-- At the time `0` the change of parameters of the junction does not narrow after the
transition. -/
theorem junctionMap_zero (θ : ℝ × ℝ → ℝ × ℝ) (w w' : ℝ → ℝ) (p : ℝ × ℝ) :
    junctionMap θ w w' 0 p = θ (narrowMap w' p) := by
  simp [junctionMap, narrowMap]

/-- At the time `1` the change of parameters of the junction narrows by `w` after the
transition. -/
theorem junctionMap_one (θ : ℝ × ℝ → ℝ × ℝ) (w w' : ℝ → ℝ) (p : ℝ × ℝ) :
    junctionMap θ w w' 1 p = narrowMap w (θ (narrowMap w' p)) := by
  simp [junctionMap, narrowMap]

end KRel

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The maps `f` and `g` parametrise one embedded rectangle which meets the set `B` exactly in
its two ends: both are smooth on the rectangle `[0, 1] × [-1, 1]` with injective differential and
injective there, they have the same image, and a point of the rectangle is sent into `B` by
either of them exactly when it lies on one of the two ends `s = 0` and `s = 1`. -/
structure IsRectPair (I : ModelWithCorners ℝ E H) (B : Set W) (f g : ℝ × ℝ → W) : Prop where
  /-- The first map is smooth on the rectangle. -/
  contMDiffOn_left : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect
  /-- The second map is smooth on the rectangle. -/
  contMDiffOn_right : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ g bandRect
  /-- The differential of the first map is injective. -/
  injective_left : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p)
  /-- The differential of the second map is injective. -/
  injective_right : ∀ p ∈ bandRect, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I g bandRect p)
  /-- The first map is injective on the rectangle. -/
  injOn_left : InjOn f bandRect
  /-- The second map is injective on the rectangle. -/
  injOn_right : InjOn g bandRect
  /-- The two maps have the same image. -/
  image_eq : f '' bandRect = g '' bandRect
  /-- The first map sends exactly the two ends into `B`. -/
  mem_left_iff : ∀ p ∈ bandRect, f p ∈ B ↔ p.1 = 0 ∨ p.1 = 1
  /-- The second map sends exactly the two ends into `B`. -/
  mem_right_iff : ∀ p ∈ bandRect, g p ∈ B ↔ p.1 = 0 ∨ p.1 = 1

/-- The differential within a set `D₁` of a composition `f ∘ ρ`, where `ρ` is a map of normed
spaces which has an injective derivative within `D₁` at the point and sends `D₁` into a set `D`
on which `f` is smooth, is injective where the differential of `f` within `D` is. -/
theorem KRel.injective_mfderivWithin_comp_of_hasFDerivWithinAt
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : E₂ → W} {D : Set E₂}
    (hf : ContMDiffOn 𝓘(ℝ, E₂) I ∞ f D) {ρ : E₁ → E₂} {D₁ : Set E₁} (hD₁ : UniqueDiffOn ℝ D₁)
    (hmaps : MapsTo ρ D₁ D) {x : E₁} (hx : x ∈ D₁) {ρ' : E₁ →L[ℝ] E₂}
    (hρ : HasFDerivWithinAt ρ ρ' D₁ x) (hρinj : Injective ρ')
    (hinj : Injective (mfderivWithin 𝓘(ℝ, E₂) I f D (ρ x))) :
    Injective (mfderivWithin 𝓘(ℝ, E₁) I (f ∘ ρ) D₁ x) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, E₁) D₁ x := (hD₁ x hx).uniqueMDiffWithinAt
  have hg : MDifferentiableWithinAt 𝓘(ℝ, E₂) I f D (ρ x) :=
    (hf (ρ x) (hmaps hx)).mdifferentiableWithinAt (by simp)
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ρ D₁ x :=
    hρ.differentiableWithinAt.mdifferentiableWithinAt
  have hf' : mfderivWithin 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ρ D₁ x = ρ' := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hρ.fderivWithin (hD₁ x hx)
  have hcomp := mfderivWithin_comp x hg hfd hmaps hu
  rw [hf'] at hcomp
  rw [hcomp]
  exact hinj.comp hρinj

namespace IsRectPair

variable {B : Set W} {f g : ℝ × ℝ → W}

/-! ### The transition -/

/-- The transition maps the rectangle into itself. -/
theorem transition_mem (h : IsRectPair I B f g) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    rectTransition g f p ∈ bandRect :=
  rectTransition_mem h.image_eq.subset hp

/-- The second map after the transition is the first map. -/
theorem apply_transition (h : IsRectPair I B f g) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    g (rectTransition g f p) = f p :=
  apply_rectTransition h.image_eq.subset hp

/-- The transition is injective on the rectangle. -/
theorem injOn_transition (h : IsRectPair I B f g) : InjOn (rectTransition g f) bandRect := by
  intro p hp p' hp' hpp'
  refine h.injOn_left hp hp' ?_
  rw [← h.apply_transition hp, ← h.apply_transition hp', hpp']

/-- The transition maps the rectangle onto itself. -/
theorem surjOn_transition (h : IsRectPair I B f g) :
    SurjOn (rectTransition g f) bandRect bandRect := by
  intro q hq
  obtain ⟨p, hp, hpq⟩ : g q ∈ f '' bandRect := h.image_eq ▸ mem_image_of_mem g hq
  exact ⟨p, hp, rectTransition_eq h.injOn_right hq hpq.symm⟩

/-- The transition maps the two ends to the two ends and the rest of the rectangle to the
rest. -/
theorem transition_fst_iff (h : IsRectPair I B f g) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ((rectTransition g f p).1 = 0 ∨ (rectTransition g f p).1 = 1) ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [← h.mem_right_iff _ (h.transition_mem hp), h.apply_transition hp, h.mem_left_iff p hp]

variable [T2Space W] [IsManifold I ∞ W]

/-- The transition is smooth on the closed rectangle. -/
theorem contDiffOn_transition (h : IsRectPair I B f g) :
    ContDiffOn ℝ ∞ (rectTransition g f) bandRect :=
  contDiffOn_rectTransition h.contMDiffOn_left h.contMDiffOn_right h.injOn_right
    h.image_eq.subset h.injective_right

/-- The derivative of the transition within the rectangle is injective. -/
theorem injective_fderivWithin_transition (h : IsRectPair I B f g) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : Injective (fderivWithin ℝ (rectTransition g f) bandRect p) :=
  injective_fderivWithin_rectTransition h.contMDiffOn_left h.contMDiffOn_right h.injOn_right
    h.image_eq.subset h.injective_right hp (h.injective_left p hp)

/-! ### The junction -/

section Junction

variable {c c' : ℝ} {w w' : ℝ → ℝ} {τ : ℝ}

omit [T2Space W] [IsManifold I ∞ W] in
/-- The change of parameters of the junction maps the rectangle into itself. -/
theorem junctionMap_mem (h : IsRectPair I B f g) (ht : IsTaper c w) (ht' : IsTaper c' w')
    (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    junctionMap (rectTransition g f) w w' τ p ∈ bandRect :=
  narrowMap_mem (fun s hs => mixWidth_pos hτ (ht.width_pos s hs))
    (fun s hs => mixWidth_le_one hτ (ht.width_le_one s hs))
    (h.transition_mem (narrowMap_mem ht'.width_pos ht'.width_le_one hp))

omit [T2Space W] [IsManifold I ∞ W] in
/-- The change of parameters of the junction is injective on the rectangle. -/
theorem injOn_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w) (ht' : IsTaper c' w')
    (hτ : τ ∈ Icc (0 : ℝ) 1) : InjOn (junctionMap (rectTransition g f) w w' τ) bandRect := by
  intro p hp p' hp' hpp'
  have h1 := narrowMap_mem ht'.width_pos ht'.width_le_one hp
  have h2 := narrowMap_mem ht'.width_pos ht'.width_le_one hp'
  exact injOn_narrowMap ht'.width_pos hp hp' (h.injOn_transition h1 h2
    (injOn_narrowMap (fun s hs => mixWidth_pos hτ (ht.width_pos s hs))
      (h.transition_mem h1) (h.transition_mem h2) hpp'))

omit [T2Space W] [IsManifold I ∞ W] in
/-- The change of parameters of the junction maps the two ends to the two ends and the rest of
the rectangle to the rest. -/
theorem junctionMap_fst_iff (h : IsRectPair I B f g) (ht' : IsTaper c' w') {p : ℝ × ℝ}
    (hp : p ∈ bandRect) :
    ((junctionMap (rectTransition g f) w w' τ p).1 = 0 ∨
      (junctionMap (rectTransition g f) w w' τ p).1 = 1) ↔ p.1 = 0 ∨ p.1 = 1 :=
  h.transition_fst_iff (p := narrowMap w' p) (narrowMap_mem ht'.width_pos ht'.width_le_one hp)

omit [T2Space W] [IsManifold I ∞ W] in
/-- On the two ends the change of parameters of the junction is the transition. -/
theorem junctionMap_of_end (h : IsRectPair I B f g) (ht : IsTaper c w) (ht' : IsTaper c' w')
    {p : ℝ × ℝ} (hp : p ∈ bandRect) (hend : p.1 = 0 ∨ p.1 = 1) :
    junctionMap (rectTransition g f) w w' τ p = rectTransition g f p := by
  have h1 : narrowMap w' p = p := by
    refine narrowMap_eq_self ?_
    rcases hend with h0 | h0 <;> rw [h0]
    · exact ht'.width_zero
    · exact ht'.width_one
  rw [junctionMap, h1]
  refine narrowMap_eq_self ?_
  rcases (h.transition_fst_iff hp).2 hend with h0 | h0 <;> rw [h0]
  · rw [ht.width_zero]
    ring
  · rw [ht.width_one]
    ring

/-- The change of parameters of the junction is smooth on the rectangle, jointly in the time and
the point. -/
theorem contDiffOn_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => junctionMap (rectTransition g f) w w' (φ q.1) q.2)
      (univ ×ˢ bandRect) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => rectTransition g f (narrowMap w' q.2))
      (univ ×ˢ bandRect) :=
    h.contDiffOn_transition.comp
      ((contDiff_narrowMap ht'.contDiff).comp contDiff_snd).contDiffOn
      fun q hq => narrowMap_mem ht'.width_pos ht'.width_le_one hq.2
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => φ q.1) (univ ×ˢ bandRect) :=
    (hφ.comp contDiff_fst).contDiffOn
  change ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
    (((rectTransition g f (narrowMap w' q.2)).1,
      (1 - φ q.1 + φ q.1 * w (rectTransition g f (narrowMap w' q.2)).1) *
        (rectTransition g f (narrowMap w' q.2)).2) : ℝ × ℝ)) (univ ×ˢ bandRect)
  exact h1.fst.prodMk (((contDiffOn_const.sub h2).add
    (h2.mul (ht.contDiff.comp_contDiffOn h1.fst))).mul h1.snd)

/-- The change of parameters of the junction has an injective derivative within the rectangle at
each of its points. -/
theorem exists_hasFDerivWithinAt_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ,
      HasFDerivWithinAt (junctionMap (rectTransition g f) w w' τ) L bandRect p ∧ Injective L := by
  have hp1 := narrowMap_mem ht'.width_pos ht'.width_le_one hp
  have hp2 := h.transition_mem hp1
  have hmix : ContDiff ℝ ∞ fun x => 1 - τ + τ * w x :=
    contDiff_const.add (contDiff_const.mul ht.contDiff)
  have h1 : HasFDerivAt (narrowMap w') (fderiv ℝ (narrowMap w') p) p :=
    ((contDiff_narrowMap ht'.contDiff).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivWithinAt (rectTransition g f)
      (fderivWithin ℝ (rectTransition g f) bandRect (narrowMap w' p)) bandRect (narrowMap w' p) :=
    (h.contDiffOn_transition.differentiableOn (by simp) _ hp1).hasFDerivWithinAt
  have h3 : HasFDerivAt (narrowMap fun x => 1 - τ + τ * w x)
      (fderiv ℝ (narrowMap fun x => 1 - τ + τ * w x) (rectTransition g f (narrowMap w' p)))
      (rectTransition g f (narrowMap w' p)) :=
    ((contDiff_narrowMap hmix).differentiable (by simp) _).hasFDerivAt
  refine ⟨_, h3.comp_hasFDerivWithinAt p (h2.comp p h1.hasFDerivWithinAt
    fun q hq => narrowMap_mem ht'.width_pos ht'.width_le_one hq), ?_⟩
  have i1 : Injective (fderiv ℝ (narrowMap w') p) :=
    injective_fderiv_narrowMap p ((ht'.contDiff.differentiable (by simp)) _)
      (ht'.width_pos p.1 hp.1).ne'
  have i2 := h.injective_fderivWithin_transition hp1
  have i3 : Injective (fderiv ℝ (narrowMap fun x => 1 - τ + τ * w x)
      (rectTransition g f (narrowMap w' p))) :=
    injective_fderiv_narrowMap _ ((hmix.differentiable (by simp)) _)
      (mixWidth_pos hτ (ht.width_pos _ hp2.1)).ne'
  exact i3.comp (i2.comp i1)

/-! ### The rectangles of the junction -/

/-- The rectangles of the junction are smooth on the rectangle, jointly in the time and the
point. -/
theorem contMDiffOn_comp_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => g (junctionMap (rectTransition g f) w w' (φ q.1) q.2))
      (univ ×ˢ bandRect) :=
  h.contMDiffOn_right.comp (h.contDiffOn_junctionMap ht ht' hφ).contMDiffOn
    fun q hq => h.junctionMap_mem ht ht' (hφI q.1) hq.2

/-- A rectangle of the junction is smooth on the rectangle. -/
theorem contMDiffOn_comp_junctionMap_of_mem (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p => g (junctionMap (rectTransition g f) w w' τ p))
      bandRect := by
  have h1 : ContDiffOn ℝ ∞ (junctionMap (rectTransition g f) w w' τ) bandRect := by
    have h2 := (h.contDiffOn_junctionMap ht ht' (contDiff_const (c := τ))).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((0 : ℝ), p)).contDiffOn
      (fun p hp => (⟨mem_univ _, hp⟩ : ((0 : ℝ), p) ∈ (univ : Set ℝ) ×ˢ bandRect))
    exact h2
  exact h.contMDiffOn_right.comp h1.contMDiffOn fun p hp => h.junctionMap_mem ht ht' hτ hp

/-- A rectangle of the junction has an injective differential within the rectangle. -/
theorem injective_mfderivWithin_comp_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I
      (fun p => g (junctionMap (rectTransition g f) w w' τ p)) bandRect p) := by
  obtain ⟨L, hL, hLinj⟩ := h.exists_hasFDerivWithinAt_junctionMap ht ht' hτ hp
  exact injective_mfderivWithin_comp_of_hasFDerivWithinAt h.contMDiffOn_right uniqueDiffOn_bandRect
    (fun q hq => h.junctionMap_mem ht ht' hτ hq) hp hL hLinj
    (h.injective_right _ (h.junctionMap_mem ht ht' hτ hp))

omit [T2Space W] [IsManifold I ∞ W] in
/-- A rectangle of the junction is injective on the rectangle. -/
theorem injOn_comp_junctionMap (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') (hτ : τ ∈ Icc (0 : ℝ) 1) :
    InjOn (fun p => g (junctionMap (rectTransition g f) w w' τ p)) bandRect :=
  fun _ hp _ hp' hpp' => h.injOn_junctionMap ht ht' hτ hp hp'
    (h.injOn_right (h.junctionMap_mem ht ht' hτ hp) (h.junctionMap_mem ht ht' hτ hp') hpp')

omit [T2Space W] [IsManifold I ∞ W] in
/-- A rectangle of the junction meets `B` exactly in its two ends. -/
theorem comp_junctionMap_mem_iff (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    g (junctionMap (rectTransition g f) w w' τ p) ∈ B ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [h.mem_right_iff _ (h.junctionMap_mem ht ht' hτ hp), h.junctionMap_fst_iff ht' hp]

omit [T2Space W] [IsManifold I ∞ W] in
/-- A rectangle of the junction has the ends of the first parametrisation. -/
theorem comp_junctionMap_of_end (h : IsRectPair I B f g) (ht : IsTaper c w)
    (ht' : IsTaper c' w') {p : ℝ × ℝ} (hp : p ∈ bandRect) (hend : p.1 = 0 ∨ p.1 = 1) :
    g (junctionMap (rectTransition g f) w w' τ p) = f p := by
  rw [h.junctionMap_of_end ht ht' hp hend, h.apply_transition hp]

end Junction

end IsRectPair

end Skein
