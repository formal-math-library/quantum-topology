/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.EdgeMonotone
import Canon.Lemmas.Skein.MullerBasisProof.Smoothing.Perturbation
import Canon.Skein.BoundaryTangle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving a planar band to vertical position

An embedded rectangle, or strip of degree one, of the plane which meets every vertical line in an
interval is moved in three stages to the band `(t, s) ↦ (t, η t + L s)`, the moves being embedded
with positive Jacobian along the core: first the abscissa is pushed slightly towards the
parameter, then the core slides close to a long edge, along which the abscissa now increases, and
finally everything is interpolated linearly.

## Main definitions

* `Skein.MullerSmoothing.planarJacobian`: the Jacobian of a linear map of the plane.
* `Skein.MullerSmoothing.IsRectMove`, `Skein.MullerSmoothing.IsStripMove`: the moves.

## Main statements

* `Skein.MullerSmoothing.exists_rect_moves`, `Skein.MullerSmoothing.exists_strip_moves`.
-/

open Set Filter Function
open scoped Topology ContDiff

noncomputable section

namespace Skein.MullerSmoothing

/-- The Jacobian of a linear map of the plane. -/
def planarJacobian (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ :=
  (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2

/-- A linear map of the plane is injective exactly when its Jacobian is not zero. -/
theorem injective_iff_planarJacobian_ne_zero (D : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    Function.Injective D ↔ planarJacobian D ≠ 0 := by
  have hlin : ∀ p q : ℝ, D (p, q) = p • D (1, 0) + q • D (0, 1) := fun p q => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  constructor
  · intro hi h
    unfold planarJacobian at h
    have key : ∀ p q : ℝ, p * (D (1, 0)).1 + q * (D (0, 1)).1 = 0 →
        p * (D (1, 0)).2 + q * (D (0, 1)).2 = 0 → p = 0 ∧ q = 0 := by
      intro p q h1 h2
      have h3 : D (p, q) = D (0, 0) := by
        rw [hlin p q, hlin 0 0]
        ext <;> simp [h1, h2]
      exact ⟨congrArg Prod.fst (hi h3), congrArg Prod.snd (hi h3)⟩
    obtain ⟨h1, h2⟩ := key (D (0, 1)).2 (-(D (1, 0)).2) (by linarith) (by ring)
    obtain ⟨h3, h4⟩ := key (D (0, 1)).1 (-(D (1, 0)).1) (by ring) (by linarith)
    have h5 : D (1, 0) = 0 := Prod.ext (by simpa using h4) (by simpa using h2)
    exact one_ne_zero (α := ℝ) (congrArg Prod.fst (hi (h5.trans (map_zero D).symm)))
  · intro h
    refine (injective_iff_map_eq_zero D).2 ?_
    rintro ⟨p, q⟩ hpq
    rw [hlin p q] at hpq
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
    unfold planarJacobian at h
    have hp : p * ((D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2) = 0 := by
      linear_combination (D (0, 1)).2 * h1 - (D (0, 1)).1 * h2
    have hq : q * ((D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2) = 0 := by
      linear_combination (D (1, 0)).1 * h2 - (D (1, 0)).2 * h1
    simp [(mul_eq_zero.1 hp).resolve_right h, (mul_eq_zero.1 hq).resolve_right h]

/-- A move of a rectangle of the plane, the abscissa in `[0, 1]` and `0`, `1` exactly at the two
ends: along the core it is injective with positive Jacobian, and the height increases across the
band at the ends. -/
structure IsRectMove (G : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The move is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2) (univ ×ˢ bandRect)
  /-- The abscissa stays in `[0, 1]`. -/
  mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, (G u p).1 ∈ Icc (0 : ℝ) 1
  /-- The abscissa is `0` exactly at the first end. -/
  eq_zero_iff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, (G u p).1 = 0 ↔ p.1 = 0
  /-- The abscissa is `1` exactly at the second end. -/
  eq_one_iff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandRect, (G u p).1 = 1 ↔ p.1 = 1
  /-- The move is an immersion along the core. -/
  jacobian_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < planarJacobian (fderivWithin ℝ (G u) bandRect (t, 0))
  /-- The core is embedded. -/
  injOn : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun t => G u (t, 0)) (Icc 0 1)
  /-- At the ends the height increases across the band. -/
  deriv_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
    0 < deriv (fun s => (G u (t, s)).2) 0

/-- A move of a strip of the plane of degree one: along the core it is injective with positive
Jacobian. -/
structure IsStripMove (G : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The move is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => G q.1 q.2)
    (univ ×ˢ ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
  /-- The move commutes with the translations by a period. -/
  add_one : ∀ u t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, G u (t + 1, s) = G u (t, s) + (1, 0)
  /-- The move is an immersion along the core. -/
  jacobian_pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
    0 < planarJacobian (fderivWithin ℝ (G u) ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (t, 0))
  /-- The core is embedded. -/
  injOn : ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective fun t => G u (t, 0)

/-! ### The derivatives of the stages -/

section Stages

variable {g : ℝ × ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)} {p : ℝ × ℝ} {D : ℝ × ℝ →L[ℝ] ℝ × ℝ}

/-- The first stage: the abscissa pushed towards the parameter by the factor `v`. -/
def push (g : ℝ × ℝ → ℝ × ℝ) (v : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - v) * (g p).1 + v * p.1, (g p).2)

/-- The second stage: the levels squeezed towards the level `s₀`. -/
def slide (s₀ u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, u * s₀ + (1 - u * s₀) * p.2)

/-- The third stage: linear interpolation towards the vertical band. -/
def lerp (g : ℝ × ℝ → ℝ × ℝ) (L u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - u) * (g p).1 + u * p.1, (1 - u) * (g p).2 + u * ((g (p.1, 0)).2 + L * p.2))

/-- The Jacobian of the first stage. -/
theorem planarJacobian_push (hu : UniqueDiffWithinAt ℝ K p) (hg : HasFDerivWithinAt g D K p)
    (v : ℝ) : planarJacobian (fderivWithin ℝ (push g v) K p) =
      (1 - v) * planarJacobian D + v * (D (0, 1)).2 := by
  have h := ((hg.fst.const_mul (1 - v)).add
    ((hasFDerivWithinAt_fst (𝕜 := ℝ) (p := p) (s := K)).const_mul v)).prodMk hg.snd
  rw [show fderivWithin ℝ (push g v) K p = _ from h.fderivWithin hu]
  simp [planarJacobian]
  ring

/-- The derivative of the second stage. -/
theorem hasFDerivAt_slide (s₀ u : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (slide s₀ u) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 - u * s₀) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (1 - u * s₀)).const_add (u * s₀))

/-- The Jacobian of the second stage. -/
theorem planarJacobian_slide {s₀ u : ℝ} (hu : UniqueDiffWithinAt ℝ K p)
    (hg : HasFDerivWithinAt g D K (slide s₀ u p)) (hK : MapsTo (slide s₀ u) K K) :
    planarJacobian (fderivWithin ℝ (g ∘ slide s₀ u) K p) =
      (1 - u * s₀) * planarJacobian D := by
  rw [(hg.comp p (hasFDerivAt_slide s₀ u p).hasFDerivWithinAt hK).fderivWithin hu]
  have h1 : D (0, 1 - u * s₀) = (1 - u * s₀) • D (0, 1) := by
    rw [← map_smul]
    congr 1
    ext <;> simp
  simp [planarJacobian, h1]
  ring

/-- The Jacobian of the third stage on the core. -/
theorem planarJacobian_lerp {t : ℝ} (hu : UniqueDiffWithinAt ℝ K (t, 0))
    (hg : HasFDerivWithinAt g D K (t, 0)) (hK : MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) K K)
    (L u : ℝ) : planarJacobian (fderivWithin ℝ (lerp g L u) K (t, 0)) =
      (1 - u) ^ 2 * planarJacobian D
        + u * (1 - u) * ((D (1, 0)).1 * L + (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2)
        + u ^ 2 * L := by
  have h0 : HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1, (0 : ℝ)))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) K (t, 0) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℝ))).prodMk
      (hasFDerivAt_const (0 : ℝ) _)).hasFDerivWithinAt
  have h1 := (hg.snd.comp (t, 0) h0 hK)
  have h := ((hg.fst.const_mul (1 - u)).add
      ((hasFDerivWithinAt_fst (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℝ)) (s := K)).const_mul u)).prodMk
    ((hg.snd.const_mul (1 - u)).add
      ((h1.add ((hasFDerivWithinAt_snd (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℝ)) (s := K)).const_mul L)
        ).const_mul u))
  rw [show fderivWithin ℝ (lerp g L u) K (t, 0) = _ from h.fderivWithin hu]
  simp [planarJacobian, show D ((0 : ℝ), (0 : ℝ)) = 0 from map_zero D]
  ring

/-- The first stage is smooth jointly in the factor. -/
theorem contDiffOn_push (hg : ContDiffOn ℝ ∞ g K) (κ : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => push g (q.1 * κ) q.2) (univ ×ˢ K) := by
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => g q.2) (univ ×ˢ K) :=
    hg.comp contDiffOn_snd fun q hq => hq.2
  have hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1 * κ) (univ ×ˢ K) :=
    contDiffOn_fst.mul contDiffOn_const
  exact (((contDiffOn_const.sub hv).mul h.fst).add (hv.mul contDiffOn_snd.fst)).prodMk h.snd

/-- The second stage is smooth jointly in the time. -/
theorem contDiffOn_slide (hg : ContDiffOn ℝ ∞ g K) {s₀ : ℝ}
    (hK : ∀ q ∈ (univ : Set ℝ) ×ˢ K, slide s₀ (Real.smoothTransition q.1) q.2 ∈ K) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => g (slide s₀ (Real.smoothTransition q.1) q.2))
      (univ ×ˢ K) := by
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => Real.smoothTransition q.1 * s₀ :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const
  refine hg.comp (ContDiff.contDiffOn ?_) hK
  exact contDiff_snd.fst.prodMk (hu.add ((contDiff_const.sub hu).mul contDiff_snd.snd))

/-- The third stage is smooth jointly in the time. -/
theorem contDiffOn_lerp (hg : ContDiffOn ℝ ∞ g K)
    (hK : MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) K K) (L : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => lerp g L q.1 q.2) (univ ×ˢ K) := by
  have h : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => g q.2) (univ ×ˢ K) :=
    hg.comp contDiffOn_snd fun q hq => hq.2
  have h0 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => g (q.2.1, 0)) (univ ×ˢ K) :=
    hg.comp ((contDiff_snd.fst.prodMk contDiff_const).contDiffOn) fun q hq => hK hq.2
  have hv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => 1 - q.1) (univ ×ˢ K) :=
    contDiffOn_const.sub contDiffOn_fst
  exact ((hv.mul h.fst).add (contDiffOn_fst.mul contDiffOn_snd.fst)).prodMk
    ((hv.mul h.snd).add (contDiffOn_fst.mul (h0.snd.add
      (contDiffOn_const.mul contDiffOn_snd.snd))))

end Stages

/-! ### The derivatives along the lines -/

section Partial

variable {g : ℝ × ℝ → ℝ × ℝ} {J : Set ℝ}

/-- The derivative along a level. -/
theorem hasDerivWithinAt_fst_line (hg : ContDiffOn ℝ ∞ g (J ×ˢ Icc (-1 : ℝ) 1)) {t s : ℝ}
    (ht : t ∈ J) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun τ => (g (τ, s)).1)
      ((fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) (t, s) (1, 0)).1) J t := by
  have h0 : HasDerivWithinAt (fun τ : ℝ => (τ, s)) ((1 : ℝ), (0 : ℝ)) J t :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_id t).prodMk (hasDerivAt_const t s))
  have hp : (t, s) ∈ J ×ˢ Icc (-1 : ℝ) 1 := ⟨ht, hs⟩
  have hmaps : MapsTo (fun τ : ℝ => (τ, s)) J (J ×ˢ Icc (-1 : ℝ) 1) := fun τ hτ => ⟨hτ, hs⟩
  exact HasFDerivWithinAt.comp_hasDerivWithinAt t
    (hg.differentiableOn (by simp) _ hp).hasFDerivWithinAt.fst h0 hmaps

/-- The derivatives across the band. -/
theorem hasDerivWithinAt_across (hg : ContDiffOn ℝ ∞ g (J ×ˢ Icc (-1 : ℝ) 1)) {t s : ℝ}
    (ht : t ∈ J) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun σ => g (t, σ)) (fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) (t, s) (0, 1))
      (Icc (-1 : ℝ) 1) s := by
  have h0 : HasDerivWithinAt (fun σ : ℝ => (t, σ)) ((0 : ℝ), (1 : ℝ)) (Icc (-1 : ℝ) 1) s :=
    HasDerivAt.hasDerivWithinAt ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  exact (hg.differentiableOn (by simp) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s
    h0 fun σ hσ => ⟨ht, hσ⟩

/-- The entries of the derivative and the Jacobian are continuous. -/
theorem continuousOn_fderivWithin_apply (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ Icc (-1 : ℝ) 1)) (v : ℝ × ℝ) :
    ContinuousOn (fun p => fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) p v) (J ×ˢ Icc (-1 : ℝ) 1) :=
  (hg.continuousOn_fderivWithin (hJ.prod (uniqueDiffOn_Icc (by norm_num))) (by simp)).clm_apply
    continuousOn_const

/-- The Jacobian is continuous. -/
theorem continuousOn_planarJacobian (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun p => planarJacobian (fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) p))
      (J ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 := continuousOn_fderivWithin_apply hJ hg (1, 0)
  have h2 := continuousOn_fderivWithin_apply hJ hg (0, 1)
  exact (h1.fst.mul h2.snd).sub (h2.fst.mul h1.snd)

/-- A nowhere vanishing Jacobian of a band has one sign. -/
theorem planarJacobian_pos_of_pos (hJc : IsPreconnected J) (hJ : UniqueDiffOn ℝ J)
    (hg : ContDiffOn ℝ ∞ g (J ×ˢ Icc (-1 : ℝ) 1))
    (hne : ∀ p ∈ J ×ˢ Icc (-1 : ℝ) 1,
      planarJacobian (fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) p) ≠ 0)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ J ×ˢ Icc (-1 : ℝ) 1)
    (h₀ : 0 < planarJacobian (fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) p₀)) :
    ∀ p ∈ J ×ˢ Icc (-1 : ℝ) 1,
      0 < planarJacobian (fderivWithin ℝ g (J ×ˢ Icc (-1 : ℝ) 1) p) := by
  intro p hp
  by_contra h
  obtain ⟨q, hq, hq0⟩ := (hJc.prod isPreconnected_Icc).intermediate_value hp hp₀
    (continuousOn_planarJacobian hJ hg) ⟨not_lt.1 h, h₀.le⟩
  exact hne q hq hq0

/-- A function which is positive on a compact set has a positive lower bound there. -/
theorem exists_pos_forall_le {K : Set (ℝ × ℝ)} (hK : IsCompact K) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f K) (hpos : ∀ p ∈ K, 0 < f p) : ∃ d > 0, ∀ p ∈ K, d ≤ f p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => hp.elim⟩
  · obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f p₀, hpos p₀ hp₀, fun p hp => hmin hp⟩

end Partial

/-! ### The moves -/

/-- **The moves of a rectangle.** -/
theorem exists_rect_moves {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiffOn ℝ ∞ g bandRect)
    (hd : ∀ p ∈ bandRect, Function.Injective (fderivWithin ℝ g bandRect p))
    (hinj : InjOn g bandRect)
    (hconn : ∀ X, ((fun p => (g p).2) '' {p ∈ bandRect | (g p).1 = X}).OrdConnected)
    (hmem : ∀ p ∈ bandRect, (g p).1 ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ p ∈ bandRect, (g p).1 = 0 ↔ p.1 = 0) (h1 : ∀ p ∈ bandRect, (g p).1 = 1 ↔ p.1 = 1)
    (hup : ∀ t ∈ ({0, 1} : Set ℝ), StrictMonoOn (fun s => (g (t, s)).2) (Icc (-1) 1)) :
    ∃ (η : ℝ → ℝ) (L₀ : ℝ), 0 < L₀ ∧ ContDiffOn ℝ ∞ η (Icc 0 1) ∧
      (∀ t ∈ ({0, 1} : Set ℝ), (g (t, -1)).2 < η t ∧ η t < (g (t, 1)).2) ∧
      ∀ L ≥ L₀, ∃ G₁ G₂ G₃ : ℝ → ℝ × ℝ → ℝ × ℝ,
        IsRectMove G₁ ∧ IsRectMove G₂ ∧ IsRectMove G₃ ∧ G₁ 0 = g ∧ G₂ 0 = G₁ 1 ∧ G₃ 0 = G₂ 1 ∧
        (∀ p, G₃ 1 p = (p.1, η p.1 + L * p.2)) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ), (G₁ u (t, 0)).2 = (g (t, 0)).2) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ),
          (G₂ u (t, 0)).2 ∈ (fun s => (g (t, s)).2) '' Icc (-1) 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ ({0, 1} : Set ℝ), (G₃ u (t, 0)).2 = η t := by
  unfold bandRect at *
  have hI : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> norm_num
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hI1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hJu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      hJu.prod (uniqueDiffOn_Icc (by norm_num))
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), planarJacobian
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) ≠ 0 := fun p hp =>
    (injective_iff_planarJacobian_ne_zero _).1 (hd p hp)
  -- at the ends only the height changes across the band
  have hend : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, s) (0, 1)).1 = 0 ∧
        0 < (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, s) (0, 1)).2 := by
    intro t ht s hs
    have hp : (t, s) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ⟨hI ht, hs⟩
    have hus := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) s hs
    have hA := hasDerivWithinAt_across hg (hI ht) hs
    have hval : ∀ σ ∈ Icc (-1 : ℝ) 1, (g (t, σ)).1 = t := fun σ hσ => by
      rcases ht with rfl | ht
      · exact (h0 _ ⟨⟨le_rfl, zero_le_one⟩, hσ⟩).2 rfl
      · obtain rfl : t = 1 := ht
        exact (h1 _ ⟨⟨zero_le_one, le_rfl⟩, hσ⟩).2 rfl
    have hxs : (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, s) (0, 1)).1 = 0 := by
      have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hA).congr
        (f₁ := fun _ => t) (fun σ hσ => (hval σ hσ).symm) (hval s hs).symm
      exact (h2.derivWithin hus).symm.trans ((hasDerivWithinAt_const s _ t).derivWithin hus)
    refine ⟨hxs, lt_of_le_of_ne ?_ fun e => hne _ hp ?_⟩
    · have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hA
      rw [← show derivWithin (fun σ => (g (t, σ)).2) (Icc (-1 : ℝ) 1) s =
        (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, s) (0,
            1)).2 from h2.derivWithin hus]
      exact (hup t ht).monotoneOn.derivWithin_nonneg
    · unfold planarJacobian
      rw [hxs, ← e]
      ring
  -- along the upper edge the abscissa does not decrease
  have hedge : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t,
      1) (1, 0)).1 := by
    intro t ht
    have hL := hasDerivWithinAt_fst_line hg ht hI1
    rw [← show derivWithin (fun τ => (g (τ, 1)).1) (Icc (0 : ℝ) 1) t =
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1,
          0)).1 from hL.derivWithin (hJu t ht)]
    exact (monotoneOn_edge (hg.of_le (by simp)) hinj hconn hmem
      (fun σ hσ => (h0 _ ⟨⟨le_rfl, zero_le_one⟩, hσ⟩).2 rfl)
      (fun σ hσ => (h1 _ ⟨⟨zero_le_one, le_rfl⟩, hσ⟩).2 rfl) abs_one).derivWithin_nonneg
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := ⟨⟨le_rfl, zero_le_one⟩, hI1⟩
  have hdet : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), 0 <
      planarJacobian (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
    refine planarJacobian_pos_of_pos isPreconnected_Icc hJu hg hne h01 ?_
    obtain ⟨e1, e2⟩ := hend 0 (Or.inl rfl) 1 hI1
    refine lt_of_le_of_ne ?_ (Ne.symm (hne _ h01))
    rw [show planarJacobian (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, 1)) =
      (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, 1) (1,
          0)).1 * (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (0, 1) (0, 1)).2 by
        unfold planarJacobian
        rw [e1]
        ring]
    exact mul_nonneg (hedge 0 ⟨le_rfl, zero_le_one⟩) e2.le
  -- the size of the push
  obtain ⟨d, hd0, hdb⟩ := exists_pos_forall_le hcpt (continuousOn_planarJacobian hJu hg) hdet
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn
    (continuousOn_fderivWithin_apply hJu hg (0, 1)).snd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ h01)
  obtain ⟨κ₁, hκ₁, hκinj⟩ := exists_pos_forall_injOn_lerp_fst (hg.of_le (by simp)) hinj hd
  obtain ⟨κ, hκ, hκle, hκ2, hκd⟩ : ∃ κ > 0, κ ≤ κ₁ ∧ κ ≤ 1 / 2 ∧ κ * (d + M) < d := by
    refine ⟨min κ₁ (min (1 / 2) (d / (2 * (d + M + 1)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h2 := (min_le_right κ₁ (min (1 / 2) (d / (2 * (d + M + 1))))).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 < min κ₁ (min (1 / 2) (d / (2 * (d + M + 1)))) := by positivity
    nlinarith
  have hjpush : ∀ v ∈ Icc (0 : ℝ) κ, ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      0 < planarJacobian (fderivWithin ℝ (push g v) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
    intro v hv p hp
    rw [planarJacobian_push (hu p hp) (hg.differentiableOn (by simp) p hp).hasFDerivWithinAt]
    have b1 := hdb p hp
    have b2 := (abs_le.1 (hM p hp)).1
    nlinarith [hv.1, hv.2, mul_le_mul_of_nonneg_left b2 hv.1,
      mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 - v by linarith [hv.2])]
  have hpush : ∀ v ∈ Icc (0 : ℝ) κ, ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      (push g v p).1 ∈ Icc (0 : ℝ) 1 ∧
      ((push g v p).1 = 0 ↔ p.1 = 0) ∧ ((push g v p).1 = 1 ↔ p.1 = 1) := by
    intro v hv p hp
    obtain ⟨a0, a1⟩ := hmem p hp
    obtain ⟨b0, b1⟩ := hp.1
    have hv1 : v ≤ 1 / 2 := hv.2.trans hκ2
    refine ⟨⟨by simp only [push]; nlinarith [hv.1], by simp only [push]; nlinarith [hv.1]⟩,
      ⟨fun e => ?_, fun e => by simp [push, (h0 p hp).2 e, e]⟩,
      ⟨fun e => ?_, fun e => by simp [push, (h1 p hp).2 e, e]⟩⟩
    · simp only [push] at e
      exact (h0 p hp).1 (by nlinarith [hv.1])
    · simp only [push] at e
      exact (h1 p hp).1 (by nlinarith [hv.1])
  set g₁ : ℝ × ℝ → ℝ × ℝ := push g κ with hg₁def
  have hg₁ : ContDiffOn ℝ ∞ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((contDiffOn_const.mul hg.fst).add (contDiffOn_const.mul contDiffOn_fst)).prodMk hg.snd
  have hκI : κ ∈ Icc (0 : ℝ) κ := ⟨hκ.le, le_rfl⟩
  have hinj₁ : InjOn g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := hκinj κ ⟨hκ.le, hκle⟩
  -- a level near the upper edge along which the abscissa increases
  obtain ⟨s₀, hs₀, hs₀1, hs₀pos⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ < 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fderivWithin ℝ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, s₀) (1,
          0)).1 := by
    have hc := (continuousOn_fderivWithin_apply hJu hg₁ (1, 0)).fst
    set N : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
        (fun p => (fderivWithin ℝ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1) ⁻¹' Iic 0
    have hN : IsCompact (Prod.snd '' N) :=
      (hcpt.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hcpt.isClosed isClosed_Iic)
        inter_subset_left).image continuous_snd
    have h1N : (1 : ℝ) ∉ Prod.snd '' N := by
      rintro ⟨⟨t, s⟩, ⟨hp, hp0⟩, rfl : s = 1⟩
      have hL := hasDerivWithinAt_fst_line hg₁ hp.1 hI1
      have h2 : HasDerivWithinAt (fun τ => (g₁ (τ, 1)).1)
          ((1 - κ) * (fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1, 0)).1 + κ * 1)
              (Icc 0 1) t :=
        ((hasDerivWithinAt_fst_line hg hp.1 hI1).const_mul (1 - κ)).add
          ((hasDerivWithinAt_id t _).const_mul κ)
      have h3 := (hL.derivWithin (hJu t hp.1)).symm.trans (h2.derivWithin (hJu t hp.1))
      have hp0' : (fderivWithin ℝ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1, 0)).1 ≤ 0 := hp0
      change (fderivWithin ℝ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 1) (1, 0)).1 = _ at h3
      nlinarith [hedge t hp.1]
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hN.isClosed.isOpen_compl.mem_nhds h1N)
    have hm0 : (0 : ℝ) ≤ max 0 (1 - ε / 2) := le_max_left _ _
    have hm1 : max (0 : ℝ) (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
    refine ⟨max 0 (1 - ε / 2), hm0, hm1, fun t ht => ?_⟩
    by_contra hcon
    refine hεs (show max (0 : ℝ) (1 - ε / 2) ∈ Metric.ball 1 ε from ?_)
      ⟨(t, max 0 (1 - ε / 2)), ⟨⟨ht, by linarith, hm1.le⟩, not_lt.1 hcon⟩, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
  have hslide : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (slide s₀ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    intro u hu' p hp
    have a1 : u * s₀ ≤ 1 := by nlinarith [hu'.2]
    have a0 : 0 ≤ u * s₀ := mul_nonneg hu'.1 hs₀
    exact ⟨hp.1, by simp only [slide]; nlinarith [hp.2.1], by simp only [slide]; nlinarith [hp.2.2]⟩
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set g₂ : ℝ × ℝ → ℝ × ℝ := g₁ ∘ slide s₀ 1 with hg₂def
  have hg₂ : ContDiffOn ℝ ∞ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    hg₁.comp ((contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))
      ).contDiffOn (hslide 1 hone)
  have hcore : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      fun t ht => ⟨ht, hI0⟩
  have hslide0 : ∀ u t, slide s₀ u (t, 0) = (t, u * s₀) := fun u t => by simp [slide]
  have hxt₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t,
      0) (1, 0)).1 := by
    intro t ht
    have hp := hslide 1 hone (hcore t ht)
    rw [((hg₁.differentiableOn (by simp) _ hp).hasFDerivWithinAt.comp (t, 0)
      (hasFDerivAt_slide s₀ 1 _).hasFDerivWithinAt (hslide 1 hone)).fderivWithin
      (hu _ (hcore t ht))]
    simpa [hslide0] using hs₀pos t ht
  -- the slope of the final height across the band
  have hline : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ) := by fun_prop
  have cA := continuousOn_fderivWithin_apply hJu hg₂ (1, 0)
  have cB := continuousOn_fderivWithin_apply hJu hg₂ (0, 1)
  obtain ⟨α, hα, hαb⟩ : ∃ α > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      α ≤ (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 0) (1, 0)).1 := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      (cA.fst.comp hline.continuousOn hcore)
    exact ⟨_, hxt₂ t₀ ht₀, fun t ht => hmin ht⟩
  obtain ⟨B, hB⟩ := hcpt.exists_bound_of_continuousOn (cB.snd.sub (cB.fst.mul cA.snd))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ h01)
  set η : ℝ → ℝ := fun t => (g₂ (t, 0)).2 with hηdef
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) :=
    hg₂.snd.comp (contDiff_id.prodMk contDiff_const).contDiffOn hcore
  have hηg : ∀ t, η t = (g (t, s₀)).2 := fun t => by
    simp [η, g₂, hslide0, g₁, push]
  refine ⟨η, (B + 1) / α + 1, by positivity, hη, fun t ht => ?_, fun L hL => ?_⟩
  · rw [hηg]
    exact ⟨hup t ht ⟨le_rfl, by norm_num⟩ ⟨by linarith, hs₀1.le⟩ (by linarith),
      hup t ht ⟨by linarith, hs₀1.le⟩ hI1 hs₀1⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLB : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t,
      0) (1, 0)).1 * L +
      (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 0) (0, 1)).2 -
        (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 0) (0, 1)).1 *
          (fderivWithin ℝ g₂ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t, 0) (1, 0)).2 := by
    intro t ht
    have b := (abs_le.1 (hB _ (hcore t ht))).1
    simp only [Pi.sub_apply, Pi.mul_apply] at b
    have e : B + 1 ≤ α * L := by
      have := mul_le_mul_of_nonneg_left hL hα.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hα.ne'] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (hαb t ht) hL0.le]
  have hjac₁ : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1), 0 <
      planarJacobian (fderivWithin ℝ g₁ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
    hjpush κ hκI
  have hjac₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      0 < planarJacobian (fderivWithin ℝ (g₁ ∘ slide s₀ u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t,
          0)) := by
    intro u hu' t ht
    have hp := hslide u hu' (hcore t ht)
    rw [planarJacobian_slide (hu _ (hcore t ht))
      (hg₁.differentiableOn (by simp) _ hp).hasFDerivWithinAt (hslide u hu')]
    exact mul_pos (by nlinarith [hu'.2]) (hjac₁ _ hp)
  have hups : ∀ t ∈ ({0, 1} : Set ℝ), ∀ σ ∈ Ioo (-1 : ℝ) 1,
      ∃ D > 0, HasDerivAt (fun s => (g (t, s)).2) D σ := fun t ht σ hσ =>
    ⟨_, (hend t ht σ (Ioo_subset_Icc_self hσ)).2,
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt σ
        (hasDerivWithinAt_across hg (hI ht) (Ioo_subset_Icc_self hσ))).hasDerivAt
        (Icc_mem_nhds hσ.1 hσ.2)⟩
  have hST : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hh : ∀ p, (g₁ p).2 = (g p).2 := fun p => rfl
  have hslder : ∀ t ∈ ({0, 1} : Set ℝ), ∀ v ∈ Icc (0 : ℝ) 1,
      ∃ D > 0, HasDerivAt (fun s => (g₁ (slide s₀ v (t, s))).2) D 0 := by
    intro t ht v hv
    have hv1 : v * s₀ < 1 := by nlinarith [hv.2]
    have hv0 : 0 ≤ v * s₀ := mul_nonneg hv.1 hs₀
    obtain ⟨D, hD, hD'⟩ := hups t ht (v * s₀) ⟨by linarith, hv1⟩
    refine ⟨D * (1 - v * s₀), mul_pos hD (by linarith), ?_⟩
    exact hD'.comp_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 - v * s₀)).const_add (v * s₀))
      (by simp)
  have hxmono : StrictMonoOn (fun t => (g₂ (t, 0)).1) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (hg₂.continuousOn.fst.comp hline.continuousOn hcore) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(HasDerivWithinAt.hasDerivAt (hasDerivWithinAt_fst_line hg₂ (Ioo_subset_Icc_self ht) hI0)
      (Icc_mem_nhds ht.1 ht.2)).deriv]
    exact hxt₂ t (Ioo_subset_Icc_self ht)
  have hG₂mem : ∀ v ∈ Icc (0 : ℝ) 1, ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      (g₁ (slide s₀ v p)).1 ∈ Icc (0 : ℝ) 1 ∧
      ((g₁ (slide s₀ v p)).1 = 0 ↔ p.1 = 0) ∧ ((g₁ (slide s₀ v p)).1 = 1 ↔ p.1 = 1) :=
    fun v hv p hp => hpush κ hκI _ (hslide v hv hp)
  refine ⟨fun u => push g (u * κ), fun u => g₁ ∘ slide s₀ (Real.smoothTransition u),
    fun u => lerp g₂ L u, ?_, ?_, ?_, ?_, ?_, ?_, fun p => ?_, fun u _ t _ => rfl,
    fun u hu' t ht => ?_, fun u hu' t ht => ?_⟩
  · have hv : ∀ u ∈ Icc (0 : ℝ) 1, u * κ ∈ Icc (0 : ℝ) κ := fun u hu' =>
      ⟨mul_nonneg hu'.1 hκ.le, mul_le_of_le_one_left hκ.le hu'.2⟩
    exact ⟨contDiffOn_push hg κ, fun u hu' p hp => (hpush _ (hv u hu') p hp).1,
      fun u hu' p hp => (hpush _ (hv u hu') p hp).2.1, fun u hu' p hp =>
          (hpush _ (hv u hu') p hp).2.2,
      fun u hu' t ht => hjpush _ (hv u hu') _ (hcore t ht),
      fun u hu' t ht t' ht' e => congrArg Prod.fst (hκinj (u * κ)
        ⟨(hv u hu').1, (hv u hu').2.trans hκle⟩ (hcore t ht) (hcore t' ht') e),
      fun u _ t ht => by
        obtain ⟨D, hD, hD'⟩ := hups t ht 0 (by norm_num)
        show 0 < deriv (fun s => (g (t, s)).2) 0
        rw [hD'.deriv]
        exact hD⟩
  · exact ⟨contDiffOn_slide hg₁ fun q hq => hslide _ (hST q.1) hq.2,
      fun u _ p hp => (hG₂mem _ (hST u) p hp).1, fun u _ p hp => (hG₂mem _ (hST u) p hp).2.1,
      fun u _ p hp => (hG₂mem _ (hST u) p hp).2.2, fun u _ t ht => hjac₂ _ (hST u) t ht,
      fun u _ t ht t' ht' e => by
        have := hinj₁ (hslide _ (hST u) (hcore t ht)) (hslide _ (hST u) (hcore t' ht')) e
        simpa [hslide0] using this,
      fun u _ t ht => by
        obtain ⟨D, hD, hD'⟩ := hslder t ht _ (hST u)
        show 0 < deriv (fun s => (g₁ (slide s₀ (Real.smoothTransition u) (t, s))).2) 0
        rw [hD'.deriv]
        exact hD⟩
  · have hK0 : MapsTo (fun p : ℝ × ℝ => (p.1, (0 : ℝ))) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := fun p hp =>
      hcore _ hp.1
    have hg₂mem := hG₂mem 1 hone
    refine ⟨contDiffOn_lerp hg₂ hK0 L, fun u hu' p hp => ?_, fun u hu' p hp => ?_,
      fun u hu' p hp => ?_, fun u hu' t ht => ?_, fun u hu' t ht t' ht' e => ?_,
      fun u hu' t ht => ?_⟩
    · obtain ⟨⟨a0, a1⟩, -⟩ := hg₂mem p hp
      exact ⟨by simp only [lerp, g₂, comp_apply]; nlinarith [hp.1.1, hu'.1, hu'.2],
        by simp only [lerp, g₂, comp_apply]; nlinarith [hp.1.2, hu'.1, hu'.2]⟩
    · obtain ⟨⟨a0, a1⟩, e0, -⟩ := hg₂mem p hp
      refine ⟨fun e => ?_, fun e => by simp [lerp, g₂, e0.2 e, e]⟩
      simp only [lerp, g₂, comp_apply] at e
      rcases hu'.2.eq_or_lt with rfl | hu1
      · simpa using e
      · exact e0.1 (by nlinarith [hp.1.1, hu'.1])
    · obtain ⟨⟨a0, a1⟩, -, e1⟩ := hg₂mem p hp
      refine ⟨fun e => ?_, fun e => by simp [lerp, g₂, e1.2 e, e]⟩
      simp only [lerp, g₂, comp_apply] at e
      rcases hu'.2.eq_or_lt with rfl | hu1
      · simpa using e
      · exact e1.1 (by nlinarith [hp.1.2, hu'.1])
    · show 0 < planarJacobian (fderivWithin ℝ (lerp g₂ L u) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (t,
          0))
      rw [planarJacobian_lerp (hu _ (hcore t ht))
        (hg₂.differentiableOn (by simp) _ (hcore t ht)).hasFDerivWithinAt hK0]
      have j2 := hjac₂ 1 hone t ht
      rcases hu'.2.eq_or_lt with rfl | hu1
      · simpa using hL0
      · have p1 := mul_pos (pow_pos (show 0 < 1 - u by linarith) 2) j2
        have p2 := mul_nonneg (mul_nonneg hu'.1 (show (0 : ℝ) ≤ 1 - u by linarith)) (hLB t ht).le
        have p3 := mul_nonneg (sq_nonneg u) hL0.le
        linarith
    · have hm : StrictMonoOn (fun t => (1 - u) * (g₂ (t, 0)).1 + u * t) (Icc (0 : ℝ) 1) := by
        intro x hx y hy hxy
        have h2 := hxmono hx hy hxy
        show (1 - u) * (g₂ (x, 0)).1 + u * x < (1 - u) * (g₂ (y, 0)).1 + u * y
        rcases hu'.1.eq_or_lt with rfl | hu0
        · linarith
        · nlinarith [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 1 - u by linarith [hu'.2]),
            mul_lt_mul_of_pos_left hxy hu0]
      exact hm.injOn ht ht' (congrArg Prod.fst e)
    · obtain ⟨D, hD, hD'⟩ := hslder t ht 1 hone
      have h2 : HasDerivAt (fun s => (1 - u) * (g₂ (t, s)).2 + u * ((g₂ (t, 0)).2 + L * s))
          ((1 - u) * D + u * (L * 1)) 0 :=
        (hD'.const_mul (1 - u)).add
            ((((hasDerivAt_id (0 : ℝ)).const_mul L).const_add _).const_mul u)
      show 0 < deriv (fun s => (1 - u) * (g₂ (t, s)).2 + u * ((g₂ (t, 0)).2 + L * s)) 0
      rw [h2.deriv]
      rcases hu'.1.eq_or_lt with rfl | hu0
      · simpa using hD
      · nlinarith [mul_pos hu0 hL0, mul_nonneg (show 0 ≤ 1 - u by linarith [hu'.2]) hD.le]
  · funext p
    simp [push]
  · funext p
    simp [slide, g₁, Real.smoothTransition.zero]
  · funext p
    simp [lerp, g₂, Real.smoothTransition.one]
  · simp [lerp, η]
  · refine ⟨Real.smoothTransition u * s₀, ?_, ?_⟩
    · exact ⟨by nlinarith [(hST u).1], by nlinarith [(hST u).2]⟩
    · simp [hslide0, hh]
  · simp [lerp, η]
    ring

/-- A continuous periodic function on a strip is bounded. -/
theorem exists_forall_abs_le_of_periodic {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, f (t + 1, s) = f (t, s)) :
    ∃ M, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, |f p| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (hf.mono (prod_mono (subset_univ _) Subset.rfl))
  refine ⟨M, fun p hp => ?_⟩
  have h1 := hM (Int.fract p.1, p.2) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp.2⟩
  have h2 := Function.Periodic.int_mul (f := fun t => f (t, p.2)) (fun t => hper t p.2 hp.2) ⌊p.1⌋
    (Int.fract p.1)
  simp only [mul_one, Int.fract_add_floor, Prod.mk.eta] at h2
  rwa [← h2, Real.norm_eq_abs] at h1

/-- A continuous periodic positive function on a strip is bounded below by a positive number. -/
theorem exists_pos_forall_le_of_periodic {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, f (t + 1, s) = f (t, s))
    (hpos : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, 0 < f p) :
    ∃ d > 0, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1, d ≤ f p := by
  obtain ⟨d, hd, hdb⟩ := exists_pos_forall_le ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) (hf.mono (prod_mono (subset_univ _) Subset.rfl))
    fun p hp => hpos p ⟨mem_univ _, hp.2⟩
  refine ⟨d, hd, fun p hp => ?_⟩
  have h1 := hdb (Int.fract p.1, p.2) ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp.2⟩
  have h2 := Function.Periodic.int_mul (f := fun t => f (t, p.2)) (fun t => hper t p.2 hp.2) ⌊p.1⌋
    (Int.fract p.1)
  simp only [mul_one, Int.fract_add_floor, Prod.mk.eta] at h2
  rwa [← h2] at h1

/-- The derivative of a map of a strip which commutes with the translations is periodic. -/
theorem fderivWithin_add_one {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, g (t + 1, s) = g (t, s) + (1, 0)) {t s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    fderivWithin ℝ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (t + 1, s) =
      fderivWithin ℝ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) (t, s) := by
  set K : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
  have hu : UniqueDiffWithinAt ℝ K (t, s) :=
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))) _ ⟨mem_univ _, hs⟩
  have hsh : HasFDerivWithinAt (fun p : ℝ × ℝ => (p.1 + 1, p.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) K (t, s) :=
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((t, s) : ℝ × ℝ))).add_const 1).prodMk
      hasFDerivAt_snd).hasFDerivWithinAt
  have h1 : HasFDerivWithinAt g (fderivWithin ℝ g K (t + 1, s)) K (t + 1, s) :=
    (hg.differentiableOn (by simp) _ (show (t + 1, s) ∈ K from ⟨mem_univ _, hs⟩)).hasFDerivWithinAt
  have hshK : MapsTo (fun p : ℝ × ℝ => (p.1 + 1, p.2)) K K := fun p hp => ⟨mem_univ _, hp.2⟩
  have h2 := (h1.comp (t, s) hsh hshK).congr
    (f₁ := fun p => g p + (1, 0)) (fun p hp => (hper p.1 p.2 hp.2).symm) (hper t s hs).symm
  have h3 := (hg.differentiableOn (by simp) _
    (show (t, s) ∈ K from ⟨mem_univ _, hs⟩)).hasFDerivWithinAt.add_const ((1 : ℝ), (0 : ℝ))
  rw [← h3.fderivWithin hu, h2.fderivWithin hu, ContinuousLinearMap.comp_id]

/-- **The moves of a strip of degree one.** -/
theorem exists_strip_moves {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    (hper : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, g (t + 1, s) = g (t, s) + (1, 0))
    (hpos : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1,
      0 < planarJacobian (fderivWithin ℝ g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1) p))
    (hinj : InjOn g ((univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1))
    (hconn : ∀ X, ((fun p => (g p).2) ''
      {p ∈ (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 | (g p).1 = X}).OrdConnected) :
    ∃ (η : ℝ → ℝ) (L₀ : ℝ), 0 < L₀ ∧ ContDiff ℝ ∞ η ∧ Periodic η 1 ∧
      ∀ L ≥ L₀, ∃ G₁ G₂ G₃ : ℝ → ℝ × ℝ → ℝ × ℝ,
        IsStripMove G₁ ∧ IsStripMove G₂ ∧ IsStripMove G₃ ∧
        G₁ 0 = g ∧ G₂ 0 = G₁ 1 ∧ G₃ 0 = G₂ 1 ∧ ∀ p, G₃ 1 p = (p.1, η p.1 + L * p.2) := by
  set K : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 with hK
  have hI0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hI1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))
  have hz : ∀ (t : ℝ) (k : ℤ), ∀ s ∈ Icc (-1 : ℝ) 1, g (t + k, s) = g (t, s) + ((k : ℝ), 0) := by
    intro t k s hs
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      push_cast at ih ⊢
      rw [← add_assoc, hper _ s hs, ih]
      ext <;> simp
      ring
    | pred k ih =>
      have := hper (t + ((-k - 1 : ℤ) : ℝ)) s hs
      push_cast at ih this ⊢
      rw [show t + (-(k : ℝ) - 1) + 1 = t + -(k : ℝ) by ring, ih] at this
      rw [eq_sub_of_add_eq this.symm]
      ext <;> simp
      ring
  have hd : ∀ p ∈ K, Function.Injective (fderivWithin ℝ g K p) := fun p hp =>
    (injective_iff_planarJacobian_ne_zero _).2 (hpos p hp).ne'
  -- along the upper edge the abscissa does not decrease
  have hcpt : ∀ X, IsCompact {p ∈ K | (g p).1 = X} := by
    intro X
    obtain ⟨M, hM⟩ := exists_forall_abs_le_of_periodic (f := fun p => (g p).1 - p.1)
      (hg.continuousOn.fst.sub continuousOn_fst) fun t s hs => by
        show (g (t + 1, s)).1 - (t + 1) = (g (t, s)).1 - t
        rw [hper t s hs, Prod.fst_add]
        ring
    refine ((isCompact_Icc (a := X - M) (b := X + M)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (hg.continuousOn.fst.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc)
        isClosed_singleton) fun p hp => ⟨?_, hp.1.2⟩
    have h2 := abs_le.1 (hM p hp.1)
    have h3 : (g p).1 = X := hp.2
    constructor <;> linarith
  have hedge : ∀ t : ℝ, 0 ≤ (fderivWithin ℝ g K (t, 1) (1, 0)).1 := by
    intro t
    have hL := hasDerivWithinAt_fst_line (J := univ) hg (mem_univ t) hI1
    rw [← show derivWithin (fun τ => (g (τ, 1)).1) univ t = (fderivWithin ℝ g K (t, 1) (1, 0)).1
      from hL.derivWithin (uniqueDiffOn_univ t (mem_univ t))]
    exact ((monotone_edge_of_periodic (hg.of_le (by simp)) hinj hper hcpt hconn
      abs_one).monotoneOn univ).derivWithin_nonneg
  -- the size of the push
  obtain ⟨d, hd0, hdb⟩ := exists_pos_forall_le_of_periodic
    (continuousOn_planarJacobian uniqueDiffOn_univ hg)
    (fun t s hs => by rw [fderivWithin_add_one hg hper hs]) hpos
  obtain ⟨M, hM⟩ := exists_forall_abs_le_of_periodic
    (continuousOn_fderivWithin_apply uniqueDiffOn_univ hg (0, 1)).snd
    (fun t s hs => by rw [fderivWithin_add_one hg hper hs])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0) ⟨mem_univ _, hI0⟩)
  obtain ⟨κ₁, hκ₁, hκinj⟩ := exists_pos_forall_injOn_lerp_fst_periodic (hg.of_le (by simp)) hinj
    (fun t s hs k => hz t k s hs) hd
  obtain ⟨κ, hκ, hκle, hκ2, hκd⟩ : ∃ κ > 0, κ ≤ κ₁ ∧ κ ≤ 1 / 2 ∧ κ * (d + M) < d := by
    refine ⟨min κ₁ (min (1 / 2) (d / (2 * (d + M + 1)))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h2 := (min_le_right κ₁ (min (1 / 2) (d / (2 * (d + M + 1))))).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 < min κ₁ (min (1 / 2) (d / (2 * (d + M + 1)))) := by positivity
    nlinarith
  have hjpush : ∀ v ∈ Icc (0 : ℝ) κ, ∀ p ∈ K,
      0 < planarJacobian (fderivWithin ℝ (push g v) K p) := by
    intro v hv p hp
    rw [planarJacobian_push (hu p hp) (hg.differentiableOn (by simp) p hp).hasFDerivWithinAt]
    have b1 := hdb p hp
    have b2 := (abs_le.1 (hM p hp)).1
    nlinarith [hv.1, hv.2, mul_le_mul_of_nonneg_left b2 hv.1,
      mul_le_mul_of_nonneg_left b1 (show 0 ≤ 1 - v by linarith [hv.2])]
  have hperpush : ∀ v t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1,
      push g v (t + 1, s) = push g v (t, s) + (1, 0) := by
    intro v t s hs
    simp only [push]
    rw [hper t s hs]
    ext <;> simp
    ring
  set g₁ : ℝ × ℝ → ℝ × ℝ := push g κ with hg₁def
  have hg₁ : ContDiffOn ℝ ∞ g₁ K :=
    ((contDiffOn_const.mul hg.fst).add (contDiffOn_const.mul contDiffOn_fst)).prodMk hg.snd
  have hκI : κ ∈ Icc (0 : ℝ) κ := ⟨hκ.le, le_rfl⟩
  have hinj₁ : InjOn g₁ K := hκinj κ ⟨hκ.le, hκle⟩
  -- a level near the upper edge along which the abscissa increases
  obtain ⟨s₀, hs₀, hs₀1, hs₀pos⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ < 1 ∧
      ∀ t : ℝ, 0 < (fderivWithin ℝ g₁ K (t, s₀) (1, 0)).1 := by
    have hc := (continuousOn_fderivWithin_apply uniqueDiffOn_univ hg₁ (1, 0)).fst
    set B : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    have hBK : B ⊆ K := prod_mono (subset_univ _) Subset.rfl
    have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
    set N : Set (ℝ × ℝ) := B ∩ (fun p => (fderivWithin ℝ g₁ K p (1, 0)).1) ⁻¹' Iic 0
    have hN : IsCompact (Prod.snd '' N) :=
      (hB.of_isClosed_subset ((hc.mono hBK).preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic)
        inter_subset_left).image continuous_snd
    have h1N : (1 : ℝ) ∉ Prod.snd '' N := by
      rintro ⟨⟨t, s⟩, ⟨-, hp0⟩, rfl : s = 1⟩
      have hL := hasDerivWithinAt_fst_line (J := univ) hg₁ (mem_univ t) hI1
      have h2 : HasDerivWithinAt (fun τ => (g₁ (τ, 1)).1)
          ((1 - κ) * (fderivWithin ℝ g K (t, 1) (1, 0)).1 + κ * 1) univ t :=
        ((hasDerivWithinAt_fst_line (J := univ) hg (mem_univ t) hI1).const_mul (1 - κ)).add
          ((hasDerivWithinAt_id t _).const_mul κ)
      have hut := uniqueDiffOn_univ (𝕜 := ℝ) t (mem_univ t)
      have h3 := (hL.derivWithin hut).symm.trans (h2.derivWithin hut)
      have hp0' : (fderivWithin ℝ g₁ K (t, 1) (1, 0)).1 ≤ 0 := hp0
      change (fderivWithin ℝ g₁ K (t, 1) (1, 0)).1 = _ at h3
      nlinarith [hedge t]
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hN.isClosed.isOpen_compl.mem_nhds h1N)
    have hm0 : (0 : ℝ) ≤ max 0 (1 - ε / 2) := le_max_left _ _
    have hm1 : max (0 : ℝ) (1 - ε / 2) < 1 := max_lt one_pos (by linarith)
    refine ⟨max 0 (1 - ε / 2), hm0, hm1, fun t => ?_⟩
    have hsI : max (0 : ℝ) (1 - ε / 2) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hm1.le⟩
    have hfr : (fderivWithin ℝ g₁ K (t, max 0 (1 - ε / 2)) (1, 0)).1 =
        (fderivWithin ℝ g₁ K (Int.fract t, max 0 (1 - ε / 2)) (1, 0)).1 := by
      have h2 := Function.Periodic.int_mul
        (f := fun t => (fderivWithin ℝ g₁ K (t, max 0 (1 - ε / 2)) (1, 0)).1)
        (fun t => by
          show (fderivWithin ℝ g₁ K (t + 1, max 0 (1 - ε / 2)) (1, 0)).1 = _
          rw [fderivWithin_add_one hg₁ (hperpush κ) hsI]) ⌊t⌋ (Int.fract t)
      rwa [mul_one, Int.fract_add_floor] at h2
    by_contra hcon
    refine hεs (show max (0 : ℝ) (1 - ε / 2) ∈ Metric.ball 1 ε from ?_)
      ⟨(Int.fract t, max 0 (1 - ε / 2)),
        ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hsI⟩, hfr.symm.le.trans (not_lt.1 hcon)⟩,
        rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right (0 : ℝ) (1 - ε / 2)]
  have hslide : ∀ u ∈ Icc (0 : ℝ) 1, MapsTo (slide s₀ u) K K := by
    intro u hu' p hp
    have a1 : u * s₀ ≤ 1 := by nlinarith [hu'.2]
    have a0 : 0 ≤ u * s₀ := mul_nonneg hu'.1 hs₀
    exact ⟨mem_univ _, by simp only [slide]; nlinarith [hp.2.1],
      by simp only [slide]; nlinarith [hp.2.2]⟩
  have hperslide : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1,
      g₁ (slide s₀ u (t + 1, s)) = g₁ (slide s₀ u (t, s)) + (1, 0) := fun u hu' t s hs =>
    hperpush κ t _ (hslide u hu' (show (t, s) ∈ K from ⟨mem_univ _, hs⟩)).2
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set g₂ : ℝ × ℝ → ℝ × ℝ := g₁ ∘ slide s₀ 1 with hg₂def
  have hg₂ : ContDiffOn ℝ ∞ g₂ K :=
    hg₁.comp ((contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd)))
      ).contDiffOn (hslide 1 hone)
  have hper₂ : ∀ t : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, g₂ (t + 1, s) = g₂ (t, s) + (1, 0) :=
    hperslide 1 hone
  have hcore : ∀ t : ℝ, ((t, 0) : ℝ × ℝ) ∈ K := fun t => ⟨mem_univ _, hI0⟩
  have hslide0 : ∀ u t, slide s₀ u (t, 0) = (t, u * s₀) := fun u t => by simp [slide]
  have hxt₂ : ∀ t : ℝ, 0 < (fderivWithin ℝ g₂ K (t, 0) (1, 0)).1 := by
    intro t
    have hp := hslide 1 hone (hcore t)
    rw [((hg₁.differentiableOn (by simp) _ hp).hasFDerivWithinAt.comp (t, 0)
      (hasFDerivAt_slide s₀ 1 _).hasFDerivWithinAt (hslide 1 hone)).fderivWithin (hu _ (hcore t))]
    simpa [hslide0] using hs₀pos t
  -- the slope of the final height across the band
  have cA := continuousOn_fderivWithin_apply uniqueDiffOn_univ hg₂ (1, 0)
  have cB := continuousOn_fderivWithin_apply uniqueDiffOn_univ hg₂ (0, 1)
  obtain ⟨α, hα, hαb⟩ : ∃ α > 0, ∀ t : ℝ, α ≤ (fderivWithin ℝ g₂ K (t, 0) (1, 0)).1 := by
    have hline : Continuous fun p : ℝ × ℝ => ((p.1, 0) : ℝ × ℝ) := by fun_prop
    obtain ⟨α, hα, h⟩ := exists_pos_forall_le_of_periodic
      (cA.fst.comp hline.continuousOn fun p _ => hcore p.1)
      (fun t s _ => by
        show (fderivWithin ℝ g₂ K (t + 1, 0) (1, 0)).1 = (fderivWithin ℝ g₂ K (t, 0) (1, 0)).1
        rw [fderivWithin_add_one hg₂ hper₂ hI0]) fun p _ => hxt₂ p.1
    exact ⟨α, hα, fun t => h (t, 0) (hcore t)⟩
  obtain ⟨B, hB⟩ := exists_forall_abs_le_of_periodic (cB.snd.sub (cB.fst.mul cA.snd))
    (fun t s hs => by
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [fderivWithin_add_one hg₂ hper₂ hs])
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) ⟨mem_univ _, hI0⟩)
  set η : ℝ → ℝ := fun t => (g₂ (t, 0)).2 with hηdef
  have hη : ContDiff ℝ ∞ η :=
    hg₂.snd.comp_contDiff (contDiff_id.prodMk contDiff_const) hcore
  refine ⟨η, (B + 1) / α + 1, by positivity, hη, fun t => ?_, fun L hL => ?_⟩
  · show (g₂ (t + 1, 0)).2 = (g₂ (t, 0)).2
    rw [hper₂ t 0 hI0, Prod.snd_add, add_zero]
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLB : ∀ t : ℝ, 0 < (fderivWithin ℝ g₂ K (t, 0) (1, 0)).1 * L +
      (fderivWithin ℝ g₂ K (t, 0) (0, 1)).2 -
        (fderivWithin ℝ g₂ K (t, 0) (0, 1)).1 * (fderivWithin ℝ g₂ K (t, 0) (1, 0)).2 := by
    intro t
    have b := (abs_le.1 (hB _ (hcore t))).1
    simp only [Pi.sub_apply, Pi.mul_apply] at b
    have e : B + 1 ≤ α * L := by
      have := mul_le_mul_of_nonneg_left hL hα.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hα.ne'] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (hαb t) hL0.le]
  have hjac₂ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      0 < planarJacobian (fderivWithin ℝ (g₁ ∘ slide s₀ u) K (t, 0)) := by
    intro u hu' t
    have hp := hslide u hu' (hcore t)
    rw [planarJacobian_slide (hu _ (hcore t))
      (hg₁.differentiableOn (by simp) _ hp).hasFDerivWithinAt (hslide u hu')]
    exact mul_pos (by nlinarith [hu'.2]) (hjpush κ hκI _ hp)
  have hxmono : StrictMono fun t => (g₂ (t, 0)).1 := by
    refine strictMono_of_deriv_pos fun t => ?_
    have h := hasDerivWithinAt_fst_line (J := univ) hg₂ (mem_univ t) hI0
    rw [hasDerivWithinAt_univ] at h
    rw [h.deriv]
    exact hxt₂ t
  have hST : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨fun u => push g (u * κ), fun u => g₁ ∘ slide s₀ (Real.smoothTransition u),
    fun u => lerp g₂ L u, ⟨contDiffOn_push hg κ, fun u => hperpush (u * κ),
      fun u hu' t => hjpush _ ⟨mul_nonneg hu'.1 hκ.le, mul_le_of_le_one_left hκ.le hu'.2⟩ _
        (hcore t),
      fun u hu' t t' e => congrArg Prod.fst (hκinj (u * κ) ⟨mul_nonneg hu'.1 hκ.le,
        (mul_le_of_le_one_left hκ.le hu'.2).trans hκle⟩ (hcore t) (hcore t') e)⟩,
    ⟨contDiffOn_slide hg₁ fun q hq => hslide _ (hST q.1) hq.2,
      fun u => hperslide _ (hST u), fun u _ t => hjac₂ _ (hST u) t, fun u _ t t' e => ?_⟩,
    ⟨contDiffOn_lerp hg₂ (fun p _ => hcore p.1) L, fun u t s hs => ?_, fun u hu' t => ?_,
      fun u hu' t t' e => ?_⟩, ?_, ?_, ?_, fun p => ?_⟩
  · have := hinj₁ (hslide _ (hST u) (hcore t)) (hslide _ (hST u) (hcore t')) e
    simpa [hslide0] using this
  · simp only [lerp]
    rw [hper₂ t s hs, hper₂ t 0 hI0]
    ext <;> simp
    ring
  · show 0 < planarJacobian (fderivWithin ℝ (lerp g₂ L u) K (t, 0))
    rw [planarJacobian_lerp (hu _ (hcore t))
      (hg₂.differentiableOn (by simp) _ (hcore t)).hasFDerivWithinAt (fun p _ => hcore p.1)]
    have j2 := hjac₂ 1 hone t
    rcases hu'.2.eq_or_lt with rfl | hu1
    · simpa using hL0
    · have p1 := mul_pos (pow_pos (show 0 < 1 - u by linarith) 2) j2
      have p2 := mul_nonneg (mul_nonneg hu'.1 (show (0 : ℝ) ≤ 1 - u by linarith)) (hLB t).le
      have p3 := mul_nonneg (sq_nonneg u) hL0.le
      linarith
  · have hm : StrictMono fun t => (1 - u) * (g₂ (t, 0)).1 + u * t := by
      intro x y hxy
      have h2 := hxmono hxy
      show (1 - u) * (g₂ (x, 0)).1 + u * x < (1 - u) * (g₂ (y, 0)).1 + u * y
      rcases hu'.1.eq_or_lt with rfl | hu0
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left h2.le (show 0 ≤ 1 - u by linarith [hu'.2]),
          mul_lt_mul_of_pos_left hxy hu0]
    exact hm.injective (congrArg Prod.fst e)
  · funext p
    simp [push]
  · funext p
    simp [slide, g₁, Real.smoothTransition.zero]
  · funext p
    simp [lerp, g₂, Real.smoothTransition.one]
  · simp [lerp, η]

end Skein.MullerSmoothing
