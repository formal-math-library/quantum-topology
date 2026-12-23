/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Bend
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CollarGerm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Squeeze

/-!
# Collars with given germs on both sides of a hypersurface

A map of the product with the line that crosses the zero level bends the lines of a collar.

## Main results

* `Supplements.GraphHQFT.exists_bentCollar`: the collar.
-/

open Set Topology Filter Function Manifold StableMappingClass
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

/-- The lines of a map that crosses the zero level, seen from the side `s` of this level. -/
def side (s : ℝ) (E : ℝ × N → ℝ × N) (p : EuclideanHalfSpace 1 × N) : EuclideanHalfSpace 1 × N :=
  (halfLineMk (s * (E (s * halfLineCoord p.1, p.2)).1), (E (s * halfLineCoord p.1, p.2)).2)

variable {E : ℝ × N → ℝ × N} (hE : ∀ p, CrossesAt (𝓡 m) E p) {s : ℝ}

include hE

theorem side_nonneg (p : EuclideanHalfSpace 1 × N) :
    0 ≤ s * (E (s * halfLineCoord p.1, p.2)).1 := by
  have h := (hE (s * halfLineCoord p.1, p.2)).nonneg
  rcases (halfLineCoord_nonneg p.1).eq_or_lt with h₀ | h₀
  · rw [← h₀, mul_zero, (hE (0, p.2)).zero rfl, mul_zero]
  · refine (mul_nonneg_iff_of_pos_left h₀).1 (h.trans_eq ?_)
    ring

theorem contMDiff_side :
    ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ (side s E) := by
  have h : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ).prod (𝓡 m)) ∞
      fun p : EuclideanHalfSpace 1 × N => E (s * halfLineCoord p.1, p.2) :=
    ContMDiff.comp (fun p => (hE p).contMDiffAt)
      ((contMDiff_const.mul (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd)
  exact (contMDiff_halfLineMk_comp (contMDiff_const.mul h.fst) (side_nonneg hE)).prodMk h.snd

theorem side_zero (y : N) : side s E (halfLineMk 0, y) = (halfLineMk 0, y) := by
  rw [side, halfLineCoord_mk_of_nonneg le_rfl, mul_zero, (hE (0, y)).zero rfl, mul_zero]

theorem injective_mfderiv_side (hs : s * s = 1) (y : N) : Injective
    (mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) (side s E) (halfLineMk 0, y)) := by
  let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) (side s E) (halfLineMk 0, y)
  have hL : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) (side s E) (halfLineMk 0, y) L :=
    ((contMDiff_side hE).mdifferentiableAt (by simp)).hasMFDerivAt
  -- along the level the map is the identity
  have h₁ : ∀ v, L (0, v) = (0, v) := fun v => by
    have h₂ : HasMFDerivAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m)) (fun y' : N => (halfLineMk 0, y')) y
        ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) :=
      (hasMFDerivAt_const (halfLineMk 0) y).prodMk (hasMFDerivAt_id y)
    have h₃ := hL.comp y h₂
    rw [show side s E ∘ (fun y' : N => (halfLineMk 0, y')) = fun y' => (halfLineMk 0, y') from
      funext (side_zero hE)] at h₃
    exact DFunLike.congr_fun (hasMFDerivAt_unique h₃ h₂) v
  -- across it the height increases
  obtain ⟨d, hd, h₂⟩ : ∃ d > 0, ∀ τ, (L (τ, 0)).1 0 = d * τ 0 := by
    have h₃ := (hE (0, y)).deriv_pos rfl
    set g : ℝ → ℝ := fun t => (E (t, y)).1
    refine ⟨deriv g 0, h₃, fun τ => ?_⟩
    have h₄ : HasDerivAt (fun u => s * g (s * u)) (deriv g 0) (halfLineCoord (halfLineMk 0)) := by
      have h₅ : HasDerivAt (fun u : ℝ => s * u) s 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul s
      have h₆ : HasDerivAt g (deriv g 0) (s * 0) := by
        rw [mul_zero]
        exact (differentiableAt_of_deriv_ne_zero h₃.ne').hasDerivAt
      have h₇ := (HasDerivAt.comp (0 : ℝ) (h₂ := g) h₆ h₅).const_mul s
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      refine h₇.congr_deriv ?_
      linear_combination deriv g 0 * hs
    have h₅ := HasMFDerivAt.comp (halfLineMk 0) h₄.hasFDerivAt.hasMFDerivAt
      (hasMFDerivAt_halfLineCoord (halfLineMk 0))
    have h₆ := ((hasMFDerivAt_halfLineCoord _).comp _
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 m) (side s E (halfLineMk 0, y)))).comp _ hL
    have h₇ := h₆.comp (halfLineMk 0) ((hasMFDerivAt_id (I := 𝓡∂ 1) (halfLineMk 0)).prodMk
      (hasMFDerivAt_const (I := 𝓡∂ 1) (I' := 𝓡 m) y (halfLineMk 0)))
    have h₈ : ((halfLineCoord ∘ Prod.fst) ∘ side s E) ∘ (fun t => (id t, y)) =
        (fun u => s * g (s * u)) ∘ halfLineCoord := funext fun t =>
      halfLineCoord_mk_of_nonneg (side_nonneg hE (t, y))
    have h₉ := DFunLike.congr_fun (hasMFDerivAt_unique (h₈ ▸ h₇) h₅) τ
    exact h₉.trans (mul_comm (τ 0) (deriv g 0))
  refine (injective_iff_map_eq_zero L).2 fun p hp => ?_
  obtain ⟨τ, v⟩ := p
  have h₃ : L (τ, v) = L (τ, 0) + (0, v) := by
    rw [← h₁ v, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h₃] at hp
  have h₄ : (L (τ, 0)).1 0 = 0 := by
    have h₅ := congrArg (fun w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) => w.1 0) hp
    simpa using h₅
  rw [h₂] at h₄
  have h₅ : τ = 0 := by
    ext i
    fin_cases i
    exact (mul_eq_zero.1 h₄).resolve_left hd.ne'
  subst h₅
  have h₆ : L ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin m))) = 0 := map_zero L
  rw [h₆, zero_add] at hp
  exact hp

variable [IsManifold (𝓡 m) ∞ N] [CompactSpace N]
  {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanHalfSpace (m + 1)) V]
  [IsManifold (𝓡∂ (m + 1)) ∞ V] [T2Space V]

/-- **A collar along bent lines.** -/
theorem exists_bentCollar (hs : s * s = 1) {c : EuclideanHalfSpace 1 × N → V}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c) (hci : Injective c) :
    ∃ (c' : EuclideanHalfSpace 1 × N → V) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c' ∧ Injective c' ∧
      ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 < ε → c' p = c (side s E p) := by
  have hb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (c (halfLineMk 0, x)) := fun x => by
    refine (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hc (halfLineMk 0, x))).1 ?_
    have h : ((halfLineMk 0, x) : EuclideanHalfSpace 1 × N) ∈
        ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × N) := by
      rw [ModelWithCorners.boundary_of_boundaryless_right]
      exact ⟨(mem_boundary_euclideanHalfSpace_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl),
        mem_univ _⟩
    exact h
  have h0 : ∀ x, (c ∘ side s E) (halfLineMk 0, x) = c (halfLineMk 0, x) := fun x =>
    congrArg c (side_zero hE x)
  obtain ⟨ε, hε, H⟩ := FurtherTheorems.GraphHQFT.exists_collar_of_squeeze (c₀ := c ∘ side s E)
    (hc.contMDiff.comp (contMDiff_side hE)) (by
      simp only [h0]
      exact fun x y h => congrArg Prod.snd (hci h)) (fun x => by rw [h0]; exact hb x) fun x => by
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) (side s E) (halfLineMk 0, x)
    have hL : Injective L := injective_mfderiv_side hE hs x
    have h := mfderiv_comp (halfLineMk 0, x) ((hc (side s E (halfLineMk 0, x))).mdifferentiableAt
      (by simp)) ((contMDiff_side hE (s := s)).mdifferentiableAt (x := (halfLineMk 0, x)) (by simp))
    rw [h]
    exact ((hc _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ⟨hL, LinearMap.injective_iff_surjective (f := L.toLinearMap) |>.1 hL⟩
  obtain ⟨κ, hκ, hκd, hκi, hκl⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκi 0 (by positivity)
  obtain ⟨hl, hi⟩ := H κ hκ hκd hκ0 hκl
  refine ⟨_, ε / 4, by positivity, hl, hi, fun p hp => ?_⟩
  have h : halfLineMap κ p.1 = p.1 := halfLine_ext (by
    rw [halfLineCoord_map ((hκi _ hp.le).symm ▸ halfLineCoord_nonneg _), hκi _ hp.le])
  show c (side s E (halfLineMap κ p.1, p.2)) = _
  rw [h]

end Supplements.GraphHQFT
