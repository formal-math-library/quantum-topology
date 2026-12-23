/-
Families of functions along slow clocks.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# Families along slow clocks

The parameters of a smooth family of functions on a three-manifold are places and speeds. Along a
clock that moves from one place to another one for a unit of time, the functions have bounded
derivatives, and their velocity is at most a multiple of the distance of the places.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_slowClock`
-/

open Manifold FurtherProofs.MonopoleKnot Set
open SeibergWitten.MovingPath (derivSize)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The velocity of a path that rests before the time zero and after the time one. -/
private theorem deriv_eq_zero_of_forall {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (h : ∀ t, f t = f (max 0 (min 1 t))) {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) (y : Y) :
    deriv (fun t => f t y) t = 0 := by
  have hd := (hf.differentiableAt y t).hasDerivAt
  rcases ht with ht | ht
  · refine (uniqueDiffOn_Iic 0 t ht).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Iic 0) (f 0 y)).congr (fun s (hs : s ≤ 0) => ?_) ?_)
    · rw [h, min_eq_right (by linarith), max_eq_left hs]
    · rw [h, min_eq_right (by linarith), max_eq_left ht]
  · refine (uniqueDiffOn_Ici 1 t ht).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const t (Ici 1) (f 1 y)).congr (fun s (hs : 1 ≤ s) => ?_) ?_)
    · rw [h, min_eq_left hs, max_eq_right zero_le_one]
    · rw [h, min_eq_left ht, max_eq_right zero_le_one]

/-- The derivatives of such a path rest at the same times. -/
private theorem pathDeriv_eq_of_forall {f : ℝ → Y → V} (hf : IsSmoothFunctionFamily f)
    (h : ∀ t, f t = f (max 0 (min 1 t))) (i : Option (Fin 3)) (t : ℝ) :
    pathDeriv e i f t = pathDeriv e i f (max 0 (min 1 t)) := by
  cases i with
  | some i => exact congrArg (frameDeriv e i) (h t)
  | none =>
    rcases le_total 1 t with h1 | h1
    · rw [min_eq_left h1, max_eq_right zero_le_one]
      exact funext fun y => (deriv_eq_zero_of_forall hf h (.inr h1) y).trans
        (deriv_eq_zero_of_forall hf h (.inr le_rfl) y).symm
    · rw [min_eq_right h1]
      rcases le_total t 0 with h2 | h2
      · rw [max_eq_left h2]
        exact funext fun y => (deriv_eq_zero_of_forall hf h (.inl h2) y).trans
          (deriv_eq_zero_of_forall hf h (.inl le_rfl) y).symm
      · rw [max_eq_right h2]

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The derivatives of a family of such paths have one bound, if the parameters lie in a compact
set. -/
private theorem exists_forall_derivSize_le {K : Set P} (hK : IsCompact K) (k : ℕ)
    {u : P → ℝ → Y → V} (hu : IsSmoothFunctionFamily fun p : ℝ × P => u p.2 p.1)
    (h : ∀ p t, u p t = u p (max 0 (min 1 t))) :
    ∃ D, ∀ p ∈ K, ∀ t y, derivSize e k (u p) t y ≤ D := by
  have h0 {u : P → ℝ → Y → V} (hu : IsSmoothFunctionFamily fun p : ℝ × P => u p.2 p.1)
      (h : ∀ p t, u p t = u p (max 0 (min 1 t))) : ∃ D, ∀ p ∈ K, ∀ t y, ‖u p t y‖ ≤ D := by
    obtain ⟨D, hD⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).prod
      isCompact_univ).exists_bound_of_continuousOn hu.continuous.continuousOn
    refine ⟨D, fun p hp t y => ?_⟩
    rw [h]
    exact hD ((_, p), y) ⟨⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hp⟩, trivial⟩
  induction k generalizing u with
  | zero => exact h0 hu h
  | succ k ih =>
    obtain ⟨D, hD⟩ := h0 hu h
    choose D' hD' using fun i => ih (isSmoothFunctionFamily_pathDeriv he hu i) fun p t =>
      pathDeriv_eq_of_forall (hu.comp_left (contDiff_id.prodMk (contDiff_const (c := p)))) (h p) i t
    exact ⟨D + ∑ i, D' i, fun p hp t y => add_le_add (hD p hp t y)
      (Finset.sum_le_sum fun i _ => hD' i p hp t y)⟩

/-- A family that vanishes at zero is at most a multiple of the parameter. -/
private theorem exists_forall_norm_le_mul {K : Set P} (hK : IsCompact K) {u : P → ℝ → Y → V}
    (hu : IsSmoothFunctionFamily fun p : ℝ × P => u p.2 p.1) (h : ∀ p, u p 0 = 0) :
    ∃ D, ∀ p ∈ K, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ y, ‖u p t y‖ ≤ D * |t| := by
  obtain ⟨D, hD⟩ := (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK).prod
    isCompact_univ).exists_bound_of_continuousOn
      (isSmoothFunctionFamily_pathDeriv he hu none).continuous.continuousOn
  refine ⟨D, fun p hp t ht y => ?_⟩
  have h1 := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := fun t => u p t y)
    (fun s _ => (hu.comp_left (contDiff_id.prodMk (contDiff_const (c := p)))).differentiableAt y s)
    (fun s hs => hD ((s, p), y) ⟨⟨hs, hp⟩, trivial⟩) (x := 0) (y := t) (by simp) ht
  simpa [h p] using h1

/-- **A family along slow clocks**, from the place `p` to the place `q`. -/
theorem exists_forall_slowClock {ζ : ℝ × ℝ → Y → V} (hζ : IsSmoothFunctionFamily ζ) (k : ℕ) :
    ∃ D, ∀ p ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      let c t := p + (q - p) * Real.smoothTransition t
      let u t := ζ (c t, -deriv c t)
      IsSmoothFunctionFamily u ∧ (∀ t, u t = u (max 0 (min 1 t))) ∧
        (∀ t y, derivSize e k u t y ≤ D) ∧ (∀ t y, ‖deriv (fun t => u t y) t‖ ≤ D * |q - p|) ∧
          ∀ t ∉ Icc (0 : ℝ) 1, ∀ y, deriv (fun t => u t y) t = 0 := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ (deriv σ) := Real.smoothTransition.contDiff.deriv'
  have hσ0 {t : ℝ} (h : t ≤ 0) : deriv σ t = 0 := Real.deriv_smoothTransition_of_nonpos h
  have hσ1 {t : ℝ} (h : 1 ≤ t) : deriv σ t = 0 := Real.deriv_smoothTransition_of_one_le h
  -- the paths that start at `p.1` and move by `p.2`
  let u (p : ℝ × ℝ) (t : ℝ) : Y → V := ζ (p.1 + p.2 * σ t, -(p.2 * deriv σ t))
  have hu : IsSmoothFunctionFamily fun q : ℝ × (ℝ × ℝ) => u q.2 q.1 :=
    hζ.comp_left ((contDiff_snd.fst.add (contDiff_snd.snd.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk
        (contDiff_snd.snd.mul (hσ.comp contDiff_fst)).neg)
  have hu' (p : ℝ × ℝ) : IsSmoothFunctionFamily (u p) :=
    hu.comp_left (contDiff_id.prodMk contDiff_const)
  have hu0 (p : ℝ × ℝ) (t : ℝ) : u p t = u p (max 0 (min 1 t)) := by
    rcases le_total 1 t with h | h
    · simp only [u, σ, min_eq_left h, max_eq_right zero_le_one, hσ1 h, hσ1 le_rfl,
        Real.smoothTransition.one_of_one_le h, Real.smoothTransition.one_of_one_le le_rfl]
    · rw [min_eq_right h]
      rcases le_total t 0 with h1 | h1
      · simp only [u, σ, max_eq_left h1, hσ0 h1, hσ0 le_rfl,
          Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos le_rfl]
      · rw [max_eq_right h1]
  obtain ⟨D₁, hD₁⟩ := exists_forall_derivSize_le he
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) k hu hu0
  -- the velocities
  obtain ⟨D₂, hD₂⟩ := exists_forall_norm_le_mul he
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (u := fun p h y => deriv (fun t => u (p.1, h) t y) p.2)
    ((isSmoothFunctionFamily_pathDeriv he hu none).comp_left
      (contDiff_snd.snd.prodMk (contDiff_snd.fst.prodMk contDiff_fst))) fun p => by
        funext y
        simp only [u, zero_mul, neg_zero, add_zero, deriv_const, Pi.zero_apply]
  refine ⟨max D₁ D₂, fun p hp q hq => ?_⟩
  intro c
  have hc (t : ℝ) : deriv c t = (q - p) * deriv σ t := by
    rw [deriv_const_add', deriv_const_mul_field]
  have hpq : q - p ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2, hq.1], by linarith [hp.1, hq.2]⟩
  simp only [hc]
  have h0 {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) (y : Y) : deriv (fun t => u (p, q - p) t y) t = 0 :=
    deriv_eq_zero_of_forall (hu' _) (hu0 _) (by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      exact ht.imp le_of_lt le_of_lt) y
  refine ⟨hu' (p, q - p), hu0 (p, q - p), fun t y => (hD₁ (p, q - p) ⟨hp, hpq⟩ t y).trans
    (le_max_left _ _), fun t y => ?_, fun t ht => h0 ht⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hD₂ (p, t) ⟨hp, ht⟩ (q - p) hpq y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · refine ((congrArg norm (h0 ht y)).trans norm_zero).trans_le (mul_nonneg ?_ (abs_nonneg _))
    exact (SeibergWitten.MovingPath.derivSize_nonneg k (u (p, q - p)) t y).trans
      ((hD₁ (p, q - p) ⟨hp, hpq⟩ t y).trans (le_max_left _ _))

end SeibergWitten.HeegaardPlug
