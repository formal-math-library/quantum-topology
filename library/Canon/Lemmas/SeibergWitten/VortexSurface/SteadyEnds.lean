/-
Paths of spinors that come to rest have ends.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlowLine
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Ends of paths that come to rest

A section of the spinor bundle over `ℝ × Y` comes to rest at both ends if and only if it tends to
sections over `Y` there, exponentially and with all derivatives.

## Main results

* `SeibergWitten.VortexSurface.HasBoundedDerivs.isSteady`: sections with two ends come to rest.
* `SeibergWitten.VortexSurface.IsSteady.exists_hasEnd`: paths that come to rest have two ends.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A path that tends to zero with exponentially small velocity is exponentially small. -/
theorem norm_le_of_norm_deriv_le_exp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {C δ : ℝ} (hδ : 0 < δ) (hf : Differentiable ℝ f)
    (h : ∀ t, 0 ≤ t → ‖deriv f t‖ ≤ C * Real.exp (-(δ * t))) (h0 : Tendsto f atTop (𝓝 0)) {s : ℝ}
    (hs : 0 ≤ s) : ‖f s‖ ≤ C / δ * Real.exp (-(δ * s)) := by
  have h1 := (h0.sub_const (f s)).norm
  rw [zero_sub, norm_neg] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop s] with t hst
  have hB (t : ℝ) : HasDerivAt (fun t => C / δ * (Real.exp (-(δ * s)) - Real.exp (-(δ * t))))
      (C * Real.exp (-(δ * t))) t := by
    refine (((((hasDerivAt_id' t).const_mul δ).fun_neg.exp).const_sub _).const_mul
      (C / δ)).congr_deriv ?_
    field_simp
  have hC : 0 ≤ C / δ := div_nonneg (by simpa using (norm_nonneg _).trans (h 0 le_rfl)) hδ.le
  refine (image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => f t - f s)
    ((hf.sub_const _).continuous.continuousOn) (fun t _ => ((hf t).hasDerivAt.sub_const
      (f s)).hasDerivWithinAt) (by simp) hB (fun t ht => h t (hs.trans ht.1))
        ⟨hst, le_rfl⟩).trans ?_
  gcongr
  exact sub_le_self _ (Real.exp_pos _).le

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {x x' : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]}

/-- Derivatives of the velocity. -/
theorem pathDeriv_pathDerivs [IsManifold (𝓡 3) ∞ Y] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → Y → F}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : ℝ × Y => f p.1 p.2) (l : List (Fin 4)) :
    (fun t y => pathDeriv e (pathDerivs e f l) t y (unit 0)) =
      pathDerivs e (fun t y => pathDeriv e f t y (unit 0)) l := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [pathDerivs, pathDeriv_comm (contMDiff_pathDerivs he hf l)]
    rw [ih]

/-- The velocity of a section with an end. -/
theorem HasEnd.exists_velocity_le (h : HasEnd e x σ) : ∃ δ > 0, ∀ l, ∃ C, ∀ t, 0 ≤ t → ∀ y,
    ‖pathDerivs e σ (l ++ [0]) t y‖ ≤ C * Real.exp (-(δ * t)) := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun l => (h (l ++ [0])).imp fun C hC t ht y => ?_⟩
  have h1 : pathDerivs e (fun s z => σ s z - x z) [0] = pathDerivs e σ [0] := by
    funext t y
    simp [pathDerivs, pathDeriv_unit_zero]
  have h2 := hC t ht y
  rwa [pathDerivs_append, h1, ← pathDerivs_append] at h2

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Sections with two ends come to rest. -/
theorem HasBoundedDerivs.isSteady (h : HasBoundedDerivs e σ) (hx : HasEnd e x fun s => σ (-s))
    (hx' : HasEnd e x' σ) : IsSteady e σ := by
  obtain ⟨δ, hδ, h1⟩ := hx.exists_velocity_le
  obtain ⟨δ', hδ', h1'⟩ := hx'.exists_velocity_le
  refine ⟨h, min δ δ', lt_min hδ hδ', fun l => ?_⟩
  obtain ⟨C, hC⟩ := h1 l
  obtain ⟨C', hC'⟩ := h1' l
  have h2 : pathDerivs e (fun t y => VortexSurface.pathDeriv e σ t y (unit 0)) l =
      pathDerivs e σ (l ++ [0]) := (pathDerivs_append σ l [0]).symm
  refine ⟨max |C| |C'|, fun ⟨t, y⟩ _ => ?_⟩
  simp only [h2]
  rcases le_total 0 t with ht | ht
  · refine (hC' t ht y).trans ?_
    rw [abs_of_nonneg ht]
    gcongr
    · exact (le_abs_self _).trans (le_max_right _ _)
    · exact min_le_right _ _
  · have h3 := hC (-t) (neg_nonneg.2 ht) y
    rw [norm_pathDerivs_neg_time he h.contMDiff, neg_neg] at h3
    refine h3.trans ?_
    rw [abs_of_nonpos ht]
    gcongr
    · exact (le_abs_self _).trans (le_max_left _ _)
    · exact neg_nonneg.2 ht
    · exact min_le_left _ _

/-- **Paths that come to rest have an end.** -/
theorem exists_hasEnd [CompactSpace Y]
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ l, ∃ C, ∀ t, 0 ≤ t → ∀ y,
      ‖pathDerivs e σ (l ++ [0]) t y‖ ≤ C * Real.exp (-(δ * t))) : ∃ x, HasEnd e x σ := by
  simp only [pathDerivs_append] at h
  change ∀ l, ∃ C, ∀ t, 0 ≤ t → ∀ y, ‖pathDerivs e (fun t y => pathDeriv e σ t y (unit 0)) l t y‖ ≤
    C * Real.exp (-(δ * t)) at h
  obtain ⟨x, hx, h1⟩ := exists_tendsSmoothly he hσ hδ fun w => by
    simpa only [pathDerivs_map_succ, pathDeriv_unit_zero] using h (w.map Fin.succ)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2 - x p.2 :=
    hσ.sub (hx.comp contMDiff_snd)
  have h2 : (fun t y => pathDeriv e (fun s z => σ s z - x z) t y (unit 0)) =
      fun t y => pathDeriv e σ t y (unit 0) := by
    funext t y
    simp [pathDeriv_unit_zero]
  have h3 (l : List (Fin 4)) : (∃ w : List (Fin 3), l = w.map Fin.succ) ∨
      ∃ l', pathDerivs e (fun s z => σ s z - x z) l =
        pathDerivs e (fun t y => pathDeriv e σ t y (unit 0)) l' := by
    induction l with
    | nil => exact .inl ⟨[], rfl⟩
    | cons k l ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨l', h3⟩
      · revert k
        refine Fin.cases (.inr ⟨w.map Fin.succ, ?_⟩) fun k => .inl ⟨k :: w, rfl⟩
        exact (pathDeriv_pathDerivs he (f := fun s z => σ s z - x z) hf _).trans (by rw [h2])
      · exact .inr ⟨k :: l', by simp only [pathDerivs, h3]⟩
  refine ⟨x, δ, hδ, fun l => ?_⟩
  rcases h3 l with ⟨w, rfl⟩ | ⟨l', h3⟩
  · obtain ⟨C, hC⟩ := h (w.map Fin.succ)
    refine ⟨C / δ, fun t ht y => norm_le_of_norm_deriv_le_exp
      (f := fun t => pathDerivs e (fun s z => σ s z - x z) (w.map Fin.succ) t y) hδ (fun t => ?_)
      (fun t ht => ?_) ?_ ht⟩
    · exact (differentiableAt_and_mdifferentiableAt ((contMDiff_pathDerivs he hf
        (w.map Fin.succ)).mdifferentiableAt (by simp) (x := (t, y)))).1
    · have h4 := congrFun (congrFun (pathDeriv_pathDerivs he (f := fun s z => σ s z - x z) hf
        (w.map Fin.succ)) t) y
      rw [h2, pathDeriv_unit_zero] at h4
      rw [h4]
      exact hC t ht y
    · simp only [pathDerivs_map_succ]
      refine tendsto_zero_iff_norm_tendsto_zero.2 (tendsto_order.2
        ⟨fun a ha => .of_forall fun t => ha.trans_le (norm_nonneg _), fun ε hε => ?_⟩)
      filter_upwards [h1 w ε hε] with t ht
      have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ t) := hσ.comp (contMDiff_const.prodMk contMDiff_id)
      have h5 := congrFun (foldr_frameDeriv_sub he h4 hx w) y
      exact (congrArg norm h5).trans_lt (ht y)
  · rw [h3]
    exact h l'

/-- **Paths that come to rest have two ends.** -/
theorem IsSteady.exists_hasEnd [CompactSpace Y] (h : IsSteady e σ) :
    ∃ x x', HasEnd e x (fun s => σ (-s)) ∧ HasEnd e x' σ := by
  obtain ⟨δ, hδ, h1⟩ := h.exists_velocity
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ (-p.1) p.2 :=
    h.contMDiff.comp (contMDiff_fst.neg.prodMk contMDiff_snd)
  have h3 (l : List (Fin 4)) : ∃ C, ∀ t y,
      ‖pathDerivs e σ (l ++ [0]) t y‖ ≤ C * Real.exp (-(δ * |t|)) := by
    rw [pathDerivs_append]
    exact (h1 l).imp fun C hC t y => hC (t, y) trivial
  obtain ⟨x, hx⟩ := VortexSurface.exists_hasEnd he (σ := fun s => σ (-s)) h2 hδ fun l =>
    (h3 l).imp fun C hC t ht y => by
      rw [norm_pathDerivs_neg_time he h.contMDiff]
      simpa only [abs_neg, abs_of_nonneg ht] using hC (-t) y
  obtain ⟨x', hx'⟩ := VortexSurface.exists_hasEnd he h.contMDiff hδ fun l =>
    (h3 l).imp fun C hC t ht y => by simpa only [abs_of_nonneg ht] using hC t y
  exact ⟨x, x', hx, hx'⟩

end SeibergWitten.VortexSurface
