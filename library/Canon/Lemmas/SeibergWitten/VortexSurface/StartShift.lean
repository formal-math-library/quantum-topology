/-
Estimates for the Seiberg-Witten equations at limits of translates.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallSolution

/-!
# Estimates for limits of translates

Translations along the line do not change the norms on its product with a closed three-manifold. So
the estimates for moving approximate solutions of the Seiberg-Witten equations hold for limits of
their translates, too.

## Main results

* `SeibergWitten.VortexSurface.HasSmallSquares.of_shift`,
  `SeibergWitten.VortexSurface.HasSmallMeans.of_shift`: small variations.
* `SeibergWitten.VortexSurface.FixesTime.of_shift`: fields that fix the time. At the limits all
  fields do.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Cut-off functions of the time with small derivatives. -/
private theorem exists_cutoff (R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ (a : ℝ → ℝ) (S : ℝ),
    ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ (∀ t, |a t| ≤ 1 ∧ |deriv a t| ≤ ε) ∧
      (∀ t, |t| ≤ R → a t = 1) ∧ ∀ t, S < |t| → a t = 0 := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖deriv β t‖ ≤ M :=
    (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support β.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set l := min (1 / (1 + |R|)) (ε / (1 + M))
  have hl : 0 < l := by positivity
  have hlR : l * (1 + |R|) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hlM : l * (1 + M) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨fun t => β (l * t), 2 / l, hβ.comp (contDiff_const.mul contDiff_id),
    β.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ l hl.ne'), fun t => ⟨?_, ?_⟩,
    fun t ht => β.one_of_mem_closedBall ?_, fun t ht => β.zero_of_le_dist ?_⟩
  · rw [abs_of_nonneg β.nonneg]
    exact β.le_one
  · rw [deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_of_pos hl]
    exact (mul_le_mul_of_nonneg_left ((hM _).trans (by linarith)) hl.le).trans hlM
  · rw [mem_closedBall_zero_iff, norm_mul, Real.norm_of_nonneg hl.le]
    exact (mul_le_mul_of_nonneg_left ((ht.trans (le_abs_self R)).trans (by linarith)) hl.le).trans
      hlR
  · rw [dist_zero_right, norm_mul, Real.norm_of_nonneg hl.le]
    exact ((div_lt_iff₀' hl).1 ht).le

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' m m' : ℝ → Y → Fin 3 → ℝ} {K τ ρ : ℝ}
  {χ χ' Λ Λ' : ℝ → Y → ℝ} {A A' φ φ' : ℝ → Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives of a translate. -/
theorem pathDeriv_shift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V V' : ℝ → Y → W}
    {c t : ℝ} (h : ∀ᶠ s in 𝓝 t, V (c + s) = V' s) (y : Y) (z : ℍ[ℝ]) :
    VortexSurface.pathDeriv e V (c + t) y z = VortexSurface.pathDeriv e V' t y z := by
  rw [← pathDeriv_comp_add]
  have h1 : deriv (fun s => V (c + s) y) t = deriv (fun s => V' s y) t :=
    EventuallyEq.deriv_eq (h.mono fun s hs => congrFun hs y)
  simp only [VortexSurface.pathDeriv, h1, h.self_of_nhds]

/-- The linearised equations at a translate. -/
theorem pathHessian_shift {V V' : ℝ → Y → SpinorPair} {c t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, V (c + s) = V' s) (h0 : V' t ≠ 0 → A (c + t) = A' t ∧ φ (c + t) = φ' t)
    (s : ℝ) (y : Y) : pathHessian he u s A φ V (c + t) y = pathHessian he u s A' φ' V' t y := by
  simp only [pathHessian, pathDeriv_shift h, h.self_of_nhds]
  by_cases ht : V' t = 0
  · rw [ht]
    simp [fieldTerm]
  · rw [(h0 ht).1, (h0 ht).2]

/-- The error of a translate. -/
theorem pathError_shift {w w' : ℝ → Y → Fin 3 → ℝ} {c t : ℝ} (hw : w (c + t) = w' t)
    (hA : ∀ᶠ s in 𝓝 t, A (c + s) = A' s) (hφ : ∀ᶠ s in 𝓝 t, φ (c + s) = φ' s) :
    pathError he u w A φ (c + t) = pathError he u w' A' φ' t := by
  funext y
  have h1 (k : Fin 3) : deriv (fun s => imPart (A s y) k) (c + t) =
      deriv (fun s => imPart (A' s y) k) t := by
    rw [← deriv_comp_const_add]
    exact EventuallyEq.deriv_eq (hA.mono fun s hs => congrArg (fun a => imPart (a y) k) hs)
  have h2 : deriv (fun s => φ s y) (c + t) = deriv (fun s => φ' s y) t := by
    rw [← deriv_comp_const_add]
    exact EventuallyEq.deriv_eq (hφ.mono fun s hs => congrFun hs y)
  simp only [pathError, pathCurvature, pathDirac, h1, h2, hw, hA.self_of_nhds, hφ.self_of_nhds]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

section Means

variable {E : Type*} [NormedAddCommGroup E] {G G' : ℝ → Y → E} {c : ℝ}

/-- The norm in mean square of a translate. -/
theorem pathMean_shift (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : ∀ t y, G (c + t) y = G' t y) : pathMean e G = pathMean e G' := by
  rw [← pathMean_comp_add he c]
  exact congrArg (pathMean e) (funext fun t => funext (h t))

/-- The norm with exponent four of a translate. -/
private theorem pathFour_shift (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : ∀ t y, G (c + t) y = G' t y) : pathFour e G = pathFour e G' := by
  rw [← pathFour_comp_add he c]
  exact congrArg (pathFour e) (funext fun t => funext (h t))

end Means

/-- A variation near the support of a function of the time, moved along the line. -/
private theorem exists_shift {b : ℝ → ℝ} (hb : HasCompactSupport b) {V : ℝ → Y → SpinorPair}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2) {δ : ℝ}
    (hδ : 0 ≤ δ) (hVδ : ∀ t y, ‖V t y‖ ≤ δ * Λ' t y) (hΛ : ∀ t y, 0 ≤ Λ t y) : ∃ R, ∀ c,
      (∀ t, |t| ≤ R → Λ (c + t) = Λ' t ∧ A (c + t) = A' t ∧ φ (c + t) = φ' t) →
      ∃ V' : ℝ → Y → SpinorPair,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ (fun p : ℝ × Y => V' p.1 p.2) ∧
        (∀ t y, ‖V' t y‖ ≤ δ * Λ t y) ∧ (∀ t, b t ≠ 0 → |t| ≤ R ∧ V' (c + t) = V t) ∧
        pathMean e (fun t y => b (-c + t) • V' t y) = pathMean e (fun t y => b t • V t y) ∧
        pathMean e (fun t y => deriv (fun t => b (-c + t)) t • V' t y) =
          pathMean e (fun t y => deriv b t • V t y) ∧
        pathMean e (fun t y => b (-c + t) • (pathHessian he u 1 A φ V' t y +
          pathQuadratic (direction he u y) (V' t y) (V' t y))) =
            pathMean e (fun t y => b t • (pathHessian he u 1 A' φ' V t y +
              pathQuadratic (direction he u y) (V t y) (V t y))) := by
  obtain ⟨R, hR⟩ := hb.isCompact.isBounded.exists_norm_le
  obtain ⟨a, S, ha, -, ha1, haR, haS⟩ := exists_cutoff (R + 1) one_pos
  refine ⟨max R S, fun c H => ?_⟩
  obtain ⟨V', hV'⟩ : ∃ V' : ℝ → Y → SpinorPair, V' = fun t y => a (-c + t) • V (-c + t) y :=
    ⟨_, rfl⟩
  have h1 (t : ℝ) (ht : t ∈ tsupport b) : |t| ≤ max R S ∧ ∀ᶠ s in 𝓝 t, V' (c + s) = V s := by
    refine ⟨(hR t ht).trans (le_max_left _ _), ?_⟩
    filter_upwards [(continuous_abs.tendsto t).eventually
      (gt_mem_nhds ((hR t ht).trans_lt (lt_add_one R)))] with s hs
    funext y
    simp only [hV', neg_add_cancel_left, haR s hs.le, one_smul]
  have h2 (t : ℝ) : deriv (fun t => b (-c + t)) (c + t) = deriv b t := by
    rw [deriv_comp_const_add, neg_add_cancel_left]
  have h3 (t : ℝ) (ht : b t ≠ 0) : t ∈ tsupport b := subset_tsupport b ht
  refine ⟨V', ?_, fun t y => ?_, fun t ht => ⟨(h1 t (h3 t ht)).1, (h1 t (h3 t ht)).2.self_of_nhds⟩,
    pathMean_shift (c := c) he fun t y => ?_, pathMean_shift (c := c) he fun t y => ?_,
    pathMean_shift (c := c) he fun t y => ?_⟩
  · rw [hV']
    exact (ha.contMDiff.comp (contMDiff_const.add contMDiff_fst)).smul
      (hV.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd))
  · obtain ⟨t, rfl⟩ : ∃ s, t = c + s := ⟨-c + t, (add_neg_cancel_left c t).symm⟩
    simp only [hV', neg_add_cancel_left, norm_smul]
    by_cases ht : |t| ≤ max R S
    · rw [(H t ht).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ha1 t).1).trans (hVδ t y)
    · rw [haS t ((le_max_right _ _).trans_lt (not_le.1 ht)), norm_zero, zero_mul]
      exact mul_nonneg hδ (hΛ _ _)
  · rw [neg_add_cancel_left]
    by_cases ht : b t = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [(h1 t (h3 t ht)).2.self_of_nhds]
  · rw [h2]
    by_cases ht : deriv b t = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [(h1 t (support_deriv_subset ht)).2.self_of_nhds]
  · rw [neg_add_cancel_left]
    by_cases ht : b t = 0
    · rw [ht, zero_smul, zero_smul]
    · obtain ⟨h4, h5⟩ := h1 t (h3 t ht)
      rw [pathHessian_shift h5 fun _ => (H t h4).2, h5.self_of_nhds]

/-- **Small variations at limits of translates** are small in mean square. -/
theorem HasSmallMeans.of_shift (h : HasSmallMeans he u K Λ A φ) (hΛ : ∀ t y, 0 ≤ Λ t y)
    (H : ∀ R : ℝ, ∃ c, ∀ t, |t| ≤ R → Λ (c + t) = Λ' t ∧ A (c + t) = A' t ∧ φ (c + t) = φ' t) :
    HasSmallMeans he u K Λ' A' φ' := fun b V δ R hb hbc hV hδ hKδ hVδ h2 h3 => by
  obtain ⟨R₀, hR₀⟩ := exists_shift (he := he) (u := u) (A := A) (A' := A') (φ := φ) (φ' := φ') hbc
    hV hδ hVδ hΛ
  obtain ⟨c, hc⟩ := H R₀
  obtain ⟨V', hV', hV'δ, -, i1, i2, i3⟩ := hR₀ c hc
  have h4 := h (fun t => b (-c + t)) V' δ R (hb.comp (contDiff_const.add contDiff_id))
    (hbc.comp_homeomorph (Homeomorph.addLeft (-c))) hV' hδ hKδ hV'δ (i2.trans_le h2)
    (i3.trans_le h3)
  simp only [deriv_comp_const_add] at h4
  rwa [i1, integral_add_left_eq_self (μ := volume) (fun t => b t ^ 2 + deriv b t ^ 2) (-c)] at h4

/-- **Small squares at limits of translates.** -/
theorem HasSmallSquares.of_shift (h : HasSmallSquares he u v m K τ ρ χ Λ A φ)
    (hΛ : ∀ t y, 0 ≤ Λ t y) (H : ∀ R : ℝ, ∃ c, ∀ t, |t| ≤ R → v (c + t) = v' t ∧ m (c + t) = m' t ∧
      χ (c + t) = χ' t ∧ Λ (c + t) = Λ' t ∧ A (c + t) = A' t ∧ φ (c + t) = φ' t) :
    HasSmallSquares he u v' m' K τ ρ χ' Λ' A' φ' := fun b V δ R hb hbc hV hδ hKδ hVδ h1 h2 h3 => by
  obtain ⟨R₀, hR₀⟩ := exists_shift (he := he) (u := u) (A := A) (A' := A') (φ := φ) (φ' := φ') hbc
    hV hδ hVδ hΛ
  suffices key : ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → _ ∧ _ ∧ _ from
    ⟨(key 0 ⟨contMDiff_const, .zero, subset_univ _⟩).1,
      (key 0 ⟨contMDiff_const, .zero, subset_univ _⟩).2.1, fun U hU => (key U hU).2.2⟩
  intro U hU
  obtain ⟨R₁, hR₁⟩ := hU.exists_forall_eq_zero
  obtain ⟨c, hc⟩ := H (max R₀ R₁)
  obtain ⟨V', hV', hV'δ, hVb, i1, i2, i3⟩ :=
    hR₀ c fun t ht => (hc t (ht.trans (le_max_left _ _))).2.2.2
  obtain ⟨h4, h5, h6⟩ := h (fun t => b (-c + t)) V' δ R (hb.comp (contDiff_const.add contDiff_id))
    (hbc.comp_homeomorph (Homeomorph.addLeft (-c))) hV' hδ hKδ hV'δ (i1.trans_le h1)
    (i2.trans_le h2) (i3.trans_le h3)
  replace h6 := h6 _ (hU.comp_add (-c))
  refine ⟨(pathFour_shift (c := c) he fun t y => ?_).symm.trans_le h4,
    (pathFour_shift (c := c) he fun t y => ?_).symm.trans_le h5, ?_⟩
  · rw [neg_add_cancel_left]
    by_cases ht : b t = 0
    · rw [ht, zero_smul, zero_smul]
    · rw [(hVb t ht).2]
  · rw [neg_add_cancel_left]
    by_cases ht : b t = 0
    · rw [ht, zero_smul, zero_smul]
    · obtain ⟨hv, hm, hχ, -⟩ := hc t ((hVb t ht).1.trans (le_max_left _ _))
      rw [fastVariation, fastVariation, hv, hm, hχ, (hVb t ht).2]
  · have h7 : pathMean e (pathHessian he u (-1) A φ fun t => U (-c + t)) =
        pathMean e (pathHessian he u (-1) A' φ' U) := pathMean_shift (c := c) he fun t y => by
      refine pathHessian_shift (.of_forall fun s => by rw [neg_add_cancel_left]) (fun ht => ?_) _ y
      obtain ⟨-, -, -, -, h⟩ := hc t (not_lt.1 fun h => ht (funext fun y =>
        hR₁ t y ((le_max_right _ _).trans_lt h)))
      exact h
    rw [pathMean_comp_add he, h7, ← integral_comp_add he c fun t y => b (-c + t) *
      ⟪pathQuadratic (direction he u y) (V' t y) (V' t y), U (-c + t) y⟫] at h6
    refine (congrArg abs (integral_congr_ae (.of_forall fun p => ?_))).trans_le h6
    simp only [neg_add_cancel_left]
    by_cases ht : b p.1 = 0
    · rw [ht, zero_mul, zero_mul]
    · rw [(hVb _ ht).2]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The linearised equations at a product with a function of the time. -/
private theorem norm_pathHessian_smul_le {a : ℝ → ℝ} (ha : Differentiable ℝ a) {c ε S : ℝ}
    (ha1 : ∀ t, |a t| ≤ 1 ∧ |deriv a t| ≤ ε) (haS : ∀ t, S < |t| → a t = 0)
    (hc : ∀ t, |t| ≤ S → A (c + t) = A' t ∧ φ (c + t) = φ' t) {U : ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2) (t : ℝ)
    (y : Y) : ‖pathHessian he u (-1) A' φ' (fun t y => a t • U (c + t) y) t y‖ ≤
      1 * ‖pathHessian he u (-1) A φ U (c + t) y‖ + ε * ‖U (c + t) y‖ := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U (c + p.1) p.2 :=
    hU.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  rw [pathHessian_smul_time (V := fun t => U (c + t)) (ha t) (h1.mdifferentiable (by simp) _)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    by_cases ht : |t| ≤ S
    · rw [pathHessian_shift (V' := fun t => U (c + t)) (.of_forall fun s => rfl) fun _ => hc t ht]
      exact mul_le_mul_of_nonneg_right (ha1 t).1 (norm_nonneg _)
    · rw [haS t (not_le.1 ht), norm_zero, zero_mul, one_mul]
      exact norm_nonneg _
  · rw [norm_pathSymbol (.inr rfl), Quaternion.norm_coe]
    exact mul_le_mul_of_nonneg_right (ha1 t).2 (norm_nonneg _)

/-- **All fields fix the time at limits of translates**: the linearised equations have no solutions
there. -/
theorem FixesTime.of_shift [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    {k k' : ℕ} {W : Fin k → ℝ → Y → SpinorPair} {W' : Fin k' → ℝ → Y → SpinorPair}
    (h : FixesTime he u K A φ W) (H : ∀ R : ℝ, ∃ c, ∀ t, |t| ≤ R →
      K ≤ |c + t| ∧ A (c + t) = A' t ∧ φ (c + t) = φ' t) (hW' : ∀ i, IsTestField univ (W' i))
    (hW0 : ∀ i, 0 < pathMean e (W' i)) (hWK : ∀ i t y, K ≤ |t| → W' i t y = 0) :
    FixesTime he u K A' φ' W' := by
  have hK := h.nonneg
  refine ⟨hK, hW', hW0, hWK, fun U hU => ?_, fun F B hF hB hFB => ?_⟩
  · obtain ⟨R, hR⟩ := hU.exists_forall_eq_zero
    obtain ⟨c, hc⟩ := H R
    refine (pathMean_comp_add he (-c) U).symm.trans_le ((h.pathMean_le _
      (hU.comp_add (-c))).trans_eq (congrArg (K * ·) (pathMean_shift (c := c) he fun t y => ?_)))
    exact pathHessian_shift (.of_forall fun s => by rw [neg_add_cancel_left])
      (fun ht => (hc t (not_lt.1 fun h => ht (funext fun y => hR t y h))).2) _ y
  obtain ⟨R, hR⟩ := hF.exists_forall_eq_zero
  have key (ε : ℝ) (hε : 0 < ε) : pathMean e F ≤ K * (B * (1 + ε * K)) := by
    obtain ⟨a, S, ha, -, ha1, haR, haS⟩ := exists_cutoff (R + 1) hε
    obtain ⟨c, hc⟩ := H (max R S)
    have h0 (t : ℝ) (ht : F t ≠ 0) : |t| ≤ R := not_lt.1 fun h => ht (funext fun y => hR t y h)
    have h1 (U : ℝ → Y → SpinorPair) (hU : IsTestField univ U) :
        |∫ p : ℝ × Y, ⟪F (-c + p.1) p.2, pathHessian he u (-1) A φ U p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
            B * (1 + ε * K) * pathMean e (pathHessian he u (-1) A φ U) := by
      have h2 : IsTestField univ fun t y => a t • U (c + t) y :=
        ⟨(ha.contMDiff.comp contMDiff_fst).smul (hU.comp_add c).1,
          (hU.comp_add c).2.1.mono fun p hp h0 =>
            hp ((congrArg (a p.1 • ·) h0).trans (smul_zero _)), subset_univ _⟩
      have h3 := (hU.pathHessian (he := he) hu hu0 hA hφ (-1)).comp_add c
      have h4 := norm_pathHessian_smul_le (he := he) (u := u) (ha.differentiable (by simp)) ha1 haS
        (fun t ht => (hc t (ht.trans (le_max_right _ _))).2) hU.1
      have h5 := h3.pathMean_le_add he (hU.comp_add c) zero_le_one hε.le h4
      rw [pathMean_comp_add he, pathMean_comp_add he, one_mul] at h5
      have h6 := mul_le_mul_of_nonneg_left (h.pathMean_le U hU) hε.le
      rw [← integral_comp_add he c fun t y => ⟪F (-c + t) y, pathHessian he u (-1) A φ U t y⟫]
      refine Eq.trans_le (congrArg abs (integral_congr_ae (.of_forall fun p => ?_)))
        ((hFB _ h2).trans ((mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl h6)) hB).trans_eq
          (by ring)))
      simp only [neg_add_cancel_left]
      by_cases ht : F p.1 = 0
      · rw [ht, Pi.zero_apply, inner_zero_left, inner_zero_left]
      · rw [pathHessian_shift _ fun _ => (hc _ ((h0 _ ht).trans (le_max_left _ _))).2]
        filter_upwards [(continuous_abs.tendsto p.1).eventually
          (gt_mem_nhds ((h0 _ ht).trans_lt (lt_add_one R)))] with s hs
        funext y
        rw [haR s hs.le, one_smul]
    have h2 := h.pathMean_le_of_forall _ _ (hF.comp_add (-c)) (by positivity) h1
    have h3 (i : Fin k) (p : ℝ × Y) : ⟪W i p.1 p.2, F (-c + p.1) p.2⟫ = 0 := by
      by_cases ht : F (-c + p.1) = 0
      · rw [ht, Pi.zero_apply, inner_zero_right]
      · have h4 := (hc _ ((h0 _ ht).trans (le_max_left _ _))).1
        rw [add_neg_cancel_left] at h4
        rw [h.eq_zero _ _ _ h4, inner_zero_left]
    simp only [h3, integral_zero, zero_div] at h2
    rwa [← Pi.zero_def, norm_zero, add_zero, pathMean_comp_add he] at h2
  have h1 : pathMean e F ≤ K * B := le_of_forall_pos_le_add fun δ hδ => by
    have h2 : 0 < K * B * K + 1 := by positivity
    refine (key (δ / (K * B * K + 1)) (by positivity)).trans ?_
    have h3 : K * B * K * (δ / (K * B * K + 1)) ≤ δ := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right hδ.le ((div_le_one h2).2 (by linarith))
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hK)

end SeibergWitten.VortexSurface
