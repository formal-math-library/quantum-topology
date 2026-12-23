/-
Coordinates that cover the product of the line with a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameStructure
import Canon.Lemmas.EmbeddedContact.ThickCurve.LongSection
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxVolume
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.SeibergWitten.LargeField.LocalSection
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox

/-!
# Finitely many coordinates

A compact three-manifold `Y` is covered by finitely many systems of coordinates of `ℝ × Y`. In each
of them, for a large perturbation `r`, the first part of a solution with bounded mass is long at
some point of each ball whose radius is a fixed multiple of `1 / √r`.

## Main results

* `SeibergWitten.VortexPosition.exists_boxes`: the coordinates.
* `SeibergWitten.VortexPosition.exists_le_norm_alphaPath`: points where the first part is long.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set
open SeibergWitten.LargeField hiding boxFrame
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y}

/-- The forms of coordinates moved in time. -/
theorem boxForms_raise (s : ℝ) (p : ℂ × ℂ) : boxForms he (raise s ∘ Φ) p = boxForms he Φ p := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · exact fderiv_add_const s
  · refine ContinuousLinearMap.ext fun w => ?_
    exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) =>
      (he.toBasisAt (mem_univ (Φ p).2)).equivFun (L w).2 k) (EmbeddedContact.boxDeriv_raise s p)

/-- The frame of coordinates moved in time. -/
theorem boxFrame_raise (s : ℝ) (p : ℂ × ℂ) : boxFrame he (raise s ∘ Φ) p = boxFrame he Φ p := by
  funext k
  simp only [boxFrame, boxMatrix, boxForms_raise]

end

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v : Y → Fin 3 → ℝ} [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **Finitely many coordinates**, moved in time, cover `ℝ × Y`. There the structure of the field
`v` is nearly standard, and there is a unit section of the line bundle of `v`. -/
theorem exists_boxes (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) :
    ∃ (m : ℕ) (Φ : Fin m → ℂ × ℂ → ℝ × Y) (J : Fin m → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (q : Fin m → ℂ × ℂ → ℍ[ℝ]) (C : Fin m → ℝ),
      (∀ j, IsBox (leftMul he v) (ball 0 2) (Φ j) (J j) ∧ IsNearlyStandard (J j) (C j) (ball 0 2) ∧
        ContDiffOn ℝ ∞ (q j) (ball 0 2) ∧ ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q j p‖ = 1 ∧
          imQ (v (Φ j p).2) * q j p = q j p * imQ (direction he u (Φ j p).2)) ∧
      ∀ y, ∃ j, ∃ p ∈ ball (0 : ℂ × ℂ) 1, (Φ j p).2 = y := by
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  have h1 (y : Y) : ∃ (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ])
      (C : ℝ), IsBox (leftMul he v) (ball 0 2) Φ J ∧ Φ 0 = (0, y) ∧
        IsNearlyStandard J C (ball 0 2) ∧ ContDiffOn ℝ ∞ q (ball 0 2) ∧
          ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
            imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2) := by
    obtain ⟨s, hs, hs1⟩ := exists_unit_section (he := he) (u := u) hdir hn hv hv1 y
    obtain ⟨-, Φ, J, hΦ, hΦW, hΦ0, -, hJ, -⟩ := hX.exists_isBox_volume_le he (0, y)
      (continuous_snd.continuousAt.eventually hs1)
    obtain ⟨C, hC⟩ := hΦ.exists_isNearlyStandard_of_lt hX (s := 2) (by norm_num) fun q hq v =>
      (hJ q hq v).trans (by gcongr; norm_num)
    have h23 : ball (0 : ℂ × ℂ) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
    refine ⟨Φ, J, fun p => s (Φ p).2, C, hΦ.mono h23, hΦ0, hC, ?_, fun p hp => hΦW (h23 hp)⟩
    exact contDiffOn_family (f := fun _ => s) (isSmoothFunctionFamily_const hs)
      (hΦ.contMDiffOn.mono h23)
  choose Φ J q C hΦ hΦ0 hJ hq hq1 using h1
  have h2 (y : Y) : {y' | ∃ p ∈ ball (0 : ℂ × ℂ) 1, (Φ y p).2 = y'} ∈ 𝓝 y := by
    have h3 := (hΦ y).isOpen_image isOpen_ball (isOpen_ball (x := (0 : ℂ × ℂ)) (ε := 1))
      (ball_subset_ball one_le_two)
    filter_upwards [(Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds
      (h3.mem_nhds ⟨0, mem_ball_self one_pos, hΦ0 y⟩)]
    rintro y' ⟨p, hp, h4⟩
    exact ⟨p, hp, congrArg Prod.snd h4⟩
  obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover _ fun y _ => h2 y
  refine ⟨F.card, fun j => Φ (F.equivFin.symm j), fun j => J (F.equivFin.symm j),
    fun j => q (F.equivFin.symm j), fun j => C (F.equivFin.symm j),
    fun j => ⟨hΦ _, hJ _, hq _, hq1 _⟩, fun y => ?_⟩
  obtain ⟨y', hy', h3⟩ := mem_iUnion₂.1 (hF (mem_univ y))
  exact ⟨F.equivFin ⟨y', hy'⟩, by simpa using h3⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {Φ : ℂ × ℂ → ℝ × Y}

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

variable (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb in
/-- **The part `α` is long** at some point near each point of a box. -/
theorem exists_le_norm_alphaPath {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {q : ℂ × ℂ → ℍ[ℝ]} {C : ℝ}
    (hΦ : IsBox (leftMul he v) (ball 0 2) Φ J) (hJ : IsNearlyStandard J C (ball 0 2))
    (hq : ContDiffOn ℝ ∞ q (ball 0 2)) (hq1 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ‖q p‖ = 1 ∧
      imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) (E : ℝ) :
    ∃ ρ K, 0 < ρ ∧ ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z → ∀ x ∈ closedBall (0 : ℂ × ℂ) 1,
      ∃ y ∈ ball x (ρ / √r), 1 / 2 ≤ ‖alphaPath he u v z (Φ y).1 (Φ y).2‖ := by
  have h1 : closure (ball (0 : ℂ × ℂ) (3 / 2)) = closedBall 0 (3 / 2) :=
    closure_ball _ (by norm_num)
  have h2 : closedBall (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have h3 : ball (0 : ℂ × ℂ) (3 / 2) ⊆ ball 0 2 := ball_subset_closedBall.trans h2
  obtain ⟨K, hK⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb (U := ball 0 (3 / 2))
    (h1 ▸ isCompact_closedBall _ _) (h1 ▸ h2) isOpen_ball isOpen_ball hΦ hq hq1 (hJ.mono h3) E
  obtain ⟨ρ, K', hρ, h4⟩ := exists_lt_norm_sq (max C (2 * |K|)) (one_half_pos (α := ℝ))
  refine ⟨ρ, |K| + |K'| + ρ ^ 2 + 1, hρ, fun r hr z hz x hx => ?_⟩
  have hρ2 := sq_nonneg ρ
  have hr0 : 0 < r := by linarith [abs_nonneg K, abs_nonneg K']
  obtain ⟨h5, h6⟩ := hK r (by linarith [le_abs_self K, abs_nonneg K']) z hz
  have h7 : ball x (1 / 2) ⊆ ball 0 (3 / 2) := ball_subset_ball' (by
    linarith [mem_closedBall.1 hx])
  have h8 : IntegrableOn (fun p => ‖windingForm (lineCoordinate he u v z Φ q)
      (lineConnection he u (fun t => (z t).1) Φ q) p‖) (ball 0 (3 / 2)) :=
    Integrable.norm <| IntegrableOn.of_bound measure_ball_lt_top
      ((contDiffOn_windingForm isOpen_ball h5.contDiffOn
        h5.contDiffOn_form).continuousOn.aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball fun q hq =>
        h5.norm_windingForm_le isOpen_ball hr0 hq)
  have h9 : K ≤ max C (2 * |K|) := by
    linarith [le_abs_self K, abs_nonneg K, le_max_right C (2 * |K|)]
  obtain ⟨y, hy, h10⟩ := h4 J r (ball 0 (3 / 2)) _ _ x
    (by linarith [le_abs_self K', abs_nonneg K]) isOpen_ball
    ((hJ.mono h3).of_le (le_max_left _ _)) (h5.of_le hr0 (le_max_right _ _)) h7
    ((setIntegral_mono_set h8 (.of_forall fun _ => norm_nonneg _) h7.eventuallyLE).trans
      (h6.trans h9))
  refine ⟨y, hy, ?_⟩
  have h11 : y ∈ ball (0 : ℂ × ℂ) 2 := by
    have h12 : ρ / √r ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 hr0)]
      exact Real.le_sqrt_of_sq_le (by linarith [abs_nonneg K, abs_nonneg K'])
    exact ball_subset_ball' (by linarith [mem_closedBall.1 hx]) hy
  rw [norm_lineCoordinate hn hv1 (hq1 y h11)] at h10
  nlinarith [norm_nonneg (alphaPath he u v z (Φ y).1 (Φ y).2)]

end SeibergWitten.VortexPosition
