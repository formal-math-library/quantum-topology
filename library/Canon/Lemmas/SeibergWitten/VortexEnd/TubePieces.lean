/-
Slow and thin pieces in the tubes.
-/
import Canon.Lemmas.Manifold.FrameVolumeImageBound
import Canon.Lemmas.SeibergWitten.VortexEnd.CylinderRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowCover
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinPiece

/-!
# Pieces in the tubes

In the tubes about the multiple orbits approximate solutions change slowly along planes: along the
sheets at the ends, and along the multiple cylinders between them. The spinor is small near the
sheets and the cylinders only, and these are thin. So functions with support in the tubes are slow
and thin pieces, also for a field that moves outside the tubes.

## Main results

* `SeibergWitten.VortexLine.LinearTube.exists_measureReal_le`: the volume of thin sets in a tube.
* `SeibergWitten.VortexEnd.IsSheets.exists_isSlowPiece`: pieces at an end with many sheets.
* `SeibergWitten.VortexEnd.exists_isSlowPiece_of_cylinder`: pieces along a multiple cylinder.
* `SeibergWitten.VortexEnd.exists_isSlowPiece_of_isTubeStart`: **pieces in the tubes**.
-/

open Complex Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix Quaternion Topology

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

namespace SeibergWitten.VortexSurface

/-- Whether a field changes slowly along planes on `Ω` depends on `v` near `Ω` only. -/
theorem IsSlowRegion.congr_field [CompactSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {v v' m : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {K ρ : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ} (h : IsSlowRegion he u v m Ω K ρ A φ w)
    (hv : ∀ t y, (t, y) ∈ Ω → ∀ᶠ p : ℝ × Y in 𝓝 (t, y), v' p.1 p.2 = v p.1 p.2) :
    IsSlowRegion he u v' m Ω K ρ A φ w := by
  have h1 {t : ℝ} {y : Y} (hp : (t, y) ∈ Ω) : v' t y = v t y := (hv t y hp).self_of_nhds
  have h2 {V : ℝ → Y → SpinorPair} (hV : IsTestField Ω V)
      (hs : ∀ t y, slowPart (v' t y) (m t y) (direction he u y) (V t y) = V t y) :
      (∀ t y, slowPart (v t y) (m t y) (direction he u y) (V t y) = V t y) ∧
      (fun t y => slowValue (v' t y) (m t y) (direction he u y)
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) =
      (fun t y => slowValue (v t y) (m t y) (direction he u y)
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) ∧
      ∀ k, planeDeriv e v' m V k = planeDeriv e v m V k := by
    refine ⟨fun t y => ?_, funext fun t => funext fun y => ?_, fun k => funext fun t =>
      funext fun y => ?_⟩
    · by_cases hp : (t, y) ∈ Ω
      · rw [← h1 hp, hs]
      · simp [hV.apply_eq_zero hp, slowPart, alphaPart]
    · by_cases hp : (t, y) ∈ Ω
      · rw [h1 hp]
      · have h3 : IsTestField Ω (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V) :=
          hV.pathHessian hu hu0 contMDiff_const contMDiff_const 1
        simp [h3.apply_eq_zero hp, slowValue, betaPart]
    · by_cases hp : (t, y) ∈ Ω
      · simp only [planeDeriv, h1 hp]
      · simp only [planeDeriv]
        rw [(hV.pathDeriv he _).apply_eq_zero hp, (hV.pathDeriv he _).apply_eq_zero hp]
  refine { h with
    isSlowAlong := { h.isSlowAlong with
      along_le := fun t y l hp hl => h.isSlowAlong.along_le t y l hp (h1 hp ▸ hl)
      norm_betaPart_le := fun t y i hp => ?_
      exists_pathCurvature_le := fun t y hp => by
        simpa only [h1 hp] using h.isSlowAlong.exists_pathCurvature_le t y hp }
    pathMean_planeDeriv_le := fun V k hV hs => ?_
    pathFour_sq_le := fun V hV hs => ?_ }
  · have h3 := h.isSlowAlong.norm_betaPart_le t y i hp
    rw [h1 hp, pathDeriv_congr (g := fun s z => betaPart (v s z) (direction he u z) (φ s z))
      ((hv t y hp).mono fun p hp => by rw [hp])]
    exact h3
  · obtain ⟨h3, h4, h5⟩ := h2 hV hs
    rw [h4, h5]
    exact h.pathMean_planeDeriv_le V k hV h3
  · obtain ⟨h3, h4, h5⟩ := h2 hV hs
    rw [h4]
    exact h.pathFour_sq_le V hV h3

end SeibergWitten.VortexSurface

variable [T2Space Y] [CompactSpace Y]

namespace SeibergWitten.VortexLine.LinearTube

/-- The measure of a set in a product is bounded by that of its sections. -/
private theorem prod_apply_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {A : Set (α × β)} (hA : MeasurableSet A) {I : Set α}
    (hI : MeasurableSet I) (h : ∀ q ∈ A, q.1 ∈ I) {c : ℝ≥0∞}
    (hc : ∀ x ∈ I, ν (Prod.mk x ⁻¹' A) ≤ c) : μ.prod ν A ≤ c * μ I := by
  rw [Measure.prod_apply hA, ← lintegral_indicator_const hI]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx]
    exact hc x hx
  · have h1 : Prod.mk x ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun y hy => hx (h _ hy)
    simp [h1]

/-- **Thin sets in a tube**: sets near finitely many points of each fibre have small volume. -/
theorem exists_measureReal_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (T : LinearTube e) {d : ℝ}
    (hd : d < T.radius) (m : ℕ) : ∃ C : ℝ, ∀ (t r : ℝ) (A : Set (ℝ × Y)) (c : Fin m → ℝ → ℝ → ℂ),
      0 ≤ r → MeasurableSet A → (∀ q ∈ A, q.1 ∈ Icc t (t + 1) ∧ (∀ i, Continuous (c i q.1)) ∧
        ∃ p : ℝ × ℂ, p.1 ∈ Icc 0 T.period ∧ ‖p.2‖ ≤ d ∧ T p = q.2 ∧
          ∃ i, ‖p.2 - c i q.1 p.1‖ ≤ r) → (volume.prod (frameVolume e)).real A ≤ C * r ^ 2 := by
  have hK : IsCompact (Icc 0 T.period ×ˢ Metric.closedBall (0 : ℂ) d) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC, h1⟩ := exists_frameVolume_image_le he (volume.prod volume : Measure (ℝ × ℂ))
    (.ofFinrankEq (by simp)) (f := T) hK fun p hp => contMDiffAt
      ((mem_closedBall_zero_iff.1 hp.2).trans_lt hd)
  have := isFiniteMeasure_frameVolume he
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0∞, D = m * (C * (NNReal.pi * ENNReal.ofReal T.period)) := ⟨_, rfl⟩
  have hD' : D ≠ ⊤ := by
    rw [hD]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) (ENNReal.mul_ne_top hC
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
  refine ⟨D.toReal, fun t r A c hr hA h => ?_⟩
  have h2 : volume.prod (frameVolume e) A ≤ D * ENNReal.ofReal r ^ 2 * volume (Icc t (t + 1)) := by
    refine prod_apply_le hA measurableSet_Icc (fun q hq => (h q hq).1) fun s _ => ?_
    rcases (Prod.mk s ⁻¹' A).eq_empty_or_nonempty with h2 | ⟨y, hy⟩
    · simp [h2]
    have hc : ∀ i, Continuous (c i s) := (h _ hy).2.1
    obtain ⟨S, hS⟩ : ∃ S : Fin m → Set (ℝ × ℂ), S = fun i =>
      Icc 0 T.period ×ˢ Metric.closedBall (0 : ℂ) d ∩ {p | ‖p.2 - c i s p.1‖ ≤ r} := ⟨_, rfl⟩
    have hSc (i : Fin m) : IsCompact (S i) := by
      rw [hS]
      exact hK.inter_right (isClosed_le (continuous_snd.sub ((hc i).comp continuous_fst)).norm
        continuous_const)
    have h3 (i : Fin m) : (volume.prod volume : Measure (ℝ × ℂ)) (S i) ≤
        NNReal.pi * ENNReal.ofReal r ^ 2 * volume (Icc 0 T.period) := by
      refine prod_apply_le (hSc i).measurableSet measurableSet_Icc (fun q hq => ?_) fun x _ => ?_
      · rw [hS] at hq
        exact hq.1.1
      · rw [mul_comm, ← Complex.volume_closedBall (c i s x)]
        refine measure_mono fun z hz => ?_
        rw [hS] at hz
        exact mem_closedBall_iff_norm.2 hz.2
    calc frameVolume e (Prod.mk s ⁻¹' A) ≤ frameVolume e (⋃ i, T '' S i) := by
          refine measure_mono fun z hz => ?_
          obtain ⟨-, -, p, hp, hpd, hpz, i, hi⟩ := h _ hz
          rw [hS]
          exact mem_iUnion.2 ⟨i, p, ⟨⟨hp, mem_closedBall_zero_iff.2 hpd⟩, hi⟩, hpz⟩
      _ ≤ ∑ i, frameVolume e (T '' S i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin m, C * (NNReal.pi * ENNReal.ofReal r ^ 2 * volume (Icc 0 T.period)) :=
          Finset.sum_le_sum fun i _ => (h1 _ (by rw [hS]; exact inter_subset_left) (hSc i)).trans
            (mul_le_mul_right (h3 i) _)
      _ = D * ENNReal.ofReal r ^ 2 := by
          rw [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.volume_Icc, sub_zero]
          ring
  refine (ENNReal.toReal_mono ?_ h2).trans_eq ?_
  · simp [ENNReal.mul_ne_top, hD']
  · simp [hr]

end SeibergWitten.VortexLine.LinearTube

namespace SeibergWitten.VortexEnd

/-- Where the smooth distance from the sheets is small, one of them is near. -/
theorem exists_norm_sub_le_sheetDistance {m : ℕ} (hm : m ≠ 0) (ρ : ℝ) (a : Fin m → ℂ → ℂ)
    (b z : ℂ) : ∃ i, ‖z - a i b‖ ≤ √m * sheetDistance ρ a b z := by
  have : NeZero m := ⟨hm⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (sheetWeight ρ a b z)
  refine ⟨i, ?_⟩
  have h1 : ∑ j, sheetWeight ρ a b z j ≤ m * sheetWeight ρ a b z i := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => hi j
  have h2 (j : Fin m) : 0 ≤ sheetWeight ρ a b z j := by
    rw [sheetWeight]
    positivity
  obtain h3 | h3 := eq_or_ne (‖z - a i b‖) 0
  · rw [h3, sheetDistance]
    positivity
  have h4 : 0 < ‖z - a i b‖ ^ 2 := by positivity
  have h5 : ‖z - a i b‖ ^ 2 * sheetWeight ρ a b z i ≤ 1 := by
    rw [sheetWeight, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
  have h6 : 0 < ∑ j, sheetWeight ρ a b z j := by
    refine (?_ : 0 < sheetWeight ρ a b z i).trans_le
      (Finset.single_le_sum (fun j _ => h2 j) (Finset.mem_univ i))
    rw [sheetWeight]
    positivity
  rw [sheetDistance, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 h6)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt h6.le]
  calc ‖z - a i b‖ ^ 2 * ∑ j, sheetWeight ρ a b z j
      ≤ ‖z - a i b‖ ^ 2 * (m * sheetWeight ρ a b z i) := by gcongr
    _ = m * (‖z - a i b‖ ^ 2 * sheetWeight ρ a b z i) := by ring
    _ ≤ m := mul_le_of_le_one_right (by positivity) h5

section Piece

variable {v n : ℝ → Y → Fin 3 → ℝ} {K ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ} {Ω : Set (ℝ × Y)}

omit [T2Space Y] [CompactSpace Y] in
/-- Cut-off functions in a tube where the field is near a field `P exp g`. -/
private theorem IsNearTubeField.isSlowPiece {T : LinearTube e} {κ ν δ M : ℝ} {R : Set (ℝ × ℝ × ℂ)}
    {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ} (hu0 : ∀ x, u x ≠ 0)
    (h : IsNearTubeField he u T κ ν ρ δ M R P g A φ) (hδ : δ ≤ K)
    (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
    (hχΩ : tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω)
    (hχK : ∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K)
    (hk : ∀ k, |k| ≤ M → (∀ b, exp (k * T.period * I) = exp ((P b).natDegree * ν * T.period * I)) →
      ∃ (m : ℝ → Y → Fin 3 → ℝ) (A' φ' : ℝ → Y → ℍ[ℝ]) (w : ℝ → Y → ℝ),
        IsSlowRegion he u v m Ω K ρ A' φ' w ∧ (∀ t s, 1 ≤ s → (volume.prod (frameVolume e)).real
          {p | p ∈ Ω ∧ p.1 ∈ Icc t (t + 1) ∧ ρ * |w p.1 p.2| ≤ s} ≤ K * (s / ρ) ^ 2) ∧
        ∀ t y, (t, y) ∈ Ω → ∃ p, T p = y ∧ (t, p) ∈ R ∧
          A' t (T p) = tubeForm ν k ρ g t p ∧ φ' t (T p) = tubeSpinor κ ν k ρ P g t p ∧
            ‖n t (T p) - m t (T p)‖ ≤ K * (|w t (T p)| + ρ⁻¹)) :
    IsSlowPiece he u v n K ρ A φ χ ∧ ((∀ t y, |χ t y| ≤ 1) → IsThinPiece he u K ρ A φ χ) := by
  obtain ⟨k, θ, hkM, hkP, hθ, -, h1⟩ := h
  obtain ⟨m, A', φ', w, h2, h3, h4⟩ := hk k hkM hkP
  have h5 (t : ℝ) (y : Y) (hy : (t, y) ∈ Ω) :
      ‖A t y - 2 * pathGradient e (fun t y => -θ t y) t y - A' t y‖ ≤ K ∧
        ‖spinorSMul (direction he u y) (exp ((-θ t y : ℝ) * I)) (φ t y) - φ' t y‖ ≤ K ∧
        ‖n t y - m t y‖ ≤ K * (|w t y| + ρ⁻¹) := by
    obtain ⟨p, rfl, hp, h5, h6, h7⟩ := h4 t y hy
    obtain ⟨h8, h9⟩ := h1 t p hp
    refine ⟨?_, ?_, h7⟩
    · rw [pathGradient_neg hθ, h5, mul_neg, sub_neg_eq_add, ← sub_sub_eq_add_sub]
      exact h8.trans hδ
    · have h10 : spinorSMul (direction he u (T p)) (exp ((-θ t (T p) : ℝ) * I)) (φ t (T p)) -
          φ' t (T p) = spinorSMul (direction he u (T p)) (exp ((-θ t (T p) : ℝ) * I))
            (φ t (T p) - spinorSMul (direction he u (T p)) (exp (θ t (T p) * I))
              (tubeSpinor κ ν k ρ P g t p)) := by
        have h10 (x y : ℍ[ℝ]) (c : ℂ) : spinorSMul (direction he u (T p)) c (x - y) =
            spinorSMul (direction he u (T p)) c x - spinorSMul (direction he u (T p)) c y := by
          simp only [spinorSMul, sub_mul]
        rw [h10, spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _)), ← exp_add, h6]
        simp [spinorSMul]
      rw [h10, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 _))
        (norm_exp_ofReal_mul_I _)]
      exact h9.trans hδ
  refine ⟨⟨fun t y => -θ t y, w, Ω, m, A', φ', hχ, hθ.neg, hχΩ, hχK, h2, h5⟩, fun hχ1 =>
    ⟨fun t y => -θ t y, w, Ω, A', φ', hχ, hθ.neg, h2.contMDiff_weight, h2.contMDiff_form,
      h2.contMDiff_spinor, hχΩ, fun t y j => ⟨hχ1 t y, hχK t y j⟩, h2.isMassiveWeight, h3,
      fun t y hy => ?_⟩⟩
  obtain ⟨h6, h7, -⟩ := h5 t y hy
  obtain ⟨h8, h9⟩ := h2.isSlowAlong.norm_le t y hy
  exact ⟨h8, h9, h6, h7⟩

end Piece

variable {v : ℝ → Y → Fin 3 → ℝ} {b₀ : Y → Fin 3 → ℝ} {κ : ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v 0)) (hv1 : ∀ y, v 0 y ⬝ᵥ v 0 y = 1) (hκ : 0 < κ)

include hu hu0

section Tube

variable {T : LinearTube e} {ν : ℝ} (hT : ∀ t, T.IsAdapted he u (v t) b₀)
  (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hT

omit [T2Space Y] in
/-- In a tube the field does not depend on time. -/
private theorem isSlowRegion_of_tube {n : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {K ρ : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {w : ℝ → Y → ℝ} (h : IsSlowRegion he u (fun _ => v 0) n Ω K ρ A φ w)
    (hΩ : ∀ p ∈ Ω, p.2 ∈ T.image T.radius) : IsSlowRegion he u v n Ω K ρ A φ w := by
  refine h.congr_field hu hu0 fun t y hp => ?_
  filter_upwards [((T.isOpen_image he le_rfl).preimage continuous_snd).mem_nhds (hΩ _ hp)]
  rintro ⟨s, -⟩ ⟨p, hp, rfl⟩
  exact ((hT s).field_eq p hp).trans ((hT 0).field_eq p hp).symm

include hv hv1 hκ hν

/-- **Pieces at an end with many sheets.** -/
theorem IsSheets.exists_isSlowPiece {ς S₀ : ℝ} (hς : ς = 1 ∨ ς = -1) {m : ℕ} (hm : m ≠ 0)
    {a : Fin m → ℂ → ℂ} (ha : IsSheets T.period (ς * ν * T.period) S₀ a) : ∃ ε S₁ : ℝ, 0 < ε ∧
      ∀ M : ℝ, ∃ K₀ ρ₀ : ℝ, ∀ {ρ S K : ℝ} {g : ℂ → ℂ → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ}
        {n : ℝ → Y → Fin 3 → ℝ}, ρ₀ ≤ ρ → 0 < ρ → S₁ ≤ S → K₀ ≤ K → 1 ≤ K →
        IsNearPotential κ ρ T.period (ς * ν * T.period) S ε (sheetPolynomial ρ a) g →
        IsEndVortex κ ρ S (sheetPolynomial ρ a) g →
        IsNearTubeField he u T κ ν ρ 1 M {q | S < ς * q.1 ∧ ‖q.2.2‖ < 2 / 3 * T.radius}
          (fun b => sheetPolynomial ρ a (ς * b)) (fun b => g (ς * b)) A φ →
        (∀ s p, S + 1 < ς * s → ‖p.2‖ < 3 / 5 * T.radius →
          ‖n s (T p) - tubePlane ρ (fun i b => a i (ς * b)) ν s p‖ ≤ K * ρ⁻¹) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) →
        tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆
          {q | S + 1 < ς * q.1 ∧ q.2 ∈ T.image (3 / 5 * T.radius)} →
        (∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K) →
          IsSlowPiece he u v n K ρ A φ χ ∧
            ((∀ t y, |χ t y| ≤ 1) → IsThinPiece he u K ρ A φ χ) := by
  have hr := T.radius_pos
  obtain ⟨ε, S₁, hε, hS₁, h1⟩ :=
    ha.exists_isSlowRegion (he := he) hu hu0 hv hv1 hκ (hT 0) hν hς
  obtain ⟨C, hC⟩ := T.exists_measureReal_le he (by linarith : 3 / 5 * T.radius < T.radius) m
  refine ⟨ε, S₁, hε, fun M => ?_⟩
  obtain ⟨K₀, ρ₀, h1⟩ := h1 M
  refine ⟨max K₀ (C * m), ρ₀, fun {ρ S K g A φ χ n} hρ hρ0 hS hK hK1 hg hg' hA hn hχ hχΩ hχK => ?_⟩
  refine hA.isSlowPiece hu0 hK1 hχ hχΩ hχK fun k hk hk' => ?_
  obtain ⟨m', A', φ', w, h2, h3⟩ := h1 ρ k S (3 / 5 * T.radius) g hρ hk hS (by linarith)
    (by simpa only [(monic_sheetPolynomial ρ a _).2] using hk' 0) hg hg'
  have hsub : T.image (3 / 5 * T.radius) ⊆ T.image T.radius :=
    image_mono fun p (hp : ‖p.2‖ < 3 / 5 * T.radius) => hp.trans (by linarith)
  have hO : IsOpen {q : ℝ × Y | S + 1 < ς * q.1 ∧ q.2 ∈ T.image (3 / 5 * T.radius)} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      ((T.isOpen_image he (by linarith)).preimage continuous_snd)
  refine ⟨m', A', φ', w, (isSlowRegion_of_tube hu hu0 hT h2 fun q hq => hsub hq.2).mono subset_rfl
    ((le_max_left _ _).trans hK) hρ0.le, fun t s hs => ?_, ?_⟩
  · have h4 := hC t (√m * (s / ρ)) {p | (S + 1 < ς * p.1 ∧ p.2 ∈ T.image (3 / 5 * T.radius)) ∧
      p.1 ∈ Icc t (t + 1) ∧ ρ * |w p.1 p.2| ≤ s} (fun i s τ => exp (ν * τ * I) * a i (ς * ⟨s, τ⟩))
      (by positivity) (hO.measurableSet.inter ((measurable_fst measurableSet_Icc).inter
        (measurableSet_le (h2.contMDiff_weight.continuous.abs.measurable.const_mul _)
          measurable_const))) ?_
    · refine h4.trans ?_
      rw [mul_pow, Real.sq_sqrt m.cast_nonneg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK) (sq_nonneg _)
    rintro ⟨x, _⟩ ⟨⟨hx, p, hp, rfl⟩, hxt, hxw⟩
    have hp : ‖p.2‖ < 3 / 5 * T.radius := hp
    refine ⟨hxt, fun i => ?_, ?_⟩
    · have hx' : S + 1 < ς * x := hx
      have h5 : Continuous fun τ : ℝ => a i (ς * ⟨x, τ⟩) := by
        refine (ha.differentiableOn i).continuousOn.comp_continuous ?_ fun τ => ?_
        · simp only [Complex.mk_eq_add_mul_I]
          fun_prop
        · rw [Set.mem_ofPred_eq, re_ofReal_mul]
          linarith
      exact (by fun_prop : Continuous fun τ : ℝ => exp (ν * τ * I)).mul h5
    · obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc T.period_pos p.1 0
      obtain ⟨p', hp'⟩ : ∃ p' : ℝ × ℂ, p' = (p.1 + k • T.period, p.2) := ⟨_, rfl⟩
      have hpp : T p' = T p := (T.eq_iff _ _ (by rw [hp']; linarith) (by linarith)).2
        ⟨by rw [hp'], -k, by simp [hp']⟩
      have hp2 : ‖p'.2‖ < 3 / 5 * T.radius := by rwa [hp']
      obtain ⟨i, hi⟩ := exists_norm_sub_le_sheetDistance hm ρ a (endPoint ν ς x p').1
        (endPoint ν ς x p').2
      rw [← (h3 x p' hx hp2).2.2.2, hpp] at hi
      refine ⟨p', ?_, hp2.le, hpp, i, ?_⟩
      · rw [hp']
        exact Ioc_subset_Icc_self (by simpa using hk)
      · have h5 : p'.2 - exp (ν * p'.1 * I) * a i (ς * ⟨x, p'.1⟩) = exp (ν * p'.1 * I) *
            ((endPoint ν ς x p').2 - a i (endPoint ν ς x p').1) := by
          rw [mul_sub, endPoint, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
        rw [h5, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
        refine hi.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [le_div_iff₀' hρ0]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) hρ0.le).trans hxw
  · rintro s _ ⟨hs, p, hp, rfl⟩
    obtain ⟨h4, h5, h6, -⟩ := h3 s p hs hp
    have hp' : ‖p.2‖ < 3 / 5 * T.radius := hp
    refine ⟨p, rfl, ⟨by linarith, by linarith⟩, h4, h5, ?_⟩
    rw [h6]
    exact (hn s p hs hp).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (zero_le_one.trans hK1))

/-- **Pieces along a multiple cylinder.** -/
theorem exists_isSlowPiece_of_cylinder {m : ℕ} (hm : m ≠ 0) (M : ℝ) : ∃ K₀ ρ₀ : ℝ,
    ∀ {ρ r S S' K : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {χ : ℝ → Y → ℝ} {n : ℝ → Y → Fin 3 → ℝ}, ρ₀ ≤ ρ →
      0 < ρ → 0 < r → 4 * r < T.radius → S ≤ S' → K₀ ≤ K → 1 ≤ K →
      IsNearTubeField he u T κ ν ρ 1 M {q | |q.1| < S' ∧ ‖q.2.2‖ < 2 * r} (fun _ => X ^ m)
        (fun _ => potential κ (X ^ m)) A φ →
      (∀ s p, |s| < S → ‖p.2‖ < 9 / 5 * r → ‖n s (T p) - ![-1, 0, 0]‖ ≤ K * (‖p.2‖ + ρ⁻¹)) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) →
      tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ {q | |q.1| < S ∧ q.2 ∈ T.image (9 / 5 * r)} →
      (∀ t y j, |pathDeriv e χ t y (unit j)| ≤ K) →
        IsSlowPiece he u v n (K ^ 3) ρ A φ χ ∧
          ((∀ t y, |χ t y| ≤ 1) → IsThinPiece he u (K ^ 3) ρ A φ χ) := by
  have hR := T.radius_pos
  obtain ⟨K₀, ρ₀, h1⟩ :=
    exists_isSlowRegion_of_cylinder (he := he) hu hu0 hv hv1 hκ (hT 0) hν hm M
  obtain ⟨C, hC⟩ := T.exists_measureReal_le he (by linarith : T.radius / 2 < T.radius) 1
  refine ⟨max K₀ C, ρ₀, fun {ρ r S S' K A φ χ n} hρ hρ0 hr hrT hS hK hK1 hA hn hχ hχΩ hχK => ?_⟩
  obtain ⟨hK2, hK3⟩ := max_le_iff.1 hK
  have hK4 : K ≤ K ^ 3 := le_self_pow₀ hK1 three_ne_zero
  refine hA.isSlowPiece hu0 (hK1.trans hK4) hχ hχΩ (fun t y j => (hχK t y j).trans hK4)
    fun k hk hk' => ?_
  obtain ⟨m', A', φ', w, h2, h3⟩ := h1 ρ k (9 / 5 * r) hρ hk (by linarith)
    (by simpa using hk' 0)
  have hsub : T.image (9 / 5 * r) ⊆ T.image T.radius :=
    image_mono fun p (hp : ‖p.2‖ < 9 / 5 * r) => hp.trans (by linarith)
  have hw (s : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < 9 / 5 * r) : ‖p.2‖ ≤ K * |w s (T p)| :=
    (h3 s p hp).2.2.2.trans (mul_le_mul_of_nonneg_right hK2 (abs_nonneg _))
  refine ⟨m', A', φ', w, (isSlowRegion_of_tube hu hu0 hT h2 fun q hq => hsub hq).mono
    (fun q hq => hq.2) (hK2.trans hK4) hρ0.le, fun t s hs => ?_, ?_⟩
  · have hO : IsOpen {q : ℝ × Y | |q.1| < S ∧ q.2 ∈ T.image (9 / 5 * r)} :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        ((T.isOpen_image he (by linarith)).preimage continuous_snd)
    refine (hC t (K * (s / ρ)) _ (fun _ _ _ => 0) (by positivity)
      (hO.measurableSet.inter ((measurable_fst measurableSet_Icc).inter
        (measurableSet_le (h2.contMDiff_weight.continuous.abs.measurable.const_mul _)
          measurable_const))) ?_).trans ?_
    · rintro ⟨x, _⟩ ⟨⟨-, p, hp, rfl⟩, hxt, hxw⟩
      have hp : ‖p.2‖ < 9 / 5 * r := hp
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc T.period_pos p.1 0
      refine ⟨hxt, fun _ => continuous_const, (p.1 + k • T.period, p.2),
        Ioc_subset_Icc_self (by simpa using hk), by linarith, ?_, 0, ?_⟩
      · exact (T.eq_iff _ _ (by linarith) (by linarith)).2 ⟨rfl, -k, by simp⟩
      · rw [sub_zero]
        refine (hw x p hp).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [le_div_iff₀' hρ0]
        exact hxw
    · rw [mul_pow, ← mul_assoc, pow_succ' K 2]
      gcongr
  · rintro s _ ⟨hs, p, hp, rfl⟩
    obtain ⟨h4, h5, h6, -⟩ := h3 s p hp
    have hp' : ‖p.2‖ < 9 / 5 * r := hp
    refine ⟨p, rfl, ⟨hs.trans_le hS, by linarith⟩, h4, h5, ?_⟩
    rw [h6]
    have h9 : ρ⁻¹ ≤ K * ρ⁻¹ := le_mul_of_one_le_left (by positivity) hK1
    refine (hn s p hs hp).trans ?_
    calc K * (‖p.2‖ + ρ⁻¹) ≤ K * (K * |w s (T p)| + K * ρ⁻¹) := by gcongr; exact hw s p hp
      _ = K ^ 2 * (|w s (T p)| + ρ⁻¹) := by ring
      _ ≤ K ^ 3 * (|w s (T p)| + ρ⁻¹) := by gcongr; simp

end Tube

omit hu hu0 in
/-- **Pieces in the tubes**: approximate solutions change slowly along planes, and the spinor is
small on thin sets only. -/
theorem exists_isSlowPiece_of_isTubeStart
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : HasBoundedDerivs e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hκ : 0 < κ) {ι : Type*}
    [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {S₀ : ℝ}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀) (hk : ∀ i, 1 < k i → 1 < m i)
    (hν : ∀ i, 1 < m i ∨ 1 < m' i → ∀ t, (T i).rotation t = ν i ∧ (T i).shear t = 0)
    (ha : ∀ i, 1 < m i → IsSheets (T i).period (-ν i * (T i).period) S₀ (a i))
    (ha' : ∀ i, 1 < m' i → IsSheets (T i).period (ν i * (T i).period) S₀ (a' i)) :
    ∃ S₁ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, ∃ K ρ₀ : ℝ, ∀ {ρ S l r : ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
      {n : ℝ → Y → Fin 3 → ℝ} {ξ : ℝ → Y → ℝ} (i : ι), ρ₀ ≤ ρ → S₁ ≤ S → 2 ≤ l → 0 < r →
      4 * r < (T i).radius → IsTubeStart he u T k m m' ν κ ρ S l r 1 ε M a a' A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => ξ p.1 p.2) →
      (∀ t y j, |ξ t y| ≤ 1 ∧ |VortexSurface.pathDeriv e ξ t y (unit j)| ≤ M) →
      (1 < k i ∧ tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆
          {q | |q.1| < S + 2 ∧ q.2 ∈ (T i).image (9 / 5 * r)} ∧
          ∀ s p, |s| < S + 2 → ‖p.2‖ < 9 / 5 * r →
            ‖n s (T i p) - ![-1, 0, 0]‖ ≤ M * (‖p.2‖ + ρ⁻¹)) ∨
        (1 < m i ∧ tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆
          {q | q.1 < -(S + 1) ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} ∧
          ∀ s p, S + 1 < -s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a i j ((-1 : ℝ) * b)) (ν i) s p‖ ≤ M * ρ⁻¹) ∨
        (1 < m' i ∧ tsupport (fun p : ℝ × Y => ξ p.1 p.2) ⊆
          {q | S + 1 < q.1 ∧ q.2 ∈ (T i).image (3 / 5 * (T i).radius)} ∧
          ∀ s p, S + 1 < s → ‖p.2‖ < 3 / 5 * (T i).radius →
            ‖n s (T i p) - tubePlane ρ (fun j b => a' i j ((1 : ℝ) * b)) (ν i) s p‖ ≤ M * ρ⁻¹) →
        IsSlowPiece he u v n K ρ A φ ξ ∧ IsThinPiece he u K ρ A φ ξ := by
  have hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (v 0) :=
    hv.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hL (i : ι) (hi : 1 < m i) := IsSheets.exists_isSlowPiece (he := he) hu hu0 hv' (hv1 0) hκ
    (hT i) (hν i (.inl hi)) (ς := -1) (.inr rfl) (by lia : m i ≠ 0) (by simpa using ha i hi)
  have hR (i : ι) (hi : 1 < m' i) := IsSheets.exists_isSlowPiece (he := he) hu hu0 hv' (hv1 0) hκ
    (hT i) (hν i (.inr hi)) (ς := 1) (.inl rfl) (by lia : m' i ≠ 0) (by simpa using ha' i hi)
  have hC (i : ι) (hi : 1 < k i) := exists_isSlowPiece_of_cylinder (he := he) hu hu0 hv' (hv1 0) hκ
    (hT i) (hν i (.inl (hk i hi))) (by lia : k i ≠ 0)
  choose εL SL hεL hL using hL
  choose εR SR hεR hR using hR
  obtain ⟨⟨ε₁, hε₁⟩, h2⟩ := Finite.exists_ge fun i : {i // 1 < m i} =>
    (⟨εL i.1 i.2, hεL i.1 i.2⟩ : Set.Ioi (0 : ℝ))
  obtain ⟨⟨ε₂, hε₂⟩, h3⟩ := Finite.exists_ge fun i : {i // 1 < m' i} =>
    (⟨εR i.1 i.2, hεR i.1 i.2⟩ : Set.Ioi (0 : ℝ))
  obtain ⟨S₃, h4⟩ := Finite.exists_le fun i : {i // 1 < m i} => SL i.1 i.2
  obtain ⟨S₄, h5⟩ := Finite.exists_le fun i : {i // 1 < m' i} => SR i.1 i.2
  refine ⟨max S₃ S₄, min ε₁ ε₂, lt_min hε₁ hε₂, fun M => ?_⟩
  have hL' (i : ι) (hi : 1 < m i) := hL i hi M
  have hR' (i : ι) (hi : 1 < m' i) := hR i hi M
  have hC' (i : ι) (hi : 1 < k i) := hC i hi M
  choose KL ρL hL' using hL'
  choose KR ρR hR' using hR'
  choose KC ρC hC' using hC'
  obtain ⟨K₅, hK₅⟩ := Finite.exists_le fun i : {i // 1 < m i} => KL i.1 i.2
  obtain ⟨K₆, hK₆⟩ := Finite.exists_le fun i : {i // 1 < m' i} => KR i.1 i.2
  obtain ⟨K₇, hK₇⟩ := Finite.exists_le fun i : {i // 1 < k i} => KC i.1 i.2
  obtain ⟨ρ₅, hρ₅⟩ := Finite.exists_le fun i : {i // 1 < m i} => ρL i.1 i.2
  obtain ⟨ρ₆, hρ₆⟩ := Finite.exists_le fun i : {i // 1 < m' i} => ρR i.1 i.2
  obtain ⟨ρ₇, hρ₇⟩ := Finite.exists_le fun i : {i // 1 < k i} => ρC i.1 i.2
  obtain ⟨K, hK⟩ := Finset.exists_le ({1, M, K₅, K₆, K₇} : Finset ℝ)
  obtain ⟨ρ₀, hρ₀⟩ := Finset.exists_le ({1, ρ₅, ρ₆, ρ₇} : Finset ℝ)
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hK hρ₀
  obtain ⟨hK1, hKM, hK5, hK6, hK7⟩ := hK
  obtain ⟨hρ1, hρ5, hρ6, hρ7⟩ := hρ₀
  have hKK : K ≤ K ^ 3 := le_self_pow₀ hK1 three_ne_zero
  refine ⟨K ^ 3, ρ₀, fun {ρ S l r A φ n ξ} i hρ hS hl hr hrT h hξ hξM hc => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hS3, hS4⟩ := max_le_iff.1 hS
  have hξK (t : ℝ) (y : Y) (j : Fin 4) : |VortexSurface.pathDeriv e ξ t y (unit j)| ≤ K :=
    (hξM t y j).2.trans hKM
  have hξ1 (t : ℝ) (y : Y) : |ξ t y| ≤ 1 := (hξM t y 0).1
  refine (?_ : IsSlowPiece he u v n (K ^ 3) ρ A φ ξ ∧ ((∀ t y, |ξ t y| ≤ 1) →
    IsThinPiece he u (K ^ 3) ρ A φ ξ)).imp_right fun h => h hξ1
  obtain ⟨hi, hξi, hn⟩ | ⟨hi, hξi, hn⟩ | ⟨hi, hξi, hn⟩ := hc
  · exact hC' i hi ((hρ₇ ⟨i, hi⟩).trans (hρ7.trans hρ)) hρ0 hr hrT (by linarith : S + 2 ≤ S + l)
      ((hK₇ ⟨i, hi⟩).trans hK7) hK1 (h.isNearTubeField_core i hi) (fun s p hs hp =>
        (hn s p hs hp).trans (mul_le_mul_of_nonneg_right hKM (by positivity))) hξ hξi hξK
  · obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_left i hi
    have h6 : {q : ℝ × ℝ × ℂ | S < -1 * q.1 ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} =
        {q | q.1 < -S ∧ ‖q.2.2‖ < 2 / 3 * (T i).radius} :=
      Set.ext fun q => and_congr_left' ⟨fun h => by linarith, fun h => by linarith⟩
    refine hL' i hi (g := g) ((hρ₅ ⟨i, hi⟩).trans (hρ5.trans hρ)) hρ0 ((h4 ⟨i, hi⟩).trans hS3)
      ((hK₅ ⟨i, hi⟩).trans (hK5.trans hKK)) (hK1.trans hKK) ?_ hg2 ?_ (fun s p hs hp =>
        (hn s p (by linarith) hp).trans (mul_le_mul_of_nonneg_right (hKM.trans hKK)
          (by positivity))) hξ (fun q hq => ?_) fun t y j => (hξK t y j).trans hKK
    · simpa using hg1.mono ((min_le_left _ _).trans (h2 ⟨i, hi⟩))
    · rw [h6]
      simpa using hg3
    · obtain ⟨h7, h8⟩ := hξi hq
      exact ⟨by linarith, h8⟩
  · obtain ⟨g, hg1, hg2, hg3⟩ := h.exists_right i hi
    refine hR' i hi (g := g) ((hρ₆ ⟨i, hi⟩).trans (hρ6.trans hρ)) hρ0 ((h5 ⟨i, hi⟩).trans hS4)
      ((hK₆ ⟨i, hi⟩).trans (hK6.trans hKK)) (hK1.trans hKK) ?_ hg2 ?_ (fun s p hs hp =>
        (hn s p (by linarith) hp).trans (mul_le_mul_of_nonneg_right (hKM.trans hKK)
          (by positivity))) hξ (fun q hq => ?_) fun t y j => (hξK t y j).trans hKK
    · simpa using hg1.mono ((min_le_right _ _).trans (h3 ⟨i, hi⟩))
    · simpa using hg3
    · obtain ⟨h7, h8⟩ := hξi hq
      exact ⟨by linarith, h8⟩

end SeibergWitten.VortexEnd
