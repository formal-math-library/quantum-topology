/-
Exact solutions near curves with the functions on their strips in other frames.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedWide

/-!
# Exact solutions near turned curves

The functions on the wide strip of a curve may be written in other frames. The exact solutions near
the curve stay the same. The equation on the strip is still invertible, with another bound.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.exists_clock_turned`: the equation on the strip.
* `SeibergWitten.VortexSurface.WideCurve.exists_norm_turned_le`: the potential.
* `SeibergWitten.VortexSurface.WideCurve.IsStartClass.turned`: approximate solutions.
* `SeibergWitten.VortexSurface.WideCurve.HasEndBound.turned`: the ends of the strip.
* `SeibergWitten.VortexSurface.WideCurve.HasLine.turned`: **exact solutions** near a turned curve.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open scoped BoundedContinuousFunction ContDiff Quaternion
open private turn turn_eq_zero support_turn_subset integral_turn continuous_turn from
  Canon.Lemmas.SeibergWitten.VortexSurface.TurnedWide

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- Turned operators with clocks. -/
private theorem exists_clock_of_isTurn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {R : PathOperator H} {k c : H →L[ℝ] H} (h : IsTurn R (.const ℝ k) (.const ℝ c))
    (hk : ∀ x, ‖k x‖ = ‖x‖) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (b b' : ℝ →ᵇ H →L[ℝ] H),
      (∀ t, k ∘L b' t = c + b t ∘L k) → ∀ (A : ℝ) (n : ℕ) (w : SquarePaths H →L[ℝ] Fin n → ℝ),
        ‖w‖ ≤ A → (clockOperator R b w).IsInvertible → (∀ x, ‖x‖ ≤ A * ‖clockOperator R b w x‖) →
          ∃ w' : SquarePaths H →L[ℝ] Fin n → ℝ, ‖w'‖ ≤ C * A ∧
            let T := clockOperator R b' w'
            T.IsInvertible ∧ ∀ x, ‖x‖ ≤ C * A * ‖T x‖ := by
  obtain ⟨U, hU⟩ := h.isInvertible_turnUnknowns
  obtain ⟨K, hK⟩ := h.isInvertible_compLpL
  have h1 (x : SquarePaths H) : ‖K x‖ = ‖x‖ := by
    have h2 : K x = k.compLpL 2 volume x := DFunLike.congr_fun hK x
    have h3 : ∀ᵐ t, ‖K x t‖ = ‖x t‖ := by
      rw [h2]
      filter_upwards [k.coeFn_compLpL (p := 2) x] with t ht
      rw [ht, hk]
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae h3]
  have hR (x : SquarePaths H) : R (U x) = K (R x) := by
    have h2 := h.apply_turnUnknowns x
    rw [fibreMul_const, ← hU, ← hK] at h2
    exact h2
  refine ⟨max 1 ‖(U.symm : PathOperator H)‖, le_max_left _ _, fun b b' hb A n w hw hi hA => ?_⟩
  have hA0 : 0 ≤ A := (norm_nonneg w).trans hw
  let K' := K.prodCongr (.refl ℝ (Fin n → ℝ))
  let w' : SquarePaths H →L[ℝ] Fin n → ℝ := w ∘L (K : PathOperator H)
  have h2 (x : SquarePaths H) : K' (clockOperator R b' w' x) = clockOperator R b w (U x) := by
    have h3 := DFunLike.congr_fun (h.comp_greenOperator (b := b) (b' := b') hb) x
    rw [← hU] at h3
    have h4 : K (greenOperator R b' x) = greenOperator R b (U x) :=
      (DFunLike.congr_fun hK _).trans ((fibreMul_const _ _).symm.trans h3)
    exact Prod.ext h4 (congrArg w (hR x).symm)
  have h3 (x : SquarePaths H) : ‖clockOperator R b' w' x‖ = ‖clockOperator R b w (U x)‖ := by
    rw [← h2]
    exact congrArg (max · _) (h1 _).symm
  refine ⟨w', ?_, ?_, fun x => ?_⟩
  · refine (w'.opNorm_le_bound hA0 fun x => ?_).trans (le_mul_of_one_le_left hA0 (le_max_left _ _))
    exact (w.le_of_opNorm_le hw _).trans_eq (congrArg (A * ·) (h1 x))
  · have h4 : (K' : _ →L[ℝ] _) ∘L clockOperator R b' w' =
        clockOperator R b w ∘L (U : PathOperator H) := ContinuousLinearMap.ext h2
    rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := K'), h4]
    exact ContinuousLinearMap.isInvertible_comp_equiv.2 hi
  · have h4 := (U.symm : PathOperator H).le_of_opNorm_le (le_max_right 1 _) (U x)
    have h5 : (U.symm : PathOperator H) (U x) = x := U.symm_apply_apply x
    rw [h5] at h4
    rw [h3, mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left (hA _) (zero_le_one.trans (le_max_left _ _)))

variable {Y : Type*} {g : ℕ} {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- The terms on the pages in other frames. -/
private theorem comp_pageStripTerm_turned (hl : IsUnitaryFrame l) (X : WideCurve Y g)
    {k c : IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1} (hk : IsFrameTurn l k c) (t : ℝ) :
    k ∘L pageStripTerm 0 1 (X.turned l).S t = c + pageStripTerm 0 1 X.S t ∘L k := by
  have h1 : sliceTerm 0 1 (wallField (0 : Fin g → ℝ × ℝ →ᵇ ℝ) 0) = 0 := by
    refine BoundedContinuousFunction.ext fun t => ?_
    have h2 : timeSlice (wallField (0 : Fin g → ℝ × ℝ →ᵇ ℝ) 0) t = 0 := by
      ext s b j
      rw [timeSlice_apply, wallField_apply, wallMap_apply]
      simp
    exact (congrArg (fibreMul (volume.restrict (Icc (0 : ℝ) 1)) 2) h2).trans (map_zero _)
  have h3 := hl.comp_stripTerm (m := 0) (c := 0) (WideCurve.isFramePotential_turned hl X)
    (fun _ _ _ _ => ⟨rfl, rfl⟩) one_pos hk t
  rwa [h1, zero_add, zero_add] at h3

/-- **The equation on the strip** in other frames is invertible, too, perhaps with a clock. -/
theorem WideCurve.exists_clock_turned (hl : IsUnitaryFrame l) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : WideCurve Y g) (A A' : ℝ), C * A ≤ A' →
      (∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ A ∧
        let T := clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 X.S) w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A * ‖T x‖) →
      ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ A' ∧
        let S := pageStripTerm 0 1 (X.turned l).S
        let T := clockOperator (timeGreen (intervalInverse 0 1)) S w
        T.IsInvertible ∧ ∀ x, ‖x‖ ≤ A' * ‖T x‖ := by
  obtain ⟨k, c, hk⟩ := hl.exists_isFrameTurn one_pos
  have hR : IsTurn (timeGreen (intervalInverse 0 1)) (.const ℝ k) (.const ℝ c) := by
    have h1 := hl.isTurn one_pos hk one_pos
    have h2 (f : SquarePaths (IntervalFunctions g 0 1)) : dilatedPath one_pos f = f := by
      refine Lp.ext ?_
      filter_upwards [coeFn_dilatedPath one_pos f] with t ht
      rw [ht, Real.sqrt_one, inv_one, one_smul, div_one]
    have h3 : dilatedOperator one_pos (timeGreen (intervalInverse 0 1)) =
        (timeGreen (intervalInverse 0 1) : PathOperator (IntervalFunctions g 0 1)) := by
      refine ContinuousLinearMap.ext fun f => (h2 _).trans
        (congrArg (timeGreen (intervalInverse 0 1)) ?_)
      exact (dilatedPath one_pos).symm_apply_eq.2 (h2 f).symm
    rwa [h3] at h1
  obtain ⟨C, hC, h⟩ := exists_clock_of_isTurn hR (hl.norm_map hk.isFrameMul)
  refine ⟨C, hC, fun X A A' hA' ⟨n, hn, w, hw, hi, hA⟩ => ?_⟩
  obtain ⟨w', h1, h2, h3⟩ := h _ _ (comp_pageStripTerm_turned hl X hk) A n w hw hi hA
  exact ⟨n, hn, w', h1.trans hA', h2, fun x =>
    (h3 x).trans (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))⟩

/-- The potential in other frames is bounded. -/
theorem WideCurve.exists_norm_turned_le (hl : IsUnitaryFrame l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : WideCurve Y g, ‖(X.turned l).S‖ ≤ ‖X.S‖ + C := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ s, ‖onHermitian (deriv l s)‖ ≤ C := by
    have hd : deriv (fun s => l s - 1) = deriv l := funext fun s => deriv_sub_const 1
    exact (onHermitian.continuous.comp
      (hl.contDiff.continuous_deriv (by simp))).bounded_above_of_compact_support
        ((hd ▸ hl.hasCompactSupport.deriv).comp_left (map_zero onHermitian))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hn (s : ℝ) (v : EuclideanSpace ℂ (Fin g)) : ‖onHermitian (l s) v‖ = ‖v‖ :=
    (hl.norm_eq s _).trans (congrArg norm ((hermitian g).apply_symm_apply v))
  refine ⟨C, hC0, fun X => (BoundedContinuousFunction.norm_le (by positivity)).2 fun p =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_⟩
  have h1 := DFunLike.congr_fun (isFramePotential_turned hl X p.1 p.2) v
  rw [← hn p.1, add_mul]
  refine (congrArg norm h1).trans_le ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · exact ((X.S p).le_of_opNorm_le (X.S.norm_coe_le_norm p) _).trans_eq (congrArg _ (hn p.1 v))
  · change ‖I • onHermitian (deriv l p.1) v‖ ≤ C * ‖v‖
    rw [norm_smul, norm_I, one_mul]
    exact (onHermitian (deriv l p.1)).le_of_opNorm_le (hC p.1) v

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {m n : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {f : ℂ → ℝ} {θ : ℝ → Y → ℝ}
  {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
  {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}

/-- Inverse frames are unitary. -/
private theorem isUnitaryFrame_inverse (hl : IsUnitaryFrame l) :
    IsUnitaryFrame fun s => Ring.inverse (l s) where
  __ := hl.inverse
  eq_one hs := by rw [hl.eq_one hs, Ring.inverse_one]
  norm_eq s v := by
    rw [← hl.norm_eq s]
    exact congrArg (fun v => ‖hermitian g v‖)
      (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hl.isUnit s)) v)

/-- Parts of the curve where conormal fields are functions on the strip. -/
private theorem WideCurve.IsInner.turned {K : ℝ} {E : Fin g → Set ℂ} (h : X.IsInner he u K E θ)
    (hl : IsUnitaryFrame l) (hE : ∀ i j, ∀ z ∈ E i, z.re ∈ Icc (0 : ℝ) 1 → z ∈ E j) :
    (X.turned l).IsInner he u K E θ where
  __ := h
  apply_eq_zero {t y} h0 h1 b hb := by
    refine h.apply_eq_zero h0 h1 fun j hj h2 => ?_
    by_cases h3 : (X.π (t, y)).re ∈ Icc (0 : ℝ) 1
    · refine hj (congrArg (· j) (turn_eq_zero (l := l) (a := fun _ => b) (z := X.π (t, y))
        (PiLp.ext fun i => ?_)))
      by_contra h4
      exact hb i h4 (hE j i _ h2 h3)
    · rw [hl.eq_one h3, onHermitian_one] at hj
      exact hb j hj h2
  exists_function {x} hx hc h0 := by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := h.exists_function hx hc h0
    have hl' := isUnitaryFrame_inverse hl
    refine ⟨turn (fun s => Ring.inverse (l s)) c, continuous_turn hl' h1,
      h2.mono support_turn_subset, fun t y hσ => ?_, fun j z hj => ?_, ?_⟩
    · refine (congrArg (X.L' (t, y)) ?_).trans (h3 t y hσ)
      have h6 := DFunLike.congr_fun (onHermitian_mul (l (X.π (t, y)).re)
        (Ring.inverse (l (X.π (t, y)).re))) (c (X.π (t, y)))
      rw [Ring.mul_inverse_cancel _ (hl.isUnit _), onHermitian_one] at h6
      exact h6.symm
    · by_cases h6 : z.re ∈ Icc (0 : ℝ) 1
      · by_contra h7
        refine hj (congrArg (· j) (turn_eq_zero (PiLp.ext fun i => ?_)))
        by_contra h8
        exact h7 (hE i j z (h4 i z h8) h6)
      · refine h4 j z fun h7 => hj ?_
        change onHermitian (Ring.inverse (l z.re)) (c z) j = 0
        rw [hl'.eq_one h6, onHermitian_one]
        exact h7
    · rwa [integral_turn hl']

variable {κ K r : ℝ} {p q q' : Fin g → Bool → ℝ}
  {Start : ℝ → ℝ → (ℝ → Y → ℍ[ℝ]) → (ℝ → Y → ℍ[ℝ]) → Prop}

/-- **The approximate solutions** near a turned curve. -/
theorem WideCurve.IsStartClass.turned {Z₀ : Set (ℝ × Y)}
    (h : X.IsStartClass he u κ f K r q q' Z₀ G Start) (hl : IsUnitaryFrame l)
    (hq : ∀ j, Icc (0 : ℝ) 1 ⊆ Ioo (q j false) (q j true)) :
    (X.turned l).IsStartClass he u κ f K r q q' Z₀ G Start where
  __ := h
  isNear hS := ⟨(h.isNear hS).contMDiff_form, (h.isNear hS).contMDiff_spinor,
    (h.isNear hS).norm_sub_le⟩
  apply_eq_zero {t y} h0 h1 b hb := by
    refine h.apply_eq_zero h0 h1 fun j h2 => ?_
    by_cases h3 : (X.π (t, y)).re ∈ Icc (0 : ℝ) 1
    · refine congrArg (· j) (turn_eq_zero (l := l) (a := fun _ => b) (z := X.π (t, y))
        (PiLp.ext fun i => hb i (.inl (h2.resolve_right fun h4 => h4 (hq j h3)))))
    · rw [hl.eq_one h3, onHermitian_one]
      exact hb j h2

/-- **The ends of the strip** of a turned curve. -/
theorem WideCurve.HasEndBound.turned {C : ℝ} {b : ℝ → Y → ℝ}
    (h : X.HasEndBound he u κ f C r p q' b G Start) (hl : IsUnitaryFrame l)
    (hq : ∀ j, Icc (0 : ℝ) 1 ⊆ Icc (q' j false) (q' j true)) :
    (X.turned l).HasEndBound he u κ f C r p q' b G Start where
  __ := h
  apply_eq_zero {t y} h0 h1 c hc := by
    refine h.apply_eq_zero h0 h1 fun j h2 => ?_
    by_cases h3 : (X.π (X.foot (t, y))).re ∈ Icc (0 : ℝ) 1
    · exact congrArg (· j) (turn_eq_zero (l := l) (a := fun _ => c) (z := X.π (X.foot (t, y)))
        (PiLp.ext fun i => hc i (hq i h3)))
    · change onHermitian (l (X.π (X.foot (t, y))).re) c j = 0
      rw [hl.eq_one h3, onHermitian_one]
      exact hc j h2
  exists_pathMean_le {ε} hε := by
    obtain ⟨δ, ρ₀, hδ, h1⟩ := h.exists_pathMean_le hε
    refine ⟨δ, ρ₀, hδ, fun ρ A φ hρ hS V v hV => ?_⟩
    obtain ⟨c, h2, h3, h4, h5, h6⟩ := h1 ρ A φ hρ hS V v hV
    refine ⟨c, h2, h3, h4, h5, ?_⟩
    have h7 : turn l c = c := funext fun z => by
      by_cases h8 : z.re ∈ Icc (0 : ℝ) 1
      · have h9 : c z = 0 := PiLp.ext fun j => by
          by_contra h9
          exact (h4 j z h9).2 h8
        rw [turn_eq_zero h9, h9]
      · change onHermitian (l z.re) (c z) = c z
        rw [hl.eq_one h8, onHermitian_one]
        rfl
    have h8 : (X.turned l).comode he u κ f ρ c = X.comode he u κ f ρ (turn l c) := rfl
    rw [h8, h7]
    exact h6

variable [T2Space Y] [CompactSpace Y]

/-- **Exact solutions** near a turned curve. -/
theorem WideCurve.HasLine.turned (h : X.HasLine he u Z f θ G W A φ z) (hl : IsUnitaryFrame l)
    (hA : ‖(X.turned l).S‖ ≤ Z.A)
    (hT : ∃ k ≤ 1, ∃ w : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin k → ℝ, ‖w‖ ≤ Z.A ∧
      let S := pageStripTerm 0 1 (X.turned l).S
      let T := clockOperator (timeGreen (intervalInverse 0 1)) S w
      T.IsInvertible ∧ ∀ x, ‖x‖ ≤ Z.A * ‖T x‖) :
    (X.turned l).HasLine he u Z f θ G W A φ z := by
  have h0 := h.isWide.hasBarriers
  obtain ⟨Z₀, b, Start, C, h1, h2, h3, h4⟩ := h.exists_start
  exact {
    isWide := h.isWide.turned Z.r_pos hl hA
    isInner := h.isInner.turned hl fun i j z hz h5 =>
      ⟨⟨(Z.le j).1.trans ((h0.left j).2.2.2.trans h5.1),
        h5.2.trans ((h0.right j).1.trans (Z.le j).2)⟩, hz.2⟩
    exists_clock := hT
    exists_start := ⟨Z₀, b, Start, C,
      h1.turned hl fun j => Icc_subset_Ioo (by linarith [h0.left j]) (by linarith [h0.right j]),
      h2.turned hl fun j => Icc_subset_Icc (by linarith [h0.left j]) (by linarith [h0.right j]),
      h3, h4⟩
    exists_near := h.exists_near }

end SeibergWitten.VortexSurface
