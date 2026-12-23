/-
The exchange of the handles, seen from one line in a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangedRays
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines

/-!
# Lines that can be exchanged

A line in a plug and another one exchange the fields in the handles. We show that the exchange has
all properties that are needed on one copy: it is slow, it is the same on the curve and on the
strip, and the fields are turned by the direction of the moving field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.isExchangeable`
-/

open Filter Manifold Real SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- In any frame an exact field has the same zeros. -/
theorem ExactField.eq_zero_of_inFrame {N G : ExactField o} {x : M} (h : (N.inFrame G).field x = 0) :
    N.field x = 0 := by
  funext k
  have h1 (i : Fin 3) := G.isPositiveFrame.isFrame.coeff_sum_eq (N.frame i) (mem_univ x)
  rw [N.field_apply, h1, h1 (k + 2)]
  exact ((N.inFrame G).extDeriv_apply x _ _).trans (by rw [h, zero_dotProduct]; rfl)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The angle of the exchange is between zero and a right angle. -/
theorem AlignedField.exchangeAngle_mem_Icc (N : AlignedField F A H P ν ε δ μ B) (s : FineScale w d)
    (y : M) : N.exchangeAngle s y ∈ Icc 0 (π / 2) := by
  have key {x : ℝ} (h : x ∈ Icc 0 1) : π / 2 * (1 - x) ∈ Icc 0 (π / 2) :=
    ⟨mul_nonneg (by positivity) (by linarith [h.2]),
      mul_le_of_le_one_right (by positivity) (by linarith [h.1])⟩
  by_cases hy : ∃ j, y ∈ (N.handle j).target
  · obtain ⟨j, hy⟩ := hy
    have h1 := (N.isScaled j).source_eq ▸ (N.handle j).map_target hy
    rw [← (N.handle j).right_inv hy, N.exchangeAngle_handle s j h1]
    have h2 (x : ℝ) : smoothTransition x ∈ Icc 0 1 :=
      ⟨smoothTransition.nonneg x, smoothTransition.le_one x⟩
    exact key (unitInterval.mul_mem (unitInterval.mul_mem (h2 _) (h2 _)) (h2 _))
  · push Not at hy
    exact key (by rw [N.coreFunction_eq_zero hy]; exact ⟨le_rfl, zero_le_one⟩)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- At the barriers the exchange is complete. -/
theorem AlignedField.IsExchangeScale.stripAngle_eq_zero (hN : N.IsExchangeScale s Z) {i : Fin g}
    {x : ℝ} (hx : x ∉ Ioo (Z.p₁ i false) (Z.p₁ i true)) :
    s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x = 0 := by
  have hk : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [hN.ε_mem.2]) hN.μ_pos
  have h1 := s.room_pos
  refine s.stripAngle_eq_zero hk hN.room_le fun h => hx ?_
  have h2 : s.room / 4 / ((1 - 2 * ε) / μ) ≤ s.room / (2 * ((1 - 2 * ε) / μ)) := by
    rw [div_div]
    gcongr
    linarith
  rw [hN.isStripSize.p₁_eq, edgePlaces, edgePlaces, if_neg (by simp), if_pos rfl,
    hN.rayPlace_eq _ (by linarith), hN.rayPlace_eq _ (by linarith), add_sub_cancel_left]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

namespace AlignedField.PlugLine

variable {f : ℂ → ℝ} {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : M) → TangentSpace (𝓡 3) y} {Λ : N.PlugLine s Z f he u}
  {Λ' : N.PlugLine s Z f he' u'} {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {τ : ℝ}

/-- In the handles the field at rest is that of the plug. -/
theorem base_eq (Λ : N.PlugLine s Z f he u) {j : Fin g ⊕ Fin g} {y : M}
    (hy : y ∈ (N.core (s.right + s.room) j).target) : Λ.base.field y = N.field y :=
  ExactField.inFrame_field_eq fun k =>
    (congrFun₂ Λ.surface.frame_first k y).trans (Λ.frame_eq j y hy k)

/-- **The exchange is slow** in the frame of the line, too. -/
theorem norm_gradient_copy_le (hN : N.IsExchangeScale s Z) (hτ : |τ| = 1) (y : M) :
    ‖pathGradient e (fun _ => (Λ.copy Λ' m τ).cosine) 0 y‖ ≤ Z.exchange / (8 * Z.r) ∧
      ‖pathGradient e (fun _ => (Λ.copy Λ' m τ).sine) 0 y‖ ≤ Z.exchange / (8 * Z.r) := by
  have h0 := N.norm_gradient_exchangeSide_le s hN.right_add_le (m := m) (G := Λ.base)
    (A' := Λ'.start.A) (φ' := Λ'.start.φ) hτ (hN.norm_gradient_le y)
  by_cases hy : ∃ j, y ∈ (N.core (s.right + s.room) j).target
  · obtain ⟨j, hj⟩ := hy
    have h1 (h : M → ℝ) :
        pathGradient e (fun _ => h) 0 y = pathGradient N.frame (fun _ => h) 0 y := by
      simp only [pathGradient_eq, frameDeriv, Λ.frame_eq j y hj]
    rw [h1, h1]
    exact h0
  · have h1 : N.exchangeAngle s =ᶠ[𝓝 y] fun _ => π / 2 := by
      have h2 : y ∉ tsupport (N.coreFunction fun _ => s.exchangeBox) := fun h => hy <|
        mem_iUnion.1 <| N.tsupport_coreFunction_subset hN.right_add_le
          (fun _ => s.tsupport_exchangeBox_subset) h
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h2] with z hz
      change π / 2 * (1 - N.coreFunction (fun _ => s.exchangeBox) z) = π / 2
      rw [hz, Pi.zero_apply, sub_zero, mul_one]
    have h2 (h : ℝ → ℝ) : ‖pathGradient e (fun _ z => τ * h (N.exchangeAngle s z)) 0 y‖ ≤
        Z.exchange / (8 * Z.r) := by
      have h3 : (fun z => τ * h (N.exchangeAngle s z)) =ᶠ[𝓝 y] fun _ => τ * h (π / 2) :=
        h1.fun_comp fun x => τ * h x
      refine le_of_eq_of_le ?_ ((norm_nonneg _).trans (hN.norm_gradient_le y))
      rw [pathGradient_eq, deriv_const, Quaternion.coe_zero, zero_add]
      have h4 : (fun i => frameDeriv e i (fun z => τ * h (N.exchangeAngle s z)) y) = 0 := by
        funext i
        rw [frameDeriv, h3.mfderiv_eq, mfderiv_const]
        rfl
      rw [h4, ← imQCLM_apply, map_zero, norm_zero]
    exact ⟨h2 cos, h2 sin⟩

/-- **A line can be exchanged with another one**, if both have the same pairs where something is
exchanged, and if fields near the rays are small in the transition. -/
theorem isExchangeable (hN : N.IsExchangeScale s Z) (hH : H.core < B) (hτ : |τ| = 1)
    (hpair : ∀ ρ t y, cos (N.exchangeAngle s y) ≠ 0 →
      Λ'.start.A ρ t y = Λ.start.A ρ t y ∧ Λ'.start.φ ρ t y = Λ.start.φ ρ t y)
    (hmean : ∀ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ →
      (∀ y, cos (N.exchangeAngle s y) * sin (N.exchangeAngle s y) = 0 → χ y = 0) →
      ∀ ε₀ > 0, ∀ᶠ ρ in atTop, ∀ V, IsTestField univ V →
        pathMean e (fun t y => ((1 - Λ.weight y) * χ y) • V t y) ≤ ε₀ * (pathMean e V +
          pathMean e (pathHessian he u (-1) (Λ.start.A ρ) (Λ.start.φ ρ) V))) :
    (Λ.copy Λ' m τ).IsExchangeable Z f Λ.column := by
  have hu (y : M) := dotProduct_direction_self he u (Λ.start.isCurveSetting.field_ne_zero y)
  have hτ2 : τ ^ 2 = 1 := by rw [← sq_abs, hτ, one_pow]
  have hB : 1 / 10 < B := by linarith [hN.right_add_le, s.right_pos, s.nine_le_room]
  have hk : 0 < (1 - 2 * ε) / μ := div_pos (by linarith [hN.ε_mem.2]) hN.μ_pos
  have h0 := N.contMDiff_exchangeAngle s hN.right_add_le
  have h1 := s.contDiff_stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s)
  have hz {y : M} (hy : τ * sin (N.exchangeAngle s y) ≠ 0) : N.zeroCutoff y = 1 :=
    zeroCutoff_eq_one_of_exchangeAngle hN.right_add_le fun h => hy (by rw [h, sin_zero, mul_zero])
  have hz' {y : M} (hy : τ * sin (N.exchangeAngle s y) ≠ 0) : N.field y ≠ 0 := fun h =>
    notMem_tsupport_zeroCutoff (by linarith) hH h
      (subset_tsupport _ (by rw [Function.mem_support, hz hy]; exact one_ne_zero))
  have hmix {A₁ A₂ : ℝ → ℝ → M → ℍ[ℝ]}
      (h : ∀ ρ t y, cos (N.exchangeAngle s y) ≠ 0 → A₂ ρ t y = A₁ ρ t y) (r ρ : ℝ) :
      (fun t y => A₁ ρ t y + (r * (τ * cos (N.exchangeAngle s y)) ^ 2) •
        (A₂ ρ t y - A₁ ρ t y)) = A₁ ρ := by
    funext t y
    by_cases hy : cos (N.exchangeAngle s y) = 0
    · simp [hy]
    · rw [h ρ t y hy, sub_self, smul_zero, add_zero]
  have hA (r ρ : ℝ) : (Λ.copy Λ' m τ).mixedForm r ρ = Λ.start.A ρ :=
    hmix (fun ρ t y hy => (hpair ρ t y hy).1) r ρ
  have hφ (r ρ : ℝ) : (Λ.copy Λ' m τ).mixedSpinor r ρ = Λ.start.φ ρ :=
    hmix (fun ρ t y hy => (hpair ρ t y hy).2) r ρ
  exact {
    contMDiff_cosine := contMDiff_const.mul (contDiff_cos.contMDiff.comp h0)
    contMDiff_sine := contMDiff_const.mul (contDiff_sin.contMDiff.comp h0)
    sq_add_sq := fun y => by
      change (τ * cos (N.exchangeAngle s y)) ^ 2 + (τ * sin (N.exchangeAngle s y)) ^ 2 = 1
      linear_combination τ ^ 2 * cos_sq_add_sin_sq (N.exchangeAngle s y) + hτ2
    norm_gradient_le := norm_gradient_copy_le hN hτ
    cosine_mul_sine_nonneg := fun y => by
      have h2 := N.exchangeAngle_mem_Icc s y
      change 0 ≤ τ * cos (N.exchangeAngle s y) * (τ * sin (N.exchangeAngle s y))
      rw [mul_mul_mul_comm, ← pow_two, hτ2, one_mul]
      exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, h2.1], h2.2⟩)
        (sin_nonneg_of_mem_Icc ⟨h2.1, by linarith [pi_pos, h2.2]⟩)
    disjoint := N.disjoint_exchangeSide s
    tsupport_subset := N.tsupport_exchangeSide_subset s hN.right_add_le
    unit_mul_self := (neg_mul_neg _ _).trans Complex.I_mul_I
    contDiff_cosine₁ := contDiff_const.mul (contDiff_cos.comp h1)
    contDiff_sine₁ := contDiff_const.mul (contDiff_sin.comp h1)
    sq_add_sq₁ := fun x => by
      let x' := s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x
      change (τ * cos x') ^ 2 + (τ * sin x') ^ 2 = 1
      linear_combination τ ^ 2 * cos_sq_add_sin_sq x' + hτ2
    abs_deriv_le := fun x => N.abs_deriv_exchangeSide_le s hτ (hN.abs_deriv_le x)
    cosine₁_eq_zero := fun {x} hx => by
      change τ * cos (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x) = 0
      rw [s.stripAngle_eq hk hN.room_le hx, cos_pi_div_two, mul_zero]
    sine₁_eq_zero := fun {i x} hx => by
      change τ * sin (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x) = 0
      rw [hN.stripAngle_eq_zero hx, sin_zero, mul_zero]
    potential_smul := Λ.isRayCurve.potential_smul
    wall_le := fun {i x} hx => Λ.isRayCurve.wall_le <| by
      by_contra h
      refine hx ?_
      change τ * sin (s.stripAngle ((1 - 2 * ε) / μ) (N.barrierPlace s) x) = 0
      rw [hN.stripAngle_eq_zero h, sin_zero, mul_zero]
    angle_eq := fun h2 _ h3 h4 =>
      have h5 := Λ.isRayCurve.exchangeAngle_eq hN h2 ⟨notMem_empty _, h3.2⟩ h4
      ⟨congrArg (fun x => τ * cos x) h5, congrArg (fun x => τ * sin x) h5⟩
    contMDiff_unitField := contMDiff_exchangeUnit hB hH Λ.base.contMDiff
      fun _ => ExactField.eq_zero_of_inFrame
    isSteady_turn := Λ.surface.isSteady_exchangeUnit hu hB hH
    dotProduct_self := fun hy t =>
      ⟨dotProduct_exchangeUnit (hz hy) fun h => hz' hy (ExactField.eq_zero_of_inFrame h),
        dotProduct_exchangeUnit (hz hy) fun h => hz' hy (Λ.surface.eq_zero hu h)⟩
    exists_le_dotProduct := Λ.exists_le_dotProduct
    turn_eq_unitField := fun {y} hy t => by
      have hy' : cos (N.exchangeAngle s y) ≠ 0 := right_ne_zero_of_mul hy
      obtain ⟨j, hj⟩ := mem_iUnion.1 (N.tsupport_cos_exchangeAngle_subset s hN.right_add_le
        (subset_tsupport _ hy'))
      change N.exchangeUnit _ y = N.exchangeUnit _ y
      rw [exchangeUnit, exchangeUnit, Λ.field_eq t y hy', Λ.base_eq hj]
    turn_eq := fun {t y} hσ h hy =>
      (Λ.surface.exchangeUnit_eq_unit (fun h' => Λ.notMem_carrier hσ h (interior_subset h')) t
        (hz hy)).trans (congrFun₂ Λ.curve_eq.1 t y).symm
    lift_smul := fun {t y} h2 _ h3 b => by
      obtain ⟨h4, h5⟩ := Λ.isRayCurve.lift_smul h2 h3 b
      change Λ.curve.L (t, y) (-Complex.I • b) = _ ∧ Λ.curve.L' (t, y) (-Complex.I • b) = _
      rw [neg_smul, map_neg, map_neg, h4, h5, neg_neg, neg_neg]
      exact ⟨rfl, rfl⟩
    exists_start := by
      obtain ⟨ε₁, Z₀, b, h2, h3, h4, h5⟩ := Λ.hasClass
      have h6 := Λ.isLinearClass ε₁
      have h7 {χ : M → ℝ} (h : ∀ y, (Λ.copy Λ' m τ).sine y = 0 → χ y = 0) (y : M)
          (hy : sin (N.exchangeAngle s y) = 0) : χ y = 0 :=
        h y (by change τ * _ = 0; rw [hy, mul_zero])
      refine ⟨Z₀, b, Λ.start.IsStart ε₁, Λ.start.C, h2, h3, fun _ => h4 _, ⟨?_, fun hχ h =>
        h6.exists_pathMean_le hχ (h7 h), fun hχ h => h6.exists_abs_integral_le hχ (h7 h)⟩, ?_⟩
      · obtain ⟨K, δ', ρ₀, hδ, h⟩ := h6.exists_norm_le
        exact ⟨K, δ', ρ₀, hδ, fun ρ A' φ V hρ hA hV t y hy =>
          h ρ A' φ V hρ hA hV t y (right_ne_zero_of_mul hy)⟩
      · exact h5.mono fun ρ h r _ => by rwa [hA, hφ]
    eventually_norm_sub_le := fun {ε₀} hε => .of_forall fun ρ t y hy _ => by
      obtain ⟨h2, h3⟩ := hpair ρ t y (right_ne_zero_of_mul hy)
      change ‖Λ'.start.A ρ t y - Λ.start.A ρ t y‖ ≤ ε₀ ∧ ‖Λ'.start.φ ρ t y - Λ.start.φ ρ t y‖ ≤ ε₀
      simp [h2, h3, hε.le]
    eventually_pathMean_le := fun {χ} hχ h2 {ε₀} hε => (hmean χ hχ (fun y hy => h2 y (by
      change τ * cos (N.exchangeAngle s y) * (τ * sin (N.exchangeAngle s y)) = 0
      rw [mul_mul_mul_comm, hy, mul_zero])) ε₀ hε).mono fun ρ h r _ V hV => by
        rw [CurveCopy.hessian, hA, hφ]
        exact h V hV }

end AlignedField.PlugLine

end SeibergWitten.HeegaardPlug
