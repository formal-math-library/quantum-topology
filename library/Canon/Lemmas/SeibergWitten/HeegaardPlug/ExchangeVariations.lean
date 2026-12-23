/-
Variations near the rays of the handles, where two copies of a manifold are half exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AxisZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RoomCore
import Canon.Lemmas.SeibergWitten.VortexEnd.SmallVariations

/-!
# Variations where an exchange is half done

Two copies of a manifold exchange the fields near the rays of the handles. Where the exchange is
half done and there is no curve, the linearised equations bound variations with the factor `ρ⁻¹`.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.PlugLine.eventually_pathMean_le`: the bound.
-/

open Filter Manifold Metric Real FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
  {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
  {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d} {Z : StripSize g}
  (hN : N.IsExchangeScale s Z) {χ : M → ℝ}
  (hχ : ∀ y, cos (N.exchangeAngle s y) * sin (N.exchangeAngle s y) = 0 → χ y = 0) {y : M}
  (hy : y ∈ tsupport χ)
include hN hχ hy

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Where the exchange is half done, the points are in the boxes about the rays, but not near the
rays before the barriers end. -/
private theorem exists_mem_box : ∃ j, ∃ p ∈ tsupport s.exchangeBox, N.handle j p = y ∧
    (p 0 ∈ Ico (-1 / 8) (s.right + s.room / 2) → 1 / 100 < p 1 ^ 2 + p 2 ^ 2) := by
  have h1 : Function.support χ ⊆ Function.support fun y => cos (N.exchangeAngle s y) :=
    fun z hz h => hz (hχ z (mul_eq_zero_of_left h _))
  obtain ⟨j, hj⟩ := mem_iUnion.1
    (N.tsupport_cos_exchangeAngle_subset s hN.right_add_le (closure_mono h1 hy))
  have h2 := (N.core _ j).map_target hj
  rw [N.source_core hN.right_add_le] at h2
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ ball 0 B, N.handle j p = y :=
    ⟨_, ball_subset_ball hN.right_add_le h2, (N.core _ j).right_inv hj⟩
  refine ⟨j, p, by_contra fun h3 => notMem_tsupport_iff_eventuallyEq.2 ?_ hy, rfl, fun h3 =>
    not_le.1 fun h4 => notMem_tsupport_iff_eventuallyEq.2 ?_ hy⟩
  · rw [EventuallyEq, ← (N.handle j).map_nhds_eq ((N.isScaled j).source_eq ▸ hp), eventually_map]
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h3, isOpen_ball.mem_nhds hp] with q hq hq'
    refine hχ _ ?_
    rw [N.exchangeAngle_handle s j hq', hq, Pi.zero_apply, sub_zero, mul_one, cos_pi_div_two,
      zero_mul]
  · filter_upwards [N.eventually_exchangeAngle_eq_zero s j hN.right_add_le h3 h4] with z hz
    exact hχ z (by rw [hz, sin_zero, mul_zero])

namespace AlignedField.PlugLine

variable {f : ℂ → ℝ} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} (Λ : N.PlugLine s Z f he u)

/-- Where the exchange is half done, the set where nothing moves lies in its core. -/
private theorem mem_interior_core (hyc : y ∈ Λ.surface.still.carrier) :
    y ∈ interior Λ.surface.still.core :=
  (Λ.hasRoom.carrier_subset hN.μ_pos hyc).resolve_right fun h => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 h
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
    filter_upwards [N.eventually_exchangeAngle_eq_zero s j hN.right_add_le hp.1 hp.2] with z hz
    exact hχ z (by rw [hz, sin_zero, mul_zero])

variable (hA : Disjoint A (F.short.image F.short.radius))
include hA

/-- Where the exchange is half done, there is no short orbit. -/
private theorem notMem_image {r : ℝ} (hr : r ≤ Λ.surface.radius) : y ∉ Λ.surface.tube.image r := by
  obtain ⟨j, p, hp, rfl, -⟩ := exists_mem_box hN hχ hy
  rintro ⟨q, hq, hqp⟩
  exact disjoint_left.1 hA (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
    ball_subset_ball hN.right_add_le (s.tsupport_exchangeBox_subset hp))))
      ⟨q, lt_of_lt_of_le hq (hr.trans Λ.surface.radius_le), hqp⟩

variable (hyi : y ∉ interior Λ.surface.still.carrier)
include hyi

/-- So there the section of the line is nearly a multiple of that of the surface. -/
private theorem mem_simpleRegion (t : ℝ) : (t, y) ∈
    simpleRegion (fun _ : Unit => Λ.surface.tube) (fun _ => Λ.k) (fun _ => Λ.k) (fun _ => Λ.m)
      (Λ.start.S + Λ.start.l) Λ.start.r (1 / 2) \ {p | p.2 ∈ interior Λ.surface.still.carrier} := by
  have h1 := Λ.notMem_image hN hχ hy hA (r := Λ.start.r) (by linarith [Λ.start.r_pos, Λ.two_mul_le])
  have h2 := Λ.notMem_image hN hχ hy hA (r := 1 / 2 * Λ.surface.radius)
    (by linarith [Λ.surface.radius_pos])
  exact ⟨fun _ => ⟨fun _ => h1, fun _ _ => h2, fun _ _ => h2⟩, hyi⟩

/-- Where the exchange is half done and the weight is not one, the section of the surface is at
rest and not zero. -/
private theorem ne_zero (hH : s.handle.IsRaised H s.left s.right)
    (hθ : y ∈ tsupport fun y => 1 - Λ.weight y) (t : ℝ) :
    Λ.surface.σ t y = Λ.surface.σ 0 y ∧ Λ.surface.σ 0 y ≠ 0 := by
  have hR := Λ.hasRoom
  have h0 := s.hasLongRay
  have hroom := s.nine_le_room
  obtain ⟨j, p, hp, rfl, hpχ⟩ := exists_mem_box hN hχ hy
  have hpB := ball_subset_ball hN.right_add_le (s.tsupport_exchangeBox_subset hp)
  obtain ⟨hp, hp'⟩ := s.mem_of_mem_tsupport hp
  have hpe : spacePoint (⟨p 0, p 1⟩, p 2) = p := by
    ext i
    fin_cases i <;> rfl
  obtain ⟨-, h1, h2⟩ := (hR.eventually_eq j (⟨p 0, p 1⟩, p 2)
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ (hp'.trans (by norm_num))).self_of_nhds
  rw [hpe] at h1 h2
  have h1 := h1 fun h => hyi (Λ.surface.hasSurface.subset_interior h)
  refine ⟨(h1 t).trans (h1 0).symm, fun h3 => ?_⟩
  have h4 : N.axisSection (direction he u) j (N.handle j p) = 0 :=
    (smul_eq_zero.1 ((h1 0).symm.trans h3)).resolve_left (by have := hN.μ_pos; positivity)
  -- the point lies on the axis
  have h5 : p 1 = 0 ∧ p 2 = 0 ∧ 0 ≤ p 0 := by
    by_cases hl : p 0 ≤ s.start + s.room + 3 / 2
    · obtain ⟨h5, h6, h7⟩ := Λ.surface.eq_zero_of_axisSection hH hN.μ_pos (hR.isRayChart j)
        (hR.spinor_eq j) ⟨hp.1, hl⟩ hp' h4
      exact ⟨h5, h6, h7.le⟩
    push Not at hl
    have h5 : N.handle j p ∉ Λ.surface.still.carrier := fun h =>
      (Λ.surface.still.eventually_vacuum.self_of_nhdsSet _
        (interior_subset (Λ.mem_interior_core hN hχ hy h))).2.2.1 (by rw [h2, h4, smul_zero])
    have h6 : p 1 ^ 2 + p 2 ^ 2 ≤ Λ.width ^ 2 := by
      by_contra! h6
      have h7 := (Λ.lt_norm j ⟨hl.le, hp.2⟩ ⟨h6.le, hp'⟩ 0).resolve_right h5
      rw [h3, norm_zero] at h7
      exact h7.not_ge Λ.start.ε'_pos.le
    have h7 : N.handle j p ∈ N.rayTube (s.strip - 4 - Λ.width)
        (s.right + 3 / 4 * s.room + Λ.width) Λ.width := by
      refine mem_iUnion.2 ⟨j, p, ⟨⟨?_, by linarith [Λ.width_mem.1, hp.2]⟩, h6⟩, rfl⟩
      rw [FineScale.strip]
      linarith [Λ.width_mem.1]
    -- the section of the line is zero, too
    have h8 : Λ.start.σ 0 (N.handle j p) = 0 := by
      obtain ⟨C, d₀, -, h8⟩ := Λ.start.isPositiveMultiple
      obtain ⟨r, -, -, h9, -⟩ := h8 _ (Λ.mem_simpleRegion hN hχ hy hA hyi 0)
      rw [h3, smul_zero, sub_zero, norm_zero, mul_zero] at h9
      exact norm_le_zero_iff.1 h9
    have h9 := (eventually_nhdsSet_iff_forall.1 Λ.agreesNear.eventually_foot_eq _ h7).self_of_nhds 0
      (by rw [h8, norm_zero]; exact Λ.curve_eq.2.2.2.2.2.1)
    rw [Λ.start.isCurveSetting.isRetraction.eq_self _ h8, N.axisFoot_handle j hpB] at h9
    have h10 : spacePoint (p 0, 0) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B := by
      rw [mem_ball_zero_iff] at hpB ⊢
      refine lt_of_le_of_lt ?_ hpB
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg p), norm_spacePoint_sq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have h11 := (N.handle j).injOn ((N.isScaled j).source_eq ▸ hpB)
      ((N.isScaled j).source_eq ▸ h10) (congrArg Prod.snd h9.1)
    exact ⟨congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h11,
      congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h11, by linarith [h0.one_le]⟩
  -- there the weight is one
  have h6 : s.right + s.room / 2 ≤ p 0 := by
    by_contra! h6
    have h7 := hpχ ⟨by linarith, h6⟩
    rw [h5.1, h5.2.1] at h7
    norm_num at h7
  have h7 : p = spacePoint (p 0, 0) := by
    ext i
    fin_cases i
    exacts [rfl, h5.1, h5.2.1]
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hθ
  rw [h7]
  filter_upwards [Λ.weight_eq_one j ⟨h6, hp.2⟩] with z hz
  rw [hz, sub_self, Pi.zero_apply]

omit hy hyi

/-- Where the exchange is half done and the weight is not one, the section of the line is not
small. -/
private theorem exists_le_norm (hH : s.handle.IsRaised H s.left s.right) :
    ∃ c > 0, ∀ t y, (1 - Λ.weight y) * χ y ≠ 0 → y ∉ Λ.surface.still.carrier →
      c ≤ ‖Λ.start.σ t y‖ := by
  obtain ⟨C, d₀, hd₀, h1⟩ := Λ.start.isPositiveMultiple
  have h2 : Continuous (Λ.surface.σ 0) := Λ.surface.hasSurface.isSteady.contMDiff.continuous.comp
    (by fun_prop : Continuous fun y => ((0 : ℝ), y))
  have hK : IsCompact ((tsupport χ ∩ tsupport fun y => 1 - Λ.weight y) \
      interior Λ.surface.still.carrier) :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.diff isOpen_interior
  obtain ⟨c, hc, h3⟩ := hK.exists_forall_le' h2.norm.continuousOn (a := 0) fun y hy =>
    norm_pos_iff.2 (Λ.ne_zero hN hχ hy.1.1 hA hy.2 hH hy.1.2 0).2
  refine ⟨d₀ / 2 * c, by positivity, fun t y hy hyc => ?_⟩
  have hyχ := subset_tsupport _ (right_ne_zero_of_mul hy)
  have hyθ := subset_tsupport (fun y => 1 - Λ.weight y) (left_ne_zero_of_mul hy)
  have hyi : y ∉ interior Λ.surface.still.carrier := fun h => hyc (interior_subset h)
  obtain ⟨r, hr, -, h4, -⟩ := h1 _ (Λ.mem_simpleRegion hN hχ hyχ hA hyi t)
  have h5 := h3 y ⟨⟨hyχ, hyθ⟩, hyi⟩
  rw [← (Λ.ne_zero hN hχ hyχ hA hyi hH hyθ t).1] at h5
  have h6 := norm_sub_norm_le (r • Λ.surface.σ t y) (Λ.start.σ t y)
  have hr0 : 0 < r := hd₀.trans_le hr
  rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hr0.le] at h6
  have h7 : d₀ / 2 * c ≤ r / 2 * ‖Λ.surface.σ t y‖ := by gcongr
  linarith

omit hχ in
/-- **Where the exchange is half done**, the linearised equations make variations small, off the
places where the weight is one. -/
theorem eventually_pathMean_le (hH : s.handle.IsRaised H s.left s.right) (hf : IsProfile (1 / 2) f)
    {χ : M → ℝ} (hχs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hχ : ∀ y, cos (N.exchangeAngle s y) * sin (N.exchangeAngle s y) = 0 → χ y = 0) {ε₀ : ℝ}
    (hε : 0 < ε₀) : ∀ᶠ ρ in atTop, ∀ V, IsTestField univ V →
      pathMean e (fun t y => ((1 - Λ.weight y) * χ y) • V t y) ≤ ε₀ * (pathMean e V +
        pathMean e (pathHessian he u (-1) (Λ.start.A ρ) (Λ.start.φ ρ) V)) := by
  obtain ⟨c, hc, h1⟩ := Λ.exists_le_norm hN hχ hA hH
  obtain ⟨m₀, hm₀, hm⟩ := Λ.surface.hasSurface.exists_pos
  have hS := Λ.start.isCurveSetting
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Λ.weight :=
    Λ.hasLine.isInner.hasBoundedDerivs.contMDiff.comp
      (f := fun y : M => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hr : Λ.start.r ≤ Λ.surface.radius := by linarith [Λ.start.r_pos, Λ.two_mul_le]
  obtain ⟨C, ρ₀, h2⟩ := Λ.surface.still.exists_pathMean_smul_le_of_subset (ι := Unit)
    (T := fun _ => Λ.surface.tube) (r := Λ.start.r) (κ := 1 / 2) hS.contMDiff_field hS.field_ne_zero
    (by norm_num) hf Λ.surface.hasSurface.isSteady_field.toHasBoundedDerivs hS.dotProduct_self
    Λ.surface.hasSurface.isSteady_length.toHasBoundedDerivs hm₀ hm hS.isNormalSection
    (hasBoundedDerivs_const he ((contMDiff_const.sub hθ).mul hχs)) (isClosed_tsupport χ)
    (fun t y h => subset_tsupport _ (right_ne_zero_of_mul h))
    (fun _ => ⟨hr, disjoint_left.2 fun y hy => Λ.notMem_image hN hχ hy hA le_rfl⟩)
    (fun y hy => Λ.mem_interior_core hN hχ hy.1 hy.2) hc h1
  obtain ⟨ε₁, _, _, h3, -, -, h4⟩ := Λ.hasClass
  filter_upwards [h4, eventually_ge_atTop ρ₀, eventually_gt_atTop 0, eventually_ge_atTop Λ.start.C,
    eventually_ge_atTop (C / ε₀)] with ρ h4 h5 hρ h6 h7 V hV
  have h8 := h2 (.inr rfl) h5 (h3.mono h4 ((div_le_one hρ).2 h6)) hV
  refine le_of_mul_le_mul_left (h8.trans ?_) hρ
  rw [← mul_assoc]
  gcongr
  · exact add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  · rw [mul_comm]
    exact (div_le_iff₀' hε).1 h7

end AlignedField.PlugLine

end SeibergWitten.HeegaardPlug
