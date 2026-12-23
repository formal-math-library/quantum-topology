/-
Functions on a strip along a curve, if the frames change away from their values.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.NarrowModes
import Canon.Lemmas.SeibergWitten.VortexSurface.SameFrames
import Canon.Lemmas.SeibergWitten.VortexSurface.StripOperators

/-!
# Functions on a part of a curve

Functions on a wide strip are normal fields along a holomorphic curve, which vanish on a part of the
curve. If the frames of the manifold, the tubes about the curve and its projection to the strip
change, but not near the other part, then functions on the strip are the same fields, and they have
the same modes.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.isWideLift_part`: functions on a wide strip.
* `SeibergWitten.VortexSurface.WideCurve.IsWide.modes_part`: their modes.
* `SeibergWitten.VortexSurface.WideCurve.IsStatic.closure_isOverStrip_subset`: the part of a static
  curve where functions have values.
-/

open Complex Filter Manifold MeasureTheory Set SeibergWitten.DiscSurface SeibergWitten.LargeField
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} {g : ℕ} {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot foot₁ : ℝ × Y → ℝ × Y}
  {W : Fin g → Set ℂ} {π π₁ : ℝ × Y → ℂ} {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
  {V : Set (ℝ × Y)}

/-- The zeros of `σ` where functions with supports in the sets `W j` have values. -/
private def valueZeros (σ : ℝ → Y → ℍ[ℝ]) (W : Fin g → Set ℂ) (π : ℝ × Y → ℂ)
    (L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]) : Set (ℝ × Y) :=
  {p | σ p.1 p.2 = 0 ∧ ∃ j b, π p ∈ W j ∧ (L p (.single j b) ≠ 0 ∨ L' p (.single j b) ≠ 0)}

private theorem apply_eq_zero {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∉ valueZeros σ W π L L')
    {b : EuclideanSpace ℂ (Fin g)} (hb : ∀ j, π p ∉ W j → b j = 0) : L p b = 0 ∧ L' p b = 0 := by
  have h1 : b = ∑ j, EuclideanSpace.single j (b j) := by
    ext i
    simp
  have h2 (j : Fin g) : L p (.single j (b j)) = 0 ∧ L' p (.single j (b j)) = 0 := by
    by_cases h3 : π p ∈ W j
    · by_contra h4
      exact hp ⟨h0, j, b j, h3, by tauto⟩
    · have h4 : EuclideanSpace.single j (b j) = 0 := by
        rw [hb j h3]
        simp
      rw [h4, map_zero, map_zero]
      exact ⟨rfl, rfl⟩
  rw [h1, map_sum, map_sum]
  exact ⟨Finset.sum_eq_zero fun j _ => (h2 j).1, Finset.sum_eq_zero fun j _ => (h2 j).2⟩

private theorem WideCurve.closure_valueZeros_subset {X : WideCurve Y g} {Z : StripSize g}
    [TopologicalSpace Y] (h : closure {p | X.σ p.1 p.2 = 0 ∧ X.IsOverStrip Z p} ⊆ V) :
    closure (valueZeros X.σ (stripPart Z.r X.Z Z.q') X.π X.L X.L') ⊆ V := by
  refine (closure_mono fun p hp => ?_).trans h
  obtain ⟨h1, j, b, h2, h3⟩ := hp
  exact ⟨h1, j, b, ⟨notMem_empty _, h2.2⟩, h3⟩

/-- Functions that are constant on normal discs do not depend on the retraction near other zeros. -/
private theorem spread_eq (hd : 0 < d) (h0 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot p).1 (foot p).2 = 0)
    (h1 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot₁ p).1 (foot₁ p).2 = 0)
    (hV : ∀ p, ‖σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ foot p ∈ V → foot₁ p = foot p) {η η₁ : ℝ → Y → ℍ[ℝ]}
    (hη : ∀ p ∈ V, η₁ p.1 p.2 = η p.1 p.2)
    (hη0 : ∀ p : ℝ × Y, p ∉ V → σ p.1 p.2 = 0 → η₁ p.1 p.2 = 0 ∧ η p.1 p.2 = 0) :
    spread σ d foot₁ η₁ = spread σ d foot η := by
  funext t y
  rw [spread, spread]
  rcases lt_or_ge ‖σ t y‖ d with h2 | h2
  · by_cases h3 : foot₁ (t, y) ∈ V ∨ foot (t, y) ∈ V
    · have h4 := hV (t, y) h2 h3
      rw [h4, or_self] at h3
      rw [h4, hη _ h3]
    · push Not at h3
      rw [(hη0 _ h3.1 (h1 (t, y) h2)).1, (hη0 _ h3.2 (h0 (t, y) h2)).2]
  · rw [tubeCutoff_eq_zero hd (by linarith), zero_smul, zero_smul]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The supports of such functions: the retraction has values in `V` there. -/
private theorem foot_mem {η : ℝ → Y → ℍ[ℝ]} (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (hfoot : ContinuousOn foot {p | ‖σ p.1 p.2‖ < d})
    (h0 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot p).1 (foot p).2 = 0)
    (hG : closure (valueZeros σ W π L L') ⊆ V)
    (hη : ∀ p : ℝ × Y, p ∉ valueZeros σ W π L L' → σ p.1 p.2 = 0 → η p.1 p.2 = 0) {p : ℝ × Y}
    (hp : p ∈ tsupport fun p : ℝ × Y => spread σ d foot η p.1 p.2) (hd : ‖σ p.1 p.2‖ < d) :
    foot p ∈ V := by
  have h3 : {p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∈ 𝓝 p :=
    (isOpen_lt hσ.norm continuous_const).mem_nhds hd
  have h4 := mem_closure_iff_frequently.1 hp
  refine hG (mem_closure_iff_frequently.2 ((hfoot.continuousAt h3).frequently ?_))
  refine (h4.and_eventually h3).mono fun q hq => ?_
  by_contra h5
  exact hq.1 ((congrArg _ (hη _ h5 (h0 q hq.2))).trans (smul_zero _))

/-- Such functions are fields in the set where the changed projection has values. -/
private theorem isTestField_spread_part {η : ℝ → Y → ℍ[ℝ]} {Ω : Set (ℝ × Y)} {A : Set ℂ}
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hfoot : ContinuousOn foot {p | ‖σ p.1 p.2‖ < d})
    (h0 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot p).1 (foot p).2 = 0)
    (hV : ∀ p, ‖σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ foot p ∈ V → foot₁ p = foot p)
    (hπ : ∀ p ∈ V, π₁ p = π p) (hG : closure (valueZeros σ W π L L') ⊆ V)
    (hη : ∀ p : ℝ × Y, p ∉ valueZeros σ W π L L' → σ p.1 p.2 = 0 → η p.1 p.2 = 0)
    (h : ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ A → p ∈ Ω') →
      IsTestField Ω' (spread σ d foot η))
    (hΩ : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π₁ (foot₁ p) ∈ A → p ∈ Ω) :
    IsTestField Ω (spread σ d foot η) := by
  have h1 := h (Ω ∪ {p | ‖σ p.1 p.2‖ < d ∧ foot p ∉ V}) fun p hp h2 => by
    by_cases h3 : foot p ∈ V
    · refine .inl (hΩ p hp ?_)
      rwa [hV p hp (.inr h3), hπ _ h3]
    · exact .inr ⟨hp, h3⟩
  exact ⟨h1.1, h1.2.1, fun p hp => (h1.2.2 hp).resolve_right fun h2 =>
    h2.2 (foot_mem hσ hfoot h0 hG hη hp h2.1)⟩

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e₁ : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he₁ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ}
  {u₁ : (y : Y) → TangentSpace (𝓡 3) y} {U : Set Y}

omit [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The modes of both types do not depend on the frames away from their supports. -/
private theorem modes_eq (hU : IsSameOn he he₁ u u₁ 0 0 U) {w w₁ : ℝ → Y → ℍ[ℝ]}
    (h : spread σ d foot₁ w₁ = spread σ d foot w)
    (hw : tsupport (fun p : ℝ × Y => spread σ d foot w p.1 p.2) ⊆ univ ×ˢ U) (v : ℝ → Y → Fin 3 → ℝ)
    (κ : ℝ) (f : ℂ → ℝ) (ρ : ℝ) :
    (unitMode he₁ u₁ v κ f σ d foot₁ w₁ ρ = unitMode he u v κ f σ d foot w ρ ∧
      tsupport (fun p : ℝ × Y => unitMode he₁ u₁ v κ f σ d foot₁ w₁ ρ p.1 p.2) ⊆ univ ×ˢ U) ∧
    unitComode he₁ u₁ κ f σ d foot₁ w₁ ρ = unitComode he u κ f σ d foot w ρ ∧
      tsupport (fun p : ℝ × Y => unitComode he₁ u₁ κ f σ d foot₁ w₁ ρ p.1 p.2) ⊆ univ ×ˢ U := by
  have h1 (t : ℝ) (y : Y) (h1 : spread σ d foot w t y = 0) :
      (unitMode he₁ u₁ v κ f σ d foot₁ w₁ ρ t y = 0 ∧ unitMode he u v κ f σ d foot w ρ t y = 0) ∧
        unitComode he₁ u₁ κ f σ d foot₁ w₁ ρ t y = 0 ∧
          unitComode he u κ f σ d foot w ρ t y = 0 := by
    obtain ⟨T, T', hT⟩ := exists_linearMap_modes he u v κ f σ d foot ρ t y
    obtain ⟨T₁, T₁', hT₁⟩ := exists_linearMap_modes he₁ u₁ v κ f σ d foot₁ ρ t y
    simp only [hT, hT₁, h, h1, map_zero, and_self]
  have h2 (t : ℝ) (y : Y) :
      unitMode he₁ u₁ v κ f σ d foot₁ w₁ ρ t y = unitMode he u v κ f σ d foot w ρ t y ∧
        unitComode he₁ u₁ κ f σ d foot₁ w₁ ρ t y = unitComode he u κ f σ d foot w ρ t y := by
    by_cases hy : y ∈ U
    · simp only [unitMode, unitComode, mode, comode, normalField, hU.direction_eq y hy,
        hU.normalVector_eq hy, hU.pathDeriv_eq hy, h, and_self]
    · have h3 : spread σ d foot w t y = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => spread σ d foot w p.1 p.2)
          (x := (t, y)) fun h => hy (hw h).2
      obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h1 t y h3
      exact ⟨h4.trans h5.symm, h6.trans h7.symm⟩
  refine ⟨⟨funext₂ fun t y => (h2 t y).1, (closure_mono ?_).trans hw⟩,
    funext₂ fun t y => (h2 t y).2, (closure_mono ?_).trans hw⟩
  · exact fun p hp h3 => hp (h1 p.1 p.2 h3).1.1
  · exact fun p hp h3 => hp (h1 p.1 p.2 h3).2.1

/-- Integrals over the zeros do not depend on the retraction and the frame near other zeros. -/
private theorem curveIntegral_eq (hU : IsSameOn he he₁ u u₁ 0 0 U) (hd : 0 < d)
    (h0 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot p).1 (foot p).2 = 0)
    (h1 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot₁ p).1 (foot₁ p).2 = 0)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2)
    (hV : ∀ p, ‖σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ foot p ∈ V → foot₁ p = foot p ∧ p.2 ∈ U)
    {f f₁ : ℝ → Y → ℝ} (hf : ∀ p ∈ V, f p.1 p.2 = f₁ p.1 p.2)
    (hf0 : ∀ p : ℝ × Y, p ∉ V → σ p.1 p.2 = 0 → f p.1 p.2 = 0 ∧ f₁ p.1 p.2 = 0) :
    curveIntegral e₁ σ foot₁ f₁ = curveIntegral e σ foot f := by
  have := isFiniteMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he₁
  have h2 : ((volume : Measure ℝ).prod (frameVolume e)).restrict (univ ×ˢ U) =
      (volume.prod (frameVolume e₁)).restrict (univ ×ˢ U) := by
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, hU.restrict_eq subset_rfl]
  have h3 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) :
      f₁ (foot₁ p).1 (foot₁ p).2 = f (foot p).1 (foot p).2 ∧
        (p ∉ univ ×ˢ U → f (foot p).1 (foot p).2 = 0) := by
    by_cases h4 : foot₁ p ∈ V ∨ foot p ∈ V
    · obtain ⟨h5, h6⟩ := hV p hp h4
      rw [h5, or_self] at h4
      exact ⟨by rw [h5, hf _ h4], fun h => (h ⟨mem_univ _, h6⟩).elim⟩
    · push Not at h4
      rw [(hf0 _ h4.1 (h1 p hp)).2, (hf0 _ h4.2 (h0 p hp)).1]
      exact ⟨rfl, fun _ => rfl⟩
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  have h4 : MeasurableSet {p : ℝ × Y | ‖σ p.1 p.2‖ < r} :=
    (isOpen_lt hσ.norm continuous_const).measurableSet
  have h5 : {p : ℝ × Y | ‖σ p.1 p.2‖ < r} ∩ univ ×ˢ U ⊆ {p | ‖σ p.1 p.2‖ < r} := inter_subset_left
  have h6 (p : ℝ × Y) (hp : p ∈ {p : ℝ × Y | ‖σ p.1 p.2‖ < r} \ ({p : ℝ × Y | ‖σ p.1 p.2‖ < r} ∩
      univ ×ˢ U)) : f (foot p).1 (foot p).2 = 0 ∧ f₁ (foot₁ p).1 (foot₁ p).2 = 0 := by
    obtain ⟨h6, h7⟩ := h3 p (lt_trans hp.1 hr.2)
    rw [h6, and_self]
    exact h7 fun h => hp.2 ⟨hp.1, h⟩
  refine congrArg _ ?_
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h4 h5 fun p hp => (h6 p hp).2).trans
    (Eq.trans ?_ (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h4 h5 fun p hp =>
      (h6 p hp).1).symm)
  rw [← Measure.restrict_restrict h4, ← h2, Measure.restrict_restrict h4]
  exact setIntegral_congr_fun (h4.inter (MeasurableSet.univ.prod hU.isOpen.measurableSet))
    fun p hp => (h3 p (lt_trans hp.1 hr.2)).1

/-- Functions on a strip as fields along a curve, if the frames and the retraction change, but not
near the zeros where these functions have values. -/
private theorem IsStripLift.part {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {P B : ℝ → Y → ℍ[ℝ]}
    {K : ℝ} {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C)
    (hA : ∀ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (W i) fun z => a z i) →
      ∀ z j, z ∉ W j → planeOperator A A' C a z j = 0)
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hn : ∀ y, direction he₁ u₁ y = direction he u y) (hd : 0 < d)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hfoot : ContinuousOn foot {p | ‖σ p.1 p.2‖ < d})
    (h0 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot p).1 (foot p).2 = 0)
    (hs : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → foot p = p)
    (h1 : ∀ p, ‖σ p.1 p.2‖ < d → σ (foot₁ p).1 (foot₁ p).2 = 0)
    (hV : ∀ p, ‖σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ foot p ∈ V → foot₁ p = foot p ∧ p.2 ∈ U)
    (hG : closure (valueZeros σ W π L L') ⊆ V) (hπ : ∀ p ∈ V, π₁ p = π p)
    (hπ' : ∀ p ∉ V, ∀ j, π₁ p ∉ W j) :
    IsStripLift he₁ u₁ v (Ω ∩ univ ×ˢ U) σ P B d foot₁ K W π₁ L L' A A' C := by
  have hVU {p : ℝ × Y} (h2 : σ p.1 p.2 = 0) (hp : p ∈ V) : p.2 ∈ U :=
    (hV p (by rwa [h2, norm_zero]) (.inr ((hs p h2).symm ▸ hp))).2
  have hGV {p : ℝ × Y} (hp : p ∉ V) : p ∉ valueZeros σ W π L L' :=
    fun h => hp (hG (subset_closure h))
  have ha0 {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) (z : ℂ)
      (j : Fin g) (hj : z ∉ W j) : a z j = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h => hj ((ha j).tsupport_subset h)
  refine { h with
    mem_interior := fun i t y h2 h3 => ?_
    exists_field := fun a ha => ?_
    exists_conormal := fun a ha => ?_
    curveIntegral_le := fun φ hφ a ha h2 => ?_ }
  · have h4 : (t, y) ∈ V := of_not_not fun h => hπ' _ h i h3
    rw [interior_inter, (isOpen_univ.prod hU.isOpen).interior_eq]
    exact ⟨h.mem_interior i t y h2 (hπ _ h4 ▸ h3), mem_univ t, hVU h2 h4⟩
  · obtain ⟨η, w, h2, h3, h4, h5, h6⟩ := h.exists_field a ha
    have h7 (p : ℝ × Y) (hp : p ∉ valueZeros σ W π L L') (h8 : σ p.1 p.2 = 0) :
        η p.1 p.2 = 0 ∧ w p.1 p.2 = 0 := by
      rw [(h5 p.1 p.2 h8).1, (h5 p.1 p.2 h8).2.1]
      exact ⟨(apply_eq_zero h8 hp (ha0 ha (π p))).1, (apply_eq_zero h8 hp (hA a ha (π p))).2⟩
    have h8 : spread σ d foot₁ η = spread σ d foot η := spread_eq hd h0 h1
      (fun p hp h => (hV p hp h).1) (fun _ _ => rfl) fun p hp h =>
        ⟨(h7 p (hGV hp) h).1, (h7 p (hGV hp) h).1⟩
    have h9 : normalField he₁ u₁ v σ d foot₁ η = normalField he u v σ d foot η :=
      funext₂ fun t y => by rw [normalField, normalField, hn, h8]
    refine ⟨η, w, h2, h3, fun t y => by rw [hn, h4], fun t y h10 => ?_, fun Ω' hΩ' => ?_⟩
    · by_cases h11 : (t, y) ∈ V
      · rw [hπ _ h11, h9, ← hU.curveOperator_eq (hVU h10 h11)]
        exact h5 t y h10
      · obtain ⟨h12, h13⟩ := h7 (t, y) (hGV h11) h10
        have h14 : a (π₁ (t, y)) = 0 := PiLp.ext fun j => ha0 ha _ j (hπ' _ h11 j)
        have h15 : planeOperator A A' C a (π₁ (t, y)) = 0 :=
          PiLp.ext fun j => hA a ha _ j (hπ' _ h11 j)
        rw [h14, h15, map_zero, map_zero]
        refine ⟨h12, h13, h13.trans ?_⟩
        have h16 : {p : ℝ × Y | ‖σ p.1 p.2‖ < d} ∈ 𝓝 (t, y) :=
          (isOpen_lt hσ.norm continuous_const).mem_nhds (by simpa [h10] using hd)
        have h17 : (closure (valueZeros σ W π L L'))ᶜ ∈ 𝓝 (foot (t, y)) :=
          isClosed_closure.isOpen_compl.mem_nhds fun h => h11 (hG (hs (t, y) h10 ▸ h))
        rw [h9, curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
        filter_upwards [h16, (hfoot.continuousAt h16).eventually_mem h17] with q hq hq'
        rw [normalField, spread, (h7 _ (fun h => hq' (subset_closure h)) (h0 q hq)).1, smul_zero]
        exact map_zero (alphaMap (v q.1 q.2) (direction he u q.2))
    · rw [h8]
      exact isTestField_spread_part hσ hfoot h0 (fun p hp h => (hV p hp h).1) hπ hG
        (fun p hp h => (h7 p hp h).1) h6 hΩ'
  · obtain ⟨w, h2, h3, h4, h5⟩ := h.exists_conormal a ha
    have h7 (p : ℝ × Y) (hp : p ∉ valueZeros σ W π L L') (h8 : σ p.1 p.2 = 0) : w p.1 p.2 = 0 := by
      rw [h4 p.1 p.2 h8]
      exact (apply_eq_zero h8 hp (ha0 ha (π p))).2
    have h8 : spread σ d foot₁ w = spread σ d foot w := spread_eq hd h0 h1
      (fun p hp h => (hV p hp h).1) (fun _ _ => rfl) fun p hp h =>
        ⟨h7 p (hGV hp) h, h7 p (hGV hp) h⟩
    refine ⟨w, h2, fun t y h9 b c hb hc => ?_, fun t y h9 => ?_, fun Ω' hΩ' => ?_⟩
    · by_cases h10 : (t, y) ∈ V
      · rw [← hU.normalVector_eq (hVU h9 h10)]
        exact h3 t y h9 b c (hn y ▸ hb) (hn y ▸ hc)
      · rw [h7 (t, y) (hGV h10) h9, inner_zero_left]
    · by_cases h10 : (t, y) ∈ V
      · rw [hπ _ h10, h4 t y h9]
      · have h11 : a (π₁ (t, y)) = 0 := PiLp.ext fun j => ha0 ha _ j (hπ' _ h10 j)
        rw [h11, map_zero, h7 (t, y) (hGV h10) h9]
    · rw [h8]
      exact isTestField_spread_part hσ hfoot h0 (fun p hp h => (hV p hp h).1) hπ hG h7 h5 hΩ'
  · have h3 (p : ℝ × Y) (h4 : σ p.1 p.2 = 0) : (p ∉ V → φ p.1 p.2 = 0) := fun hp => by
      have h5 : a (π₁ p) = 0 := PiLp.ext fun j => ha0 ha _ j (hπ' _ hp j)
      exact h2.elim (fun h2 => by rw [h2 p.1 p.2 h4, h5, map_zero]) fun h2 => by
        rw [h2 p.1 p.2 h4, h5, map_zero]
    rw [curveIntegral_eq (f := fun t y => ‖φ t y‖ ^ 2) hU hd h0 h1 hσ hV (fun _ _ => rfl)
      fun p hp h4 => by simp [h3 p h4 hp]]
    have h4 (p : ℝ × Y) (h5 : σ p.1 p.2 = 0) (hp : p ∉ V) :
        L p (a (π p)) = 0 ∧ L' p (a (π p)) = 0 := apply_eq_zero h5 (hGV hp) (ha0 ha (π p))
    refine h.curveIntegral_le φ hφ a ha (h2.imp (fun h2 t y h5 => ?_) fun h2 t y h5 => ?_) <;>
      by_cases h6 : (t, y) ∈ V
    · rw [h2 t y h5, hπ _ h6]
    · rw [(h4 _ h5 h6).1, h3 (t, y) h5 h6]
    · rw [h2 t y h5, hπ _ h6]
    · rw [(h4 _ h5 h6).2, h3 (t, y) h5 h6]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y] in
/-- The derivatives of a component. -/
private theorem fderiv_apply_eq {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ContDiff ℝ ∞ a) (z b : ℂ)
    (j : Fin g) : (fderiv ℝ a z b) j = fderiv ℝ (fun z => a z j) z b := by
  have h := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin g => ℂ) j).hasFDerivAt.comp z
    (ha.differentiable (by simp) z).hasFDerivAt
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L b) h.fderiv).symm

omit [CompactSpace Y] in
/-- Components of a function on the strip that vanish do not contribute to the linearised
equation. -/
private theorem WideCurve.IsWide.planeOperator_eq_zero {X : WideCurve Y g} {K κ A r ℓ α β k : ℝ}
    {p q q' : Fin g → Bool → ℝ} (hX : X.IsWide he u K κ A r ℓ α β k p q q') (hr : 0 < r)
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, IsPlaneTest (stripPart r X.Z q' j) fun z => a z j) {z : ℂ} {j : Fin g}
    (hz : z ∉ stripPart r X.Z q' j) :
    planeOperator (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) X.A X.C a z j = 0 := by
  have hac : ContDiff ℝ ∞ a := (contDiff_piLp 2).2 fun j => (ha j).contDiff
  have h1 (i : Fin g) (hi : z ∉ stripPart r X.Z q' i) :
      a z i = 0 ∧ ∀ b, (fderiv ℝ a z b) i = 0 := by
    have h2 : z ∉ tsupport fun z => a z i := fun h => hi ((ha i).tsupport_subset h)
    refine ⟨image_eq_zero_of_notMem_tsupport (f := fun z => a z i) h2, fun b => ?_⟩
    rw [fderiv_apply_eq hac, (notMem_tsupport_iff_eventuallyEq.1 h2).fderiv_eq]
    simp
  obtain ⟨h2, h3⟩ := h1 j hz
  have h4 : planeOperator (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) X.A X.C a z j =
      -(I * (fderiv ℝ a z 1) j) + (X.A z (fderiv ℝ a z I)) j + (X.C z (a z)) j := rfl
  rw [h4, h3, mul_zero, neg_zero, zero_add]
  by_cases h5 : z.re ∈ Icc (0 : ℝ) 1
  · have h6 (i : Fin g) : z ∉ stripPart r X.Z q' i := fun h => hz ⟨h.1, by
      linarith [hX.hasBarriers.left j, h5.1], by linarith [hX.hasBarriers.right j, h5.2]⟩
    have h7 : a z = 0 := PiLp.ext fun i => (h1 i (h6 i)).1
    rw [h7, map_zero, (hX.isWideLift.eq_page h5 _).1, h3]
    simp
  · obtain ⟨h6, -, -⟩ := hX.isWideLift.norm_layer_le h5 j (fderiv ℝ a z I)
    obtain ⟨-, h7, -⟩ := hX.isWideLift.norm_layer_le h5 j (a z)
    rw [h3, norm_zero, zero_div, norm_le_zero_iff, PiLp.sub_apply, h3, sub_zero] at h6
    rw [h2, norm_zero, mul_zero, norm_le_zero_iff, PiLp.sub_apply, sub_eq_zero] at h7
    rw [h6, h7, zero_add]
    change FloerAnalysis.wallMap _ _ (a z) j = 0
    rw [FloerAnalysis.wallMap_apply, h2]
    simp

/-- **Functions on a wide strip** are the same fields along a curve if the frames and the retraction
change, but not near the zeros where these functions have values. -/
theorem WideCurve.IsWide.isWideLift_part {X : WideCurve Y g} {Z : StripSize g} (hr : 0 < Z.r)
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hn : ∀ y, direction he₁ u₁ y = direction he u y)
    (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (h1 : ∀ p, ‖X.σ p.1 p.2‖ < d → X.σ (foot₁ p).1 (foot₁ p).2 = 0)
    (hV : ∀ p, ‖X.σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ X.foot p ∈ V → foot₁ p = X.foot p ∧ p.2 ∈ U)
    (hG : closure {p | X.σ p.1 p.2 = 0 ∧ X.IsOverStrip Z p} ⊆ V)
    (hπ : ∀ p ∈ V, π₁ p = X.π p) (hπ' : ∀ p ∉ V, ∀ j, π₁ p ∉ stripPart Z.r X.Z Z.q' j) :
    IsWideLift Z.r Z.ℓ X.Z Z.p Z.q' he₁ u₁ X.v (X.Ω ∩ univ ×ˢ U) X.σ X.P X.B d foot₁ Z.K π₁ X.L
      X.L' X.S X.m X.c X.A X.C := by
  replace hG := WideCurve.closure_valueZeros_subset hG
  have h := (hX.narrow hd hdX).isWideLift
  have hR := hX.isCurveSetting.isRetraction
  have hσ : Continuous fun p : ℝ × Y => X.σ p.1 p.2 := hX.isTransverseSection.contMDiff.continuous
  have hdX' {p : ℝ × Y} (hp : ‖X.σ p.1 p.2‖ < d) : ‖X.σ p.1 p.2‖ < X.d := by linarith
  have hfoot : ContinuousOn X.foot {p | ‖X.σ p.1 p.2‖ < d} :=
    hR.contMDiffOn.continuousOn.mono fun p hp => hdX' hp
  have h0 (p : ℝ × Y) (hp : ‖X.σ p.1 p.2‖ < d) := hR.eq_zero p (hdX' hp)
  have hGV {p : ℝ × Y} (hp : p ∉ V) : p ∉ valueZeros X.σ (stripPart Z.r X.Z Z.q') X.π X.L X.L' :=
    fun h => hp (hG (subset_closure h))
  have ha0 {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : ∀ j, tsupport (fun z => a z j) ⊆ stripPart Z.r X.Z Z.q' j) (z : ℂ) (j : Fin g)
      (hj : z ∉ stripPart Z.r X.Z Z.q' j) : a z j = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h => hj (ha j h)
  have h2 {a : ℂ → EuclideanSpace ℂ (Fin g)}
      (ha : ∀ j, tsupport (fun z => a z j) ⊆ stripPart Z.r X.Z Z.q' j) :
      curveIntegral e₁ X.σ foot₁ (fun t y => ‖X.L (t, y) (a (π₁ (t, y)))‖ ^ 2) =
          curveIntegral e X.σ X.foot (fun t y => ‖X.L (t, y) (a (X.π (t, y)))‖ ^ 2) ∧
        curveIntegral e₁ X.σ foot₁ (fun t y => ‖X.L' (t, y) (a (π₁ (t, y)))‖ ^ 2) =
          curveIntegral e X.σ X.foot (fun t y => ‖X.L' (t, y) (a (X.π (t, y)))‖ ^ 2) := by
    have h3 (p : ℝ × Y) (hp : p ∉ V) : a (π₁ p) = 0 := PiLp.ext fun j => ha0 ha _ j (hπ' _ hp j)
    have h4 (p : ℝ × Y) (h5 : X.σ p.1 p.2 = 0) (hp : p ∉ V) :
        X.L p (a (X.π p)) = 0 ∧ X.L' p (a (X.π p)) = 0 := apply_eq_zero h5 (hGV hp) (ha0 ha (X.π p))
    exact ⟨curveIntegral_eq hU hd h0 h1 hσ hV (fun p hp => by rw [hπ p hp]) fun p hp h5 => by
        simp [(h4 p h5 hp).1, h3 p hp],
      curveIntegral_eq hU hd h0 h1 hσ hV (fun p hp => by rw [hπ p hp]) fun p hp h5 => by
        simp [(h4 p h5 hp).2, h3 p hp]⟩
  refine { h with
    exists_isStripLift := h.exists_isStripLift.imp fun _ h => h.part (fun a ha z j hz =>
      hX.planeOperator_eq_zero hr ha hz) hU hn hd hσ hfoot h0 hR.eq_self h1 hV hG hπ hπ'
    integral_le := fun ha hac h3 => (h.integral_le ha hac h3).trans_eq ?_
    curveIntegral_value_le := fun ha hac h3 => ?_
    curveIntegral_edge_le := fun ha hac h3 h4 => ?_
    exists_eq := fun {t y} h3 {i} hi h4 => ?_ }
  · exact congrArg (Z.K * ·) (h2 h3).1.symm
  · exact (h2 h3).2.trans_le (h.curveIntegral_value_le ha hac h3)
  · exact (h2 h3).1.trans_le (h.curveIntegral_edge_le ha hac h3 h4)
  · have h5 : π₁ (t, y) = X.π (t, y) := hπ _ (of_not_not fun h => hπ' _ h i hi)
    rw [h5] at hi h4 ⊢
    exact h.exists_eq h3 hi h4

omit [CompactSpace Y] in
/-- **The modes of functions on a wide strip** are the same, and their supports are over `U`. -/
theorem WideCurve.IsWide.modes_part {X : WideCurve Y g} {Z : StripSize g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hU : IsSameOn he he₁ u u₁ 0 0 U) (hd : 0 < d) (hdX : 2 * d ≤ X.d)
    (h1 : ∀ p, ‖X.σ p.1 p.2‖ < d → X.σ (foot₁ p).1 (foot₁ p).2 = 0)
    (hV : ∀ p, ‖X.σ p.1 p.2‖ < d → foot₁ p ∈ V ∨ X.foot p ∈ V → foot₁ p = X.foot p ∧ p.2 ∈ U)
    (hG : closure {p | X.σ p.1 p.2 = 0 ∧ X.IsOverStrip Z p} ⊆ V)
    (hπ : ∀ p ∈ V, π₁ p = X.π p) (hπ' : ∀ p ∉ V, ∀ j, π₁ p ∉ stripPart Z.r X.Z Z.q' j)
    {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ j, tsupport (fun z => a z j) ⊆ stripPart Z.r X.Z Z.q' j) (κ' : ℝ) (f : ℂ → ℝ) (ρ : ℝ) :
    let M := unitMode he₁ u₁ X.v κ' f X.σ d foot₁ (fun t y => X.L (t, y) (a (π₁ (t, y)))) ρ
    let M' := unitComode he₁ u₁ κ' f X.σ d foot₁ (fun t y => X.L' (t, y) (a (π₁ (t, y)))) ρ
    M = mode he u κ' f ρ { X with d := d } a ∧ M' = comode he u κ' f ρ { X with d := d } a ∧
      tsupport (fun p : ℝ × Y => M p.1 p.2) ⊆ univ ×ˢ U ∧
      tsupport (fun p : ℝ × Y => M' p.1 p.2) ⊆ univ ×ˢ U := by
  replace hG := WideCurve.closure_valueZeros_subset hG
  have hR := hX.isCurveSetting.isRetraction
  have hσ : Continuous fun p : ℝ × Y => X.σ p.1 p.2 := hX.isTransverseSection.contMDiff.continuous
  have hdX' {p : ℝ × Y} (hp : ‖X.σ p.1 p.2‖ < d) : ‖X.σ p.1 p.2‖ < X.d := by linarith
  have hfoot : ContinuousOn X.foot {p | ‖X.σ p.1 p.2‖ < d} :=
    hR.contMDiffOn.continuousOn.mono fun p hp => hdX' hp
  have h0 (p : ℝ × Y) (hp : ‖X.σ p.1 p.2‖ < d) := hR.eq_zero p (hdX' hp)
  have ha0 (z : ℂ) (j : Fin g) (hj : z ∉ stripPart Z.r X.Z Z.q' j) : a z j = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun z => a z j) fun h => hj (ha j h)
  have h2 (Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
      (hΛ : ∀ p : ℝ × Y, p ∉ valueZeros X.σ (stripPart Z.r X.Z Z.q') X.π X.L X.L' →
        X.σ p.1 p.2 = 0 → Λ p (a (X.π p)) = 0) :
      spread X.σ d foot₁ (fun t y => Λ (t, y) (a (π₁ (t, y)))) =
        spread X.σ d X.foot (fun t y => Λ (t, y) (a (X.π (t, y)))) ∧
      tsupport (fun p : ℝ × Y => spread X.σ d X.foot
        (fun t y => Λ (t, y) (a (X.π (t, y)))) p.1 p.2) ⊆ univ ×ˢ U := by
    refine ⟨spread_eq hd h0 h1 (fun p hp h => (hV p hp h).1) (fun p hp => by rw [hπ p hp])
      fun p hp h => ⟨?_, hΛ p (fun h => hp (hG (subset_closure h))) h⟩, fun p hp => ?_⟩
    · rw [show a (π₁ p) = 0 from PiLp.ext fun j => ha0 _ j (hπ' _ hp j), map_zero]
    · have h2 : ‖X.σ p.1 p.2‖ < d := by
        refine lt_of_le_of_lt (closure_minimal (t := {p : ℝ × Y | ‖X.σ p.1 p.2‖ ≤ 2 * d / 3})
          (fun q hq => ?_) (isClosed_le hσ.norm continuous_const) hp) (by linarith)
        by_contra h3
        refine hq ?_
        change spread _ _ _ _ _ _ = 0
        rw [spread, tubeCutoff_eq_zero hd (not_le.1 h3).le, zero_smul]
      exact ⟨mem_univ _, (hV p h2 (.inr (foot_mem hσ hfoot h0 hG hΛ hp h2))).2⟩
  obtain ⟨h3, h4⟩ := h2 X.L fun p hp h => (apply_eq_zero h hp (ha0 (X.π p))).1
  obtain ⟨h5, h6⟩ := h2 X.L' fun p hp h => (apply_eq_zero h hp (ha0 (X.π p))).2
  have h7 := (modes_eq hU h3 h4 X.v κ' f ρ).1
  have h8 := (modes_eq hU h5 h6 X.v κ' f ρ).2
  exact ⟨h7.1, h8.1, h7.2, h8.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- **The part of a static curve** where functions on the strip have values is static. -/
theorem WideCurve.IsStatic.closure_isOverStrip_subset {X : WideCurve Y g} {Z : StripSize g} {c : ℝ}
    (hX : X.IsStatic c) : closure {p : ℝ × Y | X.σ p.1 p.2 = 0 ∧ X.IsOverStrip Z p} ⊆
      Prod.snd ⁻¹' closure {y | X.σ 0 y = 0 ∧ X.IsOverStrip Z (0, y)} := by
  refine (closure_mono fun p hp => ?_).trans (continuous_snd.closure_preimage_subset _)
  obtain ⟨h, j, b, h1, h2⟩ := hp
  have h3 : X.σ 0 p.2 = 0 := by rw [← hX.section_eq p.1, h]
  obtain ⟨h4, h5⟩ := hX.lift_eq p.1 p.2 h3
  rw [h4, h5] at h2
  refine ⟨h3, j, b, ⟨notMem_empty _, ?_⟩, h2⟩
  have h6 := hX.proj_eq p.1 p.2 h3 (h2.imp (fun h h' => h (by rw [h', zero_apply]))
    fun h h' => h (by rw [h', zero_apply]))
  have h7 := h1.2
  rwa [h6] at h7

end SeibergWitten.VortexSurface
