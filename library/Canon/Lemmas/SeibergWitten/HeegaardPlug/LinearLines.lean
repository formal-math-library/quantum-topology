/-
The linearised Seiberg-Witten equations near the lines in a plug are nearly complex linear.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitDeriv
import Canon.Lemmas.SeibergWitten.VortexEnd.LinearClass
import Canon.Lemmas.SeibergWitten.VortexEnd.LineClasses
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStructure
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldSpinor

/-!
# The equations near the lines in a plug

Two copies of a manifold exchange the fields in the handles of a plug, and elsewhere they turn the
fields by the direction of a moving field. For this the linearised Seiberg-Witten equations at the
explicit pairs of a line have to be nearly complex linear where something is turned. We prove this
for the surfaces of lines, if the derivatives of the moving field along them are bounded.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.spinor_eq_zero`: the linearised equation
  of a surface near the short orbit.
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.exists_isLinearClass`: the equations
  near the lines.
-/

open Complex SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **Near the short orbit** the linearised equation of a surface is complex linear. -/
theorem AlignedField.SolvableSurface.spinor_eq_zero (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {d' : ℝ} {foot : ℝ × M → ℝ × M}
    {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting he u R.unit Ω σ P' B' d' foot R')
    {p : ℝ × M} (hp : p ∈ interior Ω) (hpR : p.2 ∈ R.tube.image R.radius) (h0 : σ p.1 p.2 = 0) :
    B' p.1 p.2 = 0 := by
  obtain ⟨⟨t, z⟩, hz, h1⟩ := hpR
  obtain ⟨l, hl⟩ := F.short_rotation
  let ν₀ := F.short.rotation 0
  let x : ℂ := exp (-(ν₀ * t * I)) * z
  have hx : ‖x‖ < R.radius := by
    have h2 : -(ν₀ * t * I : ℂ) = (-(ν₀ * t) : ℝ) * I := by push_cast; ring
    rwa [norm_mul, h2, norm_exp_ofReal_mul_I, one_mul]
  have h2 : R.tube.flatBox ν₀ (⟨p.1, t⟩, x) = p := by
    refine Prod.ext rfl ?_
    rw [← h1]
    change R.tube (t, exp (ν₀ * t * I) * (exp (-(ν₀ * t * I)) * z)) = R.tube (t, z)
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hV : IsOpen {c : ℂ × ℂ | ‖c.2‖ < R.tube.radius ∧ |c.1.im - t| < R.tube.period / 2} :=
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
  have hT (s : ℝ) : R.tube.IsAdapted he u (R.unit s) 0 := R.hasSurface.isAdapted () s
  have hν (s : ℝ) : R.tube.rotation s = ν₀ ∧ R.tube.shear s = 0 :=
    ⟨(hl s).trans (hl 0).symm, F.short_shear s⟩
  have h3 := hS.spinor_eq_zero hV (LinearTube.isBox_flatBox (he := he) hν (hT 0).field_eq t)
    (x := (⟨p.1, t⟩, x)) ⟨hx, by simpa using half_pos R.tube.period_pos⟩ ?_ (by rwa [h2])
    (by rwa [h2])
  · rwa [h2] at h3
  · rw [h2]
    filter_upwards [continuous_snd.continuousAt.eventually ((R.tube.isOpen_image he le_rfl).mem_nhds
      (show p.2 ∈ R.tube.image R.tube.radius from ⟨_, hz, h1⟩))] with q hq
    obtain ⟨a, ha, h4⟩ := hq
    exact ⟨by rw [← h4, (hT q.1).field_eq a ha, (hT 0).field_eq a ha], fun _ => rfl⟩

end

/-- **The linearised equations near the explicit pairs of a line are nearly complex linear**, where
the fields are turned by the direction of the moving field. The terms that are not complex linear
are bounded by the derivatives of this field along the surface. -/
theorem AlignedField.SolvableSurface.exists_isLinearClass {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ C ≥ (0 : ℝ), ∀ {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
      [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
      {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
      {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
      {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {ε₁ : ℝ} {x₁ x₂ : ℝ → MonopoleFloer.Field M}
      {z : ℝ → ℝ → MonopoleFloer.Field M} (Λ : R.LineStart f ε₁ x₁ x₂ z) {s : FineScale w d},
      s.right + s.room ≤ B → H.core < B → 4 * Λ.r < R.radius →
      (∀ y ∈ R.still.carrier, N.exchangeAngle s y ≠ 0 → y ∈ interior R.still.core) →
      -- the weight
      ∀ {θ : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ → (∀ y ∈ R.still.carrier, θ y = 0) →
      (∀ y ∈ R.tube.image R.radius, θ y = 0) →
      -- the surface
      ∀ {r c₀ : ℝ} {Ω : Set (ℝ × M)}, Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k)
        (fun _ => k) (fun _ => m) (Λ.S + Λ.l) Λ.r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier} →
      (∀ p ∈ R.surface ∩ interior Ω, θ p.2 ≠ 0 → N.exchangeAngle s p.2 ≠ 0 →
        (∀ i, ‖imQ (fieldDeriv he (R.field p.1).field p.2 i)‖ ≤ r) ∧
          ‖imQ (deriv (fun t => (R.field t).field p.2) p.1)‖ ≤ r) →
      (∀ p ∈ R.surface ∩ interior Ω, θ p.2 ≠ 1 → N.exchangeAngle s p.2 ≠ 0 →
        p.2 ∉ R.tube.image R.radius → Λ.σ p.1 p.2 = 0 → Λ.B p.1 p.2 = 0) → C * r ≤ c₀ → 0 ≤ c₀ →
      ∀ ε₂ : ℝ, WideCurve.IsLinearClass he u c₀ (fun y => Real.sin (N.exchangeAngle s y))
        (fun t => N.exchangeUnit (R.field t).field) (fun _ => θ) (Λ.IsStart ε₂) := by
  obtain ⟨C, hC, hlin⟩ := StillSet.HasSurface.exists_isLinearClass hf one_half_pos
  refine ⟨2 + 16 * C, by positivity, ?_⟩
  intro M S _ _ _ _ _ _ _ _ _ g o ι a b c thin T L w d F A H P ν ε δ μ B N e he u G₁ G₂ k m n δ₁ η₁
    R ε₁ x₁ x₂ z Λ s hB hH hr hcore θ hθ hθN hθT r c₀ Ω hΩ h₁ h₀ hc hc₀ ε₂
  have hS := Λ.isCurveSetting
  rw [← hΩ] at hS
  have hn1 (y : M) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hB' : 1 / 10 < B := by linarith [s.right_pos, s.room_pos, s.nine_le_room]
  have hs {y : M} (hy : Real.sin (N.exchangeAngle s y) ≠ 0) : N.exchangeAngle s y ≠ 0 :=
    fun h => hy (by rw [h, Real.sin_zero])
  have hcut {y : M} (hy : Real.sin (N.exchangeAngle s y) ≠ 0) : N.zeroCutoff y = 1 :=
    AlignedField.zeroCutoff_eq_one_of_exchangeAngle hB (hs hy)
  have hfield {t : ℝ} {y : M} (hy : Real.sin (N.exchangeAngle s y) ≠ 0) :
      (R.field t).field y ≠ 0 := fun h =>
    AlignedField.notMem_tsupport_zeroCutoff (by linarith) hH (R.eq_zero hn1 h)
      (subset_tsupport _ (by rw [Function.mem_support, hcut hy]; exact one_ne_zero))
  refine hlin R.hasSurface Λ.l_pos Λ.r_pos (fun _ => hr) hΩ hS Λ.isTransverseSection
    (hΩ ▸ Λ.isPositiveMultiple) (fun δ ρ A φ h => h)
    (R.isSteady_exchangeUnit hn1 hB' hH).toHasBoundedDerivs
    (fun t y hy => AlignedField.dotProduct_exchangeUnit (hcut hy) (hfield hy))
    (fun t y hyV hy => ?_) (fun t y hyV hy => ?_) (fun y hyN hy => hcore y hyN (hs hy)) hθ hθN
    (fun _ => hθT) hc₀ (fun p hp h0 hpθ hps => ?_) fun p hp h0 hpθ hps => ?_
  · have h1 := R.isFilled t
    rw [AlignedField.exchangeUnit_congr (h1.pos y) (h1.field_eq y hyV), AlignedField.exchangeUnit,
      hcut hy, h1.dotProduct_self, Real.sqrt_one, div_one, one_smul]
  · have h1 : 0 < √((R.field t).field y ⬝ᵥ (R.field t).field y) :=
      Real.sqrt_pos.2 (by simpa using Matrix.dotProduct_star_self_pos_iff.2 (hfield hy))
    refine ⟨_, h1, ?_⟩
    rw [AlignedField.exchangeUnit, hcut hy, one_div, smul_inv_smul₀ h1.ne',
      R.field_eq t y (.inl (interior_subset (R.hasSurface.subset_interior hyV)))]
  · obtain ⟨h1, h2, h2'⟩ := AlignedField.SolvableSurface.norm_fieldDeriv_unit_le Λ
      (hΩ ▸ interior_subset hp) h0 fun h => hpθ (hθT _ h)
    obtain ⟨h6, h6'⟩ := h₁ p ⟨h1, hp⟩ hpθ (hs hps)
    have h3 := norm_geometryTerm_le (he := he) hS.contMDiff (-1) (hS.dotProduct_self p.1 p.2)
    have h4 := hS.norm_spinor_le hp h0
    rw [Fin.sum_univ_three] at h3 h4
    rw [abs_neg, abs_one, one_mul] at h3
    have h7 (i : Fin 3) := (h2 i).trans (h6 i)
    have h5 := mul_le_mul_of_nonneg_left (h4.trans (show _ ≤ 16 * r by
      linarith [h7 0, h7 1, h7 2])) hC
    linarith [h7 0, h7 1, h7 2]
  · by_cases hpT : p.2 ∈ R.tube.image R.radius
    · exact R.spinor_eq_zero hS hp hpT h0
    · exact h₀ p ⟨(AlignedField.SolvableSurface.norm_fieldDeriv_unit_le Λ (hΩ ▸ interior_subset hp)
        h0 hpT).1, hp⟩ hpθ (hs hps) hpT h0

end SeibergWitten.HeegaardPlug
