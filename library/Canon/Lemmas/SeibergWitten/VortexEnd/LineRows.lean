/-
Operators on paths with equations for clocks near exact solutions.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LinePairs
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart
import Canon.Lemmas.SeibergWitten.VortexSurface.PairOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.RowsOfClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedClocks

/-!
# Clocks near exact solutions

The solutions of the Seiberg-Witten equations with vortices along a surface are found near explicit
pairs. The linearised equations at these pairs and clocks are operators on paths. We replace the
clocks by the modes of their normal fields, which may belong together for the complex structure.

## Main definition

* `SeibergWitten.VortexEnd.HaveSameSigns`: fields that may be replaced in further equations.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.eventually_exists_eq_of_rows`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open private StillSet.exists_tsupport_clockField_subset from
  Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMovingStart
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The field of a clock does not vanish where its normal field does not. -/
private theorem mem_tsupport_clockField {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {b : ℝ → ℝ}
    {η : Y → Fin 3 → ℝ} {t : ℝ} {y : Y} (h : clockNormal he u v σ b η t y ≠ 0) :
    (t, y) ∈ tsupport fun p : ℝ × Y => clockField he b η p.1 p.2 := by
  refine subset_tsupport _ fun h0 => h ?_
  have h1 : (2 * b t) • imQ (fun k => frameCurl he (fun i y => η y i) k y) = 0 :=
    congrArg (fun V : SpinorPair => V.fst) h0
  rcases smul_eq_zero.1 h1 with h2 | h2
  · rw [clockNormal, (mul_eq_zero.1 h2).resolve_left two_ne_zero, zero_smul]
  · simp [clockNormal, h2, VortexSurface.pathDeriv, alphaPart]

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- In operators on paths with the pair `(A, φ)`, the further equations for the fields `W` may be
replaced by those for any `a i` near `G i`: the operator stays invertible, and its sign is the same
for all orientations. -/
def HaveSameSigns {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (ε : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) {n : ℕ}
    (W G : Fin n → ℝ → Y → SpinorPair) : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {β : ℝ →ᵇ H →L[ℝ] H},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    IsPairOperator he u ι R β A φ → ∀ {a : Fin n → SquarePaths H}
      {S S' : SquarePaths H × (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
    (∀ i, ‖a i - ι (G i)‖ ≤ ε) → (∀ x, S x = (greenOperator R β x.1, fun i => ⟪ι (W i), R x.1⟫)) →
    (∀ x, S' x = (greenOperator R β x.1, fun i => ⟪a i, R x.1⟫)) → S.IsInvertible →
    ∀ {𝒟 : Set (PathOperator H)} {τ : BorderFunction (SquarePaths H) (SquarePaths H)},
      Orients 𝒟 τ → greenOperator R β ∈ 𝒟 → S'.IsInvertible ∧ τ S' = τ S

/-- **The clocks may be replaced by modes** near explicit pairs, if their number is even. The
operator with the new equations has the same sign. The modes of two clocks may belong together for
the complex structure. -/
theorem StillSet.HasSurface.eventually_exists_eq_of_rows {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → Even n → (∀ i, ContDiff ℝ ∞ (b i) ∧
        HasCompactSupport (b i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧
        Disjoint (tsupport (η i)) N.carrier ∧ ∀ j s, T j (s, 0) ∉ tsupport (η i)) →
      ∀ᶠ l in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0, ∀ {ε : ℝ}
        {w : ℝ → ℝ → Y → Fin 3 → ℝ} {x y : ℝ → MonopoleFloer.Field Y}
        {z : ℝ → ℝ → MonopoleFloer.Field Y}
        (s : N.LineStart f ε v μ T k m m' ν a a' σ₀ b η w x y z), ε ≤ ε₀ → s.l = l → s.ε' = ε' →
        s.S = S → s.r = r →
        let G i ρ := unitMode he u v (1 / 2) f s.σ s.d s.foot (clockNormal he u v s.σ (b i) (η i)) ρ
        (∀ i j, (∀ p ∈ interior (simpleRegion T k m m' (s.S + s.l) s.r (1 / 2) \
            {p | p.2 ∈ interior N.carrier}), s.σ p.1 p.2 = 0 →
              clockNormal he u v s.σ (b j) (η j) p.1 p.2 =
                -(clockNormal he u v s.σ (b i) (η i) p.1 p.2 * imQ (direction he u p.2))) →
          Tendsto (fun ρ => pathMean e fun t y =>
            turnPair (v t y) (direction he u y) (G i ρ t y) + G j ρ t y) atTop (𝓝 0)) ∧
        (∀ i, ∀ {β : ℝ → Y → ℝ}, HasBoundedDerivs e β → (∀ t, ∀ y ∈ tsupport (η i), β t y = 0) →
          Tendsto (fun ρ => pathMean e fun t y => β t y • G i ρ t y) atTop (𝓝 0)) ∧
        ∃ ε₁ > 0, ∀ᶠ ρ in atTop, (∀ i, IsTestField univ (G i ρ)) ∧ HaveSameSigns he u ε₁ (s.A ρ)
          (s.φ ρ) (fun i => clockField he (b i) (η i)) fun i => G i ρ := by
  obtain ⟨ε₀, η₀, hε₀, hη₀, H⟩ :=
    StillSet.HasSurface.exists_pathMean_le_of_isInvertibleWith (Y := Y) one_half_pos
  refine ⟨ε₀, η₀, hε₀, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ n b η} h hχ hν hres hI hn hb => ?_⟩
  obtain ⟨K₀, hI⟩ := hI
  obtain ⟨ε₁, l₀, hε₁, H⟩ :=
    H hu0 hu hχ h hf hν hres hI fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.1⟩
  choose S₁ r₁ hr₁ hc using fun i => StillSet.exists_tsupport_clockField_subset (he := he) (N := N)
    (T := T) (k := k) (m := m) (m' := m') (hb i).2.1 (hb i).2.2.2.1 (hb i).2.2.2.2
  obtain ⟨S₂, hS₂⟩ := Finite.exists_le S₁
  filter_upwards [eventually_ge_atTop l₀, eventually_ge_atTop 0] with l hl hl0
  obtain ⟨S₀, H⟩ := H l hl
  filter_upwards [Ioc_mem_nhdsGT hε₁] with ε' hε'
  filter_upwards [eventually_ge_atTop S₀, eventually_ge_atTop S₂] with S hS hS'
  obtain ⟨r₀, hr₀, H⟩ := H S hS
  filter_upwards [Ioc_mem_nhdsGT hr₀, (eventually_all.2 fun i => eventually_le_nhds
    (hr₁ i)).filter_mono nhdsWithin_le_nhds] with r hr hr' ε w x y z s hε h1 h2 h3 h4
  subst h1 h2 h3 h4
  replace hc (i : Fin n) := hc i (s.S + s.l) s.r (1 / 2) (by linarith [hS₂ i]) (hr' i)
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  have hμσ : ∃ M, ∀ p ∈ simpleRegion T k m m' (s.S + s.l) s.r (1 / 2) \
      {p | p.2 ∈ interior N.carrier}, |μ p.1 p.2 - 1| ≤ M * ‖s.σ p.1 p.2‖ ^ 2 := by
    obtain ⟨M, hM⟩ := h.exists_abs_sub_le
    obtain ⟨C, hC, h1⟩ := s.isPositiveMultiple.exists_norm_le
    refine ⟨|M| * C ^ 2, fun p hp => ?_⟩
    refine ((hM p.1 p.2 fun h1 => hp.2 (h.subset_interior h1)).trans (mul_le_mul_of_nonneg_right
      (le_abs_self M) (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (h1 p hp).1
  obtain ⟨K₁, δ₁, ρ₁, hδ₁, H⟩ := H s.r s.ε' s.d s.σ s.P s.B s.foot s.R hr.1 hr.2 s.isCurveSetting
    s.isTransverseSection s.isPositiveMultiple s.isJoined.toIsContinued ∅ (by simp) s.K 1 0 one_pos
  obtain ⟨ε₂, hε₂, ρ₂, h1⟩ := s.isCurveSetting.exists_eq_of_rows s.isTransverseSection hf
    one_half_pos h.isSteady_length.toHasBoundedDerivs hm₀ hμm hμσ hn (b := b) (η := η)
    (fun i => ⟨(hb i).1, (hb i).2.1, (hb i).2.2.1, hc i⟩) K₁
  have hk (i : Fin n) := (isTestField_clockField (he := he) (hb i).1 (hb i).2.1
    (hb i).2.2.1).2.1.isCompact
  have hq (i : Fin n) := isTestField_clockNormal s.isTransverseSection.contMDiff
    (contMDiff_direction he u hu hu0) s.isCurveSetting.contMDiff (hb i).1 (hb i).2.1 (hb i).2.2.1
  have hlim {V : ℝ → ℝ → Y → SpinorPair} (h : ∃ C, ∀ ρ, 1 ≤ ρ → pathMean e (V ρ) ≤ C / ρ) :
      Tendsto (fun ρ => pathMean e (V ρ)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := h
    exact squeeze_zero' (.of_forall fun ρ => pathMean_nonneg _)
      ((eventually_ge_atTop 1).mono hC) (tendsto_const_nhds.div_atTop tendsto_id)
  refine ⟨fun i j hij => hlim ?_, fun i β hβ hβη => hlim ?_, ε₂, hε₂, ?_⟩
  · have hout (i : Fin n) {t : ℝ} {y : Y} (h : (t, y) ∉ interior (simpleRegion T k m m' (s.S + s.l)
        s.r (1 / 2) \ {p | p.2 ∈ interior N.carrier})) :
        clockNormal he u v s.σ (b i) (η i) t y = 0 :=
      by_contra fun h1 => h (hc i (mem_tsupport_clockField h1))
    refine s.isCurveSetting.exists_pathMean_turnPair_add_le s.isTransverseSection hf one_half_pos
      (hk i) (hc i) (hq i) (fun t y _ => mem_tsupport_clockField) fun t y h0 => ?_
    by_cases h1 : (t, y) ∈ interior (simpleRegion T k m m' (s.S + s.l) s.r (1 / 2) \
      {p | p.2 ∈ interior N.carrier})
    exacts [hij _ h1 h0, by rw [hout i h1, hout j h1, zero_mul, neg_zero]]
  · refine s.isCurveSetting.exists_pathMean_smul_unitMode_le s.isTransverseSection hf one_half_pos
      (hk i) (hc i) (hq i) (fun t y _ => mem_tsupport_clockField) hβ fun t y _ => ?_
    by_cases h1 : clockNormal he u v s.σ (b i) (η i) t y = 0
    · rw [h1, smul_zero]
    · rw [hβη t y (mem_tsupport_of_clockNormal_ne_zero h1).2, zero_smul]
  filter_upwards [s.eventually_isStart, eventually_ge_atTop ρ₁, eventually_ge_atTop ρ₂,
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun ρ : ℝ => s.C / ρ) atTop
      _).eventually_le_const (lt_min hδ₁ one_pos)] with ρ h2 hρ₁ hρ₂ hρ₃
  obtain ⟨hρ₃, hρ₄⟩ := le_min_iff.1 hρ₃
  obtain ⟨hG, -, hV⟩ := H ρ (s.A ρ) (s.φ ρ) hρ₁ ((h2.2.1.mono hρ₃).of_le hε hε'.2 le_rfl)
  refine ⟨hG, fun {H} _ _ _ {ι' R β} hι hR {a S S'} ha hS hS' i 𝒟 τ hτ h𝒟 => ?_⟩
  exact h1 ρ (s.A ρ) (s.φ ρ) hρ₂ h2.2.1.contMDiff_form h2.2.1.contMDiff_spinor
    (fun p hp => (h2.2.1.mono hρ₄).norm_sub_le p hp.1 hp.2) hG hV hι hR.dense hR.apply_eq ha hS
      hS' i hτ h𝒟

end SeibergWitten.VortexEnd
