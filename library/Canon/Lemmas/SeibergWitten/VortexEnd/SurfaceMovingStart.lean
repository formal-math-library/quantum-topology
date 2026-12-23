/-
Approximate solutions of the Seiberg-Witten equations along surfaces, with uniform estimates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TubeDiscs
import Canon.Lemmas.SeibergWitten.VortexEnd.InvertibleEstimate
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceMass
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSquares
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceStartExists
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockTime
import Canon.Lemmas.SeibergWitten.VortexSurface.ConcentratedModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStart
import Canon.Lemmas.SeibergWitten.VortexSurface.DualBound
import Canon.Lemmas.SeibergWitten.VortexSurface.PathColumns
import Canon.Lemmas.SeibergWitten.ZeroLine.PieceCover

/-!
# Approximate solutions along surfaces, with uniform estimates

The perturbation of the Seiberg-Witten equations is a large multiple of a field that moves in time
and has zeros, and comes to rest. Along a surface between the zeros and the multiple orbits the
linearised equation can be solved. Then there are approximate solutions with vortices along this
surface at which the linearised equations are uniformly onto, and clocks control their kernel.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart`: the
  estimates.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_isMovingStart`: the approximate solutions.
-/


open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- Clocks off the multiple orbits and the set where the field does not move. -/
private theorem StillSet.exists_tsupport_clockField_subset
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} [Finite ι] {N : StillSet he u J}
    {T : ι → LinearTube e} {k m m' : ι → ℕ} {b : ℝ → ℝ} {η : Y → Fin 3 → ℝ}
    (hb : HasCompactSupport b) (hη : Disjoint (tsupport η) N.carrier)
    (hT : ∀ i s, T i (s, 0) ∉ tsupport η) : ∃ S₀ r₀ : ℝ, 0 < r₀ ∧ ∀ S r a, S₀ ≤ S → r ≤ r₀ →
      tsupport (fun p : ℝ × Y => clockField he b η p.1 p.2) ⊆
        interior (simpleRegion T k m m' S r a \ {p | p.2 ∈ interior N.carrier}) := by
  obtain ⟨S₀, hS₀⟩ := hb.isCompact.isBounded.exists_norm_le
  have h1 (i : ι) := (T i).eventually_forall_notMem_image (isClosed_tsupport η).isCompact
    fun y hy h => by
      obtain ⟨p, hp, rfl⟩ := h
      exact hT i p.1 (by rwa [← show p.2 = 0 from hp])
  obtain ⟨δ, hδ0, hδ, hδT⟩ : ∃ δ > 0, (∀ i, ∀ y ∈ tsupport η, y ∉ (T i).image δ) ∧
      ∀ i, δ < (T i).radius :=
    (eventually_mem_nhdsWithin.and ((eventually_all.2 h1).and
      ((eventually_all.2 fun i => eventually_lt_nhds (T i).radius_pos).filter_mono
        nhdsWithin_le_nhds))).exists
  refine ⟨S₀ + 1, δ / 2, by positivity, fun S r a hS hr => ?_⟩
  have h2 : IsClosed (N.carrier ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ δ / 2}) :=
    N.isClosed_carrier.union (isClosed_iUnion_of_finite fun i =>
      (T i).isClosed_image_le (by linarith [hδT i]))
  have h3 : IsOpen ({p : ℝ × Y | |p.1| < S} ∩
      {p | p.2 ∉ N.carrier ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ δ / 2}}) :=
    (isOpen_lt continuous_fst.abs continuous_const).inter (h2.isOpen_compl.preimage continuous_snd)
  refine Subset.trans ?_ (interior_maximal ?_ h3)
  · refine (closure_minimal (t := tsupport b ×ˢ tsupport η) (fun p hp => ?_)
      ((isClosed_tsupport b).prod (isClosed_tsupport η))).trans fun p hp => ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      rcases not_and_or.1 h with h | h
      · simp only [clockField, image_eq_zero_of_notMem_tsupport h]
        simp
      · have h3 : (fun k => frameCurl he (fun i y => η y i) k p.2) = 0 := funext fun k => by
          rw [frameCurl_congr he (μ' := fun _ _ => 0) fun l => ?_]
          · simp [frameCurl, FrameHodge.frameDeriv_constant]
          · exact (notMem_tsupport_iff_eventuallyEq.1 h).mono fun y hy => congrFun hy l
        simp only [clockField, h3]
        simp [show imQ 0 = 0 from imQCLM.map_zero]
    · exact (hS₀ _ hp.1).trans_lt (by linarith)
    · rintro (h | h)
      · exact disjoint_left.1 hη hp.2 h
      · obtain ⟨i, q, hq, h⟩ := mem_iUnion.1 h
        exact hδ i p.2 hp.2 ⟨q, (show ‖q.2‖ ≤ δ / 2 from hq).trans_lt (by linarith), h⟩
  · rintro p ⟨h3, h4⟩
    have h3 := abs_lt.1 (show |p.1| < S from h3)
    refine ⟨fun i => ⟨fun _ h5 => h4 (.inr (mem_iUnion.2 ⟨i, ?_⟩)), fun _ h5 => by linarith,
      fun _ h5 => by linarith⟩, fun h5 => h4 (.inl (interior_subset h5))⟩
    obtain ⟨q, hq, h⟩ := h5
    exact ⟨q, ((show ‖q.2‖ < r from hq).trans_le hr).le, h⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **Uniform estimates for approximate solutions along a surface**, for all large perturbations.
They hold for all approximate solutions near vortices along the surface that come to rest. -/
theorem StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    ∃ ε₀ η₀ : ℝ, 0 < ε₀ ∧ 0 < η₀ ∧ ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.IsSlow 1 →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧ Disjoint (tsupport (η i)) N.carrier ∧
        (∀ j s, T j (s, 0) ∉ tsupport (η i)) ∧ clockField he (b i) (η i) ≠ 0) →
      ∀ᶠ L in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∀ {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
          IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
          (∀ j, IsSteady e (![σ, P, B] j)) → IsPositiveMultiple Ω ε' σ₀ σ →
          N.IsJoined (interior N.carrier) v μ σ P B → ∀ M D : ℝ, ∃ K : ℝ, ∀ C τ : ℝ, 0 < τ →
            ∃ ρ₀ : ℝ, ∀ (ε ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]), ε ≤ ε₀ → ρ₀ ≤ ρ →
              N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w →
              ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
              (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
                ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ) ∧ A (s * t) = A (s * ρ ^ τ) ∧
                  φ (s * t) = φ (s * ρ ^ τ)) →
              (∀ t y, ‖w t y‖ ≤ D * ρ ^ 2 ∧ ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2) →
              IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S L r (C / ρ) ε ε' M f σ P B a a' A φ →
              (∀ t y, ‖A t y‖ ≤ C * ρ ∧ ‖φ t y‖ ≤ C * ρ ∧ ‖pathError he u w A φ t y‖ ≤ C) →
              (∀ s : ℝ, (by
                first
                  | exact windowMean e (pathError he u w A φ) s ≤ C / ρ
                  | exact windowMean e s (pathError he u w A φ) ≤ C / ρ : Prop)) →
              ∃ v' m₁ : ℝ → Y → Fin 3 → ℝ,
                IsMovingStart he u w v' m₁ K τ ρ (fun _ _ => 1)
                  (fun i => clockField he (b i) (η i)) A φ ∧ HasColumns he u n A φ := by
  have hκ : (0 : ℝ) < 1 / 2 := one_half_pos
  obtain ⟨ε₁, hε₁, Hs⟩ := StillSet.exists_hasSmallSquares (Y := Y) hκ hf
  obtain ⟨ε₂, η₀, hε₂, hη₀, Hl⟩ :=
    StillSet.HasSurface.exists_pathMean_le_of_isInvertibleWith (Y := Y) hκ
  obtain ⟨ε, hε, hε1, hε2, hε4⟩ : ∃ ε > 0, ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ 1 / 32 :=
    ⟨min ε₁ (min ε₂ (1 / 32)), by positivity, by simp⟩
  refine ⟨ε, η₀, hε, hη₀, fun {e he u} hu0 hu {J ι} _ _
    {N χ v μ T k m m' ν V Z a a' σ₀ n b η} h hN hχ hν hres hI hb => ?_⟩
  obtain ⟨K₀, hI⟩ := hI
  obtain ⟨ε₃, l, hε₃, Hl⟩ := Hl hu0 hu hχ h hf hν hres hI fun i =>
    ⟨(hb i).1, (hb i).2.1, (hb i).2.2.1⟩
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop l] with L hL4 hlL
  obtain ⟨S₁, Hl⟩ := Hl L hlL
  obtain ⟨S₂, ε₄, hε₄, Hs⟩ := Hs hu0 hu h hN hL4
  obtain ⟨S₃, ε₅, hε₅, Hm⟩ := h.exists_pathMean_localScale_le hu hu0 hN hκ hf hL4 (ε := ε)
    (by rw [mul_one_div_cancel two_ne_zero, Real.sqrt_one]; linarith)
  obtain ⟨ε₀, hε₀, hε03, hε04, hε05, hε01⟩ : ∃ ε₀ > 0, ε₀ ≤ ε₃ ∧ ε₀ ≤ ε₄ ∧ ε₀ ≤ ε₅ ∧ ε₀ ≤ 1 :=
    ⟨min ε₃ (min ε₄ (min ε₅ 1)), by positivity, by simp⟩
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε' hε'
  choose S₅ r₅ hr₅ Hc using fun i => StillSet.exists_tsupport_clockField_subset (he := he) (N := N)
    (T := T) (k := k) (m := m) (m' := m') (hb i).2.1 (hb i).2.2.2.1 (hb i).2.2.2.2.1
  obtain ⟨S₆, hS₆⟩ := Finite.exists_le S₅
  obtain ⟨S₀, hS₀⟩ : ∃ S₀, S₁ ≤ S₀ ∧ S₂ ≤ S₀ ∧ S₃ ≤ S₀ ∧ S₆ ≤ S₀ :=
    ⟨max S₁ (max S₂ (max S₃ S₆)), by simp⟩
  filter_upwards [eventually_ge_atTop S₀] with S hS
  obtain ⟨r₁, hr₁, Hl⟩ := Hl S (hS₀.1.trans hS)
  obtain ⟨r₂, hr₂, Hs⟩ := Hs S (hS₀.2.1.trans hS)
  obtain ⟨r₃, hr₃, Hm⟩ := Hm S (hS₀.2.2.1.trans hS)
  obtain ⟨r₀, hr₀, hr01, hr02, hr03, hr05, hrT⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ r₀ ≤ r₂ ∧ r₀ ≤ r₃ ∧
      (∀ i, r₀ ≤ r₅ i) ∧ ∀ i, r₀ ≤ (T i).radius / 2 := by
    have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ (∀ i, r ≤ r₅ i) ∧
        ∀ i, r ≤ (T i).radius / 2 :=
      (eventually_le_nhds hr₁).and ((eventually_le_nhds hr₂).and ((eventually_le_nhds hr₃).and
        ((eventually_all.2 fun i => eventually_le_nhds (hr₅ i)).and
          (eventually_all.2 fun i => eventually_le_nhds (half_pos (T i).radius_pos)))))
    have h2 := h1.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
    exact (eventually_mem_nhdsWithin.and h2).exists
  filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
  intro Ω σ P B d foot R hS hσt hs h0 hj M D
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  have hμσ : ∃ M, ∀ p ∈ simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier},
      |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨M, hM⟩ := h.exists_abs_sub_le
    obtain ⟨C, hC, h11⟩ := h0.exists_norm_le
    refine ⟨|M| * C ^ 2, fun p hp => ?_⟩
    refine ((hM p.1 p.2 fun h1 => hp.2 (h.subset_interior h1)).trans (mul_le_mul_of_nonneg_right
      (le_abs_self M) (sq_nonneg _))).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact (h11 p hp).1
  obtain ⟨K₁, δ₁, ρ₁, hδ₁, Hl⟩ :=
    Hl r ε' d σ P B foot R hr.1 (hr.2.trans hr01) hS hσt h0 hj.toIsContinued ∅ (by simp) M 1 0
      one_pos
  have hσ := hS.isNormalSection
  obtain ⟨K₂, Hs⟩ := Hs hr.1 (hr.2.trans hr02) hσt hσ hs hS.isRetraction h0 hj.toIsContinued M
  obtain ⟨K₃, ρ₃, Hm⟩ :=
    Hm hr.1 (hr.2.trans hr03) hσ (max D M)
  obtain ⟨K₄, ρ₄, Hφ⟩ := h.exists_norm_spinor_le hN hκ hf hu hu0 (S := S) (l := L) (r := r)
    (ε := ε) (ε' := ε') (K := M) (by linarith) (fun i => by linarith [hr.2, hrT i]) hσ
    (by linarith) (hε'.2.trans hε01)
  obtain ⟨K₅, ρ₅, Hc⟩ := hS.exists_fixesTime hf hκ h.isSteady_length.toHasBoundedDerivs hm₀ hμm hμσ
    hσt (fun i => (hb i).1) (fun i => (hb i).2.1) (fun i => (hb i).2.2.1)
      (fun i => Hc i (S + L) r (1 / 2) (by linarith [hS₆ i]) (hr.2.trans (hr05 i)))
        (fun i => (hb i).2.2.2.2.2) (|K₁| * (n + 1))
  obtain ⟨K, hK1, hK₁, hK₂, hK₃, hK₄, hK₅, hKD⟩ : ∃ K, 1 ≤ K ∧ K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K ∧ K₄ ≤ K ∧
      K₅ ≤ K ∧ D ≤ K := ⟨max 1 (max K₁ (max K₂ (max K₃ (max K₄ (max K₅ D))))), by simp⟩
  refine ⟨K, fun C τ hτ => ?_⟩
  obtain ⟨ρ₂, Hs⟩ := Hs τ hτ
  have hρτ := tendsto_rpow_atTop hτ
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and ((eventually_ge_atTop ρ₁).and
    ((eventually_ge_atTop ρ₂).and ((eventually_ge_atTop ρ₃).and ((eventually_ge_atTop ρ₄).and
      ((eventually_ge_atTop ρ₅).and ((eventually_ge_atTop C).and
        ((eventually_ge_atTop (C / δ₁)).and ((hρτ.eventually_ge_atTop C).and
          (hρτ.eventually_ge_atTop (2 * K ^ 2)))))))))))
  refine ⟨ρ₀, fun ε₆ ρ w A φ hε₆ hρ hw hws hwe hwD hA hAC hE => ?_⟩
  obtain ⟨h1, hρ₁, hρ₂, hρ₃, hρ₄, hρ₅, hρC, hρδ, hCτ, hKτ⟩ := hρ₀ ρ hρ
  have hρ0 : 0 < ρ := by linarith
  replace hA := hA.of_le hε₆ le_rfl le_rfl
  obtain ⟨v', m₁, hv', hvm, hm₁, hve, Hs⟩ := Hs ρ hρ₂
  have hw1 : N.IsPerturbation v μ (1 / 2) ρ 1 0 w := { hw with
    norm_sub_le := fun t y hy => (hw.norm_sub_le t y hy).trans (inv_le_one_of_one_le₀ h1)
    norm_sub_field_le := fun t y hy =>
      (hw.norm_sub_field_le t y hy).trans (inv_le_one_of_one_le₀ h1) }
  have hA1 := hA.mono ((div_le_one hρ0).2 hρC)
  obtain ⟨hG, hc, hV⟩ := Hl ρ A φ hρ₁ ((hA.mono ((div_le_comm₀ hρ0 hδ₁).2 hρδ)).of_le hε2
    (hε'.2.trans hε03) le_rfl)
  replace hc (U : ℝ → Y → SpinorPair) (hU' : IsTestField univ U) (c : Fin n → ℝ) :=
    hc U 0 c 0 hU' .zero
  simp only [Pi.zero_apply, add_zero, mul_zero,
    show pathMean e (0 : ℝ → Y → SpinorPair) = 0 by simp [pathMean]] at hc
  have hU (U : ℝ → Y → SpinorPair) (hU' : IsTestField univ U) :
      pathMean e U ≤ K₁ * pathMean e (pathHessian he u (-1) A φ U) := by simpa using hc U hU' 0
  obtain ⟨hs1, hs2, hs3⟩ := Hs w A φ hw1 ⟨C * ρ, fun t y => ⟨(hAC t y).1, (hAC t y).2.1⟩⟩
    (hA1.of_le hε1 (hε'.2.trans hε04) le_rfl)
  have hτ1 : ρ ^ (1 + τ) = ρ ^ τ * ρ := by rw [add_comm, Real.rpow_add_one hρ0.ne']
  have hτ2 : C * ρ ≤ ρ ^ (1 + τ) := hτ1 ▸ mul_le_mul_of_nonneg_right hCτ hρ0.le
  refine ⟨v', m₁, {
    contMDiff_perturbation := hws
    contMDiff_unit := hv'
    dotProduct_unit := fun t y => (hvm t y).1
    contMDiff_form := hA.contMDiff_form
    contMDiff_spinor := hA.contMDiff_spinor
    eq_end := fun s hs t ht => ⟨((hwe s hs).2 t ht).1, (hve s hs t ht).1, (hve s hs t ht).2, rfl,
      ((hwe s hs).2 t ht).2⟩
    isTame_end := fun s hs => (hwe s hs).1
    norm_perturbation_le := fun t y => (hwD t y).1.trans (by gcongr)
    norm_pathDeriv_le := fun t y i => ((hwD t y).2 i).trans (by gcongr)
    norm_le := fun t y => ⟨(hAC t y).1.trans hτ2, (hAC t y).2.1.trans hτ2,
      ((hAC t y).2.2.trans hCτ).trans (hτ1 ▸ le_mul_of_one_le_right (by positivity) h1)⟩
    norm_spinor_le := fun t y => (Hφ ρ w A φ hρ₄ hw1 hA1 t y).trans
      (mul_le_mul_of_nonneg_right hK₄ (localScale_pos (by positivity)).le)
    windowMean_le := fun s => (hE s).trans (by
      rw [Real.rpow_sub_one hρ0.ne']
      gcongr)
    isUniformlyOnto := (hs3.mono hK₂ hρ0.le le_rfl).isUniformlyOnto hu hu0 hv'.continuous hm₁ hK1 h1
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hKτ (fun t y => (hvm t y).2)
      fun U hU' => (hU U hU').trans (mul_le_mul_of_nonneg_right hK₁ (pathMean_nonneg _))
    hasSmallSquares := hs1.of_le hK₂
    hasSmallMeans := hs2.of_le hK₂
    exists_clock := ?_
    pathMean_scale_le := fun f hf => ?_ }, _, K₁, hG, fun U hU' c => hc U hU' c⟩
  · have hn : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have hK1 : K₁ ≤ |K₁| * (n + 1) :=
      (le_abs_self K₁).trans (le_mul_of_one_le_right (abs_nonneg K₁) hn)
    obtain ⟨U, hU1, hU2, hU3⟩ := Hc ρ (C * ρ) A φ hρ₅ hA.contMDiff_form hA.contMDiff_spinor
      (fun t y => ⟨(hAC t y).1, (hAC t y).2.1⟩) (fun p hp => hA1.norm_sub_le p hp.1 hp.2)
      (fun U hU' => (hU U hU').trans (mul_le_mul_of_nonneg_right hK1 (pathMean_nonneg _)))
      fun V hV' => (hV V hV').trans <| by
        have h7 := pathMean_nonneg (e := e) (pathHessian he u 1 A φ V)
        have h8 := Pi.sum_norm_apply_le_norm fun i => ∫ p : ℝ × Y,
          ⟪unitMode he u v (1 / 2) f σ d foot (clockNormal he u v σ (b i) (η i)) ρ p.1 p.2,
            V p.1 p.2⟫ ∂(volume.prod (frameVolume e))
        rw [Fintype.card_fin, nsmul_eq_mul] at h8
        refine (mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)).trans ?_
        rw [mul_assoc, mul_add (n + 1 : ℝ)]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left h7 hn) (h8.trans
          (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))) (abs_nonneg K₁)
    exact ⟨U, hU1, fun i t y => ⟨(hU2 i t y).1.trans (mul_le_mul_of_nonneg_right hK₅
      (pathMean_nonneg _)), fun ht => (hU2 i t y).2 (hK₅.trans ht)⟩, hU3.mono hK₅⟩
  · refine (Hm ρ w A φ hρ₃ hw1 hws (fun t y i => ((hwD t y).2 i).trans ?_)
      (hA1.of_le le_rfl (hε'.2.trans hε05) (le_max_right _ _)) f hf).trans ?_
    · gcongr
      exact le_max_left _ _
    · gcongr

/-- **Approximate solutions along a surface**, with uniform estimates for all large
perturbations. -/
theorem StillSet.HasSurface.exists_isMovingStart {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioc 0 ε₀, ∃ η₀ > 0, ∃ δ > 0, ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J] [Finite ι]
      {N : StillSet he u J} {χ : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}
      {n : ℕ} {b : Fin n → ℝ → ℝ} {η : Fin n → Y → Fin 3 → ℝ},
      N.HasSurface v μ T k m m' ν V Z a a' σ₀ → N.IsSlow δ →
      N.AreCutoffs (η₀ / (Nat.card J + 1)) χ →
      (∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) →
      (∃ S, ∀ i, (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
        (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) →
      N.IsInvertible χ v T k m m' σ₀ b η → (∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i) ∧ Disjoint (tsupport (η i)) N.carrier ∧
        (∀ j s, T j (s, 0) ∉ tsupport (η i)) ∧ clockField he (b i) (η i) ≠ 0) →
      ∀ᶠ L in atTop, ∀ᶠ ε' in 𝓝[>] 0, ∀ᶠ S in atTop, ∀ᶠ r in 𝓝[>] 0,
        let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
        ∃ (σ P B : ℝ → Y → ℍ[ℝ]) (d M : ℝ) (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
          IsCurveSetting he u v Ω σ P B d foot R ∧ IsTransverseSection he u v σ ∧
          (∀ j, IsSteady e (![σ, P, B] j)) ∧ IsPositiveMultiple Ω ε' σ₀ σ ∧
          N.IsJoined (interior N.carrier) v μ σ P B ∧ ∀ D : ℝ, ∃ K : ℝ, ∀ τ : ℝ, 0 < τ →
            ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (w : ℝ → Y → Fin 3 → ℝ), ρ₀ ≤ ρ →
              N.IsPerturbation v μ (1 / 2) ρ ρ⁻¹ 0 w →
              ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × Y => w p.1 p.2) →
              (∀ s ∈ ({-1, 1} : Set ℝ), IsTame he u (fun _ => (w (s * ρ ^ τ), 0)) ∧
                ∀ t, ρ ^ τ ≤ t → w (s * t) = w (s * ρ ^ τ)) →
              (∀ t y, ‖w t y‖ ≤ D * ρ ^ 2 ∧ ∀ i, ‖pathDeriv e w t y (unit i)‖ ≤ D * ρ ^ 2) →
              ∃ (v' m₁ : ℝ → Y → Fin 3 → ℝ) (A φ : ℝ → Y → ℍ[ℝ]),
                IsMovingStart he u w v' m₁ K τ ρ (fun _ _ => 1)
                  (fun i => clockField he (b i) (η i)) A φ ∧
                IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S L r (C / ρ) ε ε' M f σ P B a a' A φ ∧
                HasColumns he u n A φ := by
  obtain ⟨ε₁, η₀, hε₁, hη₀, H⟩ :=
    StillSet.HasSurface.exists_isMovingStart_of_isSurfaceStart (Y := Y) hf
  have hε : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  obtain ⟨δ, hδ, Ht⟩ := StillSet.exists_isSurfaceStart (Y := Y) hf hε
  refine ⟨min ε₁ ε₀, ⟨hε, min_le_right _ _⟩, η₀, hη₀, min δ 1, by positivity,
    fun {e he u} hu0 hu {J ι} _ _ {N χ v μ T k m m' ν V Z a a' σ₀ n b η} h hN hχ hν hres hI hb =>
      ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  filter_upwards [H hu0 hu h (hN.mono (min_le_right δ 1)) hχ hν hres hI hb, eventually_ge_atTop 0]
    with L H hL
  filter_upwards [H, self_mem_nhdsWithin] with ε' H hε'
  obtain ⟨S₀, Ht⟩ := Ht hu0 hu h (hN.mono (min_le_left _ _)) hL hε'
  filter_upwards [H, eventually_ge_atTop S₀] with S H hS
  obtain ⟨r₀, hr₀, Ht⟩ := Ht S hS
  filter_upwards [H, Ioc_mem_nhdsGT hr₀] with r H hr
  obtain ⟨σ, P, B, d', M, foot, R, hσt, hσ, hs, hret, h0, hj, Ht⟩ := Ht r hr.1 hr.2
  obtain ⟨d, -, hret, hd⟩ := hret.exists_coordinate hn hn1 hv.contMDiff hv.exists_norm_le
    h.dotProduct_self hσt.contMDiff hσt.exists_norm_le hσt.imQ_mul
  have hS : IsCurveSetting he u v _ σ P B d foot R := ⟨hu, hu0, hv.contMDiff, h.dotProduct_self,
    hv.exists_norm_le, hσ, hret, hd⟩
  refine ⟨σ, P, B, d, M, foot, R, hS, hσt, hs, h0, hj, fun D => ?_⟩
  obtain ⟨K, H⟩ := H hS hσt hs h0 hj M D
  refine ⟨K, fun τ hτ => ?_⟩
  obtain ⟨C, ρ₁, Ht⟩ := Ht τ 1 hτ
  obtain ⟨ρ₂, H⟩ := H C τ hτ
  refine ⟨C, max ρ₁ ρ₂, fun ρ w hρ hw hws hwe hwD => ?_⟩
  obtain ⟨hρ₁, hρ₂⟩ := max_le_iff.1 hρ
  obtain ⟨A, φ, hA, hAe, hAC, hE⟩ := Ht ρ hρ₁ w (by rwa [one_div ρ])
  obtain ⟨v', m₁, h1, h2⟩ := H _ ρ w A φ (min_le_left _ _) hρ₂ hw hws (fun s hs => ⟨(hwe s hs).1,
    fun t ht => ⟨(hwe s hs).2 t ht, funext fun y => (hAe s hs t ht y).1,
      funext fun y => (hAe s hs t ht y).2⟩⟩) hwD hA hAC hE
  exact ⟨v', m₁, A, φ, h1, hA, h2⟩

end SeibergWitten.VortexEnd
