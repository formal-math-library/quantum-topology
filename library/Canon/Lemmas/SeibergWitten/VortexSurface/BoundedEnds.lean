/-
The static ends of the equations near a holomorphic curve have bounded inverses.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.BoundedLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CoupledLines
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyLinearCopies

/-!
# The ends of the equations near a curve

The linearised Seiberg-Witten equations near a holomorphic curve, coupled to its wide strip, are
bounded below, also while they become complex linear beside a partner of the curve.  So this is true
for the static limits of these equations at both ends of the curve, with a bound that does not
depend on the scale.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isBoundedEnd`: the bound for static limits.
* `SeibergWitten.VortexSurface.exists_isBoundedEnd`: **the ends of the equations** near a curve with
  a partner.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

universe v

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

/-- Finitely many numbers are bounded. -/
private theorem exists_forall_le {n : ℕ} (C : Fin n → ℝ) : ∃ D ≥ 0, ∀ i, C i ≤ D :=
  ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩

/-- **The static ends of a coupled line have bounded inverses**, with a bound that does not depend
on the scale. -/
theorem WideCurve.IsWide.exists_isBoundedEnd {X : WideCurve Y g}
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hZ : X.Z = ∅)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hαβ : Z.α < Z.β)
    (hS : (greenOperator Z.green (.const ℝ (X.stripTerm Z 0))).IsInvertible) (C₁ C₂ C₃ : ℝ) :
    ∃ K₀ ρ₀ : ℝ,
    ∀ {K ρ : ℝ} {H : Type} {H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {R : PathOperator H} {R' : PathOperator H'}
      {J J' : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) × H') →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) × H')}
      {s t x : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {β' : H' →L[ℝ] H'}
      {b₁ : ℝ →ᵇ IntervalFunctions g Z.α Z.β →L[ℝ] IntervalFunctions g Z.α Z.β}
      {b₂ : ℝ →ᵇ H →L[ℝ] H} {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {m : ℕ} {a : Fin m → SquarePaths H} {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {A φ : Y → ℍ[ℝ]}, K₀ ≤ K → ρ₀ ≤ ρ → IsGreen R → IsGreen R' →
      IsComplexFor (greenSum (greenSum Z.green (adjoint R)) R') J J' →
      IsCoupledLine 1 Z.green R R' J J' (Z.M / Z.r) s t β' b₁ b₂ N N' a →
      (∀ z ∈ Icc 0 (Z.M / Z.r), ∀ f g (v : Fin m → ℝ),
        ‖adjoint R g‖ + ‖adjoint N' (adjoint R g)‖ + ‖v‖ + z * ‖Z.green f‖ ≤
          C₁ * (‖greenOperator Z.green b₁ f - z • adjoint N' (adjoint R g)‖ +
            ‖greenOperator (adjoint R) (adjointTerm b₂) g + z • N (Z.green f) +
              ∑ i, v i • a i‖)) →
      (∀ z f, ‖greenSum (greenSum Z.green (adjoint R)) R' f.1‖ + ‖f.2‖ ≤
        C₂ * ‖linearised (greenSum (greenSum Z.green (adjoint R)) R') J J' z (greenTogether
          (withColumns (coupledOperator Z.green R N N' b₁ b₂ (Z.M / Z.r))
            fun i => (lpProd _ H volume).symm (0, a i))
          (withoutBorder (greenOperator R' (.const ℝ β')))) f‖) →
      -- the end
      x = s ∨ x = t → (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsStaticEnd he u Z f η ρ A φ ι R x → (greenOperator R (.const ℝ x.β₂)).IsInvertible →
      IsNearlyLinear C₃ (greenSum (greenSum Z.green (adjoint R)) R') J J'
        (termSum (x.path (Z.M / Z.r) 1) β') →
      IsBoundedEnd K Z.green R R' J J' (Z.M / Z.r) x β' := by
  obtain ⟨C₄, ρ₀, h1⟩ := hX.exists_norm_le_of_isNearCoupling_const hf hη contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hZ]; exact disjoint_empty _)
  obtain ⟨C₅, h2⟩ : ∃ C₅, ∀ x, ‖Z.green x‖ ≤
      C₅ * ‖greenOperator Z.green (.const ℝ (X.stripTerm Z 0)) x‖ := by
    obtain ⟨T, hT⟩ := hS
    refine ⟨‖Z.green ∘L T.symm.toContinuousLinearMap‖, fun x => ?_⟩
    have h1 := (Z.green ∘L T.symm.toContinuousLinearMap).le_opNorm (T x)
    rw [← hT]
    simpa using h1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Z.M / Z.r := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := hκ ▸ (div_pos Z.M_pos Z.r_pos).le
  obtain ⟨D, hD, hDi⟩ := exists_forall_le ![C₁, C₂, C₃, κ * (2 * C₄), C₅]
  refine ⟨2 * (1 + D) ^ 3, ρ₀, ?_⟩
  intro K ρ H H' _ _ _ _ _ _ R R' J J' s t x β' b₁ b₂ N N' m a ι A φ hK hρ hR hR' hJ h h3 h4 hx hι
    hx' hi hl
  rw [← hκ] at h h3 h4 hl ⊢
  have hG : IsGreen Z.green := (isGreen_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
    (isCompactOperator_intervalInverse _ _)).dilated Z.c_pos
  have h5 := h1 hρ hι hx'.isNearCoupling
  have h6 := h.isBoundedEnd (C := D) (one_mul 1) hG hR hR' hJ hD hκ0 (fun z hz f y => ?_)
    (fun z f => ?_) hx (by rw [← hx'.stripTerm_eq 0]; exact hS) hi (by
      rw [← hx'.stripTerm_eq 0]
      exact fun f => (h2 f).trans (mul_le_mul_of_nonneg_right (hDi 4) (norm_nonneg _)))
    ((mul_le_mul_of_nonneg_left (by linarith [h5.1, h5.2]) hκ0).trans (hDi 3)) (hl.mono (hDi 2))
  rotate_left
  · have h6 := h3 z hz f y 0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, norm_zero] at h6
    refine le_trans ?_ (h6.trans (mul_le_mul_of_nonneg_right (hDi 0) (by positivity)))
    rw [add_assoc]
    exact le_add_of_nonneg_right (add_nonneg (norm_nonneg _) (mul_nonneg hz.1 (norm_nonneg _)))
  · have h6 := h4 z (f, 0)
    rw [norm_zero, add_zero] at h6
    exact h6.trans (mul_le_mul_of_nonneg_right (hDi 1) (norm_nonneg _))
  exact ⟨h6.isInvertible_fst, h6.isInvertible_snd, h6.norm_coupling_le.trans hK,
    fun z f => (h6.norm_le z f).trans (by gcongr), h6.isNearlyLinear.mono hK,
    fun z f => (h6.norm_le_linearTerm z f).trans (by gcongr)⟩

/-- The limits of a coupled line at its ends. -/
private theorem exists_tendsto {H₁ H₂ H' : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
    {R' : PathOperator H'} {κ : ℝ}
    {J C : WithLp 2 (WithLp 2 (H₁ × H₂) × H') →L[ℝ] WithLp 2 (WithLp 2 (H₁ × H₂) × H')}
    {s t x : CoupledEnd H₁ H₂} {β' : H' →L[ℝ] H'} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁} {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂}
    {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {m : ℕ} {a : Fin m → SquarePaths H₂}
    (h : IsCoupledLine 1 R₁ R₂ R' J C κ s t β' b₁ b₂ N N' a) (hx : x = s ∨ x = t) :
    ∃ σ : ℝ, σ * σ = 1 ∧ Tendsto (fun t => b₁ (σ * t)) atTop (𝓝 x.β₁) ∧
      Tendsto (fun t => b₂ (σ * t)) atTop (𝓝 x.β₂) := by
  rcases hx with rfl | rfl
  · refine ⟨-1, by norm_num, ?_, ?_⟩
    · simpa [Function.comp_def] using h.tendsto_fst_atBot.comp tendsto_neg_atTop_atBot
    · simpa [Function.comp_def] using h.tendsto_snd_atBot.comp tendsto_neg_atTop_atBot
  · exact ⟨1, one_mul 1, h.tendsto_fst_atTop, h.tendsto_snd_atTop⟩

set_option maxHeartbeats 400000 in -- the statement is long
/-- **The static ends of the equations near a curve** have bounded inverses beside each copy of the
partner, also while they become complex linear. The bound `K` does not depend on the scale `ρ`. -/
theorem exists_isBoundedEnd (m : ℕ) (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → (Q.firstCopy he u w θ A φ X).HasMildChange →
      Q.toCurveCopy.HasMildChange → ∃ ε > 0, ∀ {X' : WideCurve Y g} {ς : ℝ}, X.IsEnd he u Z ς X' →
      (greenOperator Z.green (.const ℝ (X'.stripTerm Z 0))).IsInvertible →
      ∃ K₀, ∀ K ≥ K₀, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι ι₀ : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s t x : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {A₀ φ₀ : Y → ℍ[ℝ]} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι₀ V, ι₀ V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' →
      Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ a : Fin m → SquarePaths H,
      (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) →
      AreLinearColumns J ε
        (fun i => (lpProd _ _ volume).symm ((lpProd _ H volume).symm (0, a i), 0)) →
      IsGreen R → IsGreen R' → let κ := Z.M / Z.r
      IsCoupledLine 1 Z.green R (greenSum Z.green (adjoint R')) J C κ s t (s'.path κ 1)
        (X.stripTerm Z) b N N' a → x = s ∨ x = t → X'.IsStaticEnd he u Z f η ρ A₀ φ₀ ι₀ R x →
      (greenOperator R (.const ℝ x.β₂)).IsInvertible →
        IsBoundedEnd K Z.green R (greenSum Z.green (adjoint R')) J C κ x (s'.path κ 1) := by
  refine (((exists_norm_le_linearised.{v} m B hf).and
    (exists_norm_le_coupledOperator.{v} m B hf)).and (holdsForStrips_disjoint_tsupport B)).mono ?_
  intro Z η τ C hη _ ⟨⟨h1, h2⟩, hα, hβ, _⟩ Y _ _ _ _ _ _ _ e he u w n θ G W A φ z X Q hC hX hQ hP
    hQ'
  obtain ⟨C₂, ε₂, hε₂, h1⟩ := h1 hC hX hQ
  obtain ⟨ε₁, hε₁, C₁, h2⟩ := h2 hC hX
  obtain ⟨C₃, h3⟩ := hQ.exists_isNearlyLinear_of_tendsto hX hα hβ hη hP hQ'
  obtain ⟨C₄, ρ₄, h4⟩ := hQ.exists_hasLine.isWide.exists_norm_le_of_isNearCoupling_const hf hη
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hQ.eq_empty]; exact disjoint_empty _)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {X' ς} hX' hi => ?_⟩
  obtain ⟨C₅, ρ₅, h5⟩ := hX'.isWide.exists_norm_le_of_isNearCoupling_const hf hη
    contDiff_const (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hX'.eq_empty]; exact disjoint_empty _)
  have hαβ : Z.α < Z.β := by linarith
  have hκ : 0 ≤ Z.M / Z.r := (div_pos Z.M_pos Z.r_pos).le
  obtain ⟨K₀, ρ₀, h0⟩ := hX'.isWide.exists_isBoundedEnd hX'.eq_empty hf hη hαβ hi C₁ C₂
    (C₃ + 3 * (Z.M / Z.r * (2 * max C₄ C₅)))
  refine ⟨K₀, fun K hK => ?_⟩
  filter_upwards [h1, h2, h3, eventually_ge_atTop ρ₀, eventually_ge_atTop ρ₄,
    eventually_ge_atTop ρ₅] with ρ h1 h2 h3 hρ₀ hρ₄ hρ₅
  intro H H' _ _ _ _ _ _ ι ι₀ R b N N' ι' R' s t x s' A₀ φ₀ B' J C' hι hι₀ hb hN hJ a ha ha' hR hR'
    κ h hx hE hi'
  obtain ⟨σ, hσ, t1, t2⟩ := exists_tendsto h hx
  have h6 := h4 hρ₄ (fun _ _ => hJ.inner_eq) hJ.isStaticEnd.isNearCoupling
  have h7 := h5 hρ₅ hι₀ hE.isNearCoupling
  have hZ : IsGreen Z.green := (isGreen_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
    (isCompactOperator_intervalInverse _ _)).dilated Z.c_pos
  exact h0 hK hρ₀ hR (hZ.sum hR'.adjoint) hJ.isComplexFor h
    (fun z hz => h2 hι hb (hN.mono (min_le_left _ _)) z hz a
      fun i => (ha i).trans (min_le_left _ _))
    (h1 hι hb (hN.mono (min_le_right _ _)) hJ a (fun i => (ha i).trans (min_le_right _ _))
      (ha'.mono (min_le_right _ _))) hx hι₀ hE hi'
    (h3 hι hb hJ hR hR' hσ t1 t2 _ _ hκ
      (mul_le_mul_of_nonneg_left (by linarith [h7.1, h7.2, le_max_right C₄ C₅]) hκ)
      (mul_le_mul_of_nonneg_left (by linarith [h6.1, h6.2, le_max_left C₄ C₅]) hκ))

end SeibergWitten.VortexSurface
