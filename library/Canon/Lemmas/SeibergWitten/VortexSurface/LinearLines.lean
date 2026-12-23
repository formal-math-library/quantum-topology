/-
The equations near a curve become complex linear beside a copy of its partner.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalCommutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearColumns
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.NearCouplingBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCouplings

/-!
# Lines which become complex linear

A holomorphic curve with wide strips in the cylinder over a three-manifold has a partner in another
copy of the manifold. A complex structure exchanges both copies in the cores. On the way to their
complex linear part the linearised equations near both curves stay bounded below, and the bound does
not depend on the scale `ρ`.

## Main results

* `SeibergWitten.VortexSurface.exists_norm_le_linearised`: **the bound.**
* `SeibergWitten.VortexSurface.exists_isLinearBeside`: **the equations near a curve become complex
  linear** beside a copy of its partner.
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open private exists_coupledOperator_eq from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CopyTerms
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

universe v

namespace SeibergWitten.VortexSurface

variable {g : ℕ}

/-- The inverse operator on the strip has dense range. -/
private theorem denseRange_green {Z : StripSize g} (hαβ : Z.α < Z.β) : DenseRange Z.green := by
  have h1 := denseRange_timeGreen (isSymmetric_intervalInverse (d := g) hαβ subset_rfl)
    (injective_intervalInverse hαβ)
  exact (dilatedPath Z.c_pos).surjective.denseRange.comp
    (h1.comp (dilatedPath Z.c_pos).symm.surjective.denseRange (timeGreen _).continuous)
      (dilatedPath Z.c_pos).continuous

section Paths

variable {Z : StripSize g} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- A column as a path. -/
private theorem paths_column (a : SquarePaths H) : Z.paths (H' := H') 0 a 0 0 =
    (lpProd (WithLp 2 (IntervalFunctions g Z.α Z.β × H))
      (WithLp 2 (IntervalFunctions g Z.α Z.β × H')) volume).symm
        ((lpProd (IntervalFunctions g Z.α Z.β) H volume).symm (0, a), 0) := by
  refine (lpPairs _ H _ H').injective ?_
  rw [StripSize.lpPairs_paths, lpPairs_column, map_zero]

/-- The size of the couplings. -/
private theorem norm_pathCoupling_paths_le [CompleteSpace H] [CompleteSpace H'] {C : ℝ} (hC : 0 ≤ C)
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    {n n' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H'} (hN' : ‖N'‖ ≤ C)
    (hn : ‖n‖ ≤ C) (hn' : ‖n'‖ ≤ C) {x x' y y' : SquarePaths (IntervalFunctions g Z.α Z.β)}
    (h : ‖N (dilatedPath Z.c_pos x)‖ ≤ C * (‖x‖ + ‖y‖)) {v w : SquarePaths H}
    {v' w' : SquarePaths H'} :
    ‖greenSum (pathCoupling N N') (pathCoupling n n') (Z.paths x v x' v')‖ ≤
      4 * C * (‖Z.paths x v x' v'‖ + ‖firstPaths (Z.paths y w y' w')‖) := by
  have h1 := n.le_of_opNorm_le hn (dilatedPath Z.c_pos x')
  refine norm_pathCoupling_le hC hN' hn' ?_ ?_ <;> rw [StripSize.lpPairs_paths,
    StripSize.lpPairs_paths] <;> dsimp only
  · rwa [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hC)

end Paths

section Line

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {m n : ℕ} {Z : StripSize g}
  {f : ℂ → ℝ} {θ : ℝ → Y → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {W : ℝ → Fin n → ℝ → Y → SpinorPair} {A φ : ℝ → ℝ → Y → ℍ[ℝ]}
  {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g} {Q : Partner Y g}

/-- The size of the columns. -/
private theorem exists_sum_norm_le (hX : X.HasLine he u Z f θ G W A φ z) :
    ∃ K, 0 ≤ K ∧ ∀ ρ ≥ 1, ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∀ a : Fin m → SquarePaths H, (∀ i, ‖a i - ι (G i ρ)‖ ≤ 1) → ∑ i, ‖a i‖ ≤ K := by
  obtain ⟨Z₀, b₀, Start, C₀, hS, -⟩ := hX.exists_start
  choose K hK using hS.exists_pathMean_column_le
  refine ⟨∑ i, (|K i| + 1), Finset.sum_nonneg fun _ _ => by positivity,
    fun ρ hρ H _ _ ι hι a ha => Finset.sum_le_sum fun i _ => ?_⟩
  have h1 := (hK i ρ hρ).trans (le_abs_self _)
  rw [← norm_eq_pathMean_of_inner hι (hS.isTestField i ρ)] at h1
  linarith [norm_le_norm_add_norm_sub' (a i) (ι (G i ρ)), ha i]

variable (he u w Z f X Q) (K : ℝ) (η : Fin g → ℝ → ℝ) (τ : ℂ → ℝ) (ε ρ : ℝ)
  (G : Fin m → ℝ → Y → SpinorPair) (A φ : ℝ → Y → ℍ[ℝ]) in
/-- The equations near the curve `X`, beside each copy of its partner `Q`, have the bound `K` on the
way to their complex linear part, at the scale `ρ`. -/
private def HasLinearBound : Prop :=
  ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
    {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
    (∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
    IsPairOperator he u ι R b A φ → X.IsNearCoupling he u Z f η τ ε ρ A φ ι N N' →
    Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ a : Fin m → SquarePaths H,
    (∀ i, ‖a i - ι (G i)‖ ≤ ε) → let c (i : Fin m) := (lpProd _ H volume).symm (0, a i)
    AreLinearColumns J ε (fun i => (lpProd _ _ volume).symm (c i, 0)) →
    ∀ (z : unitInterval) x, ‖copiesGreen Z.green (adjoint R) Z.green (adjoint R') x.1‖ + ‖x.2‖ ≤
      K * ‖linearised (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C z
        (greenTogether
          (withColumns (coupledOperator Z.green R N N' (X.stripTerm Z) b (Z.M / Z.r)) c)
          (withoutBorder (greenOperator (greenSum Z.green (adjoint R'))
            (.const ℝ (s'.path (Z.M / Z.r) 1))))) x‖

variable {η : Fin g → ℝ → ℝ} {ρ : ℝ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
  {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
  {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {J C : WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
      WithLp 2 (IntervalFunctions g Z.α Z.β × H')) →L[ℝ]
        WithLp 2 (WithLp 2 (IntervalFunctions g Z.α Z.β × H) ×
          WithLp 2 (IntervalFunctions g Z.α Z.β × H'))}

omit [T2Space Y] [CompactSpace Y] in
/-- The operators of a curve and its partner. -/
private theorem hasOperators (h : Q.IsCopy w he u Z f η ρ ι R ι' R' s B J C)
    (h1 : ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ s : ℝ, ∀ V, IsTestField univ V →
      IsTestField univ ((Q.firstCopy he u w θ A φ X).hessian s r ρ V))
    (h2 : ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ s : ℝ, ∀ V, IsTestField univ V →
      IsTestField univ (Q.hessian s r ρ V))
    (hQ : ∀ t, Q.form ρ t = Q.form ρ 0 ∧ Q.spinor ρ t = Q.spinor ρ 0)
    (hι : ∀ V V', IsTestField univ V → IsTestField univ V' →
      ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e)))
    (hb : IsPairOperator he u ι R b (A ρ) (φ ρ)) : (Q.firstCopy he u w θ A φ X).HasOperators Z
      Q.toCurveCopy B ρ ι R b ι' R' (.const ℝ s.β₂) J C where
  mixes := h.mixes
  isTestField hr s _ hV := h1 _ hr s _ hV
  isTestField' hr s _ hV := h2 _ hr s _ hV
  inner_eq := hι
  inner_eq' _ _ hV hV' := h.inner_eq hV hV'
  isPairOperator := hb
  isPairOperator' := by
    rw [show Q.form ρ = fun _ => Q.form ρ 0 from funext fun t => (hQ t).1,
      show Q.spinor ρ = fun _ => Q.spinor ρ 0 from funext fun t => (hQ t).2]
    exact h.isStaticEnd.isPairOperator
  isComplexFor := h.isComplexFor
  apply_eq := h.apply_eq

end Line

/-- The bound at all large scales. -/
private theorem exists_hasLinearBound (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → ∃ K, ∃ ε > 0, ∀ᶠ ρ in atTop,
        HasLinearBound he u w Z f X Q K η τ ε ρ (fun i => G i ρ) (A ρ) (φ ρ) := by
  refine ((((exists_norm_le_copies.{v} m B hf).and (exists_norm_coupling_add_le.{v} m B hf)).and
    (exists_norm_nearCoupling_le.{v} B hf)).and (holdsForStrips_disjoint_tsupport B)).mono ?_
  intro Z η τ C hη hτ ⟨⟨⟨h1, h2⟩, h3⟩, hα, hβ, _⟩ Y _ _ _ _ _ _ _ e he u w n θ G W A φ z X Q hC
    hX hQ
  obtain ⟨P, hP⟩ : ∃ P, P = Q.firstCopy he u w θ A φ X := ⟨_, rfl⟩
  have hE : P.IsExchangeable Z f G := hP ▸ hQ.isExchangeable
  have hE' := hQ.isExchangeable'
  have hA : P.AreExchanged Z Q.toCurveCopy := hP ▸ hQ.areExchanged
  have hPX : P.curve.IsWide P.isFrame P.field Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q' :=
    hP ▸ hX.isWide
  have hPX' := hQ.exists_hasLine.isWide
  have hθ : P.curve.IsInner P.isFrame P.field Z.inner (fun j => {z : ℂ | z.re ∈
      Icc (Z.p₁ j false) (Z.p₁ j true) \ Icc Z.ℓ (1 - Z.ℓ)}) P.weight := hP ▸ hX.isInner
  -- the constants
  obtain ⟨K, hK, ε₁, hε₁, h1⟩ := h1 hC hX hQ
  obtain ⟨M, hM, h5⟩ := hA.exists_hasLinearTerms hE hE' hPX hPX' hf hα hβ hη hθ
    hQ.exists_hasLine.isInner
  obtain ⟨K₁, hK₁, h3⟩ := h3 hC hX.isWide
  obtain ⟨K₂, ρ₂, h4⟩ := hPX'.exists_norm_le_of_isNearCoupling.{v, 0} hf hη (τ := 1) contDiff_const
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by rw [hQ.eq_empty]; exact disjoint_bot_right)
  obtain ⟨K₃, hK₃, h6⟩ := exists_sum_norm_le hX
  have hx0 := hE.exchange_div_nonneg
  have hZK : 0 ≤ Z.K := Z.K_pos.le
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 8 * (Z.K + 1) + K₁ + |K₂| + K₃ + Z.exchange / Z.r + M := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  obtain ⟨ε₀, hε₀, h0⟩ := exists_norm_le_linearised_coupled.{0} (div_pos Z.M_pos Z.r_pos).le hK hC₁0
  obtain ⟨ε₂, hε₂, h2⟩ := h2 hC hX hQ ε₀ hε₀
  have hε : 0 < min (min ε₁ ε₂) (min ε₀ 1) := by positivity
  refine ⟨4 * (2 * K + 1), _, hε, ?_⟩
  filter_upwards [h1, h2, h3, h5 ε₀ hε₀, eventually_ge_atTop ρ₂, eventually_ge_atTop 1,
    hE.eventually_isTestField_hessian hPX, hE'.eventually_isTestField_hessian hPX'] with ρ
    h1 h2 h3 h5 hρ₂ hρ1 a1 a2
  intro H H' _ _ _ _ _ _ ι R b N N' ι' R' s' B' J C' hι hb hN hQ' a ha c ha' t₀
  have hO : P.HasOperators Z Q.toCurveCopy B' ρ ι R b ι' R' (.const ℝ s'.β₂) J C' := by
    subst hP
    exact hasOperators hQ' a1 a2 (hQ.form_eq ρ) hι hb
  have hr : (t₀ / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [t₀.2.1], by linarith [t₀.2.2]⟩
  obtain ⟨S, 𝒯, v, hS, h𝒯, h5⟩ := h5 hO _ hr
  have h7 : ‖N'‖ ≤ C₁ := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hN.norm_le).trans ?_
    rw [hC₁]
    linarith [abs_nonneg K₂]
  have hn : Q.curve.IsNearCoupling Q.isFrame Q.field Z f η 1 0 ρ (Q.form ρ) (Q.spinor ρ) ι'
      (s'.n.compLpL 2 volume) (s'.n'.compLpL 2 volume) := by
    rw [show Q.form ρ = fun _ => Q.form ρ 0 from funext fun t => (hQ.form_eq ρ t).1,
      show Q.spinor ρ = fun _ => Q.spinor ρ 0 from funext fun t => (hQ.form_eq ρ t).2]
    exact hQ'.isStaticEnd.isNearCoupling
  have hK₂ : K₂ ≤ C₁ := by
    rw [hC₁]
    linarith [le_abs_self K₂]
  obtain ⟨h8, h9⟩ := h4 hρ₂ hO.inner_eq' hn
  have hZ := denseRange_green (g := g) (Z := Z) (by linarith)
  refine h0 (b₁' := Q.curve.stripTerm Z) (𝒯 := 𝒯) (n := s'.n.compLpL 2 volume)
    (n' := s'.n'.compLpL 2 volume) (b' := .const ℝ s'.β₂) ?_ hQ'.isComplexFor
    (denseRange_greenSum (denseRange_greenSum hZ (hb.denseRange_adjoint hι))
      (denseRange_greenSum hZ (hO.isPairOperator'.denseRange_adjoint hO.inner_eq')))
    (dense_isTest hα hβ X Q.curve hb hO.isPairOperator') h𝒯 (ha'.mono
      ((min_le_right _ _).trans (min_le_left _ _))) ?_ h7 (h9.trans hK₂) t₀ ⟨S, v, hS.trans ?_, ?_⟩
  · rw [CoupledEnd.path_one, greenOperator_coupling, show Q.curve.stripTerm Z = .const ℝ s'.β₁ from
      BoundedContinuousFunction.ext hQ'.isStaticEnd.stripTerm_eq]
  · refine (h6 ρ hρ1 hι a fun i => (ha i).trans
      ((min_le_right _ _).trans (min_le_right _ _))).trans ?_
    rw [hC₁]
    linarith [abs_nonneg K₂]
  · rw [hC₁]
    linarith [abs_nonneg K₂]
  rintro q ⟨a₁, a₂, V, V', x, x', y, y', hV, hV', hq⟩
  have hPV : P.curve.IsTest Z a₁ V x y := by
    subst hP
    exact hV
  obtain ⟨U, U', F, F', z, z', ht, h5⟩ := h5 hPV hV' hq rfl
  have h10 : Z.greens R R' q = Z.paths x (ι V) x' (ι' V') := hq
  have h11 : X.stripTerm Z = P.curve.stripTerm Z := by
    subst hP
    rfl
  rw [h11]
  refine ⟨_, _, h5 rfl ?_ ?_ ?_ fun v₀ => ?_⟩
  · rw [hC₁]
    linarith [abs_nonneg K₂]
  · rw [h10]
    refine norm_pathCoupling_paths_le hC₁0 h7 (h8.trans hK₂) (h9.trans hK₂) ((h3 hι (hN.mono
      ((min_le_right _ _).trans (min_le_right _ _))) hV.isStripTest hV.isPlanePath
        hV.isPlanePath_wideOperator).trans (mul_le_mul_of_nonneg_right ?_
          (add_nonneg (norm_nonneg _) (norm_nonneg _))))
    rw [hC₁]
    linarith [abs_nonneg K₂]
  · subst hP
    exact h2 hO (hN.mono ((min_le_left _ _).trans (min_le_right _ _))) hQ' hV hV' _ hr rfl rfl hq
  · simp only [← paths_column]
    rw [h10]
    subst hP
    exact h1 hO (hN.mono ((min_le_left _ _).trans (min_le_left _ _))) hn a
      (fun i => (ha i).trans ((min_le_left _ _).trans (min_le_left _ _))) ht _ hr v₀

/-- **The equations near a curve** stay bounded below on the way to their complex linear part,
beside each copy of the partner. The bound `K` does not depend on the scale `ρ`. -/
theorem exists_norm_le_linearised (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → ∃ K, ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' →
      Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ a : Fin m → SquarePaths H,
      (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) →
      let c (i : Fin m) := (lpProd _ H volume).symm (0, a i)
      AreLinearColumns J ε (fun i => (lpProd _ _ volume).symm (c i, 0)) →
      ∀ (z : unitInterval) x, ‖copiesGreen Z.green (adjoint R) Z.green (adjoint R') x.1‖ + ‖x.2‖ ≤
        K * ‖linearised (copiesGreen Z.green (adjoint R) Z.green (adjoint R')) J C z
          (greenTogether
            (withColumns (coupledOperator Z.green R N N' (X.stripTerm Z) b (Z.M / Z.r)) c)
            (withoutBorder (greenOperator (greenSum Z.green (adjoint R'))
              (.const ℝ (s'.path (Z.M / Z.r) 1))))) x‖ :=
  (exists_hasLinearBound m B hf).mono fun _ _ _ _ _ _ h {_} _ _ _ _ _ _ _
    {_ _ _ _ _ _ _ _ _ _ _ _ _} hC hX hQ => h hC hX hQ

/-- **The equations near a curve become complex linear** beside each copy of the partner, at all
large scales `ρ`. -/
theorem exists_isLinearBeside (m : ℕ) (B : StripBounds) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) :
    HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v} [TopologicalSpace Y] [T2Space Y]
      [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {n : ℕ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B J C},
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      IsPairOperator he u ι R b (A ρ) (φ ρ) →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' →
      Q.IsCopy w he u Z f η ρ ι R ι' R' s' B J C → ∀ a : Fin m → SquarePaths H,
      (∀ i, ‖a i - ι (G i ρ)‖ ≤ ε) →
      AreLinearColumns J ε
        (fun i => (lpProd _ _ volume).symm ((lpProd _ H volume).symm (0, a i), 0)) →
        IsLinearBeside (greenSum Z.green (adjoint R)) (greenSum Z.green (adjoint R')) J C
          (s'.path (Z.M / Z.r) 1) (withColumns (coupledOperator Z.green R N N' (X.stripTerm Z) b
            (Z.M / Z.r)) fun i => (lpProd _ H volume).symm (0, a i)) := by
  refine (exists_norm_le_linearised m B hf).mono ?_
  intro Z η τ C _ _ h Y _ _ _ _ _ _ _ e he u w n θ G W A φ z X Q hC hX hQ
  obtain ⟨K, ε, hε, h⟩ := h hC hX hQ
  refine ⟨ε, hε, h.mono fun ρ h => ?_⟩
  intro H H' _ _ _ _ _ _ ι R b N N' ι' R' s' B J C' hι hb hN hP a ha ha'
  obtain ⟨B₁, hB₁⟩ := exists_coupledOperator_eq (R₁ := Z.green) (R := R) (N := N) (N' := N')
    (b₁ := X.stripTerm Z) (b := b) (κ := Z.M / Z.r)
  exact isLinearBeside_withColumns_of_le hP.isComplexFor hB₁ fun z => ⟨K, h hι hb hN hP a ha ha' z⟩

end SeibergWitten.VortexSurface
