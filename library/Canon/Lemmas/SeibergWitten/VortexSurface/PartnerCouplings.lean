/-
Couplings along a curve and its partner nearly commute with the exchange.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CopyModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.NearExchanges
import Canon.Lemmas.SeibergWitten.VortexSurface.PartnerCopies
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModes

/-!
# Couplings along a curve and its partner

A curve with wide strips and its partner are exchanged in the cores of two copies of a
three-manifold. Operators near the modes of both curves are a coupling of functions on the strips
with fields. It nearly commutes with the exchange.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_isNearCoupling`: there are exact couplings.
* `SeibergWitten.VortexSurface.exists_norm_coupling_add_le`: **near couplings nearly commute with
  the exchange.**
-/

open ContinuousLinearMap (adjoint)
open Filter FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.VortexLine Set
open scoped BoundedContinuousFunction ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

universe v

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g m : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {X : WideCurve Y g}
  {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ}

/-- **There are exact couplings**, for late scales. -/
theorem WideCurve.IsWide.exists_isNearCoupling
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : IsInnerCutoff X.Z τ) : ∃ ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}, ρ₀ ≤ ρ →
      (∀ V V', IsTestField univ V → IsTestField univ V' →
        ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      ∃ N N', X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N' := by
  obtain ⟨_, ρ₁, -, h1⟩ := hX.exists_couplings Z.r_pos hf (by norm_num) hη hτ.contDiff hτ.mem_Icc
    hτ.disjoint
  obtain ⟨ρ₂, h2⟩ := hX.exists_pathMean_comode_le hf (by norm_num)
  have hη0 (j : Fin g) (x : ℝ) (hx : x ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) :
      η j x = 0 := hη.eq_zero fun h5 => hx
    ⟨by linarith [(hX.hasBarriers.left j).2.1, h5.1, Z.r_pos],
      by linarith [(hX.hasBarriers.right j).2.2.1, h5.2, Z.r_pos]⟩
  have hηs (j : Fin g) (x : ℝ) (hx : x ∉ Icc Z.α Z.β) : η j x = 0 := hη0 j x fun h5 =>
    hx ⟨by linarith [(hX.hasBarriers.left j).1, h5.1, Z.r_pos],
      by linarith [(hX.hasBarriers.right j).2.2.2, h5.2, Z.r_pos]⟩
  refine ⟨max ρ₁ ρ₂, fun {ρ A φ H} _ _ _ {ι} hρ hι => ?_⟩
  obtain ⟨hρ₁, hρ₂⟩ := max_le_iff.1 hρ
  obtain ⟨N, N', -, -, hN, hN'⟩ := h1 hρ₁ hι
  let D : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ]
    SquarePaths (IntervalFunctions g Z.α Z.β) :=
      (dilatedPath Z.c_pos).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hD (x : SquarePaths (IntervalFunctions g Z.α Z.β)) : D (dilatedPath Z.c_pos x) = x :=
    (dilatedPath Z.c_pos).symm_apply_apply x
  refine ⟨N ∘L D, N' ∘L D, fun ha hx _ => ?_, fun hx hb hbc hV _ _ _ => ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hD, (hN _ _ ha hx).1, sub_self, norm_zero, zero_mul]
  · rw [ContinuousLinearMap.comp_apply, hD, hN' _ _ _ hx hb hbc hV, sub_self, abs_zero, zero_mul,
      zero_mul]
  · obtain ⟨x, rfl⟩ := (dilatedPath Z.c_pos).surjective x
    rw [ContinuousLinearMap.comp_apply, hD, LinearIsometryEquiv.norm_map]
    refine dense_stripPath.induction (P := fun x => ‖N' x‖ ≤ 8 * (Z.K + 1) * ‖x‖) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) x
    rintro x ⟨a, ha, hx⟩
    have h3 := isPlaneTest_cutStrip Z.r_pos hη.contDiff hη0 hτ.contDiff hτ.disjoint ha.contDiff
      ha.hasCompactSupport
    obtain ⟨h4, h5⟩ := h2 ρ _ hρ₂ h3
    have h6 := hx.integral_norm_cutStrip_sq_le hη.mem_Icc hηs hτ.mem_Icc
      (continuous_of_isPlaneTest h3).1 (continuous_of_isPlaneTest h3).2
    rw [(hN a x ha hx).2, norm_eq_pathMean_of_inner hι h4]
    have h7 := Z.K_pos
    refine le_of_sq_le_sq (h5.trans ((mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_))
      (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- The sum of the errors. -/
private theorem norm_add_le_of_norm_sub_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {E E₀ J : H →L[ℝ] H} (hJ : ∀ p, ‖J p‖ ≤ ‖p‖) {q : H} {δ M w : ℝ} (hM : 0 ≤ M)
    (h : ‖E₀ q + J (E₀ (J q))‖ ≤ δ / 2 * ‖q‖)
    (h₁ : ‖E q - E₀ q‖ ≤ δ / (4 * (M + 1)) * (M * (‖q‖ + w)))
    (h₂ : ‖E (J q) - E₀ (J q)‖ ≤ δ / (4 * (M + 1)) * (M * (‖q‖ + w))) (hδ : 0 < δ) (hw : 0 ≤ w) :
    ‖E q + J (E (J q))‖ ≤ δ * (‖q‖ + w) := by
  have h3 : δ / (4 * (M + 1)) * (M * (‖q‖ + w)) ≤ δ / 4 * (‖q‖ + w) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : E q + J (E (J q)) = E₀ q + J (E₀ (J q)) + (E q - E₀ q) + J (E (J q) - E₀ (J q)) := by
    rw [map_sub]
    abel
  rw [h4]
  refine norm_add₃_le.trans ?_
  have h5 := hJ (E (J q) - E₀ (J q))
  have h6 : δ / 2 * ‖q‖ ≤ δ / 2 * (‖q‖ + w) := by gcongr; linarith
  linarith

section Partner

variable {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ} {G : Fin m → ℝ → ℝ → Y → SpinorPair}
  {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {Q : Partner Y g}

/-- **Near couplings nearly commute with the exchange** of a curve and its partner. -/
theorem exists_norm_coupling_add_le (m : ℕ) (B : StripBounds) {f : ℂ → ℝ}
    (hf : IsProfile (1 / 2) f) : HoldsForStrips (g := g) B fun Z η τ C => ∀ {Y : Type v}
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
      {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {n : ℕ} {w : ℝ → Y → Fin 3 → ℝ} {θ : ℝ → Y → ℝ}
      {G : Fin m → ℝ → ℝ → Y → SpinorPair} {W : ℝ → Fin n → ℝ → Y → SpinorPair}
      {A φ : ℝ → ℝ → Y → ℍ[ℝ]} {z : ℝ → ℝ → MonopoleFloer.Field Y} {X : WideCurve Y g}
      {Q : Partner Y g}, X.Z = C → X.HasLine he u Z f θ G W A φ z →
      X.HasPartner he u w Z f θ G A φ Q → let P := Q.firstCopy he u w θ A φ X
      let P' := Q.toCurveCopy
      ∀ δ > 0, ∃ ε > 0, ∀ᶠ ρ in atTop,
    ∀ {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
      {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H} {b : ℝ →ᵇ H →L[ℝ] H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
      {ι' : (ℝ → Y → SpinorPair) → SquarePaths H'} {R' : PathOperator H'}
      {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H'} {B' J C'},
      P.HasOperators Z P' B' ρ ι R b ι' R' (.const ℝ s'.β₂) J C' →
      X.IsNearCoupling he u Z f η τ ε ρ (A ρ) (φ ρ) ι N N' →
      Q.IsCopy w he u Z f η ρ ι R ι' R' s' B' J C' →
      ∀ {a₁ a₂ V V' x x' y y'}, X.IsTest Z a₁ V x y → Q.curve.IsTest Z a₂ V' x' y' →
      ∀ r ∈ Icc (0 : ℝ) (1 / 2), ∀ {E J' : PathOperator (WithLp 2 (WithLp 2
        (IntervalFunctions g Z.α Z.β × H) × WithLp 2 (IntervalFunctions g Z.α Z.β × H')))} {q},
        E = greenSum (pathCoupling N N') (pathCoupling (s'.n.compLpL 2 volume)
          (s'.n'.compLpL 2 volume)) → J' = J.compLpL 2 volume → q = Z.paths x (ι V) x' (ι' V') →
        ‖E q + J' (E (J' q))‖ ≤
          δ * (‖q‖ + ‖Z.paths y (ι (P.hessian (-1) r ρ V)) y' (ι' (P'.hessian (-1) r ρ V'))‖) := by
  refine ((holdsForStrips_disjoint_tsupport B).and (holdsForStrips_isInnerCutoff B)).mono ?_
  intro Z η τ C hη _ ⟨⟨hα, hβ, _⟩, hτ⟩ Y _ _ _ _ _ _ _ e he u n w θ G W A φ z X Q hC hX hQ P P' δ hδ
  subst hC
  have hτ' : IsInnerCutoff P'.curve.Z 1 := ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩,
    fun _ => rfl, by simp [P', hQ.eq_empty], 1, one_pos, by simp [P', hQ.eq_empty]⟩
  obtain ⟨M, hM, h1⟩ := hQ.areExchanged.exists_norm_pathCoupling_sub_le hQ.isExchangeable
    hQ.isExchangeable' hX.isWide hQ.exists_hasLine.isWide hα hβ hη hτ.contDiff.continuous
  obtain ⟨ρ₀, h2⟩ := hX.isWide.exists_isNearCoupling hf hη hτ
  have h3 := hQ.areExchanged.eventually_norm_pathCoupling_add_le hQ.isExchangeable
    hQ.isExchangeable' hf hX.isWide hQ.exists_hasLine.isWide hα hβ hη hτ hτ' (half_pos hδ)
  refine ⟨δ / (4 * (M + 1)), by positivity, ?_⟩
  filter_upwards [h1, h3, eventually_ge_atTop ρ₀] with ρ h1 h3 hρ
  intro H H' _ _ _ _ _ _ ι R b N N' ι' R' s' B' J C' hO hN hP a₁ a₂ V V' x x' y y' ha ha' r hr E J'
    q hE hJ' hq
  obtain ⟨N₀, N₀', hN₀⟩ := h2 (A := A ρ) (φ := φ ρ) hρ hO.inner_eq
  have h4 : Q.form ρ = fun _ => Q.form ρ 0 := funext fun t => (hQ.form_eq ρ t).1
  have h5 : Q.spinor ρ = fun _ => Q.spinor ρ 0 := funext fun t => (hQ.form_eq ρ t).2
  have h6 := h3 hO hP.adjoint_eq hP.cutoff_eq hN₀ (by
    rw [h4, h5]
    exact hP.isStaticEnd.isNearCoupling) q
  obtain ⟨h7, h8⟩ := h1 hO hP.norm_apply (by positivity) hN hN₀ ha ha' r hr hE rfl hJ' hq rfl
  rw [← hJ'] at h6
  refine norm_add_le_of_norm_sub_le (fun p => ?_) hM h6 h7 h8 hδ (norm_nonneg _)
  rw [hJ']
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [J.coeFn_compLpL (p := 2) p] with t ht
  rw [ht, hP.norm_apply]

end Partner

end SeibergWitten.VortexSurface
