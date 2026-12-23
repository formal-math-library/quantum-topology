/-
Bounds of exact couplings between functions on a wide strip and fields along its curve.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.DenseTests
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.WideModeMaps

/-!
# Bounds of exact couplings

The modes of both types of the functions on a wide strip are bounded operators.  So the operators
between paths that are equal to them on smooth functions have a bound that does not depend on the
width of the vortices.  If they act on the values at each time, then so do their values.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsWide.exists_norm_le_of_isNearCoupling`: **the bounds.**
-/

open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

/-- Operators that act on the values of paths are not smaller than the operators of the values. -/
private theorem norm_le_norm_compLpL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : E →L[ℝ] F) :
    ‖n‖ ≤ ‖n.compLpL 2 (volume : Measure ℝ)‖ := by
  refine n.opNorm_le_bound (norm_nonneg _) fun x => ?_
  have h0 : volume (Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  have h1 : n.compLpL 2 volume (indicatorConstLp 2 measurableSet_Icc h0 x) =
      indicatorConstLp 2 measurableSet_Icc h0 (n x) := by
    refine Lp.ext ?_
    filter_upwards [n.coeFn_compLpL (p := 2) (indicatorConstLp 2 measurableSet_Icc h0 x),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := h0) (c := x),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := h0) (c := n x)]
      with t h2 h3 h4
    rw [h2, h3, h4]
    by_cases ht : t ∈ Icc (0 : ℝ) 1 <;> simp [ht]
  have h2 := (n.compLpL 2 volume).le_opNorm (indicatorConstLp 2 measurableSet_Icc h0 x)
  rw [h1, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
    norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top] at h2
  simpa using h2

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {f : ℂ → ℝ} {Z : StripSize g} {X : WideCurve Y g}

/-- **Exact couplings are bounded**, with a constant that does not depend on `ρ`. -/
theorem IsWide.exists_norm_le_of_isNearCoupling
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f)
    {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N' → ‖N‖ ≤ C ∧ ‖N'‖ ≤ C := by
  have hr := Z.r_pos
  have hη' (j : Fin g) : ContDiff ℝ ∞ (η j) ∧ (∀ s, η j s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∉ Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2), η j s = 0 :=
    ⟨hη.contDiff j, hη.mem_Icc j, fun s hs => hη.eq_zero fun h1 => hs
      ⟨by linarith [(hX.hasBarriers.left j).2.1, h1.1],
        by linarith [(hX.hasBarriers.right j).2.2.1, h1.2]⟩⟩
  obtain ⟨C, ρ₀, hC, h1⟩ := hX.exists_modeMaps hr hf (by norm_num) hη' hτ hτ1 hτZ
  refine ⟨max C (8 * (Z.K + 1)), ρ₀, fun {ρ A φ H _ _ _ ι N N'} hρ hι h =>
    ⟨N.opNorm_le_bound (hC.trans (le_max_left _ _)) fun x => ?_,
      N'.opNorm_le_bound (hC.trans (le_max_left _ _)) fun x => (h.norm_le x).trans ?_⟩⟩
  · obtain ⟨F, F', hF, hFa, -⟩ := h1 hρ hι
    obtain ⟨x, rfl⟩ := (dilatedPath (H := IntervalFunctions g Z.α Z.β) Z.c_pos).surjective x
    have h2 : N (dilatedPath Z.c_pos x) = F x := by
      refine dense_stripPath.induction (P := fun x => N (dilatedPath Z.c_pos x) = F x) ?_
        (isClosed_eq (by fun_prop) (by fun_prop)) x
      rintro x ⟨a, ha, hx⟩
      obtain ⟨y, hy⟩ : ∃ y : SquarePaths (IntervalFunctions g Z.α Z.β),
          IsPlanePath (wideOperator X.S X.m X.c a) y := by
        rcases isEmpty_or_nonempty (Fin g) with hg | ⟨⟨j⟩⟩
        · exact ⟨0, .of_forall fun t => .of_forall fun s => Subsingleton.elim _ _⟩
        have h2 := hX.hasBarriers.left j
        have h3 := hX.hasBarriers.right j
        obtain ⟨v, v', y, hv, hv', hy, -⟩ := ha.exists_path (by linarith)
        exact ⟨_, isPlanePath_wideOperator (by linarith) (by linarith) hv hv' hy⟩
      have h2 := h.norm_sub_le ha hx hy
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
      rw [h2, hFa a x ha hx]
    rw [h2, LinearIsometryEquiv.norm_map]
    exact (hF x).1.trans (by gcongr; exact le_max_left _ _)
  · gcongr
    exact le_max_right _ _

/-- **Exact static couplings are bounded**, with a constant that does not depend on `ρ`. -/
theorem IsWide.exists_norm_le_of_isNearCoupling_const
    (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q') (hf : IsProfile (1 / 2) f)
    {η : Fin g → ℝ → ℝ} {τ : ℂ → ℝ} (hη : IsEdgeCutoff Z.p₁ Z.q η) (hτ : ContDiff ℝ ∞ τ)
    (hτ1 : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hτZ : Disjoint (tsupport τ) X.Z) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
      {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] H}, ρ₀ ≤ ρ →
      (∀ V W, IsTestField univ V → IsTestField univ W →
        ⟪ι V, ι W⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
      X.IsNearCoupling he u Z f η τ 0 ρ A φ ι (n.compLpL 2 volume) (n'.compLpL 2 volume) →
        ‖n‖ ≤ C ∧ ‖n'‖ ≤ C := by
  obtain ⟨C, ρ₀, h⟩ := hX.exists_norm_le_of_isNearCoupling hf hη hτ hτ1 hτZ
  refine ⟨C, ρ₀, fun hρ hι hn => ?_⟩
  exact (h hρ hι hn).imp (norm_le_norm_compLpL _).trans (norm_le_norm_compLpL _).trans

end SeibergWitten.VortexSurface.WideCurve
