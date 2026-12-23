/-
Monopoles that differ by phases from a rigid solution over a part of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.FramesOverParts
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveFamily
import Canon.Lemmas.SeibergWitten.VortexSurface.ModeField
import Canon.Lemmas.SeibergWitten.VortexSurface.NondegenerateBound
import Canon.Lemmas.SeibergWitten.VortexSurface.PartPhase

/-!
# Monopoles near vortices over a part are non-degenerate

Let the frames and the perturbations of a family agree over an open part `O` of a three-manifold,
which contains vortices of an approximate solution. Let a monopole of the family differ by phases
from a solution near it over `O`, and let its spinor be large off a smaller part. Then the monopole
is non-degenerate. The constants are the same for the whole family.

## Main result

* `SeibergWitten.VortexSurface.exists_isNondegenerate_of_hasPhaseNear`
-/

open Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot Set
open MonopoleFloer (gaugeField)
open SeibergWitten.LargeField (IsFrameFamily IsSameOn)
open SeibergWitten.VortexPosition (HasPhaseNear)
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

omit [T2Space Y] [CompactSpace Y] in
/-- The linearised equations where the variation vanishes. -/
private theorem pathHessian_eq_zero {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {t : ℝ} {y : Y}
    (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), V p.1 p.2 = 0) (s : ℝ) : pathHessian he u s A φ V t y = 0 := by
  have h1 : V t y = 0 := h.self_of_nhds
  rw [pathHessian, pathDeriv_congr (g := fun _ _ => 0) h, h1]
  simp only [pathDeriv_const, pathSymbol, fieldTerm, map_zero, WithLp.zero_fst,
    WithLp.zero_snd, mul_zero, zero_mul, smul_zero, add_zero, Prod.mk_zero_zero]
  simp

section

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {g : Y → ℂ} {y : Y} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ᶠ p in 𝓝 y, ‖g p‖ = 1)
  {z : MonopoleFloer.Field Y}

include hu hu0 hg h1

/-- The linearised equations after a gauge transformation near a point. -/
private theorem norm_pathHessian_gaugeField {U : ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2) (s t : ℝ) :
    ‖pathHessian he u s (fun _ p => imQ ((gaugeField he u g z).1 p))
        (fun _ => (gaugeField he u g z).2) (fun t p => WithLp.toLp 2
          ((U t p).fst, spinorSMul (direction he u p) (g p) (U t p).snd)) t y‖ =
      ‖pathHessian he u s (fun _ p => imQ (z.1 p)) (fun _ => z.2) U t y‖ := by
  obtain ⟨θ, hθ, h2⟩ := exists_gaugeField_eq he u hg h1 z
  have h3 := pathHessian_gauge (he := he) (s := s) (A := fun _ p => imQ (z.1 p)) (φ := fun _ => z.2)
    (θ := fun _ => θ) hu hu0 ((hθ.comp contMDiff_snd).mdifferentiableAt (x := (t, y)) (by simp))
      (hU.mdifferentiableAt (by simp))
  have h4 := (continuous_snd.tendsto (t, y)).eventually h2
  have h5 := pathDeriv_congr (e := e) (t := t) (y := y)
    (f := fun t p => WithLp.toLp 2 ((U t p).fst, spinorSMul (direction he u p) (g p) (U t p).snd))
    (g := fun t p => WithLp.toLp 2 ((U t p).fst, spinorSMul (direction he u p)
      (Complex.exp (θ p * Complex.I)) (U t p).snd)) (h4.mono fun p hp => by rw [hp.1])
  have h6 := norm_turnVariation (he := he) (u := u) (θ := fun _ => θ)
    (V := pathHessian he u s (fun _ p => imQ (z.1 p)) (fun _ => z.2) U) (t := t) (y := y) hu0
  rw [turnVariation, ← h3] at h6
  rw [← h6, pathHessian, pathHessian, h5, h2.self_of_nhds.2 t, ← h2.self_of_nhds.1]
  simp only [gaugeField, ← h2.self_of_nhds.1]

end

/-- **The linearised equations near an exact solution.** A pair solves the equations over the open
set `O` and differs there by phases from an exact solution near a start. Its spinor is large off
`B`. Then the adjoint of the linearised equations is bounded below on the fields over `B`. -/
private theorem exists_pathMean_le_of_hasPhaseNear [MeasurableSpace Y] [BorelSpace Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (K : ℝ) {c : ℝ}
    (hc : 0 < c) {B O : Set Y} (hB : IsCompact B) (hO : IsOpen O) (hBO : B ⊆ O) :
    ∃ Q ⊆ O, IsCompact Q ∧ ∃ N τ₀ : ℝ, 1 ≤ N ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ K₁ : ℝ,
      ∃ X δ ρ₀ : ℝ, 0 < X ∧ 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → Fin 3 → ℝ) (v n : ℝ → Y → Fin 3 → ℝ)
        (χ : ℝ → Y → ℝ) (W : Fin 0 → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair)
        (x z : MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u (fun _ => w) v n K τ ρ χ W (fun _ => A) (fun _ => φ) →
      IsNearbyEnd e (1 / 16) ρ A φ V x → MonopoleFloer.IsSmoothField z →
      (∀ t, ∀ y ∈ O, pathError he u (fun _ => w) (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y = 0) →
      (∀ t, ∀ y ∈ Q, HasPhaseNear he u K₁ X δ (localScale (fun _ => w) (ρ ^ 2) t y) (fun _ => z)
        (fun _ => x) (t, y)) →
      (∀ t, ∀ y ∈ O \ B, ‖z.2 y‖ ≤ K * ρ ∧ c * ρ ^ 2 + ∑ k, ‖spinorDeriv he u
        (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y (unit k)‖ ≤ ‖z.2 y‖ ^ 2) →
      ∀ U : ℝ → Y → SpinorPair, IsTestField (univ ×ˢ B) U → pathMean e U ≤ ρ ^ (N * τ) *
        pathMean e (pathHessian he u (-1) (fun _ p => imQ (z.1 p)) (fun _ => z.2) U) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨Q, hQ, hBQ, hQO⟩ := exists_compact_between hB hO hBO
  obtain ⟨Q', hQ', hBQ', hQ'Q⟩ := exists_compact_between hB isOpen_interior hBQ
  obtain ⟨N, ε, τ₀, hN, hε, hτ₀, H⟩ := exists_pathMean_le_of_isMovingStart (he := he) hu hu0 K
    (half_pos hc) hB.isClosed isOpen_interior hBQ'
  obtain ⟨ρ₂, H2⟩ := exists_le_norm_gaugeField_sq (he := he) hu hu0 K hc
  refine ⟨Q, hQO, hQ, N, τ₀, hN, hτ₀, fun τ hτ hττ₀ K₁ => ?_⟩
  obtain ⟨ρ₁, H⟩ := H τ hτ hττ₀
  obtain ⟨X, δ, ρ₃, hX, hδ, H1⟩ := exists_gauge_of_hasPhaseNear (he := he) hu0 K K₁ hε hQ'.isClosed
    hQ'Q
  refine ⟨X, δ, max ρ₁ (max ρ₂ ρ₃), hX, hδ,
    fun ρ w v n χ W A φ V x z hρ h hx hz h0 hph hm U hU => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ₁, hρ₂, hρ₃⟩ := hρ
  obtain ⟨g, hgs, hg⟩ := H1 ρ τ w v n χ W A φ V x z hρ₃ h hx hph
  -- the fields in the other gauge
  obtain ⟨U', hU'⟩ : ∃ U' : ℝ → Y → SpinorPair, U' = fun t p => WithLp.toLp 2
    ((U t p).fst, spinorSMul (direction he u p) (g p) (U t p).snd) := ⟨_, rfl⟩
  have hUU' (t : ℝ) (y : Y) (h : U t y = 0) : U' t y = 0 := by
    simp only [hU', h]
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl (zero_mul _))
  have hU't : IsTestField (univ ×ˢ B) U' := by
    refine hU.of_eq_zero ?_ hUU'
    exact hU' ▸ (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hU.1).prodMk_space
        (contDiff_spinorSMul.comp_contMDiff ((hn.comp contMDiff_snd).prodMk_space
          ((hgs.comp contMDiff_snd).prodMk_space
            ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp hU.1)))))
  have hB' {t : ℝ} {y : Y} (hy : y ∉ B) : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), U p.1 p.2 = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hU.2.2 h).2
  have key := H ρ v n (fun _ => w) χ W (fun _ => A) (fun _ => φ)
    (fun _ p => imQ ((gaugeField he u g z).1 p)) (fun _ => (gaugeField he u g z).2) hρ₁ h
    (fun t y hy => ?_) (fun t y hy => ?_) U' hU't
  · have h1 (t : ℝ) (y : Y) : ‖U' t y‖ = ‖U t y‖ ∧
        ‖pathHessian he u (-1) (fun _ p => imQ ((gaugeField he u g z).1 p))
          (fun _ => (gaugeField he u g z).2) U' t y‖ =
            ‖pathHessian he u (-1) (fun _ p => imQ (z.1 p)) (fun _ => z.2) U t y‖ := by
      by_cases hy : y ∈ B
      · have h2 := (hg y (interior_subset (hBQ' hy))).1
        rw [hU', ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        exact ⟨congrArg (_ + · ^ 2) (norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y))
          h2.self_of_nhds _), norm_pathHessian_gaugeField hu hu0 hgs h2 hU.1 _ t⟩
      · have h3 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), U' p.1 p.2 = 0 := (hB' hy).mono fun p => hUU' p.1 p.2
        rw [pathHessian_eq_zero (hB' hy), pathHessian_eq_zero h3, h3.self_of_nhds,
          (hB' hy).self_of_nhds]
        simp
    simpa only [pathMean, fun t y => (h1 t y).1, fun t y => (h1 t y).2] using key
  · have hy' := interior_subset hy
    obtain ⟨h1, h2⟩ := hg y hy'
    obtain ⟨h3, h4⟩ := contMDiffAt_gaugeField hgs h1 hn hz t
    exact ⟨h3, h4, pathError_gaugeField_eq_zero hu hu0 hgs h1 hz
      (h0 t y (hQO (interior_subset (hQ'Q hy')))), h2 t⟩
  · have hy' := interior_subset hy.1
    obtain ⟨h1, h2⟩ := hm t y ⟨hQO (interior_subset (hQ'Q hy')), hy.2⟩
    exact H2 hρ₂ hgs (hg y hy').1 hz t h1 h2

/-- **Monopoles near a start are non-degenerate**, for a family of frames that agree over the open
set `O`. The spinor is large off `B`, and over a compact part of `O` the monopole differs from an
exact solution near the start by phases. -/
theorem exists_isNondegenerate_of_hasPhaseNear {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {E : ℝ → Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} (hE : IsFrameFamily E)
    (hE' : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) {I : Set ℝ}
    (hI : IsCompact I) {B O : Set Y} (hB : IsCompact B) (hO : IsOpen O) (hBO : B ⊆ O)
    (hEO : ∀ s ∈ I, ∀ y ∈ O, ∀ k, E s k y = e k y) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    let u (s : ℝ) (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • E s k y
    let u₀ (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • e k y
    ∃ Q ⊆ O, IsCompact Q ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ K₁ : ℝ, ∃ X δ ρ₀ : ℝ,
      0 < X ∧ 0 < δ ∧ ∀ (ρ : ℝ) (w : Y → Fin 3 → ℝ) (v n : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
        (W : Fin 0 → ℝ → Y → SpinorPair) (A φ : Y → ℍ[ℝ]) (V : Y → SpinorPair)
        (x : MonopoleFloer.Field Y), ρ₀ ≤ ρ →
      IsMovingStart he u₀ (fun _ => w) v n K τ ρ χ W (fun _ => A) (fun _ => φ) →
      IsNearbyEnd e (1 / 16) ρ A φ V x →
      ∀ s ∈ I, ∀ (w' : Y → Fin 3 → ℝ) (z : MonopoleFloer.Field Y), EqOn w' w O →
      MonopoleFloer.IsTame (hE' s) (u s) (fun _ => (w', 0)) →
      FurtherProofs.MonopoleKnot.IsMonopole (hE' s) (u s) (fun _ => (w', 0)) z →
      (∀ t, ∀ y ∈ Q, HasPhaseNear he u₀ K₁ X δ (localScale (fun _ => w) (ρ ^ 2) t y) (fun _ => z)
        (fun _ => x) (t, y)) →
      (∀ y ∉ B, ‖z.2 y‖ ≤ K * ρ ∧ c * ρ ^ 2 + ∑ k, ‖spinorDeriv (hE' s) (u s)
        (fun _ y => imQ (z.1 y)) (fun _ => z.2) 0 y (unit k)‖ ≤ ‖z.2 y‖ ^ 2) →
      MonopoleFloer.IsNondegenerate (hE' s) (u s) (fun _ => (w', 0)) (blowUp (E s) z) := by
  intro u u₀
  have hdir {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      direction he (fun y => ∑ k, m y k • e k y) = m := funext fun y =>
    direction_sum_smul he (by simpa only [dotProduct, ← sq] using hm1 y)
  have hu {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        fun y => (⟨y, ∑ k, m y k • e k y⟩ : TangentBundle (𝓡 3) Y) :=
    ContMDiff.sum_section fun k _ => (contMDiff_pi_space.1 hm k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn he k)
  have hu0 {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (y : Y) :
      ∑ k, m y k • e k y ≠ 0 := fun h => by
    have h1 := hm1 y
    rw [← hdir he] at h1
    simp [direction, h] at h1
  obtain ⟨B₁, hB₁, hBB₁, hB₁O⟩ := exists_compact_between hB hO hBO
  obtain ⟨B₂, hB₂, hB₁₂, hB₂O⟩ := exists_compact_between hB₁ hO hB₁O
  obtain ⟨Q, hQO, hQ, N, τ₀, hN, hτ₀, H⟩ := exists_pathMean_le_of_hasPhaseNear (he := he) (hu he)
    (hu0 he) K hc hB₂ hO hB₂O
  obtain ⟨D, hD, H1⟩ := exists_pathMean_le_of_parts he u₀ hO hB₁ hB₁₂ hB₂ hB₂O
  obtain ⟨C, H2⟩ := exists_forall_integral_massive_le hE hE' hm hm1 hI
  refine ⟨Q, hQO, hQ, min τ₀ (1 / (2 * N)), by positivity, fun τ hτ hτ' K₁ => ?_⟩
  obtain ⟨hττ₀, hτN⟩ := le_min_iff.1 hτ'
  obtain ⟨X, δ, ρ₁, hX, hδ, H⟩ := H τ hτ hττ₀ K₁
  obtain ⟨ρ₂, H3⟩ := eventually_atTop.1 ((tendsto_rpow_atTop
    (y := 1 / 2) (by norm_num)).eventually_ge_atTop (4 * D / √c))
  refine ⟨X, δ, max (max 1 ρ₁) (max ρ₂ (2 * |C| * |K| / c)), hX, hδ,
    fun ρ w v n χ W A φ V x hρ h hx s hs w' z hw hw' hz hph hm' => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ₁⟩, hρ₂, hρc⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hc0 := Real.sqrt_pos.2 hc
  have hsame : IsSameOn he (hE' s) u₀ (u s) w w' O := ⟨hO, fun y hy k => (hEO s hs y hy k).symm,
    fun y _ => by rw [hdir he, hdir (hE' s)], fun y hy => (hw hy).symm⟩
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => imQ (z.1 p.2) :=
    (imQCLM.contMDiff.comp hz.smooth.1).comp contMDiff_snd
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => z.2 p.2 :=
    hz.smooth.2.comp contMDiff_snd
  have hzn (t : ℝ) (y : Y) (k : Fin 4) : spinorDeriv (hE' s) (u s)
      (fun _ p => imQ (z.1 p)) (fun _ => z.2) t y (unit k) = spinorDeriv (hE' s) (u s)
        (fun _ p => imQ (z.1 p)) (fun _ => z.2) 0 y (unit k) := by
    simp [spinorDeriv, pathDeriv]
  refine isNondegenerate_of_pathMean_le (C := D * (ρ ^ (N * τ) + 1)) (hu (hE' s)) (hu0 (hE' s)) hw'
    hz (H1 (hE' s) (u' := u s) (fun _ p => imQ (z.1 p)) (fun _ => z.2) (ρ ^ (N * τ)) (2 / (√c * ρ))
      (hu (hE' s)) (hu0 (hE' s)) (fun y hy => ⟨?_, hEO s hs y hy⟩) hA hφ (by positivity)
        (by positivity) ?_ (H ρ w v n χ W A φ V x z hρ₁ h hx hz.smooth (fun t y hy => ?_) hph
          fun t y hy => ?_) fun U hU => ?_)
  · exact Finset.sum_congr rfl fun k _ => by rw [hEO s hs y hy]
  · rw [le_div_iff₀ (by positivity)] at hτN
    have h1 : ρ ^ (N * τ) ≤ ρ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have h2 : 1 ≤ ρ ^ (1 / 2 : ℝ) := Real.one_le_rpow hρ1 (by norm_num)
    have h3 : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by
      rw [← Real.rpow_add hρ0]
      norm_num
    have h4 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc0).1 (H3 ρ hρ₂))
      (by positivity : 0 ≤ ρ ^ (1 / 2 : ℝ))
    rw [← mul_div_assoc, div_le_one (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hD.le
    rw [mul_right_comm _ √c, h3] at h4
    linarith
  · rw [pathError_eq_of_isSameOn hsame hy]
    exact pathError_eq_zero_of_isMonopole hz t y
  · have h1 (k : Fin 4) : spinorDeriv he u₀ (fun _ p => imQ (z.1 p)) (fun _ => z.2) t
        y (unit k) = spinorDeriv (hE' s) (u s) (fun _ p => imQ (z.1 p)) (fun _ => z.2)
          0 y (unit k) := by
      rw [← hzn t y k]
      exact spinorDeriv_eq_of_isSameOn hsame hy.1 _ _ t _
    exact (hm' y fun h => hy.2 (interior_subset (hB₁₂ (interior_subset (hBB₁ h))))).imp_right
      (le_of_eq_of_le (congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => congrArg norm (h1 k))))
  · have hU1 : IsTestField univ U := ⟨hU.1, hU.2.1, subset_univ _⟩
    have hds : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (hE' s) (u s)) := by
      rwa [show direction (hE' s) (u s) = m from hdir _]
    have h1 : (√c / 2 * ρ * pathMean (E s) U) ^ 2 ≤ pathMean (E s) (pathHessian (hE' s) (u s) (-1)
        (fun _ p => imQ (z.1 p)) (fun _ => z.2) U) ^ 2 := by
      refine le_trans ?_ (H2 s hs (fun _ p => imQ (z.1 p)) (fun _ => z.2) U (-1) hA hφ hU1
        (.inr rfl))
      rw [mul_pow, pathMean_sq, ← integral_const_mul]
      refine integral_mono ((hU1.integrable_norm_sq (hE' s)).const_mul _)
        (hU1.integrable_mul_norm_sq (hE' s) (((hφ.continuous.norm.pow 2).sub
          (continuous_finsetSum _ fun k _ => (contMDiff_spinorDeriv hds hA hφ
            (unit k)).continuous.norm)).sub (continuous_const.mul hφ.continuous.norm))) fun p => ?_
      by_cases hp : U p.1 p.2 = 0
      · simp [hp]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨h2, h3⟩ := hm' p.2 fun h => (hU.2.2 (subset_tsupport _ hp)).2
        (interior_subset (hBB₁ h))
      have h4 : C * ‖z.2 p.2‖ ≤ |C| * (|K| * ρ) :=
        mul_le_mul (le_abs_self C) (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hρ0.le))
          (norm_nonneg _) (abs_nonneg _)
      have h5 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hρc) hρ0.le
      have h6 : (√c / 2 * ρ) ^ 2 = c * ρ ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
        ring
      have h7 : 0 < c * ρ ^ 2 := by positivity
      have h8 := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => congrArg norm (hzn p.1 p.2 k)
      rw [h6, h8]
      linarith
    have h2 := (sq_le_sq₀ (mul_nonneg (by positivity) (pathMean_nonneg _)) (pathMean_nonneg _)).1 h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

end SeibergWitten.VortexSurface
