/-
The part of the linearised Seiberg-Witten equations that is not complex linear, at approximate
solutions along surfaces that end where the field does not move.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreMass
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.StartSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.AntilinearSurface

/-!
# Surfaces with a complex linear equation

We consider an approximate solution of the Seiberg-Witten equations with vortices along a surface.
Where the linearised equation of the surface is complex linear, the linearised Seiberg-Witten
equations are complex linear up to terms whose products with variations are small. This is also true
in the tubes about multiple orbits without shear, and near the vacuum. Near the zeros of the field
it is false.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_abs_integral_antilinearTerm_le`
-/

open Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The sum of the estimates. -/
private theorem le_of_parts {ρ δ I I' C C₁ C₂ C₂' D K K' u x q q' N N' : ℝ} (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hu : 0 ≤ u) (hx : 0 ≤ x) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (huN : u ≤ N) (hxN : x ≤ N') (hC : C = |C₁| + D + K * |C₂| * |C₂'|)
    (h₁ : I' ≤ C₁ * (δ + ρ⁻¹) * N * N') (h₂ : ρ * q ≤ C₂ * N) (h₂' : ρ * q' ≤ C₂' * N')
    (hK' : K' ≤ K * ρ) (h : I ≤ I' + (D * δ * (u * x) + K' * (q * q'))) :
    I ≤ C * (δ + ρ⁻¹) * N * N' := by
  have hN : 0 ≤ N := hu.trans huN
  have hN' : 0 ≤ N' := hx.trans hxN
  have hρ' : 0 < ρ⁻¹ := inv_pos.2 hρ
  have e1 : C₁ * (δ + ρ⁻¹) * N * N' ≤ |C₁| * (δ + ρ⁻¹) * N * N' := by
    gcongr
    exact le_abs_self C₁
  have e2 : D * δ * (u * x) ≤ D * δ * (N * N') := by gcongr
  have e3 : K' * (q * q') ≤ K * |C₂| * |C₂'| * ρ⁻¹ * N * N' := by
    have h3 := mul_le_mul (h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hN))
      (h₂'.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂') hN')) (by positivity) (by positivity)
    calc K' * (q * q') ≤ K * ρ * (q * q') := by gcongr
      _ = K * ρ⁻¹ * (ρ * q * (ρ * q')) := by
        field_simp
      _ ≤ K * ρ⁻¹ * (|C₂| * N * (|C₂'| * N')) := by gcongr
      _ = _ := by ring
  have e4 : 0 ≤ D * ρ⁻¹ * N * N' := by positivity
  have e5 : 0 ≤ K * |C₂| * |C₂'| * δ * N * N' := by positivity
  rw [hC]
  linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- A function with support in `W` is cut off near the closed set `N`. -/
private theorem exists_weights {N O W : Set Y} (hN : IsClosed N) (hO : IsOpen O) (hW : IsOpen W)
    (hWN : W ∩ N ⊆ O) {θ : Y → ℝ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hθW : tsupport θ ⊆ W) :
    ∃ θ₁ η₁ θ₂ η₂ : Y → ℝ, (ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₁ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η₁ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ₂ ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ η₂) ∧ (∀ y, θ y = θ₁ y + θ₂ y) ∧
        (∀ y, θ₁ y ≠ 0 → η₁ y = 1) ∧ (∀ y, η₁ y ≠ 0 → y ∈ O) ∧ (∀ y, θ₂ y ≠ 0 → η₂ y = 1) ∧
          (∀ y, 0 ≤ η₂ y) ∧ ∀ y, η₂ y ≠ 0 → y ∈ W \ N := by
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    hO.isClosed_compl (hN.inter (isClosed_tsupport θ))
    (disjoint_compl_left_iff_subset.2 fun y hy => hWN ⟨hθW hy.2, hy.1⟩)
  have h1 : tsupport (fun y => (1 - ψ y) * θ y) ⊆ W \ N := fun y hy => by
    refine ⟨hθW (closure_mono (fun z hz => right_ne_zero_of_mul hz) hy), fun h2 => ?_⟩
    by_cases h3 : y ∈ tsupport θ
    · refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      filter_upwards [eventually_nhdsSet_iff_forall.1 hψ1 y ⟨h2, h3⟩] with z hz
      rw [hz, sub_self, zero_mul, Pi.zero_apply]
    · exact h3 (closure_mono (fun z hz => right_ne_zero_of_mul hz) hy)
  have h2 : tsupport ψ ⊆ O := fun y hy => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 hψ0 y h) hy
  obtain ⟨η₁, hη₁0, hη₁1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) hO.isClosed_compl (isClosed_tsupport ψ) (disjoint_compl_left_iff_subset.2 h2)
  obtain ⟨η₂, hη₂0, hη₂1, hη₂⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (hW.sdiff hN).isClosed_compl (isClosed_tsupport fun y => (1 - ψ y) * θ y)
    (disjoint_compl_left_iff_subset.2 h1)
  refine ⟨fun y => ψ y * θ y, η₁, fun y => (1 - ψ y) * θ y, η₂, ⟨ψ.contMDiff.mul hθ,
    η₁.contMDiff, (contMDiff_const.sub ψ.contMDiff).mul hθ, η₂.contMDiff⟩, fun y => by ring,
    fun y hy => ?_, fun y hy => by_contra fun h => ?_, fun y hy => ?_, fun y => (hη₂ y).1,
    fun y hy => by_contra fun h => ?_⟩
  · exact (eventually_nhdsSet_iff_forall.1 hη₁1 y
      (subset_tsupport _ (left_ne_zero_of_mul hy))).self_of_nhds
  · exact hy (eventually_nhdsSet_iff_forall.1 hη₁0 y h).self_of_nhds
  · exact (eventually_nhdsSet_iff_forall.1 hη₂1 y (subset_tsupport _ hy)).self_of_nhds
  · exact hy (eventually_nhdsSet_iff_forall.1 hη₂0 y h).self_of_nhds

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The terms that are not complex linear, along surfaces**: their products with variations are
small on sets where the linearised equation of the surface is complex linear. -/
theorem StillSet.HasSurface.exists_abs_integral_antilinearTerm_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {J ι : Type*} [Finite ι]
    {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
    {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z Ω : Set (ℝ × Y)}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    {σ₀ σ P B : ℝ → Y → ℍ[ℝ]} {κ S L r c₀ d : ℝ} {f : ℂ → ℝ} {foot : ℝ × Y → ℝ × Y}
    {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hf : IsProfile κ f) (hκ : 0 < κ) (hL : 0 < L) (hr : 0 < r) (hrT : ∀ i, 4 * r < (T i).radius)
    (hΩ : Ω = simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier})
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    (hσσ₀ : IsPositiveMultiple Ω c₀ σ₀ σ) {W : Set Y} (hW : IsOpen W)
    (hWN : W ∩ N.carrier ⊆ interior N.core)
    (hB : ∀ p ∈ interior Ω, p.2 ∈ W → σ p.1 p.2 = 0 → B p.1 p.2 = 0) {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hθW : tsupport θ ⊆ W) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U X : ℝ → Y → SpinorPair),
      s = 1 ∨ s = -1 → ρ₀ ≤ ρ → 0 ≤ δ → δ ≤ 1 →
      IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ →
      IsTestField univ U → IsTestField univ X →
        |∫ p : ℝ × Y, θ p.2 * ⟪antilinearTerm he u v s A φ U p.1 p.2, X p.1 p.2⟫
            ∂(volume.prod (frameVolume e))| ≤
          C * (δ + ρ⁻¹) * (pathMean e U + pathMean e (pathHessian he u s A φ U)) *
            (pathMean e X + pathMean e (pathHessian he u (-s) A φ X)) := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hv := h.isSteady_field.toHasBoundedDerivs
  have hμ := h.isSteady_length.toHasBoundedDerivs
  obtain ⟨m₀, hm₀, hμm⟩ := h.exists_pos
  obtain ⟨_, hk'⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((hk' i).2.2 hi).1, ((hk' i).2.2 hi).2.1⟩
  obtain ⟨M₀, hM₀⟩ := N.isCompact_core.exists_bound_of_continuousOn fun y hy =>
    (N.eventually_vacuum.self_of_nhdsSet y hy).2.1.continuousAt.continuousWithinAt
  have hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 := by
    obtain ⟨M₁, hM₁⟩ := h.exists_abs_sub_le
    obtain ⟨C, hC, h1⟩ := hσσ₀.exists_norm_le
    refine ⟨|M₁| * C ^ 2, fun p hp => (hM₁ p.1 p.2 fun h2 =>
      (hΩ ▸ hp).2 (h.subset_interior h2)).trans ?_⟩
    calc M₁ * ‖σ₀ p.1 p.2‖ ^ 2 ≤ |M₁| * (C * ‖σ p.1 p.2‖) ^ 2 := by
          gcongr
          · exact le_abs_self M₁
          · exact (h1 p hp).1
      _ = _ := by ring
  -- the parts of the weight
  obtain ⟨θ₁, η₁, θ₂, η, ⟨hθ₁, hη₁, hθ₂, hη⟩, hθ12, hθη₁, hη₁N, hθ₂η, hη0, hηW⟩ :=
    exists_weights N.isClosed_carrier isOpen_interior hW hWN hθ hθW
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_simpleRegion_cutoff (he := he) (T := T) k m m'
    (S := S) (S' := S + L / 2) (r := 2 * r) (r' := 3 / 2 * r) (a := 2 / 3) (a' := 3 / 5)
    (by linarith) (by linarith) (fun i => by linarith [hrT i]) (by norm_num) (by norm_num)
  obtain ⟨χ', hχ', hχ01', hχ1', hχ0'⟩ := exists_simpleRegion_cutoff (he := he) (T := T) k m m'
    (S := S + L / 2) (S' := S + L) (r := 3 / 2 * r) (r' := r) (a := 3 / 5) (a' := 1 / 2)
    (by linarith) (by linarith) (fun i => by linarith [hrT i]) (by norm_num) (by norm_num)
  have hmul {f g : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y * g t y :=
    (hf.prodMk he hg).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
  have hw : HasBoundedDerivs e fun t y => 3 * (χ' t y * η y) :=
    (hmul hχ' (hasBoundedDerivs_const he hη)).comp he (contDiff_const.mul contDiff_id)
  have hwΩ (t : ℝ) (y : Y) (h0 : 0 < 3 * (χ' t y * η y)) : (t, y) ∈ Ω ∧ y ∈ W := by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul h0.ne')
    have h3 := hηW y h2
    exact ⟨hΩ ▸ ⟨hχ0' (t, y) ((hχ01' t y).1.lt_of_ne' h1), fun h4 => h3.2 (interior_subset h4)⟩,
      h3.1⟩
  have hwi (t : ℝ) (y : Y) (h0 : 0 < 3 * (χ' t y * η y)) : (t, y) ∈ interior Ω :=
    interior_maximal (t := {p : ℝ × Y | 0 < 3 * (χ' p.1 p.2 * η p.2)})
      (fun p hp => (hwΩ p.1 p.2 hp).1) (isOpen_lt continuous_const hw.contMDiff.continuous) h0
  have hχθ := hmul hχ (hasBoundedDerivs_const he hθ₂)
  obtain ⟨C₁, ρ₁, h1⟩ := hS.exists_abs_integral_antilinearTerm_le hσ hf hκ hμ hm₀ hμm hμσ hw
    (fun t y h0 => (hwΩ t y h0).1) (fun t y h0 =>
      hB (t, y) (hwi t y (one_pos.trans_le h0)) (hwΩ t y (one_pos.trans_le h0)).2) hχθ
    fun t y h0 => by
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      rw [hχ1' (t, y) (hχ0 (t, y) ((hχ01 t y).1.lt_of_ne' h1)), hθ₂η y h2]
      norm_num
  obtain ⟨C₂, ρ₂, h2⟩ := N.exists_pathMean_smul_le hu hu0 hκ (hasBoundedDerivs_const he hη₁)
    fun t y h0 => interior_subset (hη₁N y h0)
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_antilinearTerm_le (he := he) hu hu0 hv.contMDiff
    hv.exists_norm_le h.dotProduct_self
  obtain ⟨D₁, hD₁⟩ := (hasBoundedDerivs_const he hθ₁).exists_norm_le []
  obtain ⟨D, hD⟩ := (hasBoundedDerivs_const he hθ₂).exists_norm_le []
  obtain ⟨K, hK⟩ : ∃ K, K = |D₁| * (C₃ + 1 + √(2 * κ) * |M₀|) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ by positivity
  obtain ⟨C, hC⟩ : ∃ C, C = |C₁| + |D| + K * |C₂| * |C₂| := ⟨_, rfl⟩
  have key (ρ δ ε ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U X : ℝ → Y → SpinorPair)
      (hρ : max 1 (max ρ₁ ρ₂) ≤ ρ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
      (hst : IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε ε' M f σ P B a a' A φ)
      (hU : IsTestField univ U) (hX : IsTestField univ X) :
      |∫ p : ℝ × Y, θ p.2 * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, X p.1 p.2⟫
          ∂(volume.prod (frameVolume e))| ≤
        C * (δ + ρ⁻¹) * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) *
          (pathMean e X + pathMean e (pathHessian he u 1 A φ X)) := by
    simp only [max_le_iff] at hρ
    obtain ⟨hρ1, r1, r2⟩ := hρ
    have hρ0 : 0 < ρ := one_pos.trans_le hρ1
    have hA := hst.contMDiff_form
    have hφ := hst.contMDiff_spinor
    have e1 := h1 ρ δ A φ U X r1 hδ0 hδ hA hφ (fun p hp =>
      (hst.norm_sub_le p (hΩ ▸ hp).1 (hΩ ▸ hp).2).imp_left (·.trans hδ)) hU hX
    have hcore (t : ℝ) (y : Y) (hy : y ∈ N.core) := (hst.norm_sub_vacuum_le t y hy).imp
      (·.trans hδ) (·.trans hδ)
    have e2 := h2 (-1) ρ A φ U (.inr rfl) r2 hA hφ hcore hU
    have e2' := h2 1 ρ A φ X (.inl rfl) r2 hA hφ hcore hX
    have hE := isCompactPath_antilinearTerm (he := he) hu hu0 hv.contMDiff hA hφ hU (-1)
    have hint {g : ℝ → Y → ℝ} (hg : HasBoundedDerivs e g) : Integrable (fun p : ℝ × Y =>
        g p.1 p.2 * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, X p.1 p.2⟫)
          (volume.prod (frameVolume e)) := by
      have i1 : IsCompactPath fun t y => g t y • antilinearTerm he u v (-1) A φ U t y :=
        hE.of_eq_zero (hg.contMDiff.continuous.smul hE.1) fun t y h => by rw [h, smul_zero]
      simpa only [real_inner_smul_left] using i1.integrable_inner he hX.isCompactPath
    have hη₁X {X : ℝ → Y → SpinorPair} (hX : IsTestField univ X) :
        IsTestField univ fun t y => η₁ y • X t y :=
      hX.smul_of_tsupport (hasBoundedDerivs_const he hη₁).contMDiff (subset_univ _)
    have hpt (p : ℝ × Y) : |θ p.2 * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, X p.1 p.2⟫ -
        χ p.1 p.2 * θ₂ p.2 * ⟪antilinearTerm he u v (-1) A φ U p.1 p.2, X p.1 p.2⟫| ≤
          |D| * δ * (‖U p.1 p.2‖ * ‖X p.1 p.2‖) +
            K * ρ * (‖η₁ p.2 • U p.1 p.2‖ * ‖η₁ p.2 • X p.1 p.2‖) := by
      obtain ⟨t, y⟩ := p
      rw [hθ12, ← sub_mul, show θ₁ y + θ₂ y - χ t y * θ₂ y = (1 - χ t y) * θ₂ y + θ₁ y by ring,
        add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · by_cases hp : (t, y) ∈ simpleRegion T k m m' S (2 * r) (2 / 3)
        · rw [hχ1 _ hp, sub_self, zero_mul, zero_mul, abs_zero]
          positivity
        · obtain ⟨i, hi, ⟨q, hq, hqy⟩, h4⟩ :=
            hst.norm_betaPart_le (fun i t => h.isAdapted i t) hk hL hrT hp
          obtain rfl : T i q = y := hqy
          have h5 : ‖antilinearTerm he u v (-1) A φ U t (T i q)‖ ≤ δ * ‖U t (T i q)‖ := by
            rw [antilinearTerm_eq hv.contMDiff h.dotProduct_self hu hu0 (-1) A φ
              (hU.1.mdifferentiableAt (by simp)), geometryTerm_eq_zero hv.contMDiff
                (h.isAdapted i) (fun t => (h.rotation_eq i hi t).2) (-1) t hq, zero_apply,
              zero_add, norm_massTerm, norm_mul, norm_imQ (hn1 _), mul_one]
            exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
          have h6 : |1 - χ t (T i q)| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.2 (hχ01 t _).2)]
            linarith [(hχ01 t (T i q)).1]
          rw [abs_mul, abs_mul]
          calc _ ≤ 1 * |D| * (δ * ‖U t (T i q)‖ * ‖X t (T i q)‖) :=
                mul_le_mul (mul_le_mul h6 ((hD t _).trans (le_abs_self D)) (abs_nonneg _)
                  zero_le_one) ((abs_real_inner_le_norm _ _).trans
                    (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))) (abs_nonneg _) (by positivity)
            _ = _ := by ring
      · by_cases h0 : θ₁ y = 0
        · rw [h0, zero_mul, abs_zero]
          positivity
        · have hy := interior_subset (hη₁N y (by rw [hθη₁ y h0]; exact one_ne_zero))
          have h4 : ‖φ t y‖ ≤ 1 + ρ * √(2 * κ) * |M₀| := by
            refine (norm_le_norm_sub_add _ _).trans (add_le_add (hcore t y hy).2 ?_)
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left ((hM₀ y hy).trans (le_abs_self _)) (by positivity)
          have h5 : C₃ + ‖betaPart (v t y) (direction he u y) (φ t y)‖ ≤
              (C₃ + 1 + √(2 * κ) * |M₀|) * ρ := by
            have h6 := LargeField.norm_betaPart_le (h.dotProduct_self t y) (hn1 y) (φ t y)
            nlinarith
          have h6 := (h3 (-1) A φ U t y (by simp) (hU.1.mdifferentiableAt (by simp))).trans
            (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
          rw [abs_mul, hθη₁ y h0, one_smul, one_smul, hK]
          exact (mul_le_mul ((hD₁ t y).trans (le_abs_self D₁)) ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right h6 (norm_nonneg _))) (abs_nonneg _)
              (abs_nonneg _)).trans_eq (by ring)
    have e3 := abs_integral_le_of_abs_sub_le he hU.isCompactPath hX.isCompactPath
      (hη₁X hU).isCompactPath (hη₁X hX).isCompactPath (hint (hasBoundedDerivs_const he hθ))
      (hint hχθ) (by positivity) (by positivity) hpt
    exact le_of_parts hρ0 hδ0 (abs_nonneg D) (by positivity) (pathMean_nonneg U)
      (pathMean_nonneg X) (pathMean_nonneg _) (pathMean_nonneg _)
      (le_add_of_nonneg_right (pathMean_nonneg _)) (le_add_of_nonneg_right (pathMean_nonneg _)) hC
      e1 e2 e2' le_rfl e3
  refine ⟨C, max 1 (max ρ₁ ρ₂), fun s ρ δ ε ε' M A φ U X hs hρ hδ0 hδ hst hU hX => ?_⟩
  rcases hs with rfl | rfl
  · have h4 := key ρ δ ε ε' M A φ X U hρ hδ0 hδ hst hX hU
    rw [mul_right_comm] at h4
    refine Eq.trans_le (congrArg abs (integral_congr_ae (.of_forall fun p => ?_))) h4
    exact congrArg (θ p.2 * ·) (inner_antilinearTerm hu hu0 hv.contMDiff h.dotProduct_self 1 A φ
      (hU.1.mdifferentiableAt (by simp)) (hX.1.mdifferentiableAt (by simp)))
  · rw [neg_neg]
    exact key ρ δ ε ε' M A φ U X hρ hδ0 hδ hst hU hX

end SeibergWitten.VortexEnd
