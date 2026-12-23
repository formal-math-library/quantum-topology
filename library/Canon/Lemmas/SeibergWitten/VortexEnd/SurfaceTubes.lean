/-
Variations near multiple orbits, for approximate solutions along surfaces.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreSheets
import Canon.Lemmas.SeibergWitten.VortexEnd.StartCut
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceRings
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionCutoff

/-!
# Variations near multiple orbits

In tubes about closed orbits, where the sheets of a surface come together, the linearised
Seiberg-Witten equations at an approximate solution and their adjoint bound variations. The
functions that cut them off change slowly in the time, and in the space only far from the surface.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_tubeCutoffs`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace
open private exists_pathMean_le_of_isTubeStart_aux from
  Canon.Lemmas.SeibergWitten.VortexEnd.StartCut

noncomputable section

namespace SeibergWitten.VortexEnd

/-- Sheets without resonances, for later times. -/
theorem IsNonresonant.mono {τ φ S S' : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (h : IsNonresonant τ φ S a) (hS : S ≤ S') : IsNonresonant τ φ S' a := by
  obtain ⟨μ, n, hμ, ⟨Z, C, h1, h2, h3⟩, h4⟩ := h
  exact ⟨μ, n, hμ, ⟨Z, C, h1, fun i hi b hb => h2 i hi b (hS.trans_lt hb),
    fun i hi b hb => h3 i hi b (hS.trans_lt hb)⟩, h4⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι J : Type*} [Fintype ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **Variations near multiple orbits** are bounded by the linearised equations at an approximate
solution along a surface, and by their adjoint. -/
theorem StillSet.HasSurface.exists_tubeCutoffs (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    {f : ℂ → ℝ} (hf : IsProfile κ f)
    (hν : ∀ i, 1 < m i ∨ 1 < m' i → Irrational (ν i * (T i).period / (2 * Real.pi))) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : s = 1 → ∃ S, ∀ i,
      (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S (a i)) ∧
      (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S (a' i))) :
    ∃ K ε : ℝ, 0 ≤ K ∧ 0 < ε ∧ ∀ l L : ℝ, 4 ≤ l → l ≤ L → ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ r₀ > 0,
      ∀ (r c₀ : ℝ) (σ P B : ℝ → Y → ℍ[ℝ]), 0 < r → r ≤ r₀ →
      let Ω := simpleRegion T k m m' (S + L) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      IsNormalSection he u v Ω σ P B → IsPositiveMultiple Ω c₀ σ₀ σ →
        ∃ q : ι × Fin 3 → ℝ → Y → ℝ, (∀ j, HasBoundedDerivs e (q j)) ∧ (∀ j t y, 0 ≤ q j t y) ∧
          (∀ t y, ∑ j, q j t y ≤ 1) ∧
          (∀ p ∈ simpleRegion T k m m' S (2 * r) (2 / 3), ∑ j, q j p.1 p.2 = 0) ∧
          (∀ p ∉ simpleRegion T k m m' (S + l - 1) r (1 / 2), ∑ j, q j p.1 p.2 = 1) ∧
          (∀ j t y, q j t y ≠ 0 → y ∈ (T j.1).image (T j.1).radius) ∧
          ∃ C ρ₀ : ℝ, ∀ (ρ δ ε' M : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
            0 ≤ δ → δ ≤ 1 → IsSurfaceStart N v μ T k m m' ν κ ρ S L r δ ε' ε M f σ P B a a' A φ →
            IsTestField univ U → ∀ j, pathMean e (fun t y => q j t y • U t y) ≤
              K * (pathMean e (fun t y => q j t y • pathHessian he u s A φ U t y) +
                (8 / l + δ) * pathMean e U) +
              C / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨S₁, hS₁⟩ := h.exists_isSheets fun i => (h.disjoint_domain i).mono_left subset_union_left
  obtain ⟨S₂, hS₂, hr⟩ : ∃ S₂, S₁ ≤ S₂ ∧ (s = 1 → ∀ i,
      (1 < m i → IsNonresonant (T i).period (-ν i * (T i).period) S₂ (a i)) ∧
      (1 < m' i → IsNonresonant (T i).period (ν i * (T i).period) S₂ (a' i))) := by
    rcases hs with rfl | rfl
    · obtain ⟨S, hS⟩ := hr rfl
      exact ⟨max S₁ S, le_max_left _ _, fun _ i => ⟨fun hi => ((hS i).1 hi).mono (le_max_right _ _),
        fun hi => ((hS i).2 hi).mono (le_max_right _ _)⟩⟩
    · exact ⟨S₁, le_rfl, by norm_num⟩
  have hk (i : ι) (hi : 1 < k i) : 1 < m i ∧ 1 < m' i :=
    ⟨((hS₁ i).2.2 hi).1, ((hS₁ i).2.2 hi).2.1⟩
  obtain ⟨K, S₃, ε, hK, hε, hT⟩ := exists_pathMean_le_of_isTubeStart_aux (Y := Y) hu hu0 hκ
    (fun i => h.isAdapted i 0) hk (fun i hi => ⟨hν i hi, h.rotation_eq i hi⟩) (S₀ := S₂)
    (fun (i : ι) (hi : 1 < m i) => by simpa using ((hS₁ i).1 hi).mono hS₂)
    (fun (i : ι) (hi : 1 < m' i) => by simpa using ((hS₁ i).2.1 hi).mono hS₂) hs hr
  refine ⟨K, ε, hK, hε, fun l L hl hlL => ?_⟩
  have hl0 : 0 < l := by linarith
  obtain ⟨S₄, hring⟩ := h.exists_le_norm_of_ring L
  refine ⟨max (max 0 S₃) S₄, fun S hS => ?_⟩
  simp only [max_le_iff] at hS
  obtain ⟨⟨hS0, hS3⟩, hS4⟩ := hS
  obtain ⟨r₁, hr₁, hring⟩ := hring S hS4
  have hr₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, 4 * r < (T i).radius := eventually_all.2 fun i =>
    eventually_of_mem (Ioo_mem_nhdsGT (by linarith [(T i).radius_pos] : 0 < (T i).radius / 4))
      fun r hr => by linarith [hr.2]
  obtain ⟨r₂, hr₂, hr₂0⟩ := (hr₂.and self_mem_nhdsWithin).exists
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂0, fun r c₀ σ P B hr0 hr => ?_⟩
  intro Ω hσ hσσ₀
  have hrT (i : ι) : 4 * r < (T i).radius := by linarith [hr₂ i, hr.trans (min_le_right _ _)]
  obtain ⟨c, hc, hring⟩ := hring r c₀ σ hr0 (hr.trans (min_le_left _ _)) hσσ₀
  obtain ⟨τ, χ, hτ, hχ, h1, h2, h3, h4, h5, h6⟩ := exists_startPartition he (T := T) (k := k)
    (m := m) (m' := m') h.disjoint_tube hk hS0 hl hr0 hrT
  have hmul {f g : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y * g t y :=
    (hf.prodMk he hg).comp he (Φ := fun p => p.1 * p.2) contDiff_mul
  have hτ' (j : ι × Fin 3) : HasBoundedDerivs e fun t _ => τ j t :=
    hasBoundedDerivs_time (hτ j).1.1 (C := 1) (fun t => by
      rw [Real.norm_of_nonneg ((hτ j).2 t).1.1]
      exact ((hτ j).2 t).1.2) (hτ j).1.2
  have hg (j : ι × Fin 3) (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (frameDeriv e i (χ j)) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hχ j).1
  obtain ⟨m₀, hm₀, hμ⟩ := h.exists_pos
  -- where the cut-off functions change in the space
  have hring' (j : ι × Fin 3) (t : ℝ) (y : Y) (b : Fin 3)
      (h0 : τ j t * frameDeriv e b (χ j) y ≠ 0) : c ≤ ‖σ t y‖ ∧
        (t, y) ∈ simpleRegion T k m m' (S + L) r (1 / 2) ∧ y ∉ interior N.carrier := by
    obtain ⟨p, rfl, hp⟩ := h6 j t y b (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    have hpR : ‖p.2‖ < (T j.1).radius := by
      rcases hp with ⟨-, -, -, h7⟩ | ⟨-, -, h7⟩ <;> linarith [hrT j.1, (T j.1).radius_pos]
    exact ⟨hring j.1 t p (hp.imp_left fun hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩),
      mem_simpleRegion_of_tube h.disjoint_tube hrT
        (hp.imp (fun hp => ⟨by linarith [hp.2.1], hp.2.2⟩) fun hp => hp.2),
      fun h7 => disjoint_left.1 (h.disjoint_domain j.1)
        (.inr (N.carrier_subset_domain (interior_subset h7))) ⟨p, hpR, rfl⟩⟩
  have hG (j : ι × Fin 3) (b : Fin 3) := hσ.exists_pathMean_smul_le_of_strength hu hu0
    h.isSteady_field.toHasBoundedDerivs h.dotProduct_self hf hκ h.isSteady_length.toHasBoundedDerivs
    hm₀ hμ hc (hmul (hτ' j) (hasBoundedDerivs_const he (hg j b)))
    fun t y h0 => (hring' j t y b h0).1
  choose C ρ₁ hG using hG
  refine ⟨fun j t y => τ j t * χ j y, fun j => hmul (hτ' j) (hasBoundedDerivs_const he (hχ j).1),
    fun j t y => mul_nonneg ((hτ j).2 t).1.1 ((hχ j).2 y).1, h1, h2, h3, fun j t y h0 => ?_,
    ∑ j, ∑ b, K * |C j b|, 1 + ∑ j, ∑ b, |ρ₁ j b|, fun ρ δ ε' M A φ U hρ hδ hδ1 hst hU j => ?_⟩
  · by_contra h7
    refine h0 (image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => τ j p.1 * χ j p.2)
      (x := (t, y)) fun h8 => h7 ?_)
    obtain ⟨i, b⟩ := j
    have h9 := h5 _ h8
    have him {d : ℝ} (hd : d ≤ (T i).radius) (hy : y ∈ (T i).image d) :
        y ∈ (T i).image (T i).radius :=
      image_mono (fun (p : ℝ × ℂ) (hp : ‖p.2‖ < d) => hp.trans_le hd) hy
    fin_cases b
    · exact him (by linarith [(T i).radius_pos]) h9.2
    · exact him (by linarith [hrT i]) h9.2
    · exact him (by linarith [(T i).radius_pos]) h9.2
  · have hρ1 : 1 ≤ ρ := le_trans (le_add_of_nonneg_right (by positivity)) hρ
    have hρ0 : 0 < ρ := one_pos.trans_le hρ1
    have hL := hU.pathHessian (he := he) hu hu0 hst.contMDiff_form hst.contMDiff_spinor s
    have hq : HasBoundedDerivs e fun t y => τ j t * χ j y :=
      hmul (hτ' j) (hasBoundedDerivs_const he (hχ j).1)
    have hqU := hU.smul_of_tsupport (q := fun t y => τ j t * χ j y) hq.contMDiff ((h5 j).trans
      (tubeParts_subset (T j.1) S r hlL j.2))
    have hqL := hL.smul_of_tsupport (q := fun t y => τ j t * χ j y) hq.contMDiff (subset_univ _)
    have hgU := hU.pathMean_gradient_mul_le he (hτ j).1.1 (hχ j).1 (fun t => ((hτ j).2 t).2)
      fun y => by
        rw [abs_of_nonneg ((hχ j).2 y).1]
        exact ((hχ j).2 y).2
    have hρj (b : Fin 3) : ρ₁ j b ≤ ρ := by
      have h7 := Finset.single_le_sum (f := fun b => |ρ₁ j b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ b)
      have h8 := Finset.single_le_sum (f := fun j => ∑ b, |ρ₁ j b|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [le_abs_self (ρ₁ j b)]
    have hN := add_nonneg (pathMean_nonneg (e := e) U)
      (pathMean_nonneg (e := e) (pathHessian he u s A φ U))
    have hG' (b : Fin 3) : pathMean e (fun t y => (τ j t * frameDeriv e b (χ j) y) • U t y) ≤
        |C j b| / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hρ0]
      exact (hG j b s ρ A φ U hs (hρj b) hst.contMDiff_form hst.contMDiff_spinor
        (fun t y h0 => (hst.norm_sub_le (t, y) (hring' j t y b h0).2.1 (hring' j t y b h0).2.2).imp
          (·.trans hδ1) (·.trans hδ1)) hU).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hN)
    have hLq : pathMean e (pathHessian he u s A φ fun t y => (τ j t * χ j y) • U t y) ≤
        pathMean e (fun t y => (τ j t * χ j y) • pathHessian he u s A φ U t y) +
          pathMean e fun t y => ‖pathGradient e (fun t y => τ j t * χ j y) t y‖ • U t y := by
      have hgc : IsCompactPath fun t y =>
          ‖pathGradient e (fun t y => τ j t * χ j y) t y‖ • U t y :=
        hU.isCompactPath.of_eq_zero ((contMDiff_pathGradient he hq.contMDiff).continuous.norm.smul
          hU.1.continuous) fun t y h => by rw [h, smul_zero]
      refine (hqL.isCompactPath.norm_le_add he hgc zero_le_one zero_le_one fun t y => ?_).1.trans_eq
        (by rw [one_mul, one_mul])
      rw [pathHessian_smul (hq.contMDiff.mdifferentiableAt (by simp))
        (hU.1.mdifferentiableAt (by simp)), one_mul, one_mul, norm_smul ‖_‖, norm_norm,
        ← norm_pathSymbol hs]
      exact norm_add_le _ _
    have hqU1 : pathMean e (fun t y => (τ j t * χ j y) • U t y) ≤ 1 * pathMean e U :=
      pathMean_le_mul he zero_le_one hU fun t y => by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg ((hτ j).2 t).1.1 ((hχ j).2 y).1)]
        exact mul_le_mul_of_nonneg_right (mul_le_one₀ ((hτ j).2 t).1.2 ((hχ j).2 y).1
          ((hχ j).2 y).2) (norm_nonneg _)
    rw [one_mul] at hqU1
    have hC : (K * ∑ b, |C j b|) / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) ≤
        (∑ j, ∑ b, K * |C j b|) / ρ *
          (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hρ0.le) hN
      rw [Finset.mul_sum]
      exact Finset.single_le_sum (f := fun j => ∑ b, K * |C j b|) (fun _ _ => Finset.sum_nonneg
        fun _ _ => mul_nonneg hK (abs_nonneg _)) (Finset.mem_univ j)
    refine le_trans ?_ (add_le_add_right hC _)
    have h7 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hG' b
    rw [← Finset.sum_mul, ← Finset.sum_div] at h7
    rcases h4 j with hj | hj
    · refine (hT hS3 hρ1 hδ hrT hst.toIsTubeStart j.1 j.2 hj _ hqU).trans ?_
      rw [mul_div_assoc, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hqU1 hδ]) hK
    · have h8 : pathMean e (fun t y => (τ j t * χ j y) • U t y) = 0 := by simp [pathMean, hj]
      rw [h8]
      have h9 := pathMean_nonneg (e := e) U
      have h10 := pathMean_nonneg (e := e) fun t y =>
        (τ j t * χ j y) • pathHessian he u s A φ U t y
      positivity

end SeibergWitten.VortexEnd
