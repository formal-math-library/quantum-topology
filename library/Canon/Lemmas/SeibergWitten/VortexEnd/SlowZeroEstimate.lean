/-
The linearised Seiberg-Witten equations near a zero of the perturbation, for a slow function.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ContinuedSection
import Canon.Lemmas.SeibergWitten.VortexEnd.CoreMass
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts
import Canon.Lemmas.SeibergWitten.ZeroLine.RayEstimate

/-!
# Variations near a zero of the perturbation, at the scale of a slow function

A solution of the Seiberg-Witten equations has lines of vortices that end at the zeros of the
perturbation. A function cuts variations off along such a line. The linearised equations bound the
part near the zero at the scale `Λ` of the field, up to the size of the variation where the function
changes.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_parts`: the derivatives of the function.
* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le_of_slow`: the estimate.
-/

open Complex Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The linearised equations on the product of a cut-off function and a variation, if the
derivatives of the function have several parts. -/
theorem pathMean_pathHessian_smul_le_sum
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {ι : Type*} [Fintype ι]
    {f : ℝ → Y → ℝ} {χ : ι → ℝ → Y → ℝ} {A φ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair} {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hχ : ∀ i, Continuous fun p : ℝ × Y => χ i p.1 p.2)
    (hfχ : ∀ t y, ‖pathGradient e f t y‖ ≤ ∑ i, |χ i t y|)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField univ U) :
    pathMean e (pathHessian he u s A φ fun t y => f t y • U t y) ≤
      pathMean e (fun t y => f t y • pathHessian he u s A φ U t y) +
        ∑ i, pathMean e fun t y => χ i t y • U t y := by
  have hL := (hU.pathHessian (he := he) hu hu0 hA hφ s).isCompactPath
  have hV : IsCompactPath fun t y => f t y • pathHessian he u s A φ U t y :=
    hL.of_eq_zero (hf.continuous.smul hL.1) fun t y h => by rw [h, smul_zero]
  have hUc := hU.isCompactPath
  have hχU (i : ι) : IsCompactPath fun t y => χ i t y • U t y :=
    hUc.of_eq_zero ((hχ i).smul hUc.1) fun t y h => by rw [h, smul_zero]
  have hn1 {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) : IsCompactPath fun t y => ‖V t y‖ :=
    hV.of_eq_zero hV.1.norm fun t y h => by rw [h, norm_zero]
  have hn2 (V : ℝ → Y → SpinorPair) : pathMean e (fun t y => ‖V t y‖) = pathMean e V := by
    simp only [pathMean, norm_norm]
  have h2 := IsCompactPath.sum Finset.univ fun i _ => hn1 (hχU i)
  refine ((((hn1 hV).add h2).pathMean_le_mul he zero_le_one fun t y => ?_).trans_eq
    (one_mul _)).trans (((hn1 hV).pathMean_add_le he h2).trans (add_le_add (hn2 _).le
      ((IsCompactPath.pathMean_sum_le he Finset.univ fun i _ => hn1 (hχU i)).trans_eq
        (Finset.sum_congr rfl fun i _ => hn2 _))))
  rw [pathHessian_smul (hf.mdifferentiableAt (by simp)) (hU.1.mdifferentiableAt (by simp)), one_mul]
  refine (norm_add_le _ _).trans (le_trans ?_ (le_abs_self _))
  have h4 := mul_le_mul_of_nonneg_right (hfχ t y) (norm_nonneg (U t y))
  simp only [norm_smul, Real.norm_eq_abs, norm_pathSymbol hs, ← Finset.sum_mul]
  linarith

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

/-- **The derivatives of a function that cuts off a zero** are small near the vortices. The rest has
a part in the core and a part outside of the set, where the normal section is not small. -/
theorem StillSet.exists_parts {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J} {j : J} {b χ : Y → ℝ}
    (hbs : tsupport b ⊆ (N.chart j).toFun '' (N.chart j).region)
    (hbc : ∀ y ∈ N.carrier, y ∈ tsupport b → y ∈ interior N.core ∨ ∀ᶠ x in 𝓝 y, b x = 1)
    (hχ : ∀ y, 0 ≤ χ y) {d : ℝ} (hd : 0 < d)
    (h : ∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport b → ‖p.2‖ < d →
      0 < (N.chart j).length p.1 →
        ∀ i, |frameDeriv e i b ((N.chart j).toFun p)| ≤ χ ((N.chart j).toFun p))
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : N.IsContinued (interior N.carrier) v μ σ) (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hμ : ∀ t y, 0 < μ t y) (hσ0 : Continuous (σ 0))
    (hj : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖) :
    ∃ c > 0, ∃ q : Fin 2 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q k)) ∧
      ∀ i y, |frameDeriv e i b y| ≤ χ y + ∑ k, |q k y * frameDeriv e i b y| ∧
        (q 0 y * frameDeriv e i b y ≠ 0 → y ∈ N.core) ∧
        (q 1 y * frameDeriv e i b y ≠ 0 → y ∈ N.domain \ N.carrier ∧ ∀ t, c ≤ ‖σ t y‖) := by
  obtain ⟨c, hc, hcσ⟩ := hσ.exists_le_norm hv hμ isOpen_interior hσ0 hj hd
  -- a function that is zero where the section is small
  obtain ⟨ψ, hψ, hψ1, hψ0, hψc⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    (isClosed_le hσ0.norm (continuous_const (y := c / 2)))
    (isClosed_le (continuous_const (y := c)) hσ0.norm) (disjoint_left.2 fun y hy hy1 => by
      have h1 : ‖σ 0 y‖ ≤ c / 2 := hy
      have h2 : c ≤ ‖σ 0 y‖ := hy1
      linarith)
  -- a function that is one at the points of the set, and zero outside of the core
  have hb0 {y : Y} (hy : y ∉ tsupport b) (i : Fin 3) : frameDeriv e i b y = 0 :=
    frameDeriv_eq_zero_of_eqOn (isClosed_tsupport _).isOpen_compl
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) hy i
  have hGb : closure {y | ∃ i, frameDeriv e i b y ≠ 0} ⊆ tsupport b :=
    closure_minimal (fun y ⟨i, hy⟩ => not_not.1 fun h2 => hy (hb0 h2 i)) (isClosed_tsupport _)
  have hGc : closure {y | ∃ i, frameDeriv e i b y ≠ 0} ∩ N.carrier ⊆ interior N.core := by
    refine fun y hy => (hbc y hy.2 (hGb hy.1)).resolve_right fun hk => ?_
    obtain ⟨O, hO1, hO, hyO⟩ := eventually_nhds_iff.1 hk
    obtain ⟨x, hx, i, hi⟩ := mem_closure_iff.1 hy.1 O hO hyO
    exact hi (frameDeriv_eq_zero_of_eqOn hO hO1 hx i)
  obtain ⟨θ, hθ, hθ1, hθ0, hθc⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    isOpen_interior.isClosed_compl (isClosed_closure.inter N.isClosed_carrier)
    (disjoint_compl_left_iff_subset.2 hGc)
  refine ⟨c / 2, half_pos hc, ![θ, fun y => (1 - θ y) * ψ y], ?_,
    fun i y => ⟨?_, fun h2 => ?_, fun h2 => ?_⟩⟩
  · intro k
    fin_cases k
    · exact hθ
    · exact (contMDiff_const.sub hθ).mul hψ
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hχy := hχ y
    by_cases hy : frameDeriv e i b y = 0
    · rw [hy, abs_zero, mul_zero, mul_zero, abs_zero]
      positivity
    by_cases hyc : y ∈ N.carrier
    · rw [(hθc y).1 ⟨subset_closure ⟨i, hy⟩, hyc⟩, one_mul, sub_self, zero_mul, zero_mul, abs_zero,
        add_zero]
      exact le_add_of_nonneg_left hχy
    have hyb : y ∈ tsupport b := not_not.1 fun h3 => hy (hb0 h3 i)
    obtain ⟨p, hp, rfl⟩ := hbs hyb
    by_cases h3 : d ≤ ‖p.2‖ ∨ (N.chart j).length p.1 ≤ 0
    · rw [(hψc _).1 (hcσ p (subset_closure hp) (fun h4 => hyc (interior_subset h4)) h3), mul_one]
      refine le_add_of_nonneg_of_le hχy ?_
      rw [← abs_of_nonneg (abs_nonneg _)]
      exact le_trans (by rw [← add_mul]; simp) (abs_add_le _ _)
    · rw [not_or, not_le, not_le] at h3
      exact (h p hp hyb h3.1 h3.2 i).trans (le_add_of_nonneg_right (by positivity))
  · refine interior_subset (not_not.1 fun h3 => h2 ?_)
    simp [(hθ0 y).1 h3]
  · have h3 : frameDeriv e i b y ≠ 0 := right_ne_zero_of_mul h2
    have hyc : y ∉ N.carrier := fun h4 => h2 (by simp [(hθc y).1 ⟨subset_closure ⟨i, h3⟩, h4⟩])
    obtain ⟨p, hp, rfl⟩ := hbs (not_not.1 fun h4 => h3 (hb0 h4 i))
    refine ⟨⟨.inr (mem_iUnion.2 ⟨j, p, subset_closure hp, rfl⟩), hyc⟩, fun t => ?_⟩
    rw [hσ.apply_eq hv hμ (subset_closure hp) (fun h4 => hyc (interior_subset h4)) t]
    refine (not_le.1 fun h4 => h2 ?_).le
    simp [(hψ0 _).1 h4]

/-- **Near the zeros of the field** variations are bounded at the scale `Λ` of the field, up to
their size where the cut-off function `b` changes. -/
theorem StillSet.exists_pathMean_smul_le_of_slow {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J]
      {N : StillSet he u J} {j : J} {b χ : Y → ℝ} {Λ η c : ℝ} {v : ℝ → Y → Fin 3 → ℝ}
      {μ : ℝ → Y → ℝ} {m₀ : ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
      {S l r ε' M : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ},
      -- the function `b` is slow, and changes only where `χ` is not zero
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ →
      (∀ y, b y ∈ Icc 0 1 ∧ χ y ∈ Icc 0 1) →
      tsupport b ⊆ (N.chart j).toFun '' (N.chart j).region →
      (∀ y ∈ N.carrier, y ∈ tsupport b → y ∈ interior N.core ∨ ∀ᶠ x in 𝓝 y, b x = 1) →
      0 < Λ → 0 ≤ η → 0 < c →
      (∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport b →
        |(N.chart j).length p.1| ≤ Λ * ‖(N.chart j).rate‖ ∧
          (‖p.2‖ < c → 0 < (N.chart j).length p.1 → ∀ i,
            |frameDeriv e i b ((N.chart j).toFun p)| ≤ η / Λ * χ ((N.chart j).toFun p))) →
      HasBoundedDerivs e v → (∀ t y, v t y ⬝ᵥ v t y = 1) → HasBoundedDerivs e μ → 0 < m₀ →
      (∀ t y, m₀ ≤ μ t y) → IsProfile κ f → IsNormalSection he u v Ω σ P B →
      N.IsContinued (interior N.carrier) v μ σ →
      (∀ i, r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) →
      ∃ K ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 →
        ρ₀ ≤ ρ → IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        IsTestField univ U → pathMean e (fun t y => b y • U t y) ≤
          C * (Λ * pathMean e (fun t y => b y • pathHessian he u s A φ U t y) +
            η * pathMean e fun t y => χ y • U t y) +
              K / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := IsNearSlices.exists_pathMean_le_of_lt (Y := Y) hκ
  refine ⟨min ε 1, 6 * C, by positivity, by positivity, fun {e he u} hu0 hu {J ι} _ {N j b χ Λ η d v
    μ m₀ T k m m' ν S l r ε' M f Ω σ P B a a'} hb hχ hbχ hbs hbc hΛ hη hd hslow hv hv1 hμ hm hμm hf
    hσ hσN hT => ?_⟩
  have hn := contMDiff_direction he u hu hu0
  have hS (t : ℝ) {y : Y} (hy : y ∈ N.domain) :
      (t, y) ∈ simpleRegion T k m m' (S + l) r (1 / 2) := fun i => by
    have h1 {d : ℝ} (hd : d ≤ (T i).radius) : y ∉ (T i).image d := fun h2 =>
      disjoint_left.1 (hT i).2 hy (image_mono (fun p hp => lt_of_lt_of_le hp hd) h2)
    have h2 := (T i).radius_pos
    exact ⟨fun _ => h1 (hT i).1, fun _ _ => h1 (by linarith), fun _ _ => h1 (by linarith)⟩
  have hN {s ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (hρ : 0 < ρ)
      (hA : IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 (min ε 1) ε' M f σ P B a a' A φ) (t : ℝ) :
      |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖ := by
    obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
    have h1 := hg.abs_deriv_le t
    rw [deriv_const_mul_field, abs_mul, abs_of_pos (by positivity), norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg hρ.le, mul_left_comm] at h1
    exact (le_of_mul_le_mul_left h1 (by positivity)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
  by_cases hrate1 : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖
  swap
  · exact ⟨0, 1, fun s ρ A φ U hs hρ hA hU =>
      (hrate1 (hN (s := s) (zero_lt_one.trans_le hρ) hA)).elim⟩
  obtain ⟨c, hc, q, hq, hqb⟩ := StillSet.exists_parts (χ := fun y => η / Λ * χ y) hbs hbc
    (fun y => mul_nonneg (by positivity) (hbχ y).2.1) hd (fun p hp hpb => (hslow p hp hpb).2) hσN
    hv1 (fun t y => hm.trans_le (hμm t y))
    (hσ.contMDiff.continuous.comp (Continuous.prodMk_right 0)) hrate1
  have hqi (k : Fin 2) (i : Fin 3) : HasBoundedDerivs e fun _ y => q k y * frameDeriv e i b y :=
    hasBoundedDerivs_const he ((hq k).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hb))
  have h0 (i : Fin 3) := N.exists_pathMean_smul_le hu hu0 hκ (hqi 0 i) fun t y h => (hqb i y).2.1 h
  have h1 (i : Fin 3) := hσ.exists_pathMean_smul_le_of_strength hu hu0 hv hv1 hf hκ hμ hm hμm hc
    (hqi 1 i) fun t y h => ((hqb i y).2.2 h).2 t
  choose C₀ ρ₀ h0 using h0
  choose C₁ ρ₁ h1 using h1
  have hrate := norm_pos_iff.2 (N.chart j).isFlatLine.rate_ne_zero
  obtain ⟨C', hC'⟩ : ∃ C', C' = ∑ i, (|C₀ i| + |C₁ i|) := ⟨_, rfl⟩
  have hρi (i : Fin 3) : |ρ₀ i| + |ρ₁ i| ≤ ∑ i, (|ρ₀ i| + |ρ₁ i|) := Finset.single_le_sum
    (f := fun i => |ρ₀ i| + |ρ₁ i|) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ i, (|ρ₀ i| + |ρ₁ i|) := by positivity
  have h3 : 0 ≤ ((2 * Λ) ^ 3 * ‖(N.chart j).rate‖)⁻¹ := by positivity
  refine ⟨C * (2 * Λ) * C', 1 + ∑ i, (|ρ₀ i| + |ρ₁ i|) + ((2 * Λ) ^ 3 * ‖(N.chart j).rate‖)⁻¹,
    fun s ρ A φ U hs hρ hA hU => ?_⟩
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ2 : ((2 * Λ) ^ 3 * ‖(N.chart j).rate‖)⁻¹ ≤ ρ := by linarith
  have hρ3 (i : Fin 3) : ρ₀ i ≤ ρ ∧ ρ₁ i ≤ ρ :=
    ⟨by linarith [hρi i, le_abs_self (ρ₀ i), abs_nonneg (ρ₁ i)],
      by linarith [hρi i, le_abs_self (ρ₁ i), abs_nonneg (ρ₀ i)]⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hnorm : ‖(ρ : ℂ) ^ 2 * (N.chart j).rate‖ = ρ ^ 2 * ‖(N.chart j).rate‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hρ0.le]
  obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
  -- the estimate in the flat coordinates
  have e1 := h (hg.mono_set hg.isFlatRegion.isOpen subset_rfl (min_le_left ε 1)) hn
    hA.contMDiff_form hA.contMDiff_spinor (Λ := 2 * Λ) (by positivity) (by
      rw [hnorm]
      rw [inv_le_iff_one_le_mul₀' (by positivity)] at hρ2
      have h4 : ρ ≤ ρ ^ 2 := le_self_pow₀ hρ1 two_ne_zero
      refine hρ2.trans ?_
      rw [mul_assoc, mul_comm ‖_‖]
      gcongr) hs (fun t y => b y • U t y) (hU.smul_of_tsupport (q := fun _ => b)
        (hb.comp contMDiff_snd) fun x hx => by
          have h4 : x.2 ∈ tsupport b := tsupport_comp_subset_preimage b continuous_snd hx
          obtain ⟨p, hp, hpx⟩ := hbs h4
          refine ⟨p, ⟨hp, ?_⟩, hpx⟩
          have h5 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hslow p hp (hpx ▸ h4)).1)
            (sq_nonneg ρ)
          have h6 : 0 < Λ * (ρ ^ 2 * ‖(N.chart j).rate‖) := by positivity
          rw [hnorm]
          linarith)
  -- the derivatives of the function
  have e2 := pathMean_pathHessian_smul_le_sum (he := he) hu hu0 (s := s) (f := fun _ => b)
    (χ := fun (k : Option (Fin 2 × Fin 3)) _ y =>
      k.elim (3 * (η / Λ) * χ y) fun k => q k.1 y * frameDeriv e k.2 b y) hs
    (hb.comp contMDiff_snd)
      (fun k => k.rec (continuous_const.mul (hχ.continuous.comp continuous_snd))
        fun k => (hqi k.1 k.2).contMDiff.continuous) (fun t y => by
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_smul, norm_unit, mul_one, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero,
          pathDeriv_unit_succ, deriv_const, abs_zero, zero_add, Real.norm_eq_abs]
        refine (Finset.sum_le_sum fun i _ => (hqb i y).1).trans_eq ?_
        rw [Finset.sum_add_distrib, Fintype.sum_option, Fintype.sum_prod_type_right]
        congr 1
        · rw [Option.elim_none, abs_of_nonneg (mul_nonneg (by positivity) (hbχ y).2.1),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          rfl) hA.contMDiff_form hA.contMDiff_spinor hU
  have e3 (i : Fin 3) := h0 i s ρ A φ U hs (hρ3 i).1 hA.contMDiff_form hA.contMDiff_spinor
    (fun t y hy => hA.norm_sub_vacuum_le t y hy) hU
  have e4 (i : Fin 3) := h1 i s ρ A φ U hs (hρ3 i).2 hA.contMDiff_form hA.contMDiff_spinor
    (fun t y h => hA.norm_sub_le (t, y) (hS t ((hqb i y).2.2 h).1.1) fun h3 =>
      ((hqb i y).2.2 h).1.2 (interior_subset h3)) hU
  obtain ⟨w, hw⟩ : ∃ w, w = pathMean e U + pathMean e (pathHessian he u s A φ U) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have e5 : ∑ k : Fin 2 × Fin 3,
      pathMean e (fun t y => (q k.1 y * frameDeriv e k.2 b y) • U t y) ≤ C' / ρ * w := by
    rw [Fintype.sum_prod_type_right, hC', Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have e6 := e3 i
    have e7 := e4 i
    rw [← hw] at e6 e7
    rw [Fin.sum_univ_two, div_mul_eq_mul_div, le_div_iff₀ hρ0]
    have e8 := mul_le_mul_of_nonneg_right (le_abs_self (C₀ i)) hw0
    have e9 := mul_le_mul_of_nonneg_right (le_abs_self (C₁ i)) hw0
    linarith
  have hχU : IsCompactPath fun t y => χ y • U t y :=
    hU.isCompactPath.of_eq_zero ((hχ.continuous.comp continuous_snd).smul hU.isCompactPath.1)
      fun t y h => by rw [h, smul_zero]
  have e6 : pathMean e (fun t y => (3 * (η / Λ) * χ y) • U t y) ≤
      3 * (η / Λ) * pathMean e fun t y => χ y • U t y :=
    hχU.pathMean_le_mul he (by positivity) fun t y => by
      rw [mul_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [Fintype.sum_option] at e2
  have e7 := mul_le_mul_of_nonneg_left (e2.trans (add_le_add_right (add_le_add e6 e5) _))
    (show 0 ≤ C * (2 * Λ) by positivity)
  refine e1.trans (e7.trans ?_)
  have e8 : C * (2 * Λ) * (3 * (η / Λ)) = 6 * C * η := by
    field_simp
    ring
  rw [mul_add, mul_add, ← mul_assoc _ (3 * (η / Λ)), e8, ← hw]
  have e9 : 0 ≤ C * Λ * pathMean e fun t y => b y • pathHessian he u s A φ U t y :=
    mul_nonneg (by positivity) (pathMean_nonneg _)
  have e10 : C * (2 * Λ) * (C' / ρ * w) = C * (2 * Λ) * C' / ρ * w := by ring
  linarith

end SeibergWitten.VortexEnd
