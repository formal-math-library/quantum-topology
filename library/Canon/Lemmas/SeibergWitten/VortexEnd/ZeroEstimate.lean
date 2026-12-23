/-
The linearised Seiberg-Witten equations near the zeros of a perturbation that moves.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowZeroEstimate
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroCutoffs

/-!
# The linearised equations near the zeros of a perturbation

A solution of the Seiberg-Witten equations has lines of vortices that end at the zeros of the
perturbation. We cut variations off along these lines, slowly. The linearised equations bound the
part near the zeros.

## Main results

* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le_gradient`: the estimate near one zero,
  for any function that cuts variations off there, with the gradient of this function.
* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le_slope`: only the gradient near the
  vortices counts.
* `SeibergWitten.VortexEnd.StillSet.AreCutoffs.exists_pathMean_le`: the estimate for functions that
  change slowly.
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

/-- The linearised equations on the product of a cut-off function and a variation. -/
theorem pathMean_pathHessian_smul_le_gradient
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {f : ℝ → Y → ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {U : ℝ → Y → SpinorPair} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hU : IsTestField univ U) :
    pathMean e (pathHessian he u s A φ fun t y => f t y • U t y) ≤
      pathMean e (fun t y => f t y • pathHessian he u s A φ U t y) +
        pathMean e fun t y => ‖pathGradient e f t y‖ • U t y := by
  have h1 := ((hU.pathHessian (he := he) hu hu0 hA hφ s).smul_of_tsupport hf
    (subset_univ _)).isCompactPath
  have h2 := ((hU.smul_of_tsupport hf (subset_univ _)).pathHessian (he := he) hu hu0 hA hφ
    s).isCompactPath.sub h1
  refine le_trans (le_of_eq ?_) ((h1.pathMean_add_le he h2).trans_eq ?_)
  · simp only [add_sub_cancel]
  · simp only [pathHessian_smul (hf.mdifferentiableAt (by simp)) (hU.1.mdifferentiableAt (by simp)),
      add_sub_cancel_left, pathMean, norm_pathSymbol hs, norm_smul, norm_norm]

end SeibergWitten.VortexSurface

namespace SeibergWitten.VortexEnd

/-- **The derivatives of a function that cuts off one zero** are at most `θ` near the vortices. The
rest has a part in the core and a part outside of the set, where the normal section is not small. -/
theorem StillSet.IsContinued.exists_parts {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J} {b θ : Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {σ : ℝ → Y → ℍ[ℝ]} {c : ℝ} (hc : 0 < c)
    (hσ : N.IsContinued (interior N.carrier) v μ σ) (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hμ : ∀ t y, 0 < μ t y) (hσ0 : Continuous (σ 0)) {j : J}
    (hbj : tsupport b ⊆ (N.chart j).toFun '' (N.chart j).region)
    (hbN : ∀ y ∈ N.carrier, y ∉ interior N.core → ∀ᶠ x in 𝓝 y, b x = b y) (hθ : ∀ y, 0 ≤ θ y)
    (hbθ : ∀ y ∉ interior N.carrier, ‖σ 0 y‖ < c → ∀ i, |frameDeriv e i b y| ≤ θ y) :
    ∃ q : Fin 2 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q k)) ∧
      ∀ i y, |frameDeriv e i b y| ≤ θ y + ∑ k, |q k y * frameDeriv e i b y| ∧
        (q 0 y * frameDeriv e i b y ≠ 0 → y ∈ N.core) ∧
        (q 1 y * frameDeriv e i b y ≠ 0 → y ∈ N.domain \ N.carrier ∧ ∀ t, c / 2 ≤ ‖σ t y‖) := by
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
  have hGc : closure {y | ∃ i, frameDeriv e i b y ≠ 0} ∩ N.carrier ⊆ interior N.core := by
    intro y hy
    by_contra h2
    obtain ⟨O, hO1, hO, hyO⟩ := eventually_nhds_iff.1 (hbN y hy.2 h2)
    obtain ⟨x, hx, i, hi⟩ := mem_closure_iff.1 hy.1 O hO hyO
    exact hi (frameDeriv_eq_zero_of_eqOn hO hO1 hx i)
  obtain ⟨φ, hφ, hφ1, hφ0, hφc⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (𝓡 3) (n := ⊤)
    isOpen_interior.isClosed_compl (isClosed_closure.inter N.isClosed_carrier)
    (disjoint_compl_left_iff_subset.2 hGc)
  refine ⟨![φ, fun y => (1 - φ y) * ψ y], fun k => ?_,
    fun i y => ⟨?_, fun h2 => ?_, fun h2 => ?_⟩⟩
  · fin_cases k
    · exact hφ
    · exact (contMDiff_const.sub hφ).mul hψ
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hy : frameDeriv e i b y = 0
    · rw [hy, abs_zero, mul_zero, mul_zero, abs_zero]
      linarith [hθ y]
    by_cases hyc : y ∈ N.carrier
    · rw [(hφc y).1 ⟨subset_closure ⟨i, hy⟩, hyc⟩, one_mul, sub_self, zero_mul, zero_mul, abs_zero,
        add_zero]
      exact le_add_of_nonneg_left (hθ y)
    rcases lt_or_ge ‖σ 0 y‖ c with h3 | h3
    · exact (hbθ y (fun h4 => hyc (interior_subset h4)) h3 i).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [(hψc _).1 h3, mul_one]
      refine le_add_of_nonneg_of_le (hθ y) ?_
      rw [← abs_of_nonneg (abs_nonneg _)]
      exact le_trans (by rw [← add_mul]; simp) (abs_add_le _ _)
  · refine interior_subset (not_not.1 fun h3 => h2 ?_)
    simp [(hφ0 y).1 h3]
  · have h3 : frameDeriv e i b y ≠ 0 := right_ne_zero_of_mul h2
    have hyc : y ∉ N.carrier := fun h4 => h2 (by simp [(hφc y).1 ⟨subset_closure ⟨i, h3⟩, h4⟩])
    obtain ⟨p, hp, rfl⟩ := hbj (not_not.1 fun h4 => h3 (hb0 h4 i))
    refine ⟨⟨.inr (mem_iUnion.2 ⟨j, p, subset_closure hp, rfl⟩), hyc⟩, fun t => ?_⟩
    rw [hσ.apply_eq hv hμ (subset_closure hp) (fun h4 => hyc (interior_subset h4)) t]
    refine (not_le.1 fun h4 => h2 ?_).le
    simp [(hψ0 _).1 h4]

/-- **Near one zero of the field** the linearised equations at a start bound the variations that
live in the flat coordinates, where the field along the line is small against its growth. -/
theorem StillSet.exists_pathMean_le_of_mem_region {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type*}
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {s ρ S l r δ ε' M Λ : ℝ} {f : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
      {A φ : ℝ → Y → ℍ[ℝ]} {j : J}, s = 1 ∨ s = -1 → 0 < Λ →
      1 ≤ Λ ^ 3 * (ρ ^ 2 * ‖(N.chart j).rate‖) →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' M f σ P B a a' A φ →
      ∀ V : ℝ → Y → SpinorPair, IsTestField {x | ∃ p ∈ (N.chart j).region,
        (N.chart j).toFun p = x.2 ∧ (N.chart j).length p.1 < Λ * ‖(N.chart j).rate‖} V →
        pathMean e V ≤ C * Λ * pathMean e (pathHessian he u s A φ V) := by
  obtain ⟨ε, C, hε, hC, h⟩ := IsNearSlices.exists_pathMean_le_of_lt (Y := Y) hκ
  refine ⟨ε, C, hε, hC, fun {e he u} hu0 hu {J ι N v μ T k m m' ν s ρ S l r δ ε' M Λ f σ P B a a'
    A φ j} hs hΛ hρ hA V hV => ?_⟩
  have hρ2 : 0 < ρ ^ 2 := (sq_nonneg ρ).lt_of_ne fun h1 => by
    rw [← h1, zero_mul, mul_zero] at hρ
    exact absurd hρ (by norm_num)
  have hnorm : ‖(ρ : ℂ) ^ 2 * (N.chart j).rate‖ = ρ ^ 2 * ‖(N.chart j).rate‖ := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
  refine h hg (contMDiff_direction he u hu hu0) hA.contMDiff_form hA.contMDiff_spinor hΛ
    (hρ.trans_eq (by rw [hnorm])) hs V ⟨hV.1, hV.2.1, hV.2.2.trans fun x ⟨p, hp, hpx, hl⟩ =>
      ⟨p, ⟨hp, ?_⟩, hpx⟩⟩
  rw [hnorm, mul_left_comm]
  exact mul_lt_mul_of_pos_left hl hρ2

/-- **Near one zero of the field** the linearised equations at a start bound the variations that a
function cuts off there. Where the function changes, only its gradient counts. -/
theorem StillSet.exists_pathMean_smul_le_gradient {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type*}
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {s ρ S l r δ ε' M Λ : ℝ} {f : ℂ → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
      {A φ : ℝ → Y → ℍ[ℝ]} {j : J} {χ : ℝ → Y → ℝ}, s = 1 ∨ s = -1 → 0 < Λ →
      1 ≤ Λ ^ 3 * (ρ ^ 2 * ‖(N.chart j).rate‖) →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r δ ε ε' M f σ P B a a' A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) →
      (∀ x ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, ∃ p ∈ (N.chart j).region,
        (N.chart j).toFun p = x.2 ∧ (N.chart j).length p.1 < Λ * ‖(N.chart j).rate‖) →
      ∀ U : ℝ → Y → SpinorPair, IsTestField univ U → pathMean e (fun t y => χ t y • U t y) ≤
        C * Λ * (pathMean e (fun t y => χ t y • pathHessian he u s A φ U t y) +
          pathMean e fun t y => ‖pathGradient e χ t y‖ • U t y) := by
  obtain ⟨ε, C, hε, hC, h⟩ := StillSet.exists_pathMean_le_of_mem_region (Y := Y) hκ
  refine ⟨ε, C, hε, hC, fun {e he u} hu0 hu {J ι N v μ T k m m' ν s ρ S l r δ ε' M Λ f σ P B a a'
    A φ j χ} hs hΛ hρ hA hχ hχN U hU => (h hu0 hu hs hΛ hρ hA _
      (hU.smul_of_tsupport hχ hχN)).trans (mul_le_mul_of_nonneg_left
        (pathMean_pathHessian_smul_le_gradient hu hu0 hs hχ hA.contMDiff_form hA.contMDiff_spinor
          hU) (by positivity))⟩

/-- **Near one zero of the field** the linearised equations at a start bound the variations that the
function `b` cuts off there. Where `b` changes, only the variation near the vortices counts, with
the bound `θ` for the derivatives of `b` there. -/
theorem StillSet.exists_pathMean_smul_le_slope {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type*}
      {N : StillSet he u J} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {m₀ : ℝ} {T : ι → LinearTube e}
      {k m m' : ι → ℕ} {ν : ι → ℝ} {S l r ε' M Λ c : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)}
      {σ P B : ℝ → Y → ℍ[ℝ]} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
      {j : J} {b θ : Y → ℝ}, HasBoundedDerivs e v → (∀ t y, v t y ⬝ᵥ v t y = 1) →
      HasBoundedDerivs e μ → 0 < m₀ → (∀ t y, m₀ ≤ μ t y) → IsProfile κ f →
      IsNormalSection he u v Ω σ P B → N.IsContinued (interior N.carrier) v μ σ →
      (∀ i, r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) → 0 < Λ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b → (∀ y ∈ tsupport b, ∃ p ∈ (N.chart j).region,
        (N.chart j).toFun p = y ∧ (N.chart j).length p.1 < Λ * ‖(N.chart j).rate‖) →
      (∀ y ∈ N.carrier, y ∉ interior N.core → ∀ᶠ x in 𝓝 y, b x = b y) → Continuous θ →
      (∀ y, 0 ≤ θ y) → 0 < c →
      (∀ y ∉ interior N.carrier, ‖σ 0 y‖ < c → ∀ i, |frameDeriv e i b y| ≤ θ y) →
      ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 1 ≤ ρ₀ ∧ ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair),
        s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
        IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        IsTestField univ U → pathMean e (fun t y => b y • U t y) ≤
          C * Λ * (pathMean e (fun t y => b y • pathHessian he u s A φ U t y) +
            3 * pathMean e fun t y => θ y • U t y) +
              K / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := StillSet.exists_pathMean_smul_le_gradient (Y := Y) hκ
  refine ⟨ε, C, hε, hC, fun {e he u} hu0 hu {J ι N v μ m₀ T k m m' ν S l r ε' M Λ c f Ω σ P B a a' j
    b θ} hv hv1 hμ hm hμm hf hσ hσN hT hΛ hb hbj hbN hθ hθ0 hc hbθ => ?_⟩
  have hS (t : ℝ) {y : Y} (hy : y ∈ N.domain) :
      (t, y) ∈ simpleRegion T k m m' (S + l) r (1 / 2) := fun i => by
    have h1 {d : ℝ} (hd : d ≤ (T i).radius) : y ∉ (T i).image d := fun h2 =>
      disjoint_left.1 (hT i).2 hy (image_mono (fun p hp => lt_of_lt_of_le hp hd) h2)
    have h2 := (T i).radius_pos
    exact ⟨fun _ => h1 (hT i).1, fun _ _ => h1 (by linarith), fun _ _ => h1 (by linarith)⟩
  obtain ⟨q, hq, hqb⟩ := hσN.exists_parts hc hv1 (fun t y => hm.trans_le (hμm t y))
    (hσ.contMDiff.continuous.comp (Continuous.prodMk_right 0)) (j := j)
    (fun y hy => (hbj y hy).imp fun p hp => ⟨hp.1, hp.2.1⟩) hbN hθ0 hbθ
  have hχ (k : Fin 2 × Fin 3) : HasBoundedDerivs e fun _ y => q k.1 y * frameDeriv e k.2 b y :=
    hasBoundedDerivs_const he ((hq k.1).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k.2) hb))
  have h0 (i : Fin 3) := N.exists_pathMean_smul_le hu hu0 hκ (hχ (0, i)) fun _ y => (hqb i y).2.1
  have h1 (i : Fin 3) := hσ.exists_pathMean_smul_le_of_strength hu hu0 hv hv1 hf hκ hμ hm hμm
    (half_pos hc) (hχ (1, i)) fun t y h => ((hqb i y).2.2 h).2 t
  choose C₀ ρ₀ h0 using h0
  choose C₁ ρ₁ h1 using h1
  have hrate := norm_pos_iff.2 (N.chart j).isFlatLine.rate_ne_zero
  obtain ⟨C', hC'⟩ : ∃ C', C' = ∑ i, (|C₀ i| + |C₁ i|) := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := hC' ▸ by positivity
  obtain ⟨ρ', hρ'⟩ := Finite.exists_le fun i => max (ρ₀ i) (ρ₁ i)
  refine ⟨C * Λ * C', max 1 (max ρ' (Λ ^ 3 * ‖(N.chart j).rate‖)⁻¹), by positivity, le_max_left _ _,
    fun s ρ A φ U hs hρ hA hU => ?_⟩
  simp only [max_le_iff] at hρ hρ'
  obtain ⟨hρ1, hρ2, hρ3⟩ := hρ
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  -- the estimate in the flat coordinates
  have e1 := h hu0 hu hs hΛ (by
      rw [inv_le_iff_one_le_mul₀' (by positivity)] at hρ3
      refine hρ3.trans ?_
      rw [mul_assoc, mul_comm ‖_‖]
      gcongr
      exact le_self_pow₀ hρ1 two_ne_zero) hA (χ := fun _ => b) (hb.comp contMDiff_snd)
    (fun x hx => hbj x.2 (tsupport_comp_subset_preimage b continuous_snd hx)) U hU
  -- the derivatives of the function
  have e2 (i : Fin 3) := h0 i s ρ A φ U hs ((hρ' i).1.trans hρ2) hA.contMDiff_form
    hA.contMDiff_spinor (fun t y hy => hA.norm_sub_vacuum_le t y hy) hU
  have e3 (i : Fin 3) := h1 i s ρ A φ U hs ((hρ' i).2.trans hρ2) hA.contMDiff_form
    hA.contMDiff_spinor (fun t y h => hA.norm_sub_le (t, y) (hS t ((hqb i y).2.2 h).1.1) fun h3 =>
      ((hqb i y).2.2 h).1.2 (interior_subset h3)) hU
  obtain ⟨w, hw⟩ : ∃ w, w = pathMean e U + pathMean e (pathHessian he u s A φ U) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ add_nonneg (pathMean_nonneg _) (pathMean_nonneg _)
  have e4 : ∑ k : Fin 2 × Fin 3,
      pathMean e (fun t y => (q k.1 y * frameDeriv e k.2 b y) • U t y) ≤ C' / ρ * w := by
    rw [Fintype.sum_prod_type_right, hC', Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have e5 := e2 i
    have e6 := e3 i
    rw [← hw] at e5 e6
    rw [Fin.sum_univ_two, div_mul_eq_mul_div, le_div_iff₀ hρ0]
    have e7 := mul_le_mul_of_nonneg_right (le_abs_self (C₀ i)) hw0
    have e8 := mul_le_mul_of_nonneg_right (le_abs_self (C₁ i)) hw0
    linarith
  have e5 : pathMean e (fun t y => ‖pathGradient e (fun _ => b) t y‖ • U t y) ≤
      3 * pathMean e (fun t y => θ y • U t y) + C' / ρ * w := by
    let χ (x : Option (Fin 2 × Fin 3)) (y : Y) : ℝ :=
      x.elim (3 * θ y) fun k => q k.1 y * frameDeriv e k.2 b y
    have hχ' (x : Option (Fin 2 × Fin 3)) : IsCompactPath fun t y => ‖χ x y • U t y‖ := by
      have h1 : Continuous (χ x) := by
        cases x with
        | none => exact continuous_const.mul hθ
        | some k => exact (hχ k).contMDiff.continuous.comp (Continuous.prodMk_right 0)
      exact hU.isCompactPath.of_eq_zero ((h1.comp continuous_snd).smul hU.isCompactPath.1).norm
        fun t y h => by rw [h, smul_zero, norm_zero]
    have h2 := (IsCompactPath.sum Finset.univ fun x _ => hχ' x).pathMean_le_mul he zero_le_one
      (f := fun t y => ‖pathGradient e (fun _ => b) t y‖ • U t y) fun t y => by
        rw [one_mul, norm_smul, norm_norm, Real.norm_of_nonneg (by positivity)]
        simp only [norm_smul, ← Finset.sum_mul, Real.norm_eq_abs, Fintype.sum_option]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_sum_le _ _).trans ?_
        simp only [norm_smul, norm_unit, mul_one, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero,
          pathDeriv_unit_succ, deriv_const, abs_zero, zero_add, Real.norm_eq_abs]
        refine (Finset.sum_le_sum fun i _ => (hqb i y).1).trans_eq ?_
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right]
        simp [χ, abs_of_nonneg (hθ0 y)]
    refine h2.trans ((one_mul _).trans_le
      ((IsCompactPath.pathMean_sum_le he Finset.univ fun x _ => hχ' x).trans ?_))
    have h3 (x : Option (Fin 2 × Fin 3)) :
        pathMean e (fun t y => ‖χ x y • U t y‖) = pathMean e fun t y => χ x y • U t y := by
      simp only [pathMean, norm_norm]
    rw [Fintype.sum_option, h3]
    simp only [h3]
    refine add_le_add ?_ e4
    have h4 : IsCompactPath fun t y => θ y • U t y := hU.isCompactPath.of_eq_zero
      ((hθ.comp continuous_snd).smul hU.isCompactPath.1) fun t y h => by rw [h, smul_zero]
    exact h4.pathMean_le_mul he (by norm_num) fun t y => by
      rw [norm_smul, norm_smul, ← mul_assoc, show χ none y = 3 * θ y from rfl, norm_mul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  refine e1.trans ((mul_le_mul_of_nonneg_left (add_le_add_right e5 _) (by positivity)).trans_eq ?_)
  rw [← hw]
  ring

section Cutoffs

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*} {N : StillSet he u J} {η : ℝ} {b : J → Y → ℝ}
  (hb : N.AreCutoffs η b) {j : J}

include hb

/-- The functions that cut off the zeros are constant near the points of the set off the core. -/
theorem StillSet.AreCutoffs.eventually_eq {y : Y} (hy : y ∈ N.carrier) (hyc : y ∉ interior N.core) :
    ∀ᶠ x in 𝓝 y, b j x = b j y := by
  have hs (k : J) : tsupport (b k) ⊆ (N.chart k).toFun '' (N.chart k).source :=
    (hb.tsupport_subset k).trans (image_mono (subset_closure.trans (N.chart k).closure_subset))
  obtain ⟨k, hk⟩ := hb.exists_eventually_eq y hy hyc
  obtain rfl | hkj := eq_or_ne k j
  · exact hk.mono fun x hx => hx.trans hk.self_of_nhds.symm
  · have h1 : y ∉ tsupport (b j) := fun h1 => by
      refine disjoint_left.1 (N.disjoint hkj) (hs k (subset_tsupport _ ?_)) (hs j h1)
      rw [Function.mem_support, hk.self_of_nhds]
      exact one_ne_zero
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1] with x hx
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport h1]

/-- The functions that cut off the zeros change slowly near the vortices. -/
theorem StillSet.AreCutoffs.exists_abs_frameDeriv_le (hη : 0 ≤ η) {v : ℝ → Y → Fin 3 → ℝ}
    {μ : ℝ → Y → ℝ} {σ : ℝ → Y → ℍ[ℝ]} (hσ : N.IsContinued (interior N.carrier) v μ σ)
    (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) (hμ : ∀ t y, 0 < μ t y) (hσ0 : Continuous (σ 0))
    (hj : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖) : ∃ Λ > 0, ∃ c > 0,
      (∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport (b j) →
        |(N.chart j).length p.1| ≤ Λ * ‖(N.chart j).rate‖) ∧
      ∀ y ∉ interior N.carrier, ‖σ 0 y‖ < c → ∀ i, |frameDeriv e i (b j) y| ≤ η / Λ := by
  obtain ⟨Λ, hΛ, d, hd, hbΛ⟩ := hb.exists_slow j
  obtain ⟨c, hc, hcσ⟩ := hσ.exists_le_norm hv hμ isOpen_interior hσ0 hj hd
  refine ⟨Λ, hΛ, c, hc, fun p hp hpb => (hbΛ p hp hpb).1, fun y hy h0 i => ?_⟩
  by_cases hyb : y ∈ tsupport (b j)
  · obtain ⟨p, hp, rfl⟩ := hb.tsupport_subset j hyb
    obtain ⟨h1, h2⟩ := not_or.1 fun h1 => h0.not_ge (hcσ p (subset_closure hp) hy h1)
    exact (hbΛ p hp hyb).2 (not_le.1 h1) (not_le.1 h2) i
  · rw [frameDeriv_eq_zero_of_eqOn (isClosed_tsupport _).isOpen_compl
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) hyb i, abs_zero]
    positivity

end Cutoffs

/-- **Near the zeros of the field** the linearised equations at a start bound variations. -/
theorem StillSet.AreCutoffs.exists_pathMean_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Finite J]
      {N : StillSet he u J} {η : ℝ} {b : J → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
      {m₀ : ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {S l r ε' M : ℝ} {f : ℂ → ℝ}
      {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}, N.AreCutoffs η b → 0 ≤ η → HasBoundedDerivs e v →
      (∀ t y, v t y ⬝ᵥ v t y = 1) → HasBoundedDerivs e μ → 0 < m₀ → (∀ t y, m₀ ≤ μ t y) →
      IsProfile κ f → IsNormalSection he u v Ω σ P B → N.IsContinued (interior N.carrier) v μ σ →
      (∀ i, r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) →
      ∃ K ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 →
        ρ₀ ≤ ρ → IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        IsTestField univ U → ∀ j, pathMean e (fun t y => b j y • U t y) ≤
          K * pathMean e (fun t y => b j y • pathHessian he u s A φ U t y) +
            C * η * pathMean e U +
              K / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := StillSet.exists_pathMean_smul_le_slope (Y := Y) hκ
  refine ⟨min ε 1, 6 * C, by positivity, by positivity, fun {e he u} hu0 hu {J ι} _ {N η b v μ m₀
    T k m m' ν S l r ε' M f Ω σ P B a a'} hb hη hv hv1 hμ hm hμm hf hσ hσN hT => ?_⟩
  suffices hj : ∀ j, ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 1 ≤ ρ₀ ∧ ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 → ρ₀ ≤ ρ →
      IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 (min ε 1) ε' M f σ P B a a' A φ →
        IsTestField univ U → pathMean e (fun t y => b j y • U t y) ≤
          K * pathMean e (fun t y => b j y • pathHessian he u s A φ U t y) +
            6 * C * η * pathMean e U +
              K / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) by
    choose K ρ₀ hK hρ₀ hj using hj
    obtain ⟨K', hK'⟩ := Finite.exists_le K
    obtain ⟨ρ', hρ'⟩ := Finite.exists_le ρ₀
    refine ⟨K', ρ', fun s ρ A φ U hs hρ hA hU j => (hj j s ρ A φ U hs ((hρ' j).trans hρ) hA
      hU).trans ?_⟩
    have h1 : 0 < ρ := zero_lt_one.trans_le ((hρ₀ j).trans ((hρ' j).trans hρ))
    have h2 := pathMean_nonneg (e := e) U
    have h3 := pathMean_nonneg (e := e) (pathHessian he u s A φ U)
    have h4 := pathMean_nonneg (e := e) fun t y => b j y • pathHessian he u s A φ U t y
    gcongr
    · exact hK' j
    · exact hK' j
  intro j
  have hN {s ρ : ℝ} {A φ : ℝ → Y → ℍ[ℝ]} (hρ : 0 < ρ)
      (hA : IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 (min ε 1) ε' M f σ P B a a' A φ) (t : ℝ) :
      |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖ := by
    obtain ⟨g, hg⟩ := hA.exists_isNearSlices j
    have h1 := hg.abs_deriv_le t
    rw [deriv_const_mul_field, abs_mul, abs_of_pos (by positivity), norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg hρ.le, mul_left_comm] at h1
    exact (le_of_mul_le_mul_left h1 (by positivity)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
  by_cases hslow : ∀ t, |deriv (N.chart j).length t| ≤ ‖(N.chart j).rate‖
  swap
  · exact ⟨0, 1, le_rfl, le_rfl, fun s ρ A φ U hs hρ hA hU =>
      (hslow (hN (s := s) (zero_lt_one.trans_le hρ) hA)).elim⟩
  obtain ⟨Λ, hΛ, c, hc, hbΛ, hbc⟩ := hb.exists_abs_frameDeriv_le hη hσN hv1
    (fun t y => hm.trans_le (hμm t y))
    (hσ.contMDiff.continuous.comp (Continuous.prodMk_right 0)) hslow
  have hrate := norm_pos_iff.2 (N.chart j).isFlatLine.rate_ne_zero
  obtain ⟨K, ρ₀, hK, hρ₀, h⟩ := h hu0 hu (S := S) (l := l) (M := M) (ε' := ε') (k := k) (m := m)
    (m' := m') (ν := ν) (a := a) (a' := a') (θ := fun _ => η / Λ) hv hv1 hμ hm hμm hf hσ hσN hT
    (Λ := 2 * Λ) (by positivity) (hb.contMDiff j) (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := hb.tsupport_subset j hy
      refine ⟨p, hp, rfl, ((le_abs_self _).trans (hbΛ p hp hy)).trans_lt ?_⟩
      have h1 : 0 < Λ * ‖(N.chart j).rate‖ := by positivity
      linarith) (fun y => hb.eventually_eq) continuous_const (fun _ => by positivity) hc hbc
  refine ⟨2 * C * Λ + K, ρ₀, by positivity, hρ₀, fun s ρ A φ U hs hρ hA hU => ?_⟩
  have h1 := h s ρ A φ U hs hρ
    { hA with exists_isNearSlices := fun j => (hA.exists_isNearSlices j).imp fun g hg =>
        hg.mono_set hg.isFlatRegion.isOpen subset_rfl (min_le_left ε 1) } hU
  have h2 : pathMean e (fun t y => (η / Λ) • U t y) ≤ η / Λ * pathMean e U :=
    hU.isCompactPath.pathMean_le_mul he (by positivity) fun t y => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * (2 * Λ) * 3)
  have h4 : C * (2 * Λ) * 3 * (η / Λ * pathMean e U) = 6 * C * η * pathMean e U := by
    field_simp
    ring
  have h5 := mul_nonneg hK
    (pathMean_nonneg (e := e) fun t y => b j y • pathHessian he u s A φ U t y)
  have hρ0 : 0 < ρ := zero_lt_one.trans_le (hρ₀.trans hρ)
  have h6 : 0 ≤ 2 * C * Λ / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) :=
    mul_nonneg (by positivity) (add_nonneg (pathMean_nonneg _) (pathMean_nonneg _))
  rw [add_div, add_mul (2 * C * Λ / ρ)]
  linarith

end SeibergWitten.VortexEnd
