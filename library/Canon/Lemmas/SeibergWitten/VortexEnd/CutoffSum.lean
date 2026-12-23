/-
The linearised Seiberg-Witten equations near all zeros of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroEstimate

/-!
# The linearised equations near all zeros of the perturbation

A solution of the Seiberg-Witten equations has lines of vortices that end at the zeros of the
perturbation. We cut variations off along all these lines. The linearised equations bound the parts
near the zeros together, at the scale of the field.

## Main result

* `SeibergWitten.VortexEnd.StillSet.AreCutoffs.exists_pathMean_sum_smul_le`: the estimate.
-/

open Manifold FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

/-- **Near all zeros of the field** variations are bounded at the scale `Λ` of the field, up to
their size where the cut-off functions change. -/
theorem StillSet.AreCutoffs.exists_pathMean_sum_smul_le {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y}, (∀ x, u x ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) → ∀ {J ι : Type} [Fintype J]
      {N : StillSet he u J} {b ψ : J → Y → ℝ} {Λ η₁ η : ℝ} {v : ℝ → Y → Fin 3 → ℝ}
      {μ : ℝ → Y → ℝ} {m₀ : ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
      {S l r ε' M : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
      {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}, N.AreCutoffs η₁ b →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ j)) → (∀ j y, ψ j y ∈ Icc 0 1) → 0 < Λ → 0 ≤ η →
      (∀ j, ∃ c > 0, ∀ p ∈ (N.chart j).region, (N.chart j).toFun p ∈ tsupport (b j) →
        |(N.chart j).length p.1| ≤ Λ * ‖(N.chart j).rate‖ ∧
          (‖p.2‖ < c → 0 < (N.chart j).length p.1 → ∀ i,
            |frameDeriv e i (b j) ((N.chart j).toFun p)| ≤ η / Λ * ψ j ((N.chart j).toFun p))) →
      HasBoundedDerivs e v → (∀ t y, v t y ⬝ᵥ v t y = 1) → HasBoundedDerivs e μ → 0 < m₀ →
      (∀ t y, m₀ ≤ μ t y) → IsProfile κ f → IsNormalSection he u v Ω σ P B →
      N.IsContinued (interior N.carrier) v μ σ →
      (∀ i, r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) →
      ∃ K ρ₀ : ℝ, ∀ (s ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), s = 1 ∨ s = -1 →
        ρ₀ ≤ ρ → IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ →
        IsTestField univ U → pathMean e (fun t y => (∑ j, b j y) • U t y) ≤
          C * Fintype.card J *
            (Λ * pathMean e (fun t y => (∑ j, b j y) • pathHessian he u s A φ U t y) +
              η * pathMean e fun t y => (∑ j, ψ j y) • U t y) +
            K / ρ * (pathMean e U + pathMean e (pathHessian he u s A φ U)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := StillSet.exists_pathMean_smul_le_of_slow (Y := Y) hκ
  refine ⟨ε, C, hε, hC, fun {e he u} hu0 hu {J ι} _ {N b ψ Λ η₁ η v μ m₀ T k m m' ν S l r ε' M f Ω σ
    P B a a'} hb hψ hψ1 hΛ hη hslow hv hv1 hμ hm hμm hf hσ hσN hT => ?_⟩
  choose c hc hslow using hslow
  -- at the points of the set a cut-off function changes in the core alone
  have hbN {j : J} {y : Y} (hy : y ∈ N.carrier) (hyb : y ∈ tsupport (b j)) :
      y ∈ interior N.core ∨ ∀ᶠ x in 𝓝 y, b j x = 1 := by
    have hbs (j : J) : tsupport (b j) ⊆ (N.chart j).toFun '' (N.chart j).source :=
      (hb.tsupport_subset j).trans (image_mono (subset_closure.trans (N.chart j).closure_subset))
    refine or_iff_not_imp_left.2 fun h2 => ?_
    obtain ⟨i, hi⟩ := hb.exists_eventually_eq y hy h2
    obtain rfl : i = j := by
      by_contra hij
      refine disjoint_left.1 (N.disjoint hij) (hbs i (subset_tsupport _ ?_)) (hbs j hyb)
      rw [Function.mem_support, hi.self_of_nhds]
      exact one_ne_zero
    exact hi
  have hj (j : J) := h hu0 hu (T := T) (k := k) (m := m) (m' := m') (ν := ν) (S := S) (l := l)
    (ε' := ε') (M := M) (a := a) (a' := a') (hb.contMDiff j) (hψ j)
    (fun y => ⟨hb.mem_Icc j y, hψ1 j y⟩) (hb.tsupport_subset j)
    (by
      first
      | exact fun _ => hbN
      | exact fun y hy h2 => by
          by_cases hyb : y ∈ tsupport (b j)
          · have h3 : ∀ᶠ x in 𝓝 y, b j x = 1 := (hbN hy hyb).resolve_left h2
            exact h3.mono fun x hx => hx.trans h3.self_of_nhds.symm
          · have h3 : ∀ᶠ x in 𝓝 y, b j x = 0 := notMem_tsupport_iff_eventuallyEq.1 hyb
            exact h3.mono fun x hx => hx.trans h3.self_of_nhds.symm)
    hΛ hη (hc j) (hslow j) hv hv1 hμ hm hμm hf hσ hσN hT
  choose K ρ₀ hj using hj
  obtain ⟨ρ', hρ'⟩ := Finite.exists_le ρ₀
  refine ⟨∑ j, K j, ρ', fun s ρ A φ U hs hρ hA hU => ?_⟩
  -- products with the functions
  have hL := (hU.pathHessian (he := he) hu hu0 hA.contMDiff_form hA.contMDiff_spinor
    s).isCompactPath
  have hq {q : Y → ℝ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {V : ℝ → Y → SpinorPair}
      (hV : IsCompactPath V) : IsCompactPath fun t y => q y • V t y :=
    hV.of_eq_zero ((hq.continuous.comp continuous_snd).smul hV.1) fun t y h => by rw [h, smul_zero]
  have hle {q : J → Y → ℝ} (hq0 : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (q j))
      (hq1 : ∀ j y, 0 ≤ q j y) {V : ℝ → Y → SpinorPair} (hV : IsCompactPath V) (j : J) :
      pathMean e (fun t y => q j y • V t y) ≤ pathMean e fun t y => (∑ i, q i y) • V t y := by
    refine ((hq (.sum fun i _ => hq0 i) hV).pathMean_le_mul he zero_le_one fun t y => ?_).trans_eq
      (one_mul _)
    rw [one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (hq1 j y),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hq1 i y)]
    gcongr
    exact Finset.single_le_sum (fun i _ => hq1 i y) (Finset.mem_univ j)
  have h1 := IsCompactPath.pathMean_sum_le he Finset.univ fun j (_ : j ∈ Finset.univ) =>
    hq (hb.contMDiff j) hU.isCompactPath
  simp only [← Finset.sum_smul] at h1
  refine h1.trans ((Finset.sum_le_sum fun j _ => (hj j s ρ A φ U hs ((hρ' j).trans hρ) hA hU).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hle hb.contMDiff (fun j y => (hb.mem_Icc j y).1) hL j) hΛ.le)
      (mul_le_mul_of_nonneg_left (hle hψ (fun j y => (hψ1 j y).1) hU.isCompactPath j) hη)) hC.le)
        _)).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_comm (Fintype.card J : ℝ), Finset.sum_div, Finset.sum_mul]

end SeibergWitten.VortexEnd
