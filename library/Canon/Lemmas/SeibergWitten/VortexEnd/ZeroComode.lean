/-
Variations near the zeros of a perturbation and modes of the second type.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceComodes

/-!
# Modes of the second type near the zeros of a perturbation

Near a zero of the perturbation the formal adjoint of the linearised Seiberg-Witten equations bounds
variations that are cut off slowly along the vortices. Where the cut-off function changes, only the
part of the second type counts.

## Main result

* `SeibergWitten.VortexEnd.StillSet.exists_pathMean_smul_le_comode`
-/

open MeasureTheory Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

/-- **Near one zero of the field** the formal adjoint of the linearised equations bounds the
variations that the function `b` cuts off there. Where `b` changes, only the product with one mode
of the second type counts. Its norm is at most one, and it lives in the open set `V`, which contains
the vortices where `b` changes. -/
theorem StillSet.exists_pathMean_smul_le_comode {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {κ : ℝ} (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
      {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
      {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {m₀ : ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ}
      {ν : ι → ℝ} {S l r ε' M Λ γ c d : ℝ} {f : ℂ → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]}
      {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
      {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {j : J} {b : Y → ℝ} {V : Set Y},
      IsCurveSetting he u v Ω σ P B d foot R → IsTransverseSection he u v σ →
      Ω ⊆ simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier} →
      HasBoundedDerivs e μ → 0 < m₀ → (∀ t y, m₀ ≤ μ t y) →
      (∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) → IsProfile κ f →
      N.IsContinued (interior N.carrier) v μ σ →
      (∀ i, r ≤ (T i).radius ∧ Disjoint N.domain ((T i).image (T i).radius)) → 0 < Λ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b → (∀ y ∈ tsupport b, ∃ p ∈ (N.chart j).region,
        (N.chart j).toFun p = y ∧ (N.chart j).length p.1 < Λ * ‖(N.chart j).rate‖) →
      (∀ y ∈ N.carrier, y ∉ interior N.core → ∀ᶠ x in 𝓝 y, b x = b y) → 0 ≤ γ → 0 < c →
      (∀ y ∉ interior N.carrier, ‖σ 0 y‖ < c → ∀ i, |frameDeriv e i b y| ≤ γ) → IsOpen V →
      univ ×ˢ V ⊆ Ω →
      (∀ y ∉ interior N.carrier, σ 0 y = 0 → (∀ᶠ x in 𝓝 y, b x = b y) ∨ y ∈ V) →
      ∃ K ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ]) (U : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
        IsSurfaceStart N v μ T k m m' ν κ ρ S l r 1 ε ε' M f σ P B a a' A φ → IsTestField univ U →
        ∃ x : ℝ → Y → ℍ[ℝ], IsTestField univ x ∧ IsConormal he u v σ x ∧
          (∀ t y, x t y ≠ 0 → y ∈ V) ∧ curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) ≤ 1 ∧
          pathMean e (fun t y => b y • U t y) ≤
            C * Λ * (pathMean e (fun t y => b y • pathHessian he u (-1) A φ U t y) +
              γ * ∫ p : ℝ × Y, ⟪U p.1 p.2, unitComode he u κ f σ d foot x ρ p.1 p.2⟫
                ∂(volume.prod (frameVolume e))) +
            K / ρ * (pathMean e U + pathMean e (pathHessian he u (-1) A φ U)) := by
  obtain ⟨ε, C, hε, hC, h⟩ := StillSet.exists_pathMean_smul_le_slope (Y := Y) hκ
  refine ⟨ε, 3 * C, hε, by positivity, fun {e he u J ι N v μ m₀ T k m m' ν S l r ε' M Λ γ c d f Ω
    σ P B foot R a a' j b V} hS hσ hΩ hμ hm hμm hμσ hf hσN hT hΛ hb hbj hbN hγ hc hbγ hV hVΩ
    hbV => ?_⟩
  have hσ0 : Continuous (σ 0) :=
    hS.isNormalSection.contMDiff.continuous.comp (Continuous.prodMk_right 0)
  -- the points where the function changes
  set G : Set Y := closure {y | ∃ i, frameDeriv e i b y ≠ 0} ∩ (interior N.carrier)ᶜ
  have hG : IsClosed G := isClosed_closure.inter isOpen_interior.isClosed_compl
  have hGV : G ∩ {y | σ 0 y = 0} ⊆ V := fun y hy => (hbV y hy.1.2 hy.2).resolve_left fun h1 => by
    obtain ⟨O, hO1, hO, hyO⟩ := eventually_nhds_iff.1 h1
    obtain ⟨x, hx, i, hi⟩ := mem_closure_iff.1 hy.1.1 O hO hyO
    exact hi (frameDeriv_eq_zero_of_eqOn hO hO1 hx i)
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hV.isClosed_compl (hG.inter (isClosed_eq hσ0 continuous_const))
    (disjoint_compl_left_iff_subset.2 hGV)
  have hθV : tsupport θ ⊆ V := fun y hy => not_not.1 fun h1 =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 hθ0 y h1) hy
  obtain ⟨w, hw0, hw1, hw⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hV.isClosed_compl (isClosed_tsupport θ) (disjoint_compl_left_iff_subset.2 hθV)
  -- near the vortices
  obtain ⟨O, hO, hGO, hθO⟩ := eventually_nhdsSet_iff_exists.1 hθ1
  obtain ⟨c', hc', hcσ⟩ := (hG.sdiff hO).isCompact.exists_forall_le' (f := fun y => ‖σ 0 y‖)
    hσ0.norm.continuousOn (a := 0) fun y hy => norm_pos_iff.2 fun h1 => hy.2 (hGO ⟨hy.1, h1⟩)
  obtain ⟨K₁, ρ₁, hK₁, hρ₁, h1⟩ := h hS.field_ne_zero hS.contMDiff_field (S := S) (l := l) (M := M)
    (ε' := ε') (k := k) (m := m) (m' := m') (ν := ν) (a := a) (a' := a') (θ := fun y => γ * θ y)
    ⟨hS.contMDiff, hS.exists_norm_pathDerivs_le⟩ hS.dotProduct_self hμ hm hμm hf hS.isNormalSection
    hσN hT hΛ hb hbj hbN (continuous_const.mul θ.contMDiff.continuous)
    (fun y => mul_nonneg hγ (hθ y).1) (lt_min hc hc') fun y hy h0 i => by
      obtain ⟨h1, h2⟩ := lt_min_iff.1 h0
      by_cases h3 : frameDeriv e i b y = 0
      · rw [h3, abs_zero]
        exact mul_nonneg hγ (hθ y).1
      · have h4 : y ∈ O := not_not.1 fun h4 => h2.not_ge (hcσ y ⟨⟨subset_closure ⟨i, h3⟩, hy⟩, h4⟩)
        rw [hθO y h4, mul_one]
        exact hbγ y hy h1 i
  obtain ⟨K₂, ρ₂, hK₂, h2⟩ := hS.exists_pathMean_smul_le_integral hσ hf hκ hμ hm hμm hμσ
    (w := fun _ y => 3 * w y) (hasBoundedDerivs_const he (contMDiff_const.mul w.contMDiff))
    (fun t y hy => hVΩ ⟨mem_univ t, not_not.1 fun h1 => by
      rw [(eventually_nhdsSet_iff_forall.1 hw0 y h1).self_of_nhds, mul_zero] at hy
      exact hy.false⟩) (hasBoundedDerivs_const he θ.contMDiff) (fun _ => hθ) fun t y hy => by
      rw [(eventually_nhdsSet_iff_forall.1 hw1 y (subset_tsupport _ hy)).self_of_nhds, mul_one]
  refine ⟨K₁ + 3 * C * Λ * γ * K₂, max ρ₁ ρ₂, fun ρ A φ U hρ hA hU => ?_⟩
  obtain ⟨hρ₁', hρ₂'⟩ := max_le_iff.1 hρ
  obtain ⟨x, hx, -, hxc, hx0, hx1, h3⟩ := h2 ρ A φ U hρ₂' hA.contMDiff_form hA.contMDiff_spinor
    (fun p hp => hA.norm_sub_le p (hΩ hp).1 (hΩ hp).2) hU
  refine ⟨x, hx, hxc, fun t y h => hθV (subset_tsupport _ fun h0 => h (hx0 t y h0)), hx1,
    (h1 (-1) ρ A φ U (.inr rfl) hρ₁' hA hU).trans ?_⟩
  have h4 : pathMean e (fun t y => (γ * θ y) • U t y) = γ * pathMean e fun t y => θ y • U t y := by
    simp only [mul_smul]
    rw [pathMean_const_smul, abs_of_nonneg hγ]
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ C * Λ * 3 * γ)
  have h6 := mul_nonneg (by positivity : 0 ≤ 2 * C * Λ)
    (pathMean_nonneg (e := e) fun t y => b y • pathHessian he u (-1) A φ U t y)
  have h7 : 3 * C * Λ * γ * K₂ / ρ = C * Λ * 3 * γ * (K₂ / ρ) := by ring
  rw [h4, add_div, add_mul (K₁ / ρ), h7]
  linarith

end SeibergWitten.VortexEnd
