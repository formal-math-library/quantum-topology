import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarEnds

/-!
# Planar models matched by a homomorphism

For a homomorphism respecting the complements of cores and the sides of bands, the second of two
planar models with the sides at the same ends can be chosen, possibly reflected, so that the senses
of the sides agree, and then the homomorphism is, up to an inner automorphism, the action of a
move of the plane which is the identity near all ends.

## Main results

* `Canon.AxisPunctures.PlaneMove.exists_endPoint_fixed`
* `Canon.PlanarModel.exists_matched`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

namespace AxisPunctures

/-- A move that keeps each puncture and is the identity near it fixes the circles near all
ends. -/
theorem PlaneMove.exists_endPoint_fixed {n : ℕ} (h : PlaneMove n)
    (hps : ∀ k, h.perm k = k ∧ h.sign k = 1) :
    ∃ r₁ > 0, ∀ r, 0 < r → r < r₁ → ∀ l t,
      h.toDiffeo (endPoint (n := n) l r t) = endPoint l r t := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → h.toDiffeo z = z := by
    obtain ⟨K, hK, hKz⟩ := Filter.mem_cocompact.1 h.eventually_eq_self
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨R + 1, fun z hz => hKz fun hzK => by linarith [hR z hzK, show ‖id z‖ = ‖z‖ from rfl]⟩
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j : Fin n,
      h.toDiffeo ((j : ℕ) + w) = (j : ℕ) + w := eventually_all.2 fun j => by
    have ht : Tendsto (fun w : ℂ => ((j : ℕ) : ℂ) + w) (𝓝 0) (𝓝 ((j : ℕ) : ℂ)) :=
      (continuous_const.add continuous_id).tendsto' _ _ (by simp)
    filter_upwards [ht.eventually (h.eventually_eq j)] with w hw
    rw [hw, (hps j).1, (hps j).2]
    simp
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨min ρ (|R| + 1)⁻¹, lt_min hρ (inv_pos.2 (by positivity)), fun r hr hr1 l t => ?_⟩
  have hnorm : ‖Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  cases l with
  | some j =>
    refine hball _ ?_ j
    rw [mem_ball_zero_iff, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hr1.trans_le (min_le_left _ _)
  | none =>
    refine hR _ ?_
    rw [endPoint, norm_mul, hnorm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    have h1 : r * (|R| + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (hr1.le.trans (min_le_right _ _))
        (show (0 : ℝ) ≤ |R| + 1 by positivity)
      rwa [inv_mul_cancel₀ (show |R| + 1 ≠ 0 by positivity)] at this
    have h2 : |R| + 1 ≤ r⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hr, mul_comm]
      exact h1
    linarith [le_abs_self R]

end AxisPunctures

open AxisPunctures

namespace PlanarModel

variable {S S' : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
  [T2Space S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {g n : ℕ} {e : Fin g → ℝ × ℝ → S} {e' : Fin g → ℝ × ℝ → S'}

/-- Models in which a homomorphism respecting complements and sides is a move of the plane. -/
theorem exists_matched (M : PlanarModel e n) (M₀ : PlanarModel e' n)
    (hE : M₀.endEquiv = M.endEquiv) (hinj : ∀ M' : PlanarModel e' n, Injective M'.hom)
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) (he' : ∀ i, IsAnnularBand (𝓡 2) (e' i))
    (hd' : Pairwise (Disjoint on fun i => range (e' i))) (hc' : IsConnected (coreCompl e'))
    {x : S} {x' : S'} (hx : x ∈ coreCompl e) (hx' : x' ∈ coreCompl e')
    (θ : FundamentalGroup S x →* FundamentalGroup S' x')
    (hB : ∀ p : Path x x, (∀ t, p t ∈ coreCompl e) → ∃ p' : Path x' x',
      (∀ t, p' t ∈ coreCompl e') ∧ θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'))
    {η : Fin g × Bool → ℤˣ}
    (hC : ∀ k : Fin g × Bool, ∃ (r : Path x (e k.1 (0, coreSide k.2)))
      (r' : Path x' (e' k.1 (0, coreSide k.2))), (∀ t, r t ∈ coreCompl e) ∧
        (∀ t, r' t ∈ coreCompl e') ∧
        θ (tie (Path.Homotopic.Quotient.mk r)
            (Path.Homotopic.Quotient.mk (bandEdge (he k.1) (coreSide k.2)))) =
          tie (Path.Homotopic.Quotient.mk r')
            (Path.Homotopic.Quotient.mk (bandEdge (he' k.1) (coreSide k.2))) ^ (η k : ℤ)) :
    ∃ (M' : PlanarModel e' n) (h : PlaneMove n) (u : Path (M.chart (base n)) x)
      (u' : Path (M'.chart (base n)) x') (G : FundamentalGroup S' (M'.chart (base n))),
      M'.endEquiv = M.endEquiv ∧ (∀ k, M'.sign k = η k * M.sign k) ∧
      (∀ k, h.perm k = k ∧ h.sign k = 1) ∧
      ∀ c, tieHom (Path.Homotopic.Quotient.mk u')
          (θ (tieHom (Path.Homotopic.Quotient.mk u.symm) (M.hom c))) =
        G * M'.hom (h.hom c) * G⁻¹ := by
  have hb : ∀ {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T]
      {f : Fin g → ℝ × ℝ → T} (N : PlanarModel f n), N.chart (base n) ∈ coreCompl f :=
    fun N => N.mapsTo_toFun (base n).2
  obtain ⟨u, hu⟩ := exists_path_coreCompl he hc (hb M) hx
  -- the senses agree at all ends
  have hconst : ∀ M' : PlanarModel e' n, M'.endEquiv = M.endEquiv →
      ∃ c : ℤˣ, ∀ k, η k * M.sign k * M'.sign k = c := fun M' hM' => by
    obtain ⟨u', hu'⟩ := exists_path_coreCompl he' hc' (hb M') hx'
    obtain ⟨Φ, -, hΦ⟩ := M.exists_endHom M' hM' (hinj M') he hd he' hd' θ hB hC u hu u' hu'
    refine ⟨η (M.endEquiv.symm none) * M.sign (M.endEquiv.symm none) *
      M'.sign (M.endEquiv.symm none), fun k => ?_⟩
    have h := units_eq_of_endWord Φ (ε := fun l => η (M.endEquiv.symm l) *
      M.sign (M.endEquiv.symm l) * M'.sign (M.endEquiv.symm l)) (fun l => by
        simpa using hΦ (M.endEquiv.symm l)) (M.endEquiv k)
    simpa using h
  obtain ⟨M', hM', hsign⟩ : ∃ M' : PlanarModel e' n, M'.endEquiv = M.endEquiv ∧
      ∀ k, η k * M.sign k * M'.sign k = 1 := by
    obtain ⟨c, hcst⟩ := hconst M₀ hE
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact ⟨M₀, hE, hcst⟩
    · exact ⟨M₀.reflect, hE, fun k => by rw [sign_reflect, mul_neg, hcst, neg_neg]⟩
  obtain ⟨u', hu'⟩ := exists_path_coreCompl he' hc' (hb M') hx'
  obtain ⟨Φ, hhom, hΦ⟩ := M.exists_endHom M' hM' (hinj M') he hd he' hd' θ hB hC u hu u' hu'
  have hΦ' : ∀ l, ∃ d, Φ (endWord l) = d * endWord l * d⁻¹ := fun l => by
    obtain ⟨d, hd⟩ := hΦ (M.endEquiv.symm l)
    rw [hsign, Equiv.apply_symm_apply, Units.val_one, zpow_one] at hd
    exact ⟨d, hd⟩
  obtain ⟨g₀, hg₀⟩ := hΦ' none
  obtain ⟨h, G, hps, hh⟩ := exists_planeMove Φ (fun k => hΦ' (some k)) (g₀ := g₀)
    (by rw [prod_lasso]; exact hg₀)
  refine ⟨M', h, u, u', M'.hom G, hM', fun k => ?_, hps, fun c => ?_⟩
  · have := hsign k
    rw [mul_eq_one_iff_inv_eq, Int.units_inv_eq_self] at this
    exact this.symm
  · rw [← hhom, hh, map_mul, map_mul, map_inv]

end PlanarModel

end Canon

end
