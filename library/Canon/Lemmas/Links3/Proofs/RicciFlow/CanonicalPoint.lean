/-
Canonical neighbourhoods in terms of those of the arguments about Ricci flow.
-/
import Canon.Lemmas.Links3.Proofs.RicciFlow.CapPoint
import Canon.Lemmas.Links3.Proofs.RicciFlow.RoundComponent
import Canon.Lemmas.Riemannian.Surgery.Existence.CapNeighbourhoodStatic

/-!
# Canonical neighbourhoods

The arguments about Ricci flow have one notion of a canonical neighbourhood,
`Riemannian.Surgery.IsCanonicalAt`. It includes bounds for the derivatives of the scalar curvature,
which hold on necks and caps, and which `Published3.RicciFlow.IsCanonicalAt` does not ask of closed
components. With them each canonical neighbourhood of good quality is one of the arguments.

* `Published3.RicciFlow.exists_isCanonicalAt_surgery`: at one point.
* `Published3.RicciFlow.exists_hasCanonicalNeighbourhoods_surgery`: the canonical neighbourhood
  assumption.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set Metric Topology Riemannian.Coord TopologicalSpace

noncomputable section

namespace Published3.RicciFlow

/-- The derivatives of the scalar curvature at the centre of a neck. -/
private theorem exists_isCanonicalAt_of_isNeckCentre :
    ∃ ε₀ > 0, ∃ D : ℝ, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε : ℝ} {x : M}, ε ≤ ε₀ → _root_.Riemannian.Surgery.IsNeckCentre g ε x →
        0 < _root_.Riemannian.Global.scal g x ∧
          _root_.Riemannian.Surgery.IsCanonicalAt g ε D x := by
  obtain ⟨ε₁, hε₁, B, hB⟩ := _root_.Riemannian.Surgery.exists_derivSq_le_neck 2
  obtain ⟨ε₂, hε₂, hscal⟩ := _root_.Riemannian.Surgery.exists_scal_near_neck
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, 81 * max B 1 * 2 ^ 3, ?_⟩
  rintro M _ _ _ g ε x hε ⟨Q, φ, hφ, u, hu, rfl⟩
  have hQ := hφ.scale_pos
  have hR := hscal g hφ (hε.trans (min_le_right _ _)) u
    (_root_.Riemannian.Surgery.mem_shell_of_norm_eq_one (inv_pos.2 hφ.quality_pos) hu)
  rw [abs_le] at hR
  obtain ⟨-, -, h1, h2⟩ := _root_.Riemannian.Surgery.bounds_of_derivSq_le hQ (le_max_right B 1)
    one_le_two (by linarith) fun k hk => (hB g hφ (hε.trans (min_le_left _ _)) u hu k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left B 1) (pow_nonneg hQ.le _))
  exact ⟨by linarith, Or.inl ⟨Q, φ, hφ, u, hu, rfl⟩, h1, h2⟩

section Monotone

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε C C' : ℝ} {x : M}

/-- Cap points of the arguments persist when the constant grows. -/
private theorem isCapPoint_mono (h : _root_.Riemannian.Surgery.IsCapPoint g ε C x) (h0 : 0 < C)
    (hC : C ≤ C') : _root_.Riemannian.Surgery.IsCapPoint g ε C' x := by
  obtain ⟨K, Q, φ, hφ, hx, htop, hin, hout, hK⟩ := h
  refine ⟨K, Q, φ, hφ, hx, htop, hin, hout, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hK z hz
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hC
    (pos_of_mul_pos_right (hφ.scale_pos.trans_le h1) h0.le).le),
    h2.trans (mul_le_mul_of_nonneg_right hC hφ.scale_pos.le),
    _root_.Riemannian.Surgery.ball_subset_ball
      (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) h3⟩

/-- Components of positive curvature of the arguments persist when the constant grows. -/
private theorem isPositiveComponentPoint_mono
    (h : _root_.Riemannian.Surgery.IsPositiveComponentPoint g C x) (h0 : 0 < C) (hC : C ≤ C') :
    _root_.Riemannian.Surgery.IsPositiveComponentPoint g C' x := fun z hz => by
  have hR := (div_pos_iff_of_pos_left h0).1
    (ENNReal.ofReal_pos.1 (bot_le.trans_lt (h x mem_connectedComponent).2.2.2))
  rw [Real.sqrt_pos] at hR
  obtain ⟨h1, h2, h3, h4⟩ := h z hz
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hC
    (pos_of_mul_pos_right (hR.trans_le h2) h0.le).le),
    h3.trans (mul_le_mul_of_nonneg_right hC hR.le),
    _root_.Riemannian.Surgery.ball_subset_ball
      (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)) h4⟩

/-- The bounds for the derivatives of the scalar curvature in index notation. -/
private theorem derivative_bounds_iff :
    (Riemannian.gradientNormSqAt g (Riemannian.scalarCurvatureAt g) x ≤
        C * Riemannian.scalarCurvatureAt g x ^ 3 ∧
      |Riemannian.laplaceBeltrami g (Riemannian.scalarCurvatureAt g) x +
          2 * Riemannian.ricciNormSqAt g x| ≤ C * Riemannian.scalarCurvatureAt g x ^ 2) ↔
      _root_.Riemannian.Global.gradInner g (_root_.Riemannian.Global.scal g)
          (_root_.Riemannian.Global.scal g) x ≤ C * _root_.Riemannian.Global.scal g x ^ 3 ∧
        |_root_.Riemannian.Global.lap g (_root_.Riemannian.Global.scal g) x +
          2 * _root_.Riemannian.Global.ricNormSq g x| ≤
            C * _root_.Riemannian.Global.scal g x ^ 2 := by
  have hR : _root_.Riemannian.Global.scal g = Riemannian.scalarCurvatureAt g :=
    funext (scal_eq_scalarCurvatureAt g)
  have hs := _root_.Riemannian.Global.contMDiff_scal g
  rw [gradInner_eq_gradientNormSqAt, lap_eq_laplaceBeltrami g hs, ricNormSq_eq_ricciNormSqAt, hR]

end Monotone

/-- **Canonical neighbourhoods.** Let `ε' > 0`. If `ε` is small and `C` is large, an
`(ε, C)`-canonical neighbourhood is an `(ε', C²)`-canonical neighbourhood of the arguments, provided
that, in the case of a closed component, the derivatives of the scalar curvature have the bounds
that the arguments ask for. On necks and caps these hold. -/
theorem exists_isCanonicalAt_surgery {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε₀ > 0, ∃ D : ℝ, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε C : ℝ} {x : M}, ε ≤ ε₀ → D ≤ C → IsCanonicalAt g ε C x →
        (IsPositiveComponentPoint g C x ∨ IsRoundComponentPoint g ε x →
          Riemannian.gradientNormSqAt g (Riemannian.scalarCurvatureAt g) x ≤
              C ^ 2 * Riemannian.scalarCurvatureAt g x ^ 3 ∧
            |Riemannian.laplaceBeltrami g (Riemannian.scalarCurvatureAt g) x +
                2 * Riemannian.ricciNormSqAt g x| ≤ C ^ 2 * Riemannian.scalarCurvatureAt g x ^ 2) →
        _root_.Riemannian.Surgery.IsCanonicalAt g ε' (C ^ 2) x := by
  obtain ⟨ε₁, hε₁, D, hneck⟩ := exists_isCanonicalAt_of_isNeckCentre
  obtain ⟨ε₂, hε₂, hcap⟩ := exists_isCapPoint_surgery hε' one_lt_two
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  refine ⟨min (min ε₁ ε' / √2) (min ε₂ (1 / 3000)),
    lt_min (div_pos (lt_min hε₁ hε') h2) (lt_min hε₂ (by norm_num)), max D 9, ?_⟩
  intro M _ _ _ _ g ε C x hε hC h hder
  rw [le_min_iff, le_div_iff₀' h2, le_min_iff, le_min_iff] at hε
  rw [max_le_iff] at hC
  have hC2 : 2 * C ≤ C ^ 2 := by nlinarith
  have hCC : C ≤ C ^ 2 := by linarith
  rcases h with h | ⟨U, φ, hU, hx⟩ | h | h
  · obtain ⟨h1, h2⟩ := hneck g (x := x) hε.1.1 h.surgery
    exact h2.mono h1 hε.1.2 (hC.1.trans hCC)
  · refine ⟨Or.inr (Or.inl (isCapPoint_mono (hcap g hε.2.1 ⟨U, φ, hU, hx⟩) (by linarith) hC2)),
      derivative_bounds_iff.1 ?_⟩
    obtain ⟨c, hc, hcU⟩ := hU.derivative_le
    obtain ⟨h1, h2⟩ := hcU x (interior_subset hx).1
    have hR := hU.curvature_pos x (interior_subset hx).1
    exact ⟨h1.trans (by gcongr; exacts [hc.1, hc.2.le]), h2.trans (by gcongr; linarith [hc.2])⟩
  · exact ⟨Or.inr (Or.inr (isPositiveComponentPoint_mono h.surgery (by linarith) hCC)),
      derivative_bounds_iff.1 (hder (Or.inl h))⟩
  · exact ⟨Or.inr (Or.inr (isPositiveComponentPoint_mono (h.surgery hε.2.2) (by norm_num)
      (hC.2.trans hCC))), derivative_bounds_iff.1 (hder (Or.inr h))⟩

/-- **The canonical neighbourhood assumption.** Let `ε' > 0`. If `ε` is small and `C` is large, the
assumption with the parameters `ε` and `C` implies that of the arguments with the parameters `ε'`
and `C²`, provided that the derivatives of the scalar curvature are bounded on the closed
components. -/
theorem exists_hasCanonicalNeighbourhoods_surgery {ε' : ℝ} (hε' : 0 < ε') :
    ∃ ε₀ > 0, ∃ D : ℝ, ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
      {ε C r : ℝ}, ε ≤ ε₀ → D ≤ C → HasCanonicalNeighbourhoods g ε C r →
        (∀ x, (r ^ 2)⁻¹ ≤ Riemannian.scalarCurvatureAt g x →
          IsPositiveComponentPoint g C x ∨ IsRoundComponentPoint g ε x →
          Riemannian.gradientNormSqAt g (Riemannian.scalarCurvatureAt g) x ≤
              C ^ 2 * Riemannian.scalarCurvatureAt g x ^ 3 ∧
            |Riemannian.laplaceBeltrami g (Riemannian.scalarCurvatureAt g) x +
                2 * Riemannian.ricciNormSqAt g x| ≤ C ^ 2 * Riemannian.scalarCurvatureAt g x ^ 2) →
        _root_.Riemannian.Surgery.HasCanonicalNeighbourhoods g ε' (C ^ 2) r := by
  obtain ⟨ε₀, hε₀, D, h⟩ := exists_isCanonicalAt_surgery hε'
  refine ⟨ε₀, hε₀, D, fun g ε C r hε hC hg hder x hx => ?_⟩
  rw [scal_eq_scalarCurvatureAt] at hx
  exact h g hε hC (hg x hx) (hder x hx)

end Published3.RicciFlow
